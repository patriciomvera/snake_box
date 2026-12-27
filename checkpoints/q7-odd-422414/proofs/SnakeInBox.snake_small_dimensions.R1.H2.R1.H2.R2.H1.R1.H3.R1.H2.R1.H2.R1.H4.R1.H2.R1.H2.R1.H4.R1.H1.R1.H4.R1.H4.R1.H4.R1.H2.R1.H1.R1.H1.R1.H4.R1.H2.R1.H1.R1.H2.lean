import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103366643826858) (lf 8389566525) (lf 16912449637)) (node (lf 116558434312338) (lf 1663051) (lf 3375457) (lf 116558434312338)) (node (lf 10738679950) (lf 136904298930391) (lf 138548666662936) (lf 10738679950)) (node (lf 11879686285) (lf 2007269) (lf 12482887738) (lf 11879686285))) (node (node (lf 13355835527) (lf 139100906021037) (lf 3326211) (lf 13355835527)) (node (lf 118209782161559) (lf 7583948817) (lf 3375473) (lf 118209782161559)) (node (lf 12953329821) (lf 14832787611) (lf 1335342) (lf 12953329821)) (node (lf 1466419) (lf 15235375275) (lf 12885737536) (lf 1466419))) (node (node (lf 24740957921293) (lf 106115490054304) (lf 3522863) (lf 24740957921293)) (node (lf 1269787) (lf 14564368595) (lf 10939924496) (lf 1269787)) (node (lf 8265006124671490523280) (lf 15101305037) (lf 16644333688) (lf 8265006124671490523280)) (node (lf 1396146674501828630) (lf 134706483585203) (lf 16241942642) (lf 1396146674501828630))) (node (node (lf 792721505079378056) (lf 1745097) (lf 3178821) (lf 792721505079378056)) (node (lf 85837127663781805736280084) (lf 118761685827734) (lf 85772107743256) (lf 85837127663781805736280084)) (node (lf 56628540203047) (lf 15101296856) (lf 102266795671606) (lf 56628540203047)) (node (lf 66524816023577) (lf 1135043461982748884) (lf 133055269191766) (lf 66524816023577)))) (node (node (node (lf 1597575) (lf 1548349) (lf 68727329366077) (lf 16912449638)) (node (lf 30238247673863) (lf 761933) (lf 3539297) (lf 30238247673863)) (node (lf 18143888220177) (lf 136903762043033) (lf 102265050841116) (lf 18143888220177)) (node (lf 1360113478899417126) (lf 1612345298024710182) (lf 15369453626) (lf 1360113478899417126))) (node (node (lf 7305658333200028598407) (lf 139101174472861) (lf 3514795) (lf 7305658333200028598407)) (node (lf 12282159239) (lf 1728595) (lf 3309941) (lf 12282159239)) (node (lf 15100813465) (lf 120960373571738) (lf 1335363) (lf 15100813465)) (node (lf 102816619585683) (lf 16980484301) (lf 138551351017536) (lf 102816619585683))) (node (node (lf 918828892453707914) (lf 581699) (lf 3424567) (lf 918828892453707914)) (node (lf 1286299) (lf 16443449557) (lf 105562780467216) (lf 1286299)) (node (lf 1368227) (lf 16980353229) (lf 548910) (lf 1368227)) (node (lf 101717107957911) (lf 134156727763122) (lf 14362001486) (lf 101717107957911))) (node (node (lf 5570224147) (lf 1876181) (lf 3359055) (lf 5570224147)) (node (lf 103914386186389) (lf 66526426882133) (lf 102264782405656) (lf 103914386186389)) (node (lf 32438747504683) (lf 15101264032) (lf 12214452278) (lf 32438747504683)) (node (lf 136902151184537) (lf 1693419988130136120) (lf 15369764960) (lf 136902151184537)))) (node (node (node (lf 1335443) (lf 35738221977629) (lf 139104597410012) (lf 138554706460786)) (node (lf 47832446984199) (lf 1062970472097464460) (lf 3342691) (lf 47832446984199)) (node (lf 53328528777233) (lf 136904298930377) (lf 10469621788) (lf 53328528777233)) (node (lf 1450033) (lf 15638233288) (lf 136351925076026) (lf 1450033))) (node (node (lf 2885804043) (lf 1581121) (lf 3391773) (lf 2885804043)) (node (lf 7896026202252887867526) (lf 16309215443) (lf 3424633) (lf 7896026202252887867526)) (node (lf 88521223381137) (lf 14094516378) (lf 14362632278) (lf 88521223381137)) (node (lf 837769598262853778) (lf 1657386792527921200) (lf 14362894422) (lf 837769598262853778))) (node (node (lf 43433863536647) (lf 1630403) (lf 3350935) (lf 43433863536647)) (node (lf 12550627475) (lf 1540279456911474758) (lf 117657408552976) (lf 12550627475)) (node (lf 434221) (lf 139103322218701) (lf 15033172014) (lf 434221)) (node (lf 101167352037526) (lf 68727597867093) (lf 917582) (lf 101167352037526))) (node (node (lf 10403111059) (lf 118210990497927) (lf 3277139) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 66526426882073) (lf 10201186328) (lf 6936696433977169445004)) (node (lf 12550774955) (lf 1089996469384528034) (lf 12214648886) (lf 12550774955)) (node (lf 136352328261784) (lf 136905574121656) (lf 136354475212896) (lf 136352328261784)))) (node (node (node (lf 9597689991) (lf 106115557187757) (lf 3162371) (lf 9597689991)) (node (lf 12282175639) (lf 6510207049) (lf 3506535) (lf 12282175639)) (node (lf 53330676293657) (lf 8265118743802991411352) (lf 10469818396) (lf 53330676293657)) (node (lf 62126769446959) (lf 15906463915) (lf 12885540928) (lf 62126769446959))) (node (node (lf 13624270987) (lf 1441187618644951072) (lf 3309867) (lf 13624270987)) (node (lf 119307280507029) (lf 8929188018558074372242) (lf 3416479) (lf 119307280507029)) (node (lf 123708011454621) (lf 68725987057741) (lf 1335398) (lf 123708011454621)) (node (lf 7852171315) (lf 7852679219) (lf 835651) (lf 7852171315))) (node (node (lf 79174434898054) (lf 11953940565911115726914) (lf 3473729) (lf 79174434898054)) (node (lf 1532059) (lf 118761685926086) (lf 9664593936) (lf 1532059)) (node (lf 15302230178) (lf 139103053652125) (lf 917550) (lf 15302230178)) (node (lf 66524816023607) (lf 139104933028053) (lf 123159664394326) (lf 66524816023607))) (node (node (lf 14161240211) (lf 15638012103) (lf 3473751) (lf 14161240211)) (node (lf 10805797015) (lf 123709622509781) (lf 10201382936) (lf 10805797015)) (node (lf 11879686315) (lf 958565) (lf 138550679928886) (lf 11879686315)) (node (lf 103916399648939) (lf 1024059) (lf 917605) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 103366643826842) (lf 8389501021) (lf 16913309820)) (node (lf 116558702747794) (lf 1679563) (lf 3440993) (lf 116558702747794)) (node (lf 10738647182) (lf 123709622509721) (lf 10940022812) (lf 10738647182)) (node (lf 15906250925) (lf 1612345848116297798) (lf 117660227125306) (lf 15906250925))) (node (node (lf 11208417415) (lf 139100906021021) (lf 3350935) (lf 11208417415)) (node (lf 12282159251) (lf 7584096333) (lf 3441009) (lf 12282159251)) (node (lf 15100813469) (lf 14832722075) (lf 12215148598) (lf 15100813469)) (node (lf 32439284441139) (lf 129757540335786) (lf 12885819456) (lf 32439284441139))) (node (node (lf 86321394720907) (lf 106115489988768) (lf 3309875) (lf 86321394720907)) (node (lf 10537361555) (lf 14832804051) (lf 9664053264) (lf 10537361555)) (node (lf 352291) (lf 16980386013) (lf 16912769148) (lf 352291)) (node (lf 1396146674501730326) (lf 133605898215603) (lf 16644595832) (lf 1396146674501730326))) (node (node (lf 792721505079361672) (lf 1876169) (lf 3260741) (lf 792721505079361672)) (node (lf 85837127663781805736280076) (lf 118211594469526) (lf 10939990040) (lf 85837127663781805736280076)) (node (lf 12215181474) (lf 123709823844512) (lf 105565330604086) (lf 12215181474)) (node (lf 106115288719513) (lf 2039929) (lf 136353804124246) (lf 106115288719513)))) (node (node (node (lf 1204363) (lf 35738222026781) (lf 139104664527069) (lf 16241279088)) (node (lf 47830433718279) (lf 14832738507) (lf 3162467) (lf 47830433718279)) (node (lf 35736342732825) (lf 136904298930389) (lf 105563585773596) (lf 35736342732825)) (node (lf 1360113478899417102) (lf 1908841) (lf 12483084346) (lf 1360113478899417102))) (node (node (lf 84122371432583) (lf 139100905906333) (lf 3547567) (lf 84122371432583)) (node (lf 14429642887) (lf 12470512450370236071954) (lf 3342709) (lf 14429642887)) (node (lf 12953329809) (lf 14765670554) (lf 1597603) (lf 12953329809)) (node (lf 133603213631667) (lf 16980484269) (lf 639043) (lf 133603213631667))) (node (node (lf 1171471) (lf 614467) (lf 3473719) (lf 1171471)) (node (lf 10537361555) (lf 16443482325) (lf 9664225296) (lf 10537361555)) (node (lf 1400995) (lf 16980353181) (lf 1597486) (lf 1400995)) (node (lf 101167352135846) (lf 1099011914909499570) (lf 15033172046) (lf 101167352135846))) (node (node (lf 10134659219) (lf 1026937276964864194) (lf 3440975) (lf 10134659219)) (node (lf 121506572230805) (lf 66526963769431) (lf 105563317338136) (lf 121506572230805)) (node (lf 32438747488267) (lf 123709823844512) (lf 117659958689846) (lf 32438747488267)) (node (lf 105565532897432) (lf 1693419987324829752) (lf 15033221216) (lf 105565532897432)))) (node (node (node (lf 1597587) (lf 68723839311925) (lf 139104597409980) (lf 138555109113976)) (node (lf 10268893331) (lf 1504245711217672206) (lf 3359079) (lf 10268893331)) (node (lf 53330676293661) (lf 123709622395033) (lf 117658213859356) (lf 53330676293661)) (node (lf 35737416622125) (lf 1941731) (lf 138550948364346) (lf 35737416622125))) (node (node (lf 9597722763) (lf 1441187618913452080) (lf 3178789) (lf 9597722763)) (node (lf 1253401) (lf 14430134419) (lf 3449251) (lf 1253401)) (node (lf 123705863938201) (lf 1810525) (lf 15033172003) (lf 123705863938201)) (node (lf 1089971177395601554) (lf 1990771) (lf 15033172035) (lf 1089971177395601554))) (node (node (lf 9961593089371192508422) (lf 1663171) (lf 3375425) (lf 9961593089371192508422)) (node (lf 1269907) (lf 1540279456911474710) (lf 123154966773776) (lf 1269907)) (node (lf 10773348927599370633250) (lf 123709890863261) (lf 827438) (lf 10773348927599370633250)) (node (lf 100617260679318) (lf 112434676543674628493180980) (lf 16241279054) (lf 100617260679318))) (node (node (lf 12013723795) (lf 109964519030918) (lf 3293523) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 53332287332377) (lf 117657945423896) (lf 8117288054694580748428)) (node (lf 12550758539) (lf 827491) (lf 12214730806) (lf 12550758539)) (node (lf 1531963) (lf 136905573990584) (lf 138553498501216) (lf 1531963)))) (node (node (node (lf 10134560903) (lf 106115557187741) (lf 3187075) (lf 10134560903)) (node (lf 14429659287) (lf 7583948873) (lf 3539303) (lf 14429659287)) (node (lf 53330676293649) (lf 9150562459341049888920) (lf 10469900316) (lf 53330676293649)) (node (lf 62125695688721) (lf 1859787) (lf 117660629778496) (lf 62125695688721))) (node (node (lf 11476885643) (lf 106115557171377) (lf 3359023) (lf 11476885643)) (node (lf 119309428007061) (lf 6241820755) (lf 3383707) (lf 119309428007061)) (node (lf 123705863905425) (lf 53332555702301) (lf 917539) (lf 123705863905425)) (node (lf 7852204085) (lf 64329148424243) (lf 1597542) (lf 7852204085))) (node (node (lf 1187857) (lf 1646787) (lf 3506497) (lf 1187857)) (node (lf 12550627475) (lf 972895731106496662) (lf 133050571571216) (lf 12550627475)) (node (lf 1368103) (lf 9298167940976408625308) (lf 16241279022) (lf 1368103)) (node (lf 66524279136281) (lf 1135043461982863588) (lf 15369683030) (lf 66524279136281))) (node (node (lf 14161436819) (lf 15638143177) (lf 3490135) (lf 14161436819)) (node (lf 87971266216078) (lf 136903762043093) (lf 10201464856) (lf 87971266216078)) (node (lf 12684992683) (lf 1876195) (lf 105565599039546) (lf 12684992683)) (node (lf 103916399648923) (lf 942139) (lf 1876080) (lf 103916399648923))))) (node (node (node (node (lf 1204359) (lf 103366643761306) (lf 8389500989) (lf 917606)) (node (lf 1237015) (lf 13758980235) (lf 3490145) (lf 1237015)) (node (lf 10335993998) (lf 136903762043081) (lf 10469359644) (lf 10335993998)) (node (lf 12684992653) (lf 1612345848116297766) (lf 123157785346106) (lf 12684992653))) (node (node (lf 13355901063) (lf 106115557073053) (lf 3449251) (lf 13355901063)) (node (lf 14429642899) (lf 7584096329) (lf 3457393) (lf 14429642899)) (node (lf 10805780625) (lf 14161633435) (lf 12483584058) (lf 10805780625)) (node (lf 32439284424723) (lf 1941613) (lf 133053792796736) (lf 32439284424723))) (node (node (lf 95118293082253) (lf 106115221553312) (lf 3326259) (lf 95118293082253)) (node (lf 10537361547) (lf 16443416787) (lf 100065222246416) (lf 10537361547)) (node (lf 417827) (lf 15101304989) (lf 12482723886) (lf 417827)) (node (lf 1396146124410372118) (lf 134156727894226) (lf 16912449603) (lf 1396146124410372118))) (node (node (lf 3422724115) (lf 1745101) (lf 3293509) (lf 3422724115)) (node (lf 121506840682651) (lf 1777753) (lf 10200924184) (lf 121506840682651)) (node (lf 11208507526) (lf 123709823844512) (lf 12214362166) (lf 11208507526)) (node (lf 136902151184567) (lf 1693419988130267224) (lf 138552827412566) (lf 136902151184567)))) (node (node (node (lf 1335435) (lf 68723839311931) (lf 139104664395965) (lf 16643981424)) (node (lf 47832447000599) (lf 15906480331) (lf 3228003) (lf 47832447000599)) (node (lf 53328528777241) (lf 123709622493337) (lf 10469531676) (lf 53328528777241)) (node (lf 1360113478899384334) (lf 66528037642343) (lf 12483166266) (lf 1360113478899384334))) (node (node (lf 110511187435657) (lf 864795044787617948) (lf 3244303) (lf 110511187435657)) (node (lf 14429905047) (lf 14430150867) (lf 3252619) (lf 14429905047)) (node (lf 15100813457) (lf 14765605018) (lf 1335374) (lf 15100813457)) (node (lf 133602945163411) (lf 15906480301) (lf 1597518) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 680003) (lf 3506487) (lf 43433863553039)) (node (lf 10537361547) (lf 14832803989) (lf 13087408144) (lf 10537361547)) (node (lf 1466531) (lf 139103322218709) (lf 639022) (lf 1466531)) (node (lf 101167352135830) (lf 133605831098546) (lf 1876046) (lf 101167352135830))) (node (node (lf 10403094675) (lf 1630279) (lf 3490127) (lf 10403094675)) (node (lf 103914386186381) (lf 53332287348761) (lf 10201096216) (lf 103914386186381)) (node (lf 10994520700901422022666) (lf 1859683) (lf 123157516910646) (lf 10994520700901422022666)) (node (lf 136352328261814) (lf 136905641107641) (lf 15033303136) (lf 136352328261814)))) (node (node (node (lf 873787397950750854) (lf 68723839311917) (lf 139104597278908) (lf 873787397950750854)) (node (lf 100615582834835) (lf 6510207053) (lf 3424615) (lf 100615582834835)) (node (lf 35736342700049) (lf 136904298930329) (lf 123155772080156) (lf 35736342700049)) (node (lf 35737416622121) (lf 1941707) (lf 12885450816) (lf 35737416622121))) (node (node (lf 10403045515) (lf 1441187618913452064) (lf 3309861) (lf 10403045515)) (node (lf 84628054252200188107210772) (lf 133605092909203) (lf 3539321) (lf 84628054252200188107210772)) (node (lf 106113677893777) (lf 68725987057749) (lf 15033720928) (lf 106113677893777)) (node (lf 1089973376418857106) (lf 7852679267) (lf 15033983072) (lf 1089973376418857106))) (node (node (lf 9731956875) (lf 1728707) (lf 3408193) (lf 9731956875)) (node (lf 12550627467) (lf 1540279456911376406) (lf 15369109520) (lf 12550627467)) (node (lf 1417379) (lf 139103322218653) (lf 1876014) (lf 1417379)) (node (lf 1515577) (lf 139104933028083) (lf 16643981390) (lf 1515577))) (node (node (lf 14161207443) (lf 1646665) (lf 3359063) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 53332287234073) (lf 123155503644696) (lf 8117414157133615939724)) (node (lf 837764100167843978) (lf 860261) (lf 133053121708086) (lf 837764100167843978)) (node (lf 4094124083) (lf 136904768684216) (lf 835685) (lf 4094124083)))) (node (node (node (lf 10134610055) (lf 139101174472891) (lf 3227907) (lf 10134610055)) (node (lf 100615582834823) (lf 7584096335) (lf 3244397) (lf 100615582834823)) (node (lf 10805813401) (lf 9150593986187708924056) (lf 133051376877596) (lf 10805813401)) (node (lf 62126769446929) (lf 1859755) (lf 123158187999296) (lf 62126769446929))) (node (node (lf 13624500363) (lf 106115288670369) (lf 3440943) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 7852433491) (lf 83572547584016) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 68725987057693) (lf 1335408) (lf 123708011454617)) (node (lf 1499191) (lf 63228563054643) (lf 917571) (lf 1499191))) (node (node (lf 720655664502898824) (lf 1745091) (lf 3522881) (lf 720655664502898824)) (node (lf 12550627467) (lf 118761685926038) (lf 136349106503696) (lf 12550627467)) (node (lf 30239724216359) (lf 1843297) (lf 16643981358) (lf 30239724216359)) (node (lf 35737953542169) (lf 1117027414004498644) (lf 14362132566) (lf 35737953542169))) (node (node (lf 15944596496403) (lf 14564270217) (lf 3539287) (lf 15944596496403)) (node (lf 87971266216078) (lf 119311441764505) (lf 133051108442136) (lf 87971266216078)) (node (lf 15906218155) (lf 1908965) (lf 12482797626) (lf 15906218155)) (node (lf 103916399583387) (lf 2072701) (lf 16242221170) (lf 103916399583387))))) (node (node (node (node (lf 1335431) (lf 102816283967642) (lf 8389369917) (lf 16241279078)) (node (lf 30238247673875) (lf 1663115) (lf 3514795) (lf 30238247673875)) (node (lf 1318945) (lf 119311441666201) (lf 100066027552796) (lf 1318945)) (node (lf 15906349229) (lf 1612345848116068390) (lf 12483076154) (lf 15906349229))) (node (node (lf 13356032135) (lf 139101174472877) (lf 3482023) (lf 13356032135)) (node (lf 118209782145171) (lf 7584096273) (lf 3482023) (lf 118209782145171)) (node (lf 12953329817) (lf 14765670602) (lf 12886237248) (lf 12953329817)) (node (lf 92487031319405306755432466) (lf 13429788191944442740780) (lf 136352327729216) (lf 92487031319405306755432466))) (node (node (lf 112711552868493) (lf 1597507) (lf 3359031) (lf 112711552868493)) (node (lf 12550643867) (lf 14832836821) (lf 102264245534736) (lf 12550643867)) (node (lf 811043) (lf 16980353237) (lf 12885426222) (lf 811043)) (node (lf 101717107957927) (lf 134156727894194) (lf 16913031292) (lf 101717107957927))) (node (node (lf 3422740499) (lf 1876173) (lf 3342661) (lf 3422740499)) (node (lf 86322065875085) (lf 53332287348821) (lf 100065759117336) (lf 86322065875085)) (node (lf 1400875) (lf 15101296800) (lf 13087719478) (lf 1400875)) (node (lf 136901614297241) (lf 1693419988130267192) (lf 15033213024) (lf 136901614297241)))) (node (node (node (lf 1597579) (lf 68723570860061) (lf 139104127525053) (lf 16912449648)) (node (lf 47832446984211) (lf 15906611405) (lf 3309923) (lf 47832446984211)) (node (lf 35736342732817) (lf 136903762026649) (lf 13087506460) (lf 35736342732817)) (node (lf 1360112928808026126) (lf 62129454243881) (lf 133053390143546) (lf 1360112928808026126))) (node (node (lf 109961364447366) (lf 1135011022429847708) (lf 3522841) (lf 109961364447366)) (node (lf 118209782145159) (lf 16309199059) (lf 3375481) (lf 118209782145159)) (node (lf 15101075617) (lf 120960373571738) (lf 14362001443) (lf 15101075617)) (node (lf 133603213598867) (lf 1135037413527748780) (lf 14362001475) (lf 133603213598867))) (node (node (lf 43433863536651) (lf 811075) (lf 3522871) (lf 43433863536651)) (node (lf 12550643867) (lf 1761367) (lf 9664315408) (lf 12550643867)) (node (lf 1859747) (lf 123709890928797) (lf 14362001454) (lf 1859747)) (node (lf 828762948696850582) (lf 2007157) (lf 835662) (lf 828762948696850582))) (node (node (lf 12013707411) (lf 56630687948871) (lf 3539279) (lf 12013707411)) (node (lf 121506572230797) (lf 66526426882121) (lf 13087473688) (lf 121506572230797)) (node (lf 102815948431499) (lf 13060808269526108487714) (lf 15369420854) (lf 102815948431499)) (node (lf 136351858475160) (lf 136905574121688) (lf 133055940280416) (lf 136351858475160)))) (node (node (node (lf 1543626759) (lf 68723839311901) (lf 139104060407996) (lf 1543626759)) (node (lf 10268893319) (lf 7583948877) (lf 3457383) (lf 10268893319)) (node (lf 53328528744465) (lf 136903761928345) (lf 15369207836) (lf 53328528744465)) (node (lf 35737416622097) (lf 1941675) (lf 13087801408) (lf 35737416622097))) (node (node (lf 11476787339) (lf 1441187618913386528) (lf 3326245) (lf 11476787339)) (node (lf 101715094462613) (lf 16309182611) (lf 3187075) (lf 101715094462613)) (node (lf 123705863938193) (lf 53332555767837) (lf 1876131) (lf 123705863938193)) (node (lf 3825639475) (lf 7852679251) (lf 1876163) (lf 3825639475))) (node (node (lf 9731956871) (lf 1859779) (lf 3440961) (lf 9731956871)) (node (lf 1269899) (lf 1540278906820018198) (lf 9664512016) (lf 1269899)) (node (lf 1876141) (lf 139103053717661) (lf 835630) (lf 1876141)) (node (lf 35737953558553) (lf 136905641320661) (lf 16912449614) (lf 35737953558553))) (node (node (lf 12013756563) (lf 14564270279) (lf 3424599) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 66526963769369) (lf 15369175064) (lf 8117414157133615890572)) (node (lf 1417261) (lf 893029) (lf 136351656640566) (lf 1417261)) (node (lf 3959840811) (lf 1024115) (lf 1876070) (lf 3959840811)))) (node (node (node (lf 11208351879) (lf 103916399599773) (lf 3293443) (lf 11208351879)) (node (lf 118207768879239) (lf 6510206993) (lf 3285391) (lf 118207768879239)) (node (lf 10805813393) (lf 14832787659) (lf 138548935098396) (lf 10805813393)) (node (lf 106114751766673) (lf 1663147) (lf 15369502784) (lf 106114751766673))) (node (node (lf 15944059559947) (lf 106115490054320) (lf 3457327) (lf 15944059559947)) (node (lf 7969714099905612644488) (lf 7852433429) (lf 85771570872336) (lf 7969714099905612644488)) (node (lf 123708011454609) (lf 15101305045) (lf 16241680498) (lf 123708011454609)) (node (lf 1396146674501828646) (lf 134706483716307) (lf 1597552) (lf 1396146674501828646))) (node (node (lf 792721505079378060) (lf 1679561) (lf 3547567) (lf 792721505079378060)) (node (lf 1286173) (lf 972895731106496662) (lf 138548129792016) (lf 1286173)) (node (lf 30239724199943) (lf 1585320401323098144) (lf 16912449582) (lf 30239724199943)) (node (lf 66524816023605) (lf 1135041812513980628) (lf 14362214486) (lf 66524816023605))) (node (node (lf 29139004497941) (lf 15638012041) (lf 3318163) (lf 29139004497941)) (node (lf 10738679958) (lf 123709622509769) (lf 136349643374616) (lf 10738679958)) (node (lf 12685025453) (lf 1941733) (lf 13087752250) (lf 12685025453)) (node (lf 102816351084699) (lf 8389566557) (lf 16644874360) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe9a30ac2b105b1 0x6742a3437786ee 0x664264419d8336 0x17520cec19d0986) (w 0x18342f883a7853a 0x124e25d84928c2f 0x125430cc4b30879 0x17ac1c685f08c37)) (q (w 0x187e25d84528c3b 0x12c222ec42b08b9 0x188e22b86218966 0x128e25884b30945) (w 0x10ea183c30704d5 0x12cc24146258976 0xe341f244b18962 0x18a625d84ae8c4f))) (q (q (w 0x12ba315c4bb0901 0x109c24b462d8926 0x10ee30f843a8c5f 0x73230fc629088d) (w 0x5840c4462983aa 0x18ce0cc82388c63 0xb8231ac20b0a35 0x6bc00a409f813e)) (q (w 0x2b40824637829a 0x18ee0ec81be8c73 0x5f60bd817d0825 0x18f62ce83430b51) (w 0xda231fc3d50791 0x26c08146418626 0x191604d80fe8c87 0x191e2d885310029)))) (q (q (q (w 0x116c242c4870909 0x11b6243846c8c93 0x52212c4250891 0x17ca066c0cb019a) (w 0x332325c5850446 0x336067857f0a4a 0x19362a185c70029 0x149e2cb85270029)) (q (w 0x14d629a85b50029 0x14962bf85250029 0x904122817f045d 0xd441a6826a8c9f) (w 0x105c0c18242869b 0xbf41834651844e 0xc1e1a1836685fb 0x11640c68427087d))) (q (q (w 0x14de29b8014887f 0x194e1298255064d 0xfa232ac4bb088d 0x195422946578c46) (w 0x113232dc1c30cb3 0xe0420844298852 0x12cc23b465d86fe 0x197e25d847488ef)) (q (w 0x52330c42b08f9 0x1102291c5670a46 0x11dc235442b8856 0x15ac0ec85e28883) (w 0xd2413546638b36 0x16740ec85f08ccb 0x14c40ac46678ada 0x150c0ac46698bb6))))) (q (q (q (q (w 0x86410e85438c06 0x19b606a80148cd7 0x802337c46104b1 0x104a338c14b029a) (w 0x564339c37f0702 0x19d62a186718ce2 0x108e0a98423086d 0x34421bc09301fd)) (q (w 0x19e61ea83f28cef 0x14c629885b10cd9 0xf1a336c0dd0409 0x192411b467b8702) (w 0x19fe06c81048cfb 0x74a340c2b305b9 0xb8a341c149029a 0xf1a342c25104aa))) (q (q (w 0x10fc11b468787aa 0x1a2e06980fe8d13 0xfba234c4bb08d1 0x198416a468d87aa) (w 0x18bc23c4661889e 0x112630c84488d1f 0x836106820b0a3d 0x18662c5820b0a31)) (q (w 0x1a4628282170abd 0x1a0e34286830029 0x1b416680eb0105 0x16b4296801480db) (w 0xdec1c083c48a5b 0x5960a481648d27 0x1a561be838107e1 0x3fa252c4270949)))) (q (q (q (w 0x1a5e04d811d823a 0xb6e128825505b5 0x421984b70831 0xbdc1f4443382a6) (w 0x62c21d82368d33 0x106c20c80008d37 0x106e06985348833 0x187e0e1861f07d5)) (q (w 0x1a760eb81d909fd 0xcaa0b1c14902c5 0x76c1f4469f81b2 0x1a660ed86988d43) (w 0xdc21c4c1610711 0x112a1b8c14f06f6 0xa9c2674427884e 0x8e432c863a8d47))) (q (q (w 0x1a9e15385d08d4b 0x1052354c3cf0821 0x1342355c3cf0412 0xd1c33246ad854e) (w 0x1742332c327068f 0xcc2351c5cb0d46 0x702357c0db0566 0x1ace11a86b18cb2)) (q (w 0x812354c3a50d51 0x36c19546b58642 0x109e21384968d6f 0x6fa35cc2c50571) (w 0xb2c20b46bb82c2 0x94c12a83308d7b 0x1b0609780fe8d7f 0x18a361c34306c1)))))) (q (q (q (q (q (w 0x65c26c46c584fa 0x1b260cc86c78ab2 0x169a363c19d0d8d 0xb0c1b046cb83b6) (w 0x1b3e13586cd8582 0x1252368c2b10661 0xd041b044958966 0x1b4e1a0826a8967)) (q (w 0xb8a107c20f0a15 0x9aa36ac023004e 0xa8426446d7858e 0x9aa36dc5a30db3) (w 0xb7436ec2f905fe 0x1b8609183668dbf 0x1b4a371c31104d5 0xbc41f446e5867e))) (q (q (w 0x1ba632a84a08dcf 0x109e1c384270385 0xcc2375c39107dd 0x5940e946ed850e) (w 0x28c07f80770ddf 0x13bc27180148de3 0x68c0d2843289c7 0x69620683e08347)) (q (w 0x402379c1ef0481 0xdb41e346f580aa 0x1be60d581d28def 0x81237dc1ab040d) (w 0x5fc12046fd8432 0xa842ef46ff848a 0x15409681008e03 0x19f633e835e8e07)))) (q (q (q (w 0xcb2382c2b105b9 0x27a383c3490506 0xb2c1e2409f85fa 0x19da384c2af0656) (w 0xd14195470b8252 0x1c3e176835e8e1b 0x1c46171827705b9 0x1c4e1fd82b10c15)) (q (w 0xa2e198828b0655 0xd9a38ac1ab0799 0xf041ee4717827e 0x195e32b82348e33) (w 0x81a38dc0d90405 0x36419883a18742 0xc4c186826a8e3b 0x1b8e18586e28e3f))) (q (q (w 0x18c02f8019005d 0x17e0928102805f 0x402390c1ab078d 0xac42ad47238192) (w 0xa742a8472587ee 0x10a6214847a8e4f 0xa742ac47298382 0x1cb60b986fa8e57)) (q (w 0x902397c3f90abd 0x119c12c47318452 0x1cce1b0855088cf 0xe341c1862d07d5) (w 0x111a39ac5570ab2 0xe4c1e244478c56 0x11ee243847a8727 0x1532243c13b06d1))))) (q (q (q (q (w 0x117c227462b853a 0xb6401282dc889f 0xc9c16583928e6f 0x41c1b34393872a) (w 0x1cee17283608e73 0x1cf639b827305b1 0x72c0e6802302c9 0xa3c14683268e7f)) (q (w 0x15542a5839304d6 0xe4e3158558851b 0x3642a2462b8aa2 0x1d0e196874187f2) (w 0xe541d4828f0abe 0x1b8c16286ea8e8b 0x18ac3a2874784d6 0x1d162aa854b051a))) (q (q (w 0x130a392c7250abd 0xc6c09d87498542 0xd9c1b0854d0e4a 0xa3c1d48265051a) (w 0x1c9609d84e48637 0x96424584b708c1 0x156418d862a88c3 0x152c367431b8e8a)) (q (w 0xa34315831b0aaa 0xc6e1c68382851b 0x122e2aa852102b1 0x120e241847705a5) (w 0xc9a25bc3d50821 0xc72290c2830682 0x1b3e16c82e30142 0x1392232c46504b1)))) (q (q (q (w 0xf841e2474583c2 0x9ac290862a8e97 0x8d2315c5550a96 0xc9a3a6c1e10216) (w 0x374198474f858e 0xb241c987328ea3 0x1c9a1c9c62b0596 0x15342ac8327067e)) (q (w 0xe4c1e2862b0736 0x155c18d85588727 0x1c9e10d82028c57 0xe4a399c34d0821) (w 0xd408146cd8d9a 0x1b34369475381fe 0xb42366c5550a96 0x125c25384790e76))) (q (q (w 0xac42a7826f0c56 0x15342ab82a90d9a 0x1d0a24bc39306da 0x125c2ae87470682) (w 0xefc1cd87330abe 0xe4c146854b0aaa 0x125e0eb8238877f 0x7fc399872f0a89)) (q (w 0x129e2a585550782 0x15741ea87410abd 0x11d425d84af0c4e 0xf3c25982e505a2) (w 0xe8c19684a7078e 0x9ac13782830682 0x155415882af0a9e 0xe4c154828d0a96))))))) (q (q (q (q (q (q (w 0xefc2ac854d0aae 0xdc612b8370851b 0x6d2037c06f0105 0xe041ee4083829a) (w 0xefe1c083de836b 0x5d20d9c14d0365 0x95415c41758296 0x9ce12882728573)) (q (w 0x6c21edc38107b5 0xe041f041b1829a 0xe461be839087bb 0x1b1a1d7c37f075d) (w 0x95435c43df8462 0x11d61c0871887c3 0xf4a0d2c2cb0349 0x50c0b643d386f2))) (q (q (w 0x5b60a281a68287 0xdba0d3c24d0555 0x19ac33a42ab828e 0x1e003815886df) (w 0x220fc41f0001 0x107400044218842 0x54e21a81528003 0x10c212cc46304b1)) (q (w 0x117c217441d8972 0x10c6256848c885f 0x962000c4ad0001 0x11fc2394259893e) (w 0x107e23f841e886b 0x111222fc47f08c9 0x1144210444588a2 0x5260a480148843)))) (q (q (q (w 0x520a7c14f0029 0x53400a414b8296 0x5560aa8014829b 0x52228c5290029) (w 0x14fc00a44638a72 0x11ce29e801488cb 0x5223fc5030029 0x130400a448d8a82)) (q (w 0x360068158802b 0x562008c01102b1 0x93c15541598a56 0x16dc29b42ab86e6) (w 0x11d6162847486e7 0x53a0d2c3810349 0x91c228414f84ae 0x5662db8158848f))) (q (q (w 0x1192228c5bb08c5 0x16fc23944638b82 0x11ce287847e88cb 0x5223fc5c30919) (w 0x8743384015899a 0xbbc174845e891b 0x34003814c85df 0x129e1058234893f)) (q (w 0x2c2256c1e10471 0x1d437744b3803a 0xb141e644b9800a 0x85421142c5878e) (w 0x6743488236842b 0x130611282428977 0x1d22281c12d0e91 0x1ac0404529827e))))) (q (q (q (q (w 0xd9a035c0ff01e6 0xfaa079c353026e 0x14de11c852b8c46 0x73229cc1a10ded) (w 0xb4a29ec1ad0146 0x1aac1f4453f811a 0x197c22e84af046a 0x15c081454188fa)) (q (w 0x7041dd83e88a8b 0x170e09486428b6f 0xe0a311c0850205 0x1ec25c466b84de) (w 0x67425684e48973 0x41c09c81330a8e 0x8417144ad826e 0x19d60da84108ce3))) (q (q (w 0x9aa355c1130cf9 0x8d21abc35706b2 0x26c17046b98232 0x10d621a848e8d8f) (w 0xf941f581bb07a5 0xb5403481a68377 0x9d412c46cd85a2 0x1b3415484710726)) (q (w 0x156c2a4855305a2 0x9d6324835e84b3 0x5ec0ba4393846a 0x192606c80fe88e3) (w 0x374366c2870659 0xede1db82d28def 0x1aaa38cc48306bd 0x6cc10346ab8416)))) (q (q (q (w 0xcb403c82b88e5f 0xd0414185210e67 0x1dc0e6474184ca 0x1d1e13782d08e87) (w 0x151a3a4c2a905a1 0x1a443a644bb8976 0x43c25d46918a0a 0x12ee26185050a8e)) (q (w 0x151c25d86910e49 0x117434844ad895a 0xc4c1f584e5096a 0xda4189874505ca) (w 0xd9c1a28557071a 0x151c2ac828d0aba 0x1d2c32f87488977 0x1cd41f5836d095e))) (q (q (w 0x15642ab838d0aaa 0x12ec2ad44c38aba 0x1cac2a8855f07ee 0x8640b882048977) (w 0x1cac1b4855089cb 0x75437f848a8a0b 0x9bc28282e50986 0x9842a784bb0aae)) (q (w 0x157c1fb855b051a 0x189a245c72b0aa2 0xa5c177825907a2 0x9bc31582ab091e) (w 0x197c24986210aae 0x154c256845308ae 0xfdc2a7855d0a92 0x156439585510abe)))))) (q (q (q (q (q (w 0x156424585290916 0xd8a12cc72b0aa2 0xbfc1b442ef8dba 0x157c1fb855a86c7) (w 0xf441b1828c87a3 0x122e395855104b2 0xb641b6826d0c55 0x15742aa82b10e96)) (q (w 0x12b4229849304c2 0xa3417f848b0ab2 0x154412c855d07a2 0x4bc24542598e56) (w 0xc1c395855104b2 0x19d212cc72b0aa2 0x140c2a843d18752 0x9662ac82590e56))) (q (q (w 0xb82245c1ab0395 0x20c0e9448f84e2 0x12ee2078204895b 0xbee18282fb04d5) (w 0x9aa0bac03b02e9 0xc9a187c317061e 0x32c19544c38e66 0xeac11084168a0b)) (q (w 0x105c0fe83a28a53 0x7f614187070752 0x80410280770365 0x154639585508a8f) (w 0x156c1fb86c30abd 0xc043a045538aa2 0x152c2a885530dc6 0x74a2a5c2590aaa)))) (q (q (q (w 0x8ac20b45538352 0xd1c25b45558756 0x15760c384148aaf 0x812315c1ab0405) (w 0x1184155467581b2 0x1a460d5873e88c3 0xa34188850306d1 0x156412c85510a96)) (q (w 0x140e1d5841284b3 0x9aa29fc2ed0a7d 0x12c41af43d187a2 0x152e10e82008963) (w 0x9021ddc3bb0381 0xac41e2455183ca 0x90c0cf836e8ab3 0x374396436f843a))) (q (q (w 0xad405382dc8e4b 0xf5e1eb83c48e57 0x1cce15b80db0661 0x90a39ac2b505b9) (w 0x6bc103473f8242 0x96612c854c8e8b 0x1412254c45f0951 0xbf43634505856e)) (q (w 0x1d2605180fe8d8f 0x1b8c18083410985 0xf461a683d08e9b 0x40a3aac2c9077d) (w 0xa7c2b447578132 0x1d6e14e85688eb3 0x15823aec0c30a45 0x13123afc3f901b2))))) (q (q (q (q (w 0x15b23b0c5690542 0x15da3b1c573053a 0x1d64262476583c2 0x1d6e3ad85728ecf) (w 0x81a3aec0c50eb9 0xfe42b0476982e6 0xbdc0f083928ed7 0xd4c1a7826a8edb)) (q (w 0x64c0ca8152869f 0x1dbe06c833082a7 0x15bc008800d0a45 0x1dce06782048ee3) (w 0xf123b8c0070ee1 0x4123bac2c90582 0x15b23bbc0d30126 0xb1c369477986ce))) (q (q (w 0x31c09181008da7 0x6ee25481ba8ef7 0x1302254c56f0ee1 0x89425444c1833e) (w 0x6641c685368ee3 0xfac31683868a6f 0x1df609582448c5b 0xfdc2c281ab0bdd)) (q (w 0x740a6477f87f2 0xb1c195478180e6 0x196c11c478384d6 0x1e1605585348cb7) (w 0xf323c3c0730299 0x29434547898362 0x9ce13b82728d17 0xacc3c5c2e305ba)))) (q (q (q (w 0x1e3e15084d28f1b 0x1e223c8c2b10799 0xa2c3c147938562 0x196e0eb865a8f07) (w 0xeba20dc0d70835 0x29407f4795851e 0x13cc05284e28f2f 0x1e6e06b81008f33)) (q (w 0x17fa3cec1650959 0x66424b479f8d2a 0x10ee21d8188892f 0x1e862298655037d) (w 0x1d3a3d1c32505c5 0x84139474f8736 0xe8a139c2e305ba 0xa3e141832d051e))) (q (q (w 0x4123d2c187075d 0x191a3d3c0d300ea 0xcb23d4c0a90146 0x1eae3a882b90586) (w 0xe001800b0161 0x1e1a3d6c7a90209 0x1ebe0e881cb0152 0x17aa161c2c30571)) (q (w 0x10421947b182c2 0x7e41d1403f807e 0x1062088413063e 0xcb20fcc40f0d69) (w 0xe5c0fc841503f6 0x1ec0d88041072a 0x1061ea83c7078a 0x16040fcc2a1098d)))))))) (q (q (q (q (q (q (q (w 0x10ce14e8598872f 0xa7426746b58b3a 0x1e3c2e547b3854e 0x1ede13d83908f6b) (w 0x168a3d8c7b10ad9 0xd0419646b58d6a 0x19840e247b98506 0x176c0b0826f011a)) (q (w 0x15bc2fb85cd09ee 0xe8c1d680068cc3 0x1ee437b81ff029a 0x198437186d30506) (w 0x6841888315051a 0x1ec0d882e504aa 0xa361e282b1078e 0x127c1d681710745))) (q (q (w 0x1732133c2670506 0x1eee2f48661853a 0x6c4133826b0bf6 0x1762133c25500f6) (w 0x1efe2ef87bd853a 0x1ca604687290a7d 0x17742f5857109f2 0x14fe214853e8f83)) (q (w 0x17242e5872909e1 0x1aec12c47298ad2 0xb4423e844f0ec6 0x1ca43df82e504de) (w 0xa3413383170f82 0x1dd415481a10562 0xf143db83f103aa 0x139424f4267878e)))) (q (q (q (w 0x1aee3b18568851b 0x17ca394c29d0c09 0xd7a3b1c58507f2 0x1ecc2ce47b7867a) (w 0x9bc14947bf8b46 0x1ecc3e0c5d10c0a 0x117411a87be8f67 0xa742e447bf88de)) (q (w 0x1ecc3e2c5df0f87 0x1efc14947b38f7e 0x17ac2e585d904de 0x12c02b81070f66) (w 0x1bc04b8029017e 0x5340f58209043e 0xa1c146820506c2 0x7541408325063e))) (q (q (w 0x9541be849f02e2 0x1be0b1807b0362 0x1bc1d181870ce9 0x98413c827f0ab2) (w 0xdf424f81710dd6 0x99c1f983ef0362 0xf1c1e2807b04aa 0x58e3d2820480df)) (q (w 0x17f4006800708c5 0x340038524843f 0x36410342678b12 0x10de0698436851b) (w 0x6d2133c01104cd 0x149a3d9c4130596 0x167c003800d0022 0xf1c16283dc8f7f))))) (q (q (q (q (w 0x24c0688104858b 0x12c625883e88f8f 0x1f2606880d50a4d 0x1f2e2d0826f0b35) (w 0x8841d587b30a51 0x1f3609285448f67 0x6d23e7c2210a8d 0x157420841b58d7a)) (q (w 0x6d60da83da8abb 0x14d21edc29f0d4d 0x1a9e2c280d501a2 0x1af62c682a7098d) (w 0x1e5a1cbc3970b19 0x3443cb47d18186 0x1f4e21985a28f2f 0x1a0a3eac29d09b1))) (q (q (w 0x15c34147d7815a 0x4123ecc0ad00aa 0x8123edc0ab0042 0x1f7606a8101006e) (w 0x1e0608087810405 0x1e02209c3d50825 0xda42b647818fba 0x1f8615084f08fbf)) (q (w 0x17b23f1c29f09e1 0x1f962e5878f8f1e 0xf6c3eac7d5099d 0xf2a3f2c7e507b7) (w 0x1e8411943cb8642 0x1fa608383688fcf 0x6643f5c38d0761 0x1fbe09f83688fdb)))) (q (q (q (w 0x72a3b9c2230ee5 0xbc427447f183ca 0xbc427347f38b22 0xbc423f47f58aee) (w 0xbc427a47f789c6 0xbb42f847f985d6 0x13ca3fcc7f909fe 0x1fe42f185d905ee)) (q (w 0x13c417685c88ff7 0x1ffe34186468ffb 0xa161a082850651 0x7440e580730105) (w 0xca638f83688107 0x9a41be831907dd 0xcaa134c2630702 0x67c254471f8666))) (q (q (w 0x200e1a283669003 0x148a369c2ff0da5 0xd9a049c093012e 0x2b43d44805825a) (w 0x201e0f184a88f53 0x127a049c0990125 0x25c3e6449f8022 0x1eb631c87ac8f9b)) (q (w 0x1d2a04fc009013d 0xc2c3a6474b8d26 0x1d3635f87828617 0x7f224fc159093d) (w 0x4643b641fd8692 0x99e2c482668edb 0x8fa338c01d0ce1 0xa7c26f423f83de)))))) (q (q (q (q (q (w 0x9bc1c347838bae 0x175c13786089013 0x203600e81d09017 0x142a407c0c30e91) (w 0xa8426e4811821a 0x28c3a187489027 0x205604c80fe8e87 0x48439848178192)) (q (w 0x34008847e8e63 0x80a40cc5ff000e 0x6ac162481b80e2 0x207e1a986dc903b) (w 0x174a410c2a10ba9 0x182c26dc4db0542 0x209615085d69047 0x1c0068011029d))) (q (q (w 0x440a4482786f6 0x209641284de9053 0xfa3fac7f50ad5 0x38c070807d00fe) (w 0x1f61588736807f 0x1d4203fc0cf0659 0xdc41d140e1850e 0x8060d5820081c7)) (q (w 0x732012c02503a1 0x1d460d5848b0046 0x8e011849f0399 0xb8c34282770dad) (w 0xa5c23346d785ba 0xf6416383f29057 0x203600f880c905b 0x7321dfc1ab077d)))) (q (q (q (w 0xaa438f41cd814e 0x20be1c683848e3f 0xfd61f8875507e9 0x76c178808d0c3d) (w 0xec01e86d08c3f 0xb3c0558798807b 0x28c05484e28eab 0x20c621f82328f33)) (q (w 0x13dc006801109c5 0x52a419c4f7000e 0xb1241ac011000e 0x14b241bc1e5104e) (w 0x1734008800d000e 0x173c0b085689073 0x186e30d818c9077 0x109a41ec3d507e1))) (q (q (w 0x1c29a442782c2 0x12f241fc00d0022 0x52420c111021a 0x17a441f4843801a) (w 0x440038450907f 0x87a422c5f7001a 0x1b5c195421f8022 0x1852145c2b10516)) (q (w 0x90a13cc27904f6 0xed41c246158256 0x14e2423c3e7076b 0xf9c31d8385079e) (w 0x14e63108425092a 0x3fa424c1710401 0x66411b484b803a 0x17cc1fb85ee909b))))) (q (q (q (q (w 0x111622284aa909f 0x1794289834b0829 0xe041be83ee8957 0x1b240ce85a286fb) (w 0x95412e874a833b 0x7f40ba43ef84ae 0x1ac424b41758746 0x67c12141fd83ae)) (q (w 0x214609486408d63 0x1ae2429c12f0201 0x84c10a46b983c2 0x8563c080fe8427) (w 0xc40a14781818e 0xce419a84668287 0x6240a1818c866b 0xf9c20483b08287))) (q (q (w 0x10263de85c88673 0x1bd2336c1730cd9 0x48410a47bd818a 0xf2242ac21b018e) (w 0x3cc1944857856e 0x216e15385d890b3 0xa842e4485d89a2 0x2176095885c90bf)) (q (w 0xec242fc85f09a1 0xf9e1c683e70d52 0x4ce1aa813306cd 0x21862c183fb0bc1) (w 0x1052431c1d70d65 0x1cec1f5486587aa 0x160c1fc85e48e77 0x57c0ae81a290cf)))) (q (q (q (w 0xda20aec16902d6 0x6642ef415f8dc6 0x114c312818902d3 0x5a4119416b82c2) (w 0x19540fb863a8347 0x198c0d1845302d6 0x15ac0b0859b0bc6 0xe2c0ea883c82d7)) (q (w 0x125422983850346 0x5a40c4843d0c4a 0xdb42b5816103ee 0x5ac1fd85e10082) (w 0x160c2a788670b36 0xc3c1d485568347 0x75c33c84f3062e 0x68c0b487e703aa))) (q (q (w 0x5840b583fb0bc2 0x15ac2c185b10bb6 0x17742cd88670a9e 0x1fb4374863a82d7) (w 0xe942ef85dd02c2 0x178c0fa834b082e 0x824433854f0ad6 0x160c0b5820b0a26)) (q (w 0xf542f041a38b36 0x82c0d183fb0956 0x160c2cd816b0412 0x13420b5c86707fa) (w 0x1f142ec41a38c2a 0x12ae0b085dc874b 0xd9a2abc54f0ad6 0x1ba61a18663825e))))))) (q (q (q (q (q (q (w 0x5ae43383a502d6 0x13ca3e2c0950c8d 0x82c0f085130266 0x4ce0b482370472) (w 0x13ca370c3550dc1 0x13440f083670276 0x188425282a107ce 0x17242ee845708b2)) (q (w 0x177c2a785e30266 0x219c1d283430b06 0x4ec1b341338b36 0x4cc0b4854e8277) (w 0xe5426141338b36 0x1574334416987b2 0x160c1fd85e107aa 0xe9443381330686))) (q (q (w 0xf6609683068267 0xf9e1d287390265 0x144c085885109e5 0x219c1f38355069a) (w 0xe942cd85b10bb6 0x1340c541338266 0x76411a43a5832e 0x17861ff865687cf)) (q (w 0xb5a1d3c3a70c19 0x182a126c249049a 0x9bc1c445e3853a 0xf041e1806e8fcf) (w 0x219e175835e8787 0x21a632683f708c5 0x1aca223c4470381 0xc62435c1d7011a)))) (q (q (q (w 0xfcc1f882c704f6 0xfc604681fc858f 0x183c436c29d0bad 0x1a743b284e690df) (w 0x1a7436584ea8ecb 0x1b2e1fb84fc8d3b 0xfdc2a148718a02 0x564006883490e7)) (q (w 0x21d634985fc906b 0x87a43bc29d1071 0x13434d421f8bfa 0xe641974197832e) (w 0x1054101841708ea 0xcbe1a58223019e 0x20e223ac29d0c19 0x5240e548798756))) (q (q (w 0x166402684c890f7 0x120e154848290fb 0x21fe28d82170c1d 0x18ea108c2110469) (w 0xe1a440c18f0892 0xfe42eb43878c36 0xbac0ec83928c37 0xde41ba83e49107)) (q (w 0x56c0ea81d086eb 0x17821bcc18d0472 0x5bc10243e5880e 0x11407a416f8442) (w 0x8d4319887e808b 0x1c0088842880f 0x183c1fc858c8bc3 0x21fe30d85809087))))) (q (q (q (q (w 0x221623183fb0a49 0x112443c3fb0ba5 0xa7442140458456 0x3c00988849113) (w 0xfe4263488b8012 0x223e1fc864c911b 0x2400780130a4a 0x21ee0a6887a9123)) (q (w 0x8b22c7c3f70b1d 0x104a449c4150aba 0xcd244ac3ab0456 0x5bc00643358532) (w 0xefe1df83f282df 0xfce089811b097d 0x202244bc29d0b19 0xbac1f5480982c2))) (q (q (w 0x15c07d489983b2 0x226e23280fb812e 0x206625481d91031 0x34003801108e5) (w 0x1c0088464913b 0x44c288489f801a 0x228e14e852c9143 0x15ea452c3fb0af5)) (q (w 0x5e441a48a787f2 0x22ae11388269153 0x22b62c883f90c25 0x22be13383f90a85) (w 0x22c61fd83f90c21 0x163e458858f0b25 0x183c458c2a109bd 0x1ac2459c3f90bae)))) (q (q (q (w 0x4642d146b18432 0x17ec44f48b589f6 0x16341fd860a913f 0x22e61378604916f) (w 0x22ee27882f70ba9 0xbdc2c848bd853a 0x23060cf8614917f 0x152e24f88350a95)) (q (w 0x12fa26ac4d50bc1 0x178642084e1022e 0x2106419810d1139 0x184a461c2271181) (w 0x13a2462c50105ee 0xcf42eb48bf917e 0xfec27e433d8a22 0xfdc10f48c789d2))) (q (q (w 0x150c413881d1193 0x21dc44f48cb8432 0x13ec086851a90ef 0x20cc0868516919b) (w 0x229c2d448419082 0x3d41668080914f 0x1e7c24f408181e2 0x3d609a86fe81e3)) (q (w 0x173a166c49f0d0d 0xe7438a46878e52 0x1c5625c80710e8a 0x1e2a394c2191091) (w 0x1d160e882e3004e 0xe6c1ee82cb064d 0x20da424c2c50792 0x4d426048cf893e)))))) (q (q (q (q (q (w 0x13064648542826b 0x232630783f70c15 0xcf61af829d0679 0xa742e983f70bad) (w 0x9c3ce48d19192 0x20a2256c4b9095a 0x1e760068159000e 0x1632281c2270a05)) (q (w 0x9dc18e48298e26 0x140a18ec2dd05c6 0x6d611383ab036a 0x80433987291069) (w 0x1ecc2a54503843a 0x1ece10e854b8ce6 0x234e27483f90a01 0x173a437c3f910dd))) (q (q (w 0x145c44e48d5853a 0x227619180e28a2f 0x235e27d82ed0bbd 0x40c062880d10f5) (w 0xfe435e48d981fe 0x2364054887a8d7b 0x3d43de81590a7a 0x67c11740f58256)) (q (w 0x3d40958241048a 0x1543cd40f587b6 0x14f60548544845f 0x1e6e3ec80ad0205) (w 0x1e0a07ac0f50b1d 0x1a4c14546bd8d7a 0x1dd2349c2b101ae 0xac403e831d0e9e)))) (q (q (q (w 0x236600286f08e9f 0x7941f78155119d 0x14f411788d906e6 0x163c07a83db0256) (w 0x1d5604d875481eb 0x1ef23ccc0990f31 0x1cc40d47bd823e 0x5160a2815c9037)) (q (w 0x812098c13110b1 0xdd40dd415d8646 0xfe084803e8377 0x5d21bac1210e45) (w 0xe43d541758752 0x236e09583da90b3 0x237605480a30295 0x216446e814d040d))) (q (q (w 0x40407f8749003a 0x236c46fc0d90d7e 0x3d434888e181ea 0x230610c88c091c7) (w 0x86410081790485 0x238c47081ab106e 0x1922470c0f511b6 0x238405680f511b6)) (q (w 0x99c1fd821e81eb 0xf6c46188768c93 0x1d3c3c540f581ea 0xac4338474f8562) (w 0x40c01a86830ce3 0x1ed243bc0ad01fe 0x17b409780f50256 0x216246dc12f01ea))))) (q (q (q (q (w 0xfec2c248598016 0x1614067872691c3 0x13a2393c3f90efe 0x1f8427d477f87f6) (w 0x239612a83c491c7 0x237a473c7bd0a69 0x87a46fc58f11b6 0xfdc2e348e98432)) (q (w 0x440a487f091d7 0x5640788007001a 0x5fc0f2869507c6 0x79446d82450aa2) (w 0x3c647085ee801b 0x237c07a854b060e 0x89c324415991b6 0x56646f8159043a))) (q (q (w 0x874113879d0105 0x5640f286950aa2 0x20da041c8db11be 0x5660d5820102f2) (w 0x2092100c7e10979 0x22cc1cb454b87f2 0x9040ac88af033e 0x56604188db0486)) (q (w 0x22ba126c24d0b5d 0x20c11d817f0d22 0x86441b455182b2 0x1dd41b446918356) (w 0xc6c154836d0e96 0x12bc32f849305a2 0x16041c6826f07d6 0x16142c887f30b16)))) (q (q (q (w 0x1b14017431b8b06 0x152c1fc85f306d2 0x3d445781850636 0x91434881e303aa) (w 0x20c0ac88db0aa2 0x154412286911086 0xbe0ac808311b6 0x17b441f819f0f69)) (q (w 0x236c07a8243060e 0xd0c32e4159805e 0xf1c0d28366833f 0x22ac41f819f093e) (w 0x20c07a8159044e 0x189a017c8db005e 0x532041c7eb0946 0xfdc41241598352))) (q (q (w 0xfdc30741e389b6 0xf1e1fb86128637 0x213c09f81e31191 0x1bfc26041e381ea) (w 0xa0c17743eb83c6 0x13941d182530646 0x13040ab81790306 0xbc1b8823d109e)) (q (w 0x90a11ec3eb01ea 0x78e11e81e31196 0x122c0e687250291 0xfbc39488370ea2) (w 0x73601781e30356 0x78e128825d0d9d 0x163a11ec2a109ad 0x4fc0fc42ef839a))))))))) (q (q (q (q (q (q (q (q (w 0x3d42c285810b1a 0x7e60e6864f07f2 0x17cc1f5c13f1161 0x183c32785d701ea) (w 0x1b7a0fcc1cd03f2 0xac442485210392 0x122e1f785890b0a 0xac429086dd0e79)) (q (w 0x122e1fc848a8947 0xbbc07a802f03f2 0xd8c25141f9839a 0x183c2eb85f307d6) (w 0xfbc07a81f90c06 0x1c9a0fcc02f05de 0x99a1f5c0f50272 0xfae1f586ff07f2))) (q (q (w 0xfac01780f50915 0x7360e682ef03f2 0x17cc09c86ff0a85 0x4d445840f581ea) (w 0x183c2eb80f5119e 0x7e417781cd0c06 0x4e6158832681eb 0x3d428187b301e9)) (q (w 0x11944518534839b 0x7340da864883f3 0x236443b40f581ea 0xbe01780f511b6) (w 0x163207ac3fb0b15 0xbac2f641cd87f6 0x1642177c60d0bbe 0x18840dd43eb87f6)))) (q (q (q (w 0x96c12a81e28377 0xf24164831c83c7 0xad439581ad014e 0xc76053868084b7) (w 0x138c245c1e10a6d 0x136e228852708ca 0x13a2281c1170991 0x1be2274c57b0232)) (q (w 0x1c9426d454b82ca 0x9642a587150aa3 0x23441ae87fb005e 0xcf424183308b07) (w 0x1ef40828287010a 0x210c09986bd00aa 0xd743fd8583005e 0xb2c1ee433d81ae))) (q (q (w 0x6b415b83c90656 0x96419e84db01a6 0xd743fd88d1005e 0xcf608f87488597) (w 0x1c943cc81190a4d 0xf6a241c54b0146 0x1bc44474583845e 0x120c27481070b06)) (q (w 0xb2e01782cb11a2 0x5cc071828f02c5 0x58e1b880dd050e 0x160e0d480a70ddd) (w 0x193e12c816309b5 0x193c17b86cb1189 0x193e165802f0b06 0x41c05687530d05))))) (q (q (q (q (w 0x193e16585830c9e 0x154417b872509c5 0x193c241825b04b2 0x96e165802f06ba) (w 0x163c1ae80ad0e9d 0x154a12dc25b0596 0x58c43442cb82ca 0x120e04a82ca82c7)) (q (w 0x19da0b1c25b02c6 0x31c40a4551824a 0x19f2327c1130a36 0x20721ffc40107fe) (w 0x58c2418725029e 0x1a062c7816384b6 0x20c20284030cf9 0x20e1fc83ff0b16))) (q (q (w 0x664041886f0b25 0x58c0178259114e 0x142406688148107 0xfe440b851e819b) (w 0x20c0838113019a 0xbc12d8163114e 0x3363de84648107 0x20e0b180831085)) (q (w 0xbac09980a10e09 0x58c340808305ca 0x10ca041c02f04b6 0xa742784163805e) (w 0x96446a853703c2 0x1e0212dc8bd02c6 0x138427783ff8446 0x96c08381130232)))) (q (q (q (w 0x1a6a201c1630106 0x80c202c1670412 0xa1c3d54681840e 0x28439686918016) (w 0x1aa43f6469b8806 0x5940e846a98c4e 0x1a6c12c853703aa 0x17dc0b7469b82c6)) (q (w 0x52a34dc0830d36 0x1af610282030352 0x188425286a911a9 0x19f422b84590666) (w 0x1afc35e8209046e 0x58c0cc80830d36 0x1aa606e869b84b2 0x1a6c35480db1145))) (q (q (w 0x1aa605087c28d37 0x5bc1bf828701c5 0x20c354854b02e6 0xdfe34d82eb0806) (w 0x20d22a5c0a10f89 0x1af410385db0442 0x1ffc00981a90b06 0x100c041837f0a96)) (q (w 0x1ffa1bfc69b05d6 0xdfc06e854b01b6 0xdfe201869b05d6 0xdfc08388150805) (w 0x34406384728807 0x44c20180d501a3 0x5ba1bfc16306fe 0x5be1bf80830bf6)))))) (q (q (q (q (q (w 0xf3c19683990821 0x7843b686570666 0x10ee21d82368807 0x824201848309f5) (w 0x160c35e820705de 0x5bc23280130352 0xbc2d1808306ba 0x36c232416f86fe)) (q (w 0xdfc0b7840381ba 0x41c32788b482df 0xbc1bf85a302de 0xaa4199871882df) (w 0xa1c1bfc331065a 0x96c050813305d6 0x2860b7802f010a 0xccc1a586ab0a21))) (q (q (w 0xa742c08287065a 0x221c2c0425b8332 0xb8415884ac8907 0xb94175813305ba) (w 0x19f212dc25904b6 0x12b6199834b0c32 0xbc050825b0865 0x12f2050c16f0106)) (q (w 0x46c08c88150dea 0x13aa12dc1070866 0x96c05045038a06 0x25429640a1805e) (w 0x5340a481ce812b 0x6b40b281ce84b7 0x96c2c083fb0ba6 0xa7435f84f1012a)))) (q (q (q (w 0x96429b81d503c2 0x152c1458648812b 0xc74271837302aa 0xbac17b813303c6) (w 0xd74017809505ca 0xbac3958132812b 0xadc19584ad05ca 0x162c22883fb0c0e)) (q (w 0x5bc041802f012a 0x9640b181990142 0x1d2440a84e2812b 0x58c04a81070232) (w 0xb7409940958142 0x252050c2e505d6 0x1c4296416381ae 0xcdc0dd8456839f))) (q (q (w 0xfec10586ab046e 0xe342c085ab0a22 0xd2c329825a8377 0xa940e781bb0196) (w 0x14dc0ea829d0546 0x96446a819907fa 0x34c3d486828377 0x1c42a584e2839f)) (q (w 0x1e4158888483c7 0xbdc09981e30142 0x10cc0b181bb05d6 0xbc041816f012a) (w 0x31404c84e08107 0x11ca0b1c0350206 0x4640b180c901a6 0x10cc04181070226))))) (q (q (q (q (w 0x1742041c02f012a 0x120432f82d104de 0xbbc154833306be 0x1b44198832d0266) (w 0xd741fd860b050e 0x18140b7858d005e 0xcc204ac0d70106 0x6b415b83cd0736)) (q (w 0x11942c683fb0c16 0x82c314865682c7 0x32c1e4851b079e 0x1e405083fb0c16) (w 0x11940b1807700e2 0x163401785a3012a 0x33204ac08302de 0x46c28d84d9101e))) (q (q (w 0x168c04a81070226 0x1602041c02f0106 0xd2c195409587f6 0x20e04183a68143) (w 0x73a065c7cb0b31 0xf32066c2cf01ae 0xc9a03cc07700f2 0x12f20b1c2a90666)) (q (w 0x3420b7c11b0232 0x3463e480d50226 0x13220ddc11308e5 0x73e1f9850b0222) (w 0x78e1ea83431125 0x38a12dc107060d 0x8ca151c171075a 0x117425084af0672)))) (q (q (q (w 0xb62152c49b0926 0x7c2128c25504a2 0x53443d81d30132 0x29c3c642d98292) (w 0x18cc0cc843e85ef 0xdce15986b68673 0x8521d3c7610ae5 0x43c25e43f381b2)) (q (w 0x10fe05585448867 0x128636e82b10a41 0x12b617c865d07a2 0x14b60858115097d) (w 0x13822a2c0a50e69 0x45427d44338866 0x35c366454b89b2 0x1840c080488b07))) (q (q (w 0x7ac34a404980ba 0x181e094836480c3 0x95c12a80130f11 0x193e06a87028c53) (w 0x38a32bc0d70dd9 0x10ca0bac17502f6 0x1a742b144338a5a 0x1a0e15084bc8cfb)) (q (w 0x1a6e010801d05c1 0x183a34ec7830be5 0x2ac3c346a9853a 0x1ade14e85848d57) (w 0x5bc27a811509a5 0x1b1608c853482df 0x17ca365c37d0dd5 0x9c404f46cd853a))))))) (q (q (q (q (q (q (w 0x123e057848e813f 0x1672367c1990465 0xd32281c16f0a06 0x22842cc46df85fe) (w 0x18d631a85a28dd7 0x12f2376c7650471 0x42c08784e30c9e 0x354381852c8de3)) (q (w 0x14b637884e108e6 0x2ac08180570865 0x1662296c7970a5a 0x58426246f18db6) (w 0x31c34b46ff89ae 0x1c563b288308d2f 0x163238cc7bd09c5 0x125a35bc5810d6e))) (q (q (w 0x15a4278811904ea 0x9d62e585990ba2 0x175a29cc1d90a71 0x5842b947258d9a) (w 0x4b41b447278c0a 0x17e04d805e8e53 0x17b2375c6eb0b95 0x1272395c51b0226)) (q (w 0xdde15583770862 0x4ac1ed812b0f1d 0xb321edc12b0d46 0x95c47242cd904e) (w 0x9601380248863 0x119a24ec29d0bdd 0x3fa179c2f305ea 0xde217ac0c7023e)))) (q (q (q (w 0x118a1bcc45d0856 0x172233c05700aa 0x178c2e940ef81de 0x36447482148d47) (w 0xff408385c10b1e 0x1cb418386108e5b 0x184635185ef020e 0x17f4396c6e506cd)) (q (w 0x17bc08386410b82 0x1b405f47358d46 0x3543b4406d86ca 0x42c1a2851c8e7b) (w 0x18442d2873509fa 0x17bc1b386a30bde 0xbea28ec1070d46 0x5d420b46118506))) (q (q (w 0xcb4156826b0752 0x17f42e08347064e 0xf4c222816c82eb 0x111610b884c87a7) (w 0xcb239ac12701fd 0x614031474f81b2 0x61602b86d880c7 0x812031c17f00c5)) (q (w 0x1d9433e417f8442 0xd5409183648cfb 0x161425385148ea3 0x5bc2ce47538b3a) (w 0xc7c1d147618bc2 0x20e41d5817d0aba 0xe8a18fc3d5078a 0x5c4294822102ba))))) (q (q (q (q (w 0x174c1fd85811072 0x209a0aec879063e 0x79c3fe431f8756 0x172c1c2835f1076) (w 0x1bac249848504f2 0x2254229845b03c6 0xccc41382330442 0xc7c20984b70412)) (q (w 0xdb42e785990332 0x15341c581d506e2 0x19e434683d50d96 0x5762e8815d06e2) (w 0x191a0f1c6b10cd1 0x8ce3e687bd0aa2 0x1c2c3e6864f0c8d 0x8bc323431f8bb2))) (q (q (w 0xbc29e81e50e86 0x41c0f1810702d6 0x44c18f84f283c7 0x78c2cd81330216) (w 0x824255871483cb 0x191c40d856b0a9e 0x15c3d486e30332 0x3cc394854f0096)) (q (w 0x4c43bd870305ea 0x4cc2ef85db0b62 0x79428981e30b36 0x144c0f18133019e) (w 0x8cc27940cf83ca 0x144c06785d90232 0x78c099859b03ca 0x3ce10d8204819f)))) (q (q (q (w 0x1724067870109a1 0x4c610c8668819f 0x16d20f1c3ed03d9 0x4bc42e41e5853a) (w 0x1acc0d0868083db 0x40404282090096 0x902119c0ff042a 0xa7402942f58262)) (q (w 0x16c000c001085a 0x62406381410062 0x21c31281050206 0x196c22980850112) (w 0x16bc29784f3092e 0x8c41ae804b019e 0x14c408040538332 0x1ab43e381250f9a))) (q (q (w 0x153c2b5816100a6 0xbd2029c16b0096 0x166c15384d10256 0x5b2029c16b00a6) (w 0x19540a181bf02a2 0x66431984530c4a 0x22609f82f4810f 0x12c09fc0d910a5)) (q (w 0x4a432d84f28287 0x33c0828101010a 0x10e4221808682a3 0x3640a84087883e) (w 0x50c2cd81990096 0x5840b580530bb2 0x191a029c54f0ad6 0x49433b87cd0fba)))))) (q (q (q (q (q (w 0x1a240eb820909e6 0x5ac2cd81990672 0x153c2b58161019e 0x50c04484088287) (w 0x177442f805302d6 0xc1c096885e80a7 0x54603d81b28113 0xc400b80670001)) (q (w 0x50c0c481c3037e 0x16bc29785dd02c2 0x18940cc82310ad6 0x75431984530caa) (w 0x16c067854f00a6 0x2242ec400190be 0xc4c24340018002 0x50e09d834d0113))) (q (q (w 0xfca0b6c1711069 0x166c10e85b1024e 0x1bca17ac16b0002 0x7b60b5821d03da) (w 0x6460c8819b0345 0x7b20cdc12f10b5 0x68e000859b05ea 0x5e40c184130a8d)) (q (w 0x60c0cd82428307 0x68c33488c109a2 0x5ac000859b043a 0x5ac06c86fc8003) (w 0x6fc0d0871a8307 0x15ac0c4843d084a 0x5ac02981d50a9e 0x60c334419b8aae)))) (q (q (q (w 0x153c0c8819b02ce 0x60c098816a8307 0x19c00b80868263 0x6240df81c30062) (w 0x189432a85570672 0x664319845307ee 0x42f281310b36 0x14bc2a7805303aa)) (q (w 0x7cc2b580cf0b5e 0x20aa000c5df02d6 0x22a412140538536 0x4c61fd8560810f) (w 0x3fa0b5c1231005 0x24c07f41838eba 0x66e17f84ac8323 0x15ea0d1c221113d))) (q (q (w 0x1cf20dfc59103b2 0x6640c441ed8366 0x90e1a1858e8313 0x192203fc34b00fd) (w 0x3c214dc34b0aaa 0x48404342f5853a 0xc7e0638223040a 0xf4219cc1d90d49)) (q (w 0x109a186c30d0626 0x3940774313871a 0x3be0eb81c281cb 0xd3624d84b5108d) (w 0xa6414a84610705 0x9ec1df43858c5e 0x6ac1fa839104c2 0x171c1a181f884c3))))) (q (q (q (q (w 0x1dba0fcc3f70ca6 0x5341c8c25304aa 0x72413043bf8352 0xf841ca841087db) (w 0xcc21cac32b065a 0xae410283e1873e 0xe5441682c7081a 0xb1c205889c8573)) (q (w 0x105c0b48414858f 0xae40fd81ff058e 0x7240d481ab07da 0x2761df80af013a) (w 0x1a5400486e30d85 0x2bc0d582610e82 0x2761df81c9013a 0x6ac05680d50d21))) (q (q (w 0x6642d4409d813a 0xfe430441698c1e 0x23416a41c98b16 0x742130c2ed03f7) (w 0x209c33d409d813a 0x6ac37d817b106a 0x1e84319417b8c56 0x27604e81ca8573)) (q (w 0x123a0e5c65f076d 0xed2163c26b05f6 0xf12176c627071a 0x30c19e439587aa) (w 0xbde00282f68187 0x27a165c0050595 0x41c296409f84be 0xc3618a830c867b)))) (q (q (q (w 0x20a0f6c00b03d9 0x98c04f43b587c6 0xede06e8858813f 0xf220cdc3010335) (w 0x1941e943bf834a 0x2d40e081b9057e 0xbc404681db0d42 0x12bc23e844f085e)) (q (w 0x32408e40658cbe 0x47617584b0816b 0x1362040c0330101 0x3401741b9809a) (w 0x13409584de801b 0xafe2748584805f 0x29e05780a702a9 0x1832057c1bf0ac1))) (q (q (w 0x6fe2b985a303b2 0x12da164c2c907b9 0x122a1e2c865030e 0x174427885d51176) (w 0x85c2c943d38b9e 0x215a106c20d0a12 0x47c29e43ed835e 0xcb4161833087eb)) (q (w 0x35c06985268587 0x102e45c85d08813 0xbd2206c1570c91 0x10462e0840d0dc6) (w 0xb3c208874105e9 0xdc414181748823 0x5d62e082fb060a 0x5d443084110c15)))))))) (q (q (q (q (q (q (q (w 0x163a0bac40d0b1e 0xea417d429b8536 0xb0401d84c301c6 0xee1438327065a) (w 0xea420b847101c5 0xfec44b42c18506 0xec16043a982ea 0xea4078403b8692)) (q (w 0x10342c7803b0dc6 0x120c0ba83fb0afe 0x5d614e84828077 0xee01d824306c1) (w 0x22dc01d817501e1 0x163c1a182f48077 0x5d63e687e481e3 0x962160c76b0af1))) (q (q (w 0x3400042f5809a 0xdec2ac41338266 0x7a411643a9868e 0x55c13486730f3e) (w 0xd0c1a583470752 0xec1ea843107c6 0x9a634782d6845b 0x98c1d4c2cd0075)) (q (w 0xec209822d0756 0xa402b84d287c7 0xe3c060841b007e 0xe6c0e383830662) (w 0x22c1ca863f06da 0x1d1c16a82a9010a 0x17b42f585cb04de 0x14542f385b30a66)))) (q (q (q (w 0x124c20e848506be 0x114c22a845b0cbe 0xc4413b82e50076 0xa6182813304fa) (w 0xa411a87d30ea5 0x1d82014c31103aa 0x13d201fc10700c6 0xfc01484eb0726)) (q (w 0xea4115822703d6 0xb9418b831104fa 0x82411682630666 0x572014c3e303aa) (w 0x13ec27a808b853a 0xec414b83768183 0x96413781990706 0x1c3c2f685eb02ba))) (q (q (w 0x116c24984a5090a 0xecc11a845308b2 0xec346838b07fa 0x168c045863c84ef) (w 0xfc06082770117 0x75410483fd0666 0x89c115817704fe 0xd0c1f18263059a)) (q (w 0x1a3411682790266 0x22a01fc03b0052 0x102c1c2408b87fa 0xa742fc85bd0c0a) (w 0x3061af82e702ba 0x1214060866b0bd5 0x114c22c845b0926 0xccc1d9808b046a))))) (q (q (q (q (w 0x4cc1a1868d0716 0x57401d804106da 0x167408784d28117 0x18c060c1cf0a2a) (w 0xfc0f3808b020e 0x754104834304f2 0x89c115868d04fe 0x8b41318029059a)) (q (w 0x19e2014c3e30076 0x8b4014883d04f6 0x223426f40298076 0x161a031c2a1007f) (w 0x1d8a045c60107f2 0xfe444b415d8d52 0x21fc0aec76302ba 0x1b94115c029039f))) (q (q (w 0xa41fc86031122 0x210c39488b0845b 0x8ac188887f07f2 0x21fa116c029045a) (w 0x210c39484c70542 0x224411583410dc6 0xa611685890052 0x1f92115c157115d)) (q (w 0xeb41418291008e 0x224418783150052 0x2132116c8af0456 0x21f425f810b041a) (w 0xa417a88050192 0x3e41bc426390fe 0x41c023819d0992 0x98c15083670522)))) (q (q (q (w 0x1ee414188d3001a 0x210c1d6847d08ba 0x1484154874704b2 0x1b8c0e4887f05ca) (w 0xa4448822b045a 0x12440db8422808f 0xaac0e281c3071e 0x1f9c0b08809028e)) (q (w 0x96402382c1011a 0x22c1d981771086 0x18bc23e844f11a6 0xaa40e4874708f2) (w 0x21fc17286e30a42 0xec448822b045a 0xe6c1934047915e 0x11c18c82af07ae))) (q (q (w 0xec014822d059e 0x11c18881ce808f 0x4cc3088138808f 0x2244014803b008e) (w 0x53c1e640478456 0xb74195878700e2 0x4e41588737050e 0xa41b0815c80e3)) (q (w 0x147a023c87f008e 0x2fa045c50907f2 0xb3205fc02b024a 0xa402383c50cba) (w 0xcd41af40298076 0xbac03e81328077 0x82c2cc404785ca 0x8a437940f98a22)))))) (q (q (q (q (q (w 0xd0c294415d801a 0x6de043820482ef 0x197c32a83bb05a5 0x13d408984ea845b) (w 0x42c28a426389c2 0x66e0cd836084ef 0x16742cb85a90c7a 0x167c24f820684f3)) (q (w 0x168c153827884f7 0x13240bd85a507ee 0x18e405685530fb2 0x19b40c380e284f3) (w 0x18e401b803904f6 0x5b4103427b82f6 0x7c13d85270352 0x5b631c859f04f2))) (q (q (w 0x9e631b871d0799 0x1c8a044c0890dc9 0x200a13dc0c91096 0x122c27a4137826e) (w 0xbc4295863284fb 0xc0c3f4427f83c2 0xa5e11784728523 0xb361b486df06cd)) (q (w 0x3f2173c1b1077d 0x1cd217ac0c500aa 0x47c17a430f8136 0xc5e094881485eb) (w 0x17c218cc1210fa1 0xc9e2b684f50c3e 0x87e03b84e5043d 0x6ca19ac2eb0f6d)))) (q (q (q (w 0x1c6a10fc00d043e 0x1cb210fc21f11d2 0xc1c2c743618c82 0x4bc10f85e30bde) (w 0x87e2e985e30bde 0x8bc345843f08c5 0x8cc078832a86ef 0x236407f857500ea)) (q (w 0x156c0cc85c101a6 0x3c610f85a50a3a 0x1c8c081801b0091 0x1d04078846708c6) (w 0x208c096822f06ee 0x174c35185ef0c16 0x14f411784628037 0x75c2ba812d0e86))) (q (q (w 0x17bc411801b03aa 0x87c2d284fd0d46 0x17f409483608037 0x174c24e801b0b82) (w 0x9bc17582d48037 0x6e00d860a8093 0x70a078c399082d 0xbc40fd421f83b6)) (q (w 0x8ce0f9802883f7 0x5b209ec13d0651 0x4020b6c00d0f92 0x13bc25040818102) (w 0xf4443842f189ee 0xbfc17884ef09ee 0x162178c30105f2 0x1402c42f98d36))))) (q (q (q (q (w 0x1d5402d80d9020a 0x16c34d84e280b7 0x1d5417880d9020a 0x10fc3cb84e280b7) (w 0x16e02d84bd025a 0xca638188e30979 0xca202dc05b01aa 0x1c14463432981ae)) (q (w 0xbc402d83290eaa 0x10fc3e884e280b7 0xc17a42f18f7a 0x14f4407871885eb) (w 0x106020801a8653 0xfdc00d827911a5 0x1d4050850109de 0xca417a827b09c6))) (q (q (w 0x32408380ff02de 0x98c178823104c6 0x5be083823102de 0xbc2118c7910035) (w 0x1f8c25e4263820e 0x138a131c4f504c6 0x1784117843f0d16 0x98e27a810704c6)) (q (w 0x9e600681710f9d 0x5f40bc83d5047d 0x6da0bcc21d001a 0x874339812701b2) (w 0x49c0bc8674824f 0x49e246821d04f2 0xc9a0bcc00d0de5 0x1ec42f585ed071a)))) (q (q (q (w 0x2342b9417d8be2 0x7402c41b789f6 0x1b044298003043b 0xd0c195423f801a) (w 0xbc61e6801a84f3 0xbc217ac3430ca5 0xc9e154836d077a 0x9a613782691011)) (q (w 0xfca194c63f0035 0x130211dc23b0722 0x2c43c38075079a 0x4043818057104e) (w 0x36411f86bf01fe 0x2cc1208219001a 0x5bc27542198476 0x6e60dc85d08477))) (q (q (w 0x6a158c2b10035 0x18dc00d43778792 0x6ce1d981b28707 0x6a157c2af0035) (w 0xad400d42b7856e 0xe161e0801a856b 0x6a0d5c1ab0035 0x6b400d41af835e)) (q (w 0xe2e368801a835b 0x6a1b8c3b306e1 0x1d2c00d438f8e12 0xe4e37c801a8723) (w 0xc2a1ccc7330035 0x141400d430b8766 0xeb63c9801a8753 0x1cba037c06f0035))))))) (q (q (q (q (q (q (w 0xf2c00d43b18766 0xb16162801a8777 0x6a03ec07d0035 0x1c8400d43bd8ab2) (w 0xf061f7801a877f 0x6a1e2c7890035 0xa2c00d403d807a 0x38e1d980e28517)) (q (w 0x151a1e4c6790035 0xecc0da43cb8766 0xf361d9858e836b 0x6a1e8c4a30035) (w 0xecc1db43d58d26 0xa8e1d982a2876f 0x6a03cc0790035 0x14e400d41398272))) (q (q (w 0xfbe314801a87c7 0x6a206c5450035 0x1bec00d43c38786 0xe561ca801a8823) (w 0x7b2121c3b30485 0x5ec00d41ed8766 0xc361d9830c82f7 0x6a209c3b30f9d)) (q (w 0xecc16143d787ae 0x1c6038801a8587 0x6a14dc3b30535 0xfb400d4047808e) (w 0x105e1d9888a87db 0x6a173c2e70035 0xecc0a8441d8e0a 0x6e338801a82a3)))) (q (q (q (w 0x1632044c0890275 0x10fc473413b8c6a 0x60e04981828767 0x1f3421b822f0a45) (w 0x1312216c4c5083f 0x4a433e442f8286 0x1dc430a4431825e 0x141a21cc1190ac6)) (q (w 0x15b2221c10d0696 0x110e27384430686 0x230c40388010ef9 0x15b41a8813c88ab) (w 0x15bc22a84c50222 0x15b21a8c4430ace 0x15bc089810f085e 0xd442b1442f8ace))) (q (q (w 0x15b21a8c443085e 0x141c1aa84598eb2 0x15c072435586a2 0x10c04940e581f6) (w 0x64207ec0fd00ba 0x3943ae80fd00aa 0x15bc2b38357005a 0xd442838355098a)) (q (w 0x1052016c1070886 0x24c05f80bd03c6 0x10c3ae80e701da 0x10e22a805d01fa) (w 0x10c02a80570305 0x1d7402284a88087 0xb408380430056 0x10bc22a85628057))))) (q (q (q (q (w 0x1de2015c02b0a0e 0xb40838507021a 0x1852021c02b09ce 0x15b2022c2291002) (w 0x1142b18119100a 0x10c01584e7005a 0x139c32888068057 0x1cc41b3856d022e)) (q (w 0xac262802d020e 0x158c08d87788087 0xb40838043008b 0x1de2021c02b098a) (w 0x131402185070222 0xae083802d0056 0x43427381110859 0x141c39c802d8ada))) (q (q (w 0x41c20f4043820e 0x141c083802c80bb 0x159c2b78088805b 0x86416040bd805a) (w 0xb41a08042817f 0x159c2b7815e81cb 0x7bc08380e5005a 0x39605e8107048a)) (q (w 0xbfc083802b017d 0x159c2b786e50e52 0x2f4273802d0086 0xd0409e402b81ca) (w 0x42427385670ade 0x10c016802b098a 0x159c044402b8a0e 0x43c262810b09ce)))) (q (q (q (w 0xac2b181130ada 0x902015c56f0a0e 0xac083802d8ee2 0x3dc0c0873e8087) (w 0x41c0218807044a 0x131408380450056 0x21441a7404380ba 0x15bc2b1811b0ada)) (q (w 0x174262802b0ace 0xd4c09e40bd8086 0xac02180bd08b2 0x174262856f0ace) (w 0x2ec1b587e48087 0x3ac074805d0482 0x24c08380ff0086 0x3fc07580450056))) (q (q (w 0x17426281070126 0x1f7a022c02b0086 0x2e402e84c50236 0x314083804301fe) (w 0xb42b1405d8056 0x31407f80b700ba 0x10c0158107008a 0xac1a28738805b)) (q (w 0x131440084388087 0x15b408c8563022e 0xac01684e70086 0xb609b83a68057) (w 0x15ec28481130b09 0x143c08584ee8087 0x10fc29340458b2e 0x1e1202ec7d10f7a)))))) (q (q (q (q (q (w 0x46413b4093814a 0x2dc408859c816f 0xd2c1a180b78476 0x49c1fd85088173) (w 0x2ee05c834b021a 0x2e405ec12711c1 0x14d205dc3430176 0x2fe21f822f0d16)) (q (w 0x2e405d81270efd 0x135408885168173 0x41c12082270177 0x2ea062c0c1017a) (w 0x2f406281e9036a 0x2ee1a180b90182 0x146205ec3fd06dd 0x3162f585a10226))) (q (q (w 0x1b62072c1850b31 0x1664072852700aa 0x1e4039828a81cb 0x149a03cc3ad0462) (w 0x1ff42e540e78376 0x34c06b852481d3 0x83410785a881d7 0x3de0cc85fa81db)) (q (w 0x55c0ea86951031 0x18418a837c81fb 0xe34152880880c3 0x3dc2fd85cd108a) (w 0x3f403085ff04b2 0xef41df86690ade 0x67c2a188730456 0x55c3df838106f6)))) (q (q (q (w 0x17ea030c5fb0f76 0x21413440f78cc2 0xaa433486c1071a 0x21d41de80d90bfe) (w 0x67c439822b00de 0x17340ab838106f6 0x15bc07b85e904b2 0x17dc2fd8061001a)) (q (w 0x3de1ef823680c3 0x3b6076820d0af5 0xbf207ec06104d5 0x1841a3411180c2) (w 0x4de03086dc8227 0x4209ec0610dc5 0x184003401180c2 0x55e03082fa800f))) (q (q (w 0x1b1a0afc0610615 0x18424f418180c2 0x616030874c8307 0x8a0c8c0610cc9) (w 0x18436b402380c2 0x6d6030828a833f 0xf420ddc0611069 0x18437241e380c2)) (q (w 0x7be030881e83d3 0x50a106c061063d 0x1843ce414380c2 0x866030830c841f) (w 0xd82112c061058d 0x184043422780c2 0x8ae03082cc810f 0x1e2044c0610111))))) (q (q (q (q (w 0x184369407980c2 0x87e046821e80c3 0x17c09286230499 0x93c12483888483) (w 0x14340858496848b 0x132c120877b09da 0xa74025804d0b66 0x1174215847b031a)) (q (w 0x584122849b0932 0x16540cc85b90b56 0x16ca120c5bd0a92 0x16e2126c4cb07b2) (w 0x93e2358495048a 0xa74025813f0b65 0x92412785ab0526 0x9042a485bd0496))) (q (q (w 0x1714026824c827f 0x11b41fc8293053a 0x9242dc82450932 0x15f42de85490496) (w 0x91a09fc5ab027e 0x4b429e822f11b2 0x15942d582a10996 0x16aa09fc5bd027e)) (q (w 0x16f409f85b3053a 0xfd43de8526827f 0x1ee436642418186 0x171c156824581fa) (w 0x2ac326424787ee 0x92e052824987ee 0x912126c2e505b9 0xb942e382e104e2)))) (q (q (q (w 0xfdc12682ad0636 0x934159864d0bae 0xf3406c83f70496 0xe8a122c3cd03da) (w 0xa1c14782050f4a 0xa8c003424b82e6 0x1cdc15680fd0506 0x171c125864d091e)) (q (w 0xc741e6837107ee 0xf3406c82e5048a 0x92e06c83cc848b 0x5cc0b880230295) (w 0x3f404f81f08047 0x8960068283044a 0x175c09688b10635 0x92c1fb80ad01fe))) (q (q (w 0x1a7417b87d8849b 0x92c1fb8639049a 0x5440cf8372849b 0xf3410383b100e6) (w 0xc6a127c283049a 0x1cdc09b85f3053a 0xfdc2eb82830b8e 0x93c06d83250c9a)) (q (w 0x93e1fb8287079a 0x1abc126824b0761 0xcb2127c3cd049e 0xee4223424b8496) (w 0xb82134c4b106be 0xab407e82710492 0xfdc2e3814b0e6e 0x3f612783cd02e6)))))))))) (q (q (q (q (q (w 0x171c07e81370d99 0xf342eb831b0d5e 0x91c18d40fd87ee 0x1cdc19085d704be) (w 0xfdc2e386af0296 0x92c12783cd02e6 0x21b418d424781fa 0x91c0af85f30493)) (q (w 0xc6a0afc3f70b8e 0x91e24a862105da 0x92e18d83f70e49 0xfdc12282470c11) (w 0x91e21e815f078e 0x91c12fc1610c11 0xfdc12c824d0af2 0x93412f8578848f))) (q (q (w 0x137a135c3f704b2 0x175c026802f087e 0x59c123826b031e 0x171c357814b04b2) (w 0x93c1e6817307ee 0x12c41dc8880805f 0xccc2f981070096 0x2ac3dc80ff020a)) (q (w 0x59c12280d90e9e 0x171c357814b04b2 0x3f412783cd02e6 0x15e401785a903b2) (w 0x57c1e383f7049a 0x3f602b8104805f 0x63e06c815f8156 0x15e412c825f005d)))) (q (q (q (w 0x922017c3f7049a 0x4dc17c424587ee 0x41412285f3025a 0x36414185c701fe) (w 0xf341278173005e 0x294326402f87ee 0x93c0b9802f0156 0x252017c3f7079a)) (q (w 0xd0c0cd4095853a 0xbc1fd80950b0a 0x19fc2c6867f082e 0xec204ac04b07f6) (w 0x66e06c86bf0296 0x9161fd80a50a49 0x1abc039839f040d 0x1f5c0cd40db81b6))) (q (q (w 0x2ac04a824501b6 0x22fc13440db812a 0x2e409881db11c2 0x2143bf83330486) (w 0x25404d85830c72 0xfec01483eb01ae 0x25606d804b005e 0x1bdc05cc4bb01c5)) (q (w 0xa1c04a817301ba 0x38a04ac02f01b6 0xeac05380250f46 0x5c406e802f0826) (w 0x47c3e8879a804b 0x147c40185f2814f 0x36e083810b0232 0x202c149844103f5))))) (q (q (q (w 0x1d42eb83310502 0x9ec07f86130162 0x2154064804b0052 0x2cc0de85c706ea) (w 0x36c2d481070bca 0x157c189860e8167 0x184c0ed86091016 0x150a08fc08d0052)) (q (w 0x42426f811f1182 0x36c2d480b30a3e 0x1c5c26f40b38bca 0x147c1b1810903d2) (w 0x36e08385c702d6 0x42c28f80c90e19 0x36e15880db0b52 0xc6400d80550c99))) (q (w 0x147c26f85a906ea 0x17cc08681170232 0x2ce059802f01b6 0xac40388521026d) (w 0x144027841880e3 0xc8c0714051827e 0x1c29481710756 0x1b7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(1,963870386017198219),(3,1409159),(6,1581239),(8,1409171),(10,657604719695413264),(13,118207097659506),(17,58639802162356030572650642),(18,532372856694875868738563924083),(20,2039994),(21,12214255649),(22,123707273224246),(23,16913195123),(29,8276094665860160089353458796740640),(30,118208976740466),(31,138550948528144),(32,1139547610090487922),(33,8265006138415385100321),(34,878307490923741217),(35,6862796847897752903769),(36,103367622153040725921095702),(40,14351922699557398528015),(41,15053052125886106165314),(45,123709487775768),(46,7932964730795029831744),(47,118207768830094),(48,1013431426757615810),(49,1135009370343350351),(50,6957173539756478022558477596229657),(53,66498742218954119836795020),(54,68010047067423896402837640),(55,1121530462801936498),(56,1013430876867412082),(60,1017931725769457778),(62,118761685311602),(63,139101778436253),(64,56825417187140972361957515),(65,136351723864161),(67,106115489947808),(68,123708078497937),(69,138550948626460),(73,1008924524165546080),(74,14429347855),(78,1121499123901980838),(79,118210990121095),(80,139102315061402),(83,118209782194321),(87,9150449853955188408377),(89,1134975279509544985),(90,10537345174),(91,1008911880117485601),(92,76472712461335815397785715),(93,9335047882586253582369),(94,1139516821147484305),(95,1008924524769583200),(96,1008911880117420065),(97,100615851237521),(98,1008911880117076001),(101,117660629655616),(102,118209782177926),(103,14362001441),(104,7084391982655930638369),(109,1139513520464912499),(112,14094393483),(113,129755929460851),(114,864771402401456192),(115,58034195383254618657792033),(116,1008923974476439630),(117,102264984354874),(118,1135012671697158205),(119,11437274089914821189654),(120,1139531665628430507),(121,869297543829495962),(122,12483190886),(123,1441231049958326304),(124,864776895597092923),(125,720660613043462279),(126,84672462856327),(136,977399330331181209),(137,139103053611202),(142,36574286124867380379582496),(147,16980123835),(153,14362820694),(154,106114483200145),(155,1013429227600052418),(156,120960709116018),(157,864793393506418749),(158,1121520016837673154),(159,67),(161,1139534413803233425),(162,247607957310063223079140941863),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,116010692010099),(169,122105197422654854925770786),(170,873793445264703622),(171,1121515618656944322),(172,7158178974346951868550),(174,9335169500118231785624),(175,118207835938951),(177,13556752467),(178,1368198),(180,1135012667535532079),(181,1843357),(182,968376736503873600),(183,1008889883777048600),(186,15033639047),(187,139103321940141),(188,1116998823077740696),(189,102816619380850),(190,74961665777190732219211823),(191,1139513521673158810),(192,968386083359834265),(193,1466540),(194,119311106113690),(196,11142342363015744405542),(199,118210050531463),(200,1139526168003281090),(203,23878683284360327426474001),(206,105562780344367),(207,995413729243398294),(209,139100906020976),(210,136355885326525),(211,1522279351851835410),(213,102816619585650),(214,100617327632498),(215,102816350888050),(216,102266796662930),(217,100067571810419),(218,118207835979890),(219,819738702582046743),(220,79172353777679),(221,1409195),(223,1116998272918880313),(228,16912957542),(229,15237537589268316872726),(230,12483190896),(231,16913268922),(241,1013428127081709682),(242,123158389465167),(244,123709890822338),(246,102816552149107),(247,8302030247998388715677),(252,878282200948195443),(253,12618117929805699014681),(254,279794095952431733781381193750),(256,83572548313112),(262,139101174456477),(263,1409191),(264,11806208971939774726173),(265,123617277192009961460531234),(266,873801694353555610),(268,9335065930523223466099),(270,83022792745098),(271,11437526309087280939033),(274,64987585138110960391086215),(275,123708078555289),(277,1139534415212855456),(278,1022573837773095336522956595222),(279,10738606219),(280,124259243802738),(281,2039867),(285,1008911879848075288),(286,79172421337167),(287,8301998709602763604112),(288,864791744306356288),(293,16913268851),(296,14497276099),(300,46),(301,16980385825),(304,12618009843414642122777),(305,1008924524231794712),(307,12483657786),(313,118211594076303),(314,554655172754491305912271749167),(316,139103322128538),(317,10738704519),(318,37221467107853044957138850601087918112),(319,299615645498780756036223762457),(322,1013425378637856907),(326,12550815914),(328,123709487783969),(331,5903660745403007025180),(333,12483534963),(341,23757471843),(343,14295916658),(344,14430134386),(346,118211661160562),(347,14161174642),(348,279794095989347741577211330592),(351,8265006138415116664865),(352,138550948839478),(353,963881381267652723),(354,1135043460707270770),(356,138555110105305),(357,102816619348115),(364,74960559017599351705911430),(365,118761685803158),(371,614085060385566118166249226354),(375,1117015867252408409),(376,124258908258418),(377,123314123386405014953541657),(378,16980385987),(379,14429905043),(387,16980385952),(391,118210453258393),(395,123707340308633),(397,16912375920),(398,118761685704851),(403,97863179329587),(404,1139547609016713330),(407,1139547057717338269),(410,106390084357094681826557981),(412,36572404367797585294180384),(414,68010010295533488610746401),(422,130568453148416927244681254),(433,123709488177312),(441,120960708993171),(442,12953297038),(443,134154512908402),(444,1072111387911702669827462397966),(447,61056435924611024069853206),(449,7158178972145177116786),(450,134704335839346),(451,31435871654537908059422734),(452,13208332681418425950255),(453,118211057238130),(455,124259109388402),(456,9298276030116244635762),(457,842273746773524594),(458,1139547610090717298),(459,12483428410),(460,111063224967282),(464,1022428728394137754),(466,11142189240628413808657),(467,12214992950),(468,120956816351346),(471,138554371571884),(472,6899902032168378056819),(473,67707778719033190731882592),(474,100614307520609),(475,963873134192189555),(477,9003029042994028437618),(480,138555109695602),(481,1121512317907263602),(482,8338874179505261527154),(484,1139547609419415666),(485,846779546498056307),(486,16912957555),(489,74959009063197465706356768),(490,118207567454322),(491,1121520566325100658),(493,15033966753),(494,138555110105300),(496,14094262426),(497,1042382087290659613793833115686),(498,37783396393906147640672288),(499,11806461178467179749408),(502,134152969150578),(503,107214867447922),(504,279800745413397015364444094489),(505,106665245892768),(506,100615851221127),(511,1139517370903298205),(513,102814740168816),(514,57128054056024804384047118),(515,96723363430780763346690080),(516,105563519238208),(517,7516905543),(518,118761685409906),(520,842273747041992818),(523,13087752307),(525,123155705282656),(526,118761685434482),(528,15089733908562725388294),(529,15089887040847405711394),(530,3449143),(531,31435871654542306642878486),(532,2810167),(536,1117016414861140025),(537,702645114417717281),(538,2908499),(539,10738671763),(541,19647258394225192691089440),(543,118208238592135),(546,96718677764131256539545629),(548,2548015),(551,3547447),(552,80273610948710),(558,3547457),(559,14942313105852063088706),(562,80273610948720),(564,3383631),(569,702641815480746012),(570,136347495702607),(571,3449175),(573,3514711),(575,1116972981198831736),(578,3514721),(583,972895730502393991),(585,3383655),(586,3449191),(587,96718234826095207838384153),(595,11806208973589243494429),(596,12215222326),(601,7896026202252887867535),(604,14161469587),(621,3894599021803947797848626720792608),(626,106115422855322),(641,1008911879848984609),(658,837749804301860922),(659,864771402066083904),(666,1008886590141939808),(667,299615645461891771489036132384),(670,100616052547719),(671,11474311710845455228953),(672,849303339624973870246088081440),(677,684626315714240545),(680,102814606057617),(681,842273746773524627),(705,1802379),(731,7626953570371634206016490371997718),(737,123709487784078),(752,702645114417979425),(771,123709823844505),(779,16644833400),(780,837755299443515453),(781,16912072763),(782,1117015860474355808),(783,4464580488031405129753),(784,3449209),(786,3383599),(790,36573843430029008950460454),(791,3481959),(792,11142297321521979711530),(793,11806425149669892284448),(794,864776897878794299),(797,11437526296992653131814),(801,118208238657678),(802,118208238665881),(805,8264992611671437213754),(808,1139531664957218976),(809,1802435),(810,3383607),(811,1720459),(812,2629943),(813,19647073926779507122053142),(815,3383639),(817,15101296833),(819,9150593972441799458873),(823,14315123807345938333762),(826,12617998506),(830,1116998272919207993),(831,12550586510),(833,684626315781464088),(834,14430003350),(835,835681),(836,19647258394225192422604814),(837,14429716627),(843,118210050629785),(844,13872496542762679066649),(847,14765670587),(851,1008891537675518010),(853,968380584526274698),(856,869297544030847121),(858,15033958464),(859,15033909306),(860,11806461196059701379097),(861,15033876534),(862,58639839069354975732777094),(863,1597594),(864,123708011397270),(866,67705232969259177191153689),(868,79169199677487),(871,11806425149670160793647),(874,118211594215559),(876,864770300876283968),(877,105562780590144),(880,16980385949),(883,13872496542762007986201),(884,16980385985),(886,96723215973969593341706272),(887,100617260548230),(888,12886081600),(890,87971266175115),(891,14765482123),(894,869297544030929050),(895,819734300173066256),(897,123705394077835),(899,16980222106),(901,123707608735891),(903,12986944727638752886809),(904,118211594494102),(905,118211660873787),(907,123709823656081),(909,12617998514),(910,124808664146098),(911,10335526995),(913,10738704526),(915,100063074705447),(916,15101264017),(917,1008892085954682913),(925,13872964974300141256760),(926,12550815883),(929,101167351988371),(930,968389380955103382),(931,12618036865563303231567),(932,100616052621459),(936,139103322177693),(938,118207634554904),(939,100616052613262),(941,12214607926),(943,100065961025590),(945,138553499009120),(947,100065222598710),(950,4464548965583463874585),(951,14094516411),(953,139100771664029),(955,10268860558),(963,873796744135131270),(965,118211594076294),(970,138554371711148),(971,118210050654355),(973,968374535937212561),(979,14161174670),(980,100615448510550),(982,824243403734728790),(983,873799495061913738),(984,1008906378531954727),(988,15101173914),(990,10537279627),(992,1504263854031978510),(998,10268844167),(1000,118208238690451),(1001,12885696576),(1002,9664471056),(1003,968374534997622918),(1005,118210855911559),(1010,1835152),(1011,108202661326189092844003375),(1012,15101263905),(1015,123709555220625),(1018,9150548930945954291766),(1019,74959009283906837427200087),(1020,1117015863091470423),(1021,1117015867252736089),(1023,6752183951195412414550),(1026,15101296785),(1030,101167351849095),(1033,1116971880479072335),(1034,100616052621465),(1037,103366643605651),(1040,136347495833617),(1042,138548129792113),(1044,118211661480048),(1047,13208413754460270772262),(1049,11543969816),(1052,1409102),(1053,100060793004071),(1055,15033794656),(1056,774704908016033825),(1057,16912957552),(1065,123708011397262),(1066,106665581437085),(1073,19647258425752038678929430),(1075,12987052816778924843040),(1077,26296534923593984359268377),(1085,7158165463545855164550),(1087,16912957518),(1089,299610809352780439751368302624),(1092,138550948143183),(1095,1134987379708313659),(1096,16913031354),(1097,9335151500565276999836),(1100,113643491624268673533354039),(1101,48362715070890886598574192),(1103,1409136),(1105,657601420891922529),(1106,105565599457344),(1107,138551351525440),(1110,138555109621880),(1114,864774698855833633),(1120,106115422855313),(1121,139101174341777),(1126,702645112270495777),(1129,138550948593688),(1130,7584137313),(1131,963853890657984601),(1132,12282232979),(1134,873798944500670602),(1141,16913031283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa1c37b81730171 0x2e618d81cd01ba 0xe4c37782b10da9 0x74208fc0ad0356) (w 0x9c141811103e2 0x1c44171878b0322 0xa44218829083a 0x2b400685bf023e)) (q (w 0x446139867e804f 0x2e42df822502b1 0xcb208fc027039a 0x16fc0ac811f01b6) (w 0x73408882ad0172 0x36e01380ad0636 0x123c04f830503e1 0x36c00685bf0226))) (q (q (w 0x56418d80ad03a2 0x9c0e680b90b7e 0x8c012817e813f 0x56404f81c70306) (w 0x2e418d85bf0352 0x19fa011c027039a 0x73401181d3003e 0x52200fc0ad004e)) (q (w 0x8c0e9801f05ee 0x16fc05680270172 0x8e05281b4803f 0x9e4421402581a6) (w 0x12c3bb84fa804f 0xa0420587c104c2 0x177c06982b70662 0x120432f8469004a)))) (q (q (q (w 0x34c195833310ce 0x17b430685df056e 0x960148573004a 0x2841a188cd0bd9) (w 0x34c19584371086 0x9204fc107056e 0x34c0de809f004e 0x17b2012c573056e)) (q (w 0x210c19483430106 0x6b4069832b000a 0xbc2012c2b7004a 0x4c00283830742) (w 0x34c15b8331004a 0x34c1f040258016 0x80c069820500f6 0x68c18d402781a6))) (q (q (w 0x940e68027004a 0x9e0b0821e804b 0x1ee1b481ef06cd 0x117a04fc13f0841) (w 0x4fc33740a1827e 0x34e09f81448173 0x14a06dc13f05e5 0x4fc01d4053827e)) (q (w 0x44601284648077 0x100c01e86fd113d 0x100c0da41118222 0x47e17f81e28227) (w 0x6d2098c0ab0d81 0x44409fc0d90156 0x68410488628223 0xa3433a84fb116a))))) (q (q (q (q (w 0x17b408885a30136 0x10442b98113010a 0x100c0128465007a 0x384232403d827e) (w 0x38601282b10156 0x384088c11f0839 0x6c201ec5bf007a 0x3412040e1801a)) (q (w 0x47e00683b08227 0x20209fc00d05b1 0xac419540818016 0x5260ec85b6828b) (w 0x8120c1c129044d 0x21e063821b010e 0x1214169871f06bd 0x646229845b0cbe))) (q (q (w 0x66e2ea81db09e1 0x53c17881ff0d7d 0x52a0d1c14b04aa 0x16d20d1c1a303f2) (w 0x171c1ca808305ea 0x9540a783ef07f2 0x52c0d184170a4a 0x6a617a88908347)) (q (w 0x6ae27d840b03f5 0xcc403c8039029d 0x3241ba827b10aa 0x6b634582b1001a) (w 0x6b42f0843f052d 0x434083868b0782 0x10fc34582968363 0x43408381c78bc2)))) (q (q (q (w 0x8341f781ac83a3 0x3408381b103a2 0x576083815c835b 0x41c0e381ad005e) (w 0x230442041ad821a 0x31c07941b18a12 0x6c409a81bb04ce 0x1f540d68233021a)) (q (w 0x31e1ae8263022e 0xeca086c05b09e9 0x20404941178fa2 0x3243b1822901fe) (w 0xdc07980c7020e 0x32407f81010126 0x14d2040c0c7020e 0x7cc3cb86a70dea))) (q (q (w 0x2fc2694093887e 0x41c04085150212 0x1e2040c0c7021a 0x3ac0a780f387f6) (w 0x34083868b01d7 0x149209ac107087e 0x294079c14f01e6 0x20400681350d82)) (q (w 0x1aaa09ac107087e 0xa3436081ad8d7e 0x1e5c0d8c1a301b2 0x2040838135087e) (w 0xfa09ac107045e 0x8ac04541bb8456 0x43408381bb0212 0x6ee09a8081018e)))))) (q (q (q (q (q (w 0x6ec26681090a1d 0x31e09a80c7021a 0xc041e2815d11d5 0x3412b825504a2) (w 0x1ec04081070fa2 0x31e0408107018e 0x43606c81310361 0xdc01c811f0715)) (q (w 0x1e5c06c8101021a 0xde0838081018e 0x162040c4490385 0x41c32180350036) (w 0x162063c037061e 0xc3c3218035000e 0xd640cf410d8ca2 0xc3c08683210176))) (q (q (w 0x31c08380370136 0x230c00880f2818f 0x34063843f017a 0xc3c0838643006a) (w 0x53411840bd806e 0x31e01a8011029e 0x190a00dc01b0c85 0x26c342830f018e)) (q (w 0x31e08380370036 0x103418482c906ed 0x31c0aa82b500ee 0x41c32180350036) (w 0x26c34280bd061e 0xc0c036401b806e 0x2f4017801a806f 0x30405580b48037)))) (q (q (q (w 0x6401b801b00ae 0x6608380ab01fe 0x168426b811b0bd5 0x41c00c8102806f) (w 0xc8407f40198156 0x1b605582df06ca 0x41c1b3800900c1 0x140c036801b0a06)) (q (w 0x6c08380570042 0x42428540098032 0x40a00cc4330992 0x2605581070012) (w 0x201414284330a4d 0x243f4813700c2 0x26c0b580450d16 0x8600d810701fe))) (q (q (w 0x8406b80cd01d5 0x86083868b0012 0x84083832106cd 0x42c3aa80fe8043) (w 0x41c345800908e6 0x19141178432808b 0x1322022c107008a 0x191402d8109045e)) (q (w 0x6c022850b0a4e 0x5ac083868b0012 0x39c20d40218042 0x6402d40458192) (w 0xc0c16d40618036 0x133408a805b0eaa 0x1b600d800f0b2e 0x514015834b0165))))) (q (q (q (q (w 0x324053829b07f2 0x8ec28180b7057e 0x11203bc01b0042 0x41c34581b507aa) (w 0x1dc04d80090036 0xa6c1fd8042808b 0x86010801b008a 0x20ca021c0e50b45)) (q (w 0x1640aa81150b86 0x1e5c293806d002a 0x2400d81070042 0x20141a2833c802b) (w 0x6c29380150522 0x8408387970012 0x26c03d8060802b 0x3c06a870301fe))) (q (q (w 0x3e0838021002a 0x26c04980d101fd 0x6c08380b70182 0x2600780210012) (w 0x140c08b811900b9 0x3c00486970476 0x26083801b0042 0xb72007c1ad0519)) (q (w 0xc9a00ac2b3014a 0x5843f381c50342 0x4740e584808037 0x100408e40218e1e) (w 0x1160f083e50eda 0xb4a02ec121010d 0x188421284770292 0x1b615783d680c3)))) (q (q (q (w 0x1de14e88670ba9 0x1ee155809f0921 0xea043c1fb09d5 0x774211803b81b6) (w 0x1dc3064093852a 0x188439d407790ce 0x29e1c6823508ae 0x1c2059c19709bd)) (q (w 0xba402940718686 0x58c3a34053813e 0x27e1da804710ce 0x1ada05ec45d094d) (w 0xc440f440c787f6 0x1ea066c7ef0e2e 0xa7441d407b828e 0x35c14382c281a3))) (q (q (w 0x26c0bc40d58016 0x4e41a4819f05ce 0x1e4158868b0736 0x230c41c40db801a) (w 0x174443f82a7099e 0x11f4227802681cb 0x1f340d584fb01cf 0x18143f2822f08ca)) (q (w 0x4cc12c829d004a 0x11d406380e501b6 0x36e072888901ca 0x1d8c3f288c3107d) (w 0x119206dc02901b6 0x36c35d40e5845e 0x8b434c40db801a 0x3ae278819b011a))))))) (q (q (q (q (q (q (w 0x1ba406dc3db01b5 0x40e1b181e281e7 0x187c01f808911a5 0xe3412c81610542) (w 0x724456884310fe 0xf3409781030266 0xeea01fc0db01e6 0x1afc32983dd01c2)) (q (w 0xfc12b825d0026 0x13ea009c0f3079a 0x4a01fc027071a 0x2406740138052) (w 0x18e031887e8113 0x41c07f84b30201 0x3cc16040cf8012 0x1ad4009c00d0026))) (q (q (w 0x18cc1f1845681b7 0x4c0de80af0af6 0x2be0b08591071a 0x2bc31881f70571) (w 0x114c312819902c2 0x31c46a80af8c66 0x2f424d40e184b2 0x9b406483890a36)) (q (w 0xb8c388836d030a 0x1c4c03c807d0156 0x94232858d037a 0xfc21481aa80f3) (w 0x18b43f287cd0c0a 0x11c03c800104de 0x181401281d908ca 0xfe2e881bd0e4e)))) (q (q (q (w 0xe2c31a88830001 0x160c14383330696 0x3842c6803f01ae 0x31c06d81d90026) (w 0x17b201fc1bd04b2 0x76401f85eb015e 0xfe12c80c701b6 0x160436781f50c75)) (q (w 0x12d4137845d089e 0xe340b088990c5a 0x1142023c2eb03b2 0x3242c183a901f6) (w 0x4c01b80c50696 0x160c44d4037820e 0x1cac26c834b0192 0x5bc01b8047004a))) (q (q (w 0x36c083811b0232 0x31c12c803f0112 0x2440278052806f 0x109c1c3862d011e) (w 0x172c30e819904de 0x179c2f585ed0f62 0x36c0ec80370a66 0x9640de803f0112)) (q (w 0x4c45340378c2e 0xde01b81ce807f 0x23c15e8435034d 0xb5416883e90556) (w 0x18bc23d84af0fce 0x11e225844d0caa 0x21a027c1430de1 0x13c27540538196))))) (q (q (q (q (w 0xe3403880010c3e 0x16842d188a502c2 0x13e0de80130b2e 0x19c2c6807b105d) (w 0x70c0fb80170062 0x5843188339031a 0x114c24986550c4a 0xd3200bc1d90472)) (q (w 0x7341c6863308ba 0x15040d580008063 0x50c1a1807105ca 0x66436485bf0e52) (w 0x6f40b08031002e 0xe9200bc04f03b2 0x135c10f886b01a6 0xc1c094812d09f2))) (q (q (w 0x430c86250caa 0x18cc038816b08a6 0x16ec30280f50b9e 0x76400b858b0bea) (w 0xdc0de8259009e 0x40428110802f 0x114c32a821f0386 0x5ac46980ed07ce)) (q (w 0x76412c81610306 0xf3444881c9007e 0xdc0de8013002e 0xc601b825b002f) (w 0x5ac469810b0115 0xc4448803f0306 0x137200bc037002e 0x22b4183812d1042)))) (q (q (q (w 0xa400b80370c1a 0xc609484f0802f 0x181a01bc2190ea1 0xdc10c81430176) (w 0xe0928002806f 0x10ca01fc0130fa5 0x5c160404f8dc2 0x1c63fb84da80cf)) (q (w 0x17b42f587fb04f9 0x14d43de851480f3 0x1d5c05b407b8a06 0x21e00b875a80fb) (w 0x13ea044c17507a5 0xfd43e686350d72 0xa741e9408b8b46 0xfc14e8088811f))) (q (q (w 0xa404382590106 0x6740dc8378807f 0x4c2d1845d0116 0x5c2b980a90b1a) (w 0xa4c02880b8810f 0xa0414480690576 0x27c024807705a2 0x7c09982ef0816)) (q (w 0x11bc23e84890532 0x14ec3028083010e 0x5c2b985d10bf2 0xfc3068259018e) (w 0x75429b401f8052 0xac420e874505ca 0x49420d8814807f 0xfc03c87e50f9a)))))) (q (q (q (q (q (w 0x15b42f680130b3a 0x9642f580c7002e 0x1e201fc01f0be2 0x17c401f80ad0132) (w 0x7c2ce80170ada 0x7e01482590026 0x29a01fc3fb072d 0xd0c18385770862)) (q (w 0x82c2b880670052 0x158c2b0802d0a0e 0x7c00b85730026 0x8bc29e85268093) (w 0x166436c812d11b2 0x1c2028c0130b46 0x4cc292888f0286 0x8bc3cd853d08fe))) (q (q (w 0x124009812d11b2 0xfe01f801f04b2 0x2364117853d027d 0x7840184067825a) (w 0x5ac07c80a7060e 0x17542e7861b0686 0x14403383970026 0x442018c01f0092)) (q (w 0xe402c4069815a 0x324391827b065a 0x1a0a038c123068a 0x137a03bc38d04fe) (w 0x1dc1508129060e 0x9641fc801f1026 0x1441cb8031047a 0xfc03380690266)))) (q (q (q (w 0x1b9a018c01f0092 0x75427d8893079e 0xc1c31087af0252 0xd0c22b815b0b06) (w 0x6e430780f70d12 0x1c4018860d0276 0xe5c1fc80690266 0x14401f8067033a)) (q (w 0x12412c801f0026 0x7e00f81a90052 0x1ca418881e91009 0xfe12d801e8063) (w 0x4fc02a87bd00f9 0x41c009853d11b2 0x1f9400b801f0056 0x7c033802a8093))) (q (q (w 0x13a028c049002e 0xfc0314037806e 0x39201fc04900a2 0xac01281070a7a) (w 0x146a024c017003e 0x136404c810f016a 0x4c2d180490a96 0xfc00b801f0056)) (q (w 0xd443d40138052 0x79c40a87570e86 0x44c08c807a802f 0x8ec05b80df0186) (w 0x5e083853d002e 0x66219801909d5 0x16b40d481e50b7d 0xa5401d40138026))))) (q (q (q (q (w 0xa60508152803f 0x8ec29e87bd0d89 0xb0a01ac1070a06 0x4a01dc3310972) (w 0xcbc009403f83e6 0x13e0b880128093 0x4a028c1730025 0x364009406381ba)) (q (w 0x1a6102801280cf 0x4a038c2030025 0x81c00940778446 0x1ee0d7801280f3) (w 0x192a03ec2210025 0x1c2c0094083807e 0x22638e8012810f 0x4a045c3990025))) (q (q (w 0x854009409189ca 0x2863b98012813f 0x4a053c5530025 0x1ac400940af9036) (w 0x2e61db8012816b 0x4a05dc2cb0025 0x1af400940bd8aa2 0x31620180128187)) (q (w 0x4a02ec05d0025 0x1cf400940c78796 0x32e34f80128193 0x4a069c3f30025) (w 0xdcc00940d783da 0x36e3b7801281b3 0x4a04ec09d0025 0xec400940dd82f6)))) (q (q (q (w 0x38638d801281bf 0x4a01fc03f00c9 0xfb4009406582ee 0x3b6093801281cb) (w 0x4a079c16d0025 0xa3400940f587fe 0x3e60ac801281ef 0x4a07dc18f0025)) (q (w 0x5fc009407f80fe 0xf601e80128207 0x3c2007c00f0025 0x4e03b807f0696) (w 0x2da01fc03f03f5 0x4c0504035806a 0x1de46e81048027 0x1fe19f82af0655))) (q (q (w 0x141c2bc8217046d 0x169a016c563005a 0x209418d405380a6 0x6c16b40f187ee) (w 0xa1c02880e28037 0x12602480a08213 0x42403481870f29 0x2862c1806300a2)) (q (w 0x18c084840f00d1 0x40a031c0510b06 0x77c108404f809e 0x24c109823480d3) (w 0x120400f8193032a 0x79c04e401f88a6 0x2760a580de8127 0x407d8157002a)))))))) (q (q (q (q (q (q (q (w 0x2ec3ff401580ce 0x19c00a87a901fa 0x40410e80fe802b 0x4143ed80588177) (w 0x59204dc09b0302 0x79c04987ad101a 0x2ec0a0809b0002 0x4c3838063002a)) (q (w 0x1e1c082401380ce 0x3443d8401580b2 0x59c04dc43b0127 0x1e1c05780f70412) (w 0x1c2057c2590332 0x1a2205dc0f7080a 0x66406382090126 0x2ec0a880db073e))) (q (q (w 0x2bc082804b0332 0x96404e80250d6a 0x66404d409381ae 0x75c0c882348137) (w 0x17b427d857311ae 0x6cc03882090136 0x37c04286b502ce 0x24c00280fd0f9a)) (q (w 0x19c00982cf04b2 0xe7c03c40af8fca 0x18c01d80f9018f 0xec02780068077) (w 0x4c16780af00ce 0x41400181008027 0x294082400380aa 0xee06b8059013a)))) (q (q (q (w 0x1f92009c0130495 0x1114270404f81fa 0x101c0eb850109f6 0xc05e809c814b) (w 0x2407a80c1016e 0x41c07f8101003a 0x3dc1cf80da815f 0x2e404e878700ea)) (q (w 0x3fc080801d0012 0x140a060c013020e 0x3fc0608099002e 0x4e009810700ce) (w 0x3aa00bc0d70139 0x115c2ea85690c42 0x1fe4376829d08a6 0x1643bb40998332))) (q (q (w 0x2ea060c00b017a 0x1412c80950366 0x1ad40ba809881a3 0x2143fc80608133) (w 0x12c26981050f9a 0x115c312818b074a 0x199c2b6863308a6 0x404c85cb0be2)) (q (w 0x1ad412c819901a2 0x1406f81670026 0x67406840058126 0x24c35a825902be) (w 0x1bb4034802880c3 0x840c8833b066e 0x17e40db84fb0532 0x146c0ba860d0a76))))) (q (q (q (q (w 0x4177831b0092 0x17442f681bf00c2 0x24c35a8259000a 0x83a002c0670026) (w 0x30c05180a700fa 0xfdc2d480d5027e 0x86002801301e6 0x25403180f90175)) (q (w 0x1da014c259005e 0x3e405d80f70096 0xa612c802901aa 0x5a4012806308c9) (w 0x9641fb80290332 0x13a010c021000a 0x19c00280210152 0xa741fb8082800b))) (q (q (w 0x1fec065833304ea 0x2740608075016e 0x4c12c80d30172 0x3fc080801d0012) (w 0xc6c002810700ce 0x4e0028067015e 0x1d2440a80350085 0x19c00981070202)) (q (w 0x3bc2784005800a 0x9bc00d40139076 0x14076824a8037 0x8602b8100800b) (w 0x1f5c00b40298256 0x1a2a017c0d90b06 0x1400b803b025a 0xc7405087fe806b)))) (q (q (q (w 0xbc1a18035015a 0x143dc82cf026e 0x16409680fe805f 0xee3d38075006b) (w 0x4b407f8787018d 0x35400b803b01b6 0x175a024c005005e 0x59c1fb85a90166)) (q (w 0x5403880790412 0x5c01d82790092 0xbc06a800504b2 0x237401a8104802b) (w 0x35400a80f900f2 0x1e200ac005005e 0x1c0c07f80f911ba 0xb2017c005025a))) (q (q (w 0x82016c19d014a 0x1940784021825a 0x1400a8021000e 0x3fc04b8016800f) (w 0x1418b8129010e 0x5c0488010802b 0x143608853003a 0xf8403c4011801a)) (q (w 0x1d400287030f0e 0x40400e802f019e 0x54003810701fe 0x99403540158022) (w 0xdc2198795075e 0x205407181870086 0x35c02880330072 0x7400280590016)))))) (q (q (q (q (q (w 0x27c00a80ff0202 0x19c0088007020e 0x1e0f583c8800b 0x2e3fb84db08fd) (w 0x196c0e18655003d 0x75c00d84f88023 0x125423b842504b2 0x5402d84f2802b)) (q (w 0x39c029401583ae 0x1bc200bc4eb0b42 0x40200dc6b50062 0x1a2c21f80430812) (w 0x200ec6db025a 0x166412c801d002e 0x6c2d386b50ac6 0x6e03380dc802f))) (q (q (w 0x5e00b801d800a 0x195c05581a3001d 0x19c1588023036a 0x1e40258404801f) (w 0x7e12c810500e2 0x3da011c005001d 0xe7403383310786 0x962017c0410736)) (q (w 0x46411d40338136 0x59c00b8033006b 0xce070820901ee 0x1ec40eb80810311) (w 0x59c01984f50ada 0xce00b825901ee 0xa7427a81fd0ad9 0xcc0d08073019e)))) (q (q (q (w 0x2140338259002e 0x460eb80108067 0x14ec393860f019e 0x15cc2f684fb0bf2) (w 0x9640428033004a 0x15b2019c067002e 0x68414e84f507e2 0x412c8199003e)) (q (w 0x7e03380ff020e 0x6dc39380110c1d 0x17b427d85f90a76 0x3fc083801f0ae6) (w 0x400b82590066 0x64424b401180ce 0x3a42e8808d0232 0x442e584f10ad2))) (q (q (w 0x400b825900ce 0x460028023005e 0x17ac2f8861d07c5 0x1412c856d0f62) (w 0xf43198457011e 0x96400b80050012 0x1832004c0110cfa 0x15cc27d840b007e)) (q (w 0x5f400283d3053a 0x114306401f84b2 0xd400f808f09f6 0x2400087fb02fa) (w 0x2612c80170022 0x17ac013826f008d 0x96427a85cb0be2 0x13405d4011800a))))) (q (q (q (q (w 0x4c0e181a10dfe 0x7e03382590382 0x9e0db808d0401 0x9c0098015003d) (w 0x19541d3803104b2 0x1c016845308ae 0x640ce813d0002 0xc43dc816b001e)) (q (w 0x2400b825900ce 0x196400f4007800a 0x5c0ce80270dda 0x392009c2590cfa) (w 0xc1c005801587ba 0x4c09687030042 0x4033807f04b2 0x240038005001e))) (q (q (w 0x8405880fe8017 0x540674013825a 0x14033830700fe 0x1c004800b020e) (w 0x1fd429b85728013 0x15dc0158259001e 0x19f400480050ae2 0x1e00e8017000e)) (q (w 0xd6c07b83850195 0xa0c1cf806d00de 0xa43f240098736 0xf0c06480f70296) (w 0x19c00480db0116 0x34076800500ba 0x14fc0e24009800e 0xb141c881a10552)))) (q (q (q (w 0x19c1cd808d071e 0x9643438161000a 0x3b4033808d06fe 0x1fec003800d0002) (w 0x3fa005c0090046 0xb5425e80850256 0xcd4240865f053e 0x13fc27c84e104de)) (q (w 0x17400584f10a02 0x1c006800101da 0x19c00480230ff6 0x17c40ed80108017) (w 0x34000800b09ea 0x2401187fb000e 0x334033823e8003 0x260038005001e))) (q (q (w 0x8fc0d280e50025 0x34033866301a6 0x8c0038005025e 0x12a2000c0010012) (w 0x26006812b016a 0x42b6800d0ece 0x8fa005c007001a 0x15e400580090ebe)) (q (w 0x1c006802301da 0x22417840018002 0x33c07f807b00ea 0x34000810700ce) (w 0x1192000c005000e 0x943e680c50006 0x17c02a88a2800f 0x494002803d017e))))))) (q (q (w 0x2600080bd0f9a 0x2f43e680031145 0x19c00185350002 0x1f3405e8009000e) (w 0x2001c7e50002 0x1400d80030306 0x2001c2550003 0x180db04a6)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h61 h79 h84 h90 h95 h103 h109 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1495 u95 95) u125 125),(R u61 Z3184 61),Z4151⟩,⟨(R (R Z509 u66 66) u90 90),Z1852,Z3758,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2255,Z3939,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u98 (R u82 Z2587 82) 98),(R Z4053 u103 103),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1535,Z3327,(R u65 Z127 65)⟩,⟨Z548,(R u40 Z2021 40),Z3826,Z548⟩,⟨(R u79 Z806 79),(R u109 Z2309 109),(R Z3982 u87 87),(R u79 Z806 79)⟩,⟨Z1235,(R u117 Z2745 117),(R Z4073 u115 115),Z1235⟩⟩,⟨⟨Z261,(R (R Z1655 u95 95) u128 128),Z3543,Z261⟩,⟨Z618,(R u98 Z2145 98),Z3899,Z618⟩,⟨Z829,(R u109 Z2357 109),Z4014,Z829⟩,⟨(R (R Z1364 u31 31) u59 59),Z2948,Z4098,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z404 u104 104),(R u98 Z1736 98),Z3632,(R Z404 u104 104)⟩,⟨Z694,(R (R Z2221 u111 111) u123 123),Z3918,Z694⟩,⟨Z935,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4034,Z935⟩,⟨Z1413,(R Z3017 u90 90),Z4121,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,Z3195,(R Z4157 u115 115)⟩,⟨Z520,(R u40 (R u34 Z1916 34) 40),Z3764,Z520⟩,⟨Z788,Z2259,Z3945,Z788⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),Z4058,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1542,Z3337,Z139⟩,⟨(R u79 Z555 79),Z2064,Z3848,(R u79 Z555 79)⟩,⟨(R u79 Z810 79),(R (R u109 Z2324 109) u111 111),Z3991,(R u79 Z810 79)⟩,⟨Z1273,(R u117 Z2787 117),Z4078,Z1273⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1663 1) 34),Z3575,(R Z298 u66 66)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z2157 98),Z3903,(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2363 109),(R Z4020 u87 87),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1370,(R (R Z2961 u123 123) u125 125),(R Z4103 u103 103),Z1370⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1742 98),Z3680,(R u1 Z421 1)⟩,⟨Z703,Z2226,Z3924,Z703⟩,⟨Z1025,(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4038 u103 103),Z1025⟩,⟨Z1439,(R (R Z3094 u59 59) u64 64),Z4134,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1512,(R (R Z3224 u125 125) u128 128),Z4166⟩,⟨Z532,(R Z1955 u104 104),Z3774,Z532⟩,⟨Z792,Z2266,(R Z3949 u103 103),Z792⟩,⟨Z1182,(R (R (R Z2696 u84 84) u115 115) u120 120),Z4063,Z1182⟩⟩,⟨⟨(R u1 Z206 1),Z1606,Z3452,(R u1 Z206 1)⟩,⟨Z562,(R u109 Z2102 109),Z3860,Z562⟩,⟨Z814,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3996,Z814⟩,⟨(R Z1282 u90 90),(R (R Z2881 u55 55) u64 64),Z4082,(R Z1282 u90 90)⟩⟩,⟨⟨Z319,(R u98 (R u65 Z1689 65) 98),Z3613,Z319⟩,⟨(R u79 Z656 79),(R (R Z2191 u47 47) u59 59),Z3907,(R u79 Z656 79)⟩,⟨(R u18 Z894 18),Z2369,(R Z4025 u87 87),(R u18 Z894 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2977,(R (R Z4110 u103 103) u120 120),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1781,Z3703,(R u65 Z443 65)⟩,⟨Z718,Z2233,(R Z3928 u103 103),Z718⟩,⟨(R u117 Z1058 117),(R Z2538 u115 115),(R Z4044 u115 115),(R u117 Z1058 117)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z3119 u123 123) u128 128),Z4139,(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1528,Z3317,(R u65 Z115 65)⟩,⟨(R u79 Z544 79),(R u40 Z2016 40),Z3791,(R u79 Z544 79)⟩,⟨Z796,Z2271,(R Z3955 u115 115),Z796⟩,⟨Z1191,(R u117 Z2736 117),(R Z4067 u103 103),Z1191⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1631 u31 31) u64 64),Z3524,(R u65 Z233 65)⟩,⟨Z595,Z2114,Z3875,Z595⟩,⟨Z819,Z2343,(R Z4006 u115 115),Z819⟩,⟨(R u18 Z1297 18),(R u61 Z2919 61),(R Z4091 u115 115),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 (R Z1729 u2 2) 34),Z3617,(R (R Z349 u87 87) u103 103)⟩,⟨(R u109 (R u79 Z660 79) 109),(R (R Z2217 u111 111) u123 123),(R Z3914 u120 120),(R u109 (R u79 Z660 79) 109)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2375,(R (R Z4030 u87 87) u120 120),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨Z1401,Z3003,Z4115,Z1401⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1828 98),Z3721,(R u65 Z450 65)⟩,⟨(R u79 Z751 79),Z2250,(R Z3934 u115 115),(R u79 Z751 79)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),Z4049,(R u82 Z1103 82)⟩,⟨Z1478,(R u63 (R u61 Z3128 61) 63),(R Z4145 u120 120),Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1496 u95 95) u125 125),(R u61 Z3185 61),Z4152⟩,⟨(R (R Z510 u66 66) u90 90),(R u117 (R u109 Z1886 109) 117),Z3760,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2256,Z3942,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),Z4054,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1536,Z3328,(R u65 Z128 65)⟩,⟨(R u79 Z550 79),(R u40 Z2025 40),Z3828,(R u79 Z550 79)⟩,⟨(R u79 Z807 79),(R u109 Z2311 109),Z3984,(R u79 Z807 79)⟩,⟨Z1236,(R (R u117 Z2751 117) u125 125),(R Z4075 u120 120),Z1236⟩⟩,⟨⟨Z275,(R (R Z1656 u95 95) u128 128),Z3560,Z275⟩,⟨(R u79 Z645 79),(R u98 Z2148 98),(R Z3900 u87 87),(R u79 Z645 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2358 109),Z4016,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2958,Z4100,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z405 u104 104),(R u98 Z1737 98),Z3637,(R Z405 u104 104)⟩,⟨Z695,(R (R Z2222 u111 111) u123 123),Z3921,Z695⟩,⟨(R (R (R Z965 u84 84) u87 87) u115 115),(R (R Z2483 u104 104) u111 111),Z4035,(R (R (R Z965 u84 84) u87 87) u115 115)⟩,⟨Z1426,Z3071,Z4122,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1503,Z3220,(R Z4162 u120 120)⟩,⟨Z521,(R u98 Z1936 98),Z3765,Z521⟩,⟨Z789,Z2261,Z3946,Z789⟩,⟨(R (R Z1153 u31 31) u55 55),Z2647,(R Z4059 u115 115),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1546,Z3339,Z172⟩,⟨(R u79 Z556 79),(R Z2089 u45 45),Z3849,(R u79 Z556 79)⟩,⟨(R u79 Z811 79),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3992,(R u79 Z811 79)⟩,⟨Z1274,(R u117 Z2788 117),(R Z4079 u103 103),Z1274⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),Z3577,Z300⟩,⟨(R u109 Z651 109),(R u98 Z2160 98),Z3904,(R u109 Z651 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2365 109),(R Z4021 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2963 u125 125),(R Z4105 u103 103),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R Z1745 u66 66) 98),Z3683,(R u65 Z434 65)⟩,⟨Z704,Z2229,Z3925,Z704⟩,⟨Z1037,(R (R Z2487 u104 104) u128 128),Z4039,Z1037⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z3096 u59 59) u64 64),(R Z4135 u115 115),(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1513,(R (R Z3225 u125 125) u128 128),Z4167⟩,⟨(R u79 Z539 79),(R (R Z1984 u47 47) u55 55),Z3784,(R u79 Z539 79)⟩,⟨Z793,Z2267,Z3950,Z793⟩,⟨Z1184,(R u119 (R u117 Z2727 117) 119),Z4064,Z1184⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1628 u31 31) u64 64),Z3488,(R u65 Z221 65)⟩,⟨Z565,(R u109 Z2103 109),Z3861,Z565⟩,⟨Z816,Z2329,Z3999,Z816⟩,⟨(R Z1285 u90 90),Z2912,Z4085,(R Z1285 u90 90)⟩⟩,⟨⟨(R Z322 u15 15),(R u98 (R u65 Z1692 65) 98),Z3614,(R Z322 u15 15)⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R Z2193 u47 47) u59 59),Z3909,(R u109 (R u79 Z657 79) 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2370,(R Z4026 u87 87),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2990,(R Z4111 u103 103),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1795 u103 103) u115 115),Z3704,(R u65 Z446 65)⟩,⟨Z719,Z2236,Z3929,Z719⟩,⟨(R u117 Z1069 117),(R u34 (R u18 Z2551 18) 34),(R Z4046 u120 120),(R u117 Z1069 117)⟩,⟨Z1447,(R (R Z3120 u123 123) u128 128),Z4140,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1529,Z3318,(R u65 Z116 65)⟩,⟨(R u79 Z545 79),(R u40 Z2017 40),Z3792,(R u79 Z545 79)⟩,⟨Z797,Z2273,(R Z3957 u120 120),Z797⟩,⟨Z1192,(R u119 (R u117 Z2738 117) 119),Z4068,Z1192⟩⟩,⟨⟨(R u65 Z237 65),Z1643,Z3536,(R u65 Z237 65)⟩,⟨Z607,(R u34 Z2122 34),Z3881,Z607⟩,⟨Z821,Z2344,(R Z4009 u120 120),Z821⟩,⟨(R u18 Z1303 18),Z2922,(R Z4092 u115 115),(R u18 Z1303 18)⟩⟩,⟨⟨Z353,(R u98 Z1730 98),Z3618,Z353⟩,⟨(R u109 Z663 109),(R Z2218 u111 111),Z3915,(R u109 Z663 109)⟩,⟨Z917,Z2381,(R Z4031 u87 87),Z917⟩,⟨Z1404,(R Z3013 u90 90),Z4117,Z1404⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1839 98),Z3722,(R u65 Z452 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2252,(R Z3936 u120 120),(R (R u79 Z771 79) u95 95)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),Z4050,(R u82 Z1107 82)⟩,⟨Z1479,(R u63 (R u61 Z3137 61) 63),(R Z4146 u120 120),Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1497 u95 95) u125 125),(R u61 Z3186 61),(R (R Z4154 u115 115) u120 120)⟩,⟨Z512,(R u109 Z1887 109),Z3762,Z512⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2257,(R Z3943 u87 87),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2616 u55 55) u59 59),Z4056,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1540,Z3333,(R u65 Z129 65)⟩,⟨(R u79 Z551 79),(R u40 Z2028 40),Z3829,(R u79 Z551 79)⟩,⟨(R u79 Z808 79),(R u109 Z2320 109),Z3986,(R u79 Z808 79)⟩,⟨Z1247,Z2753,Z4076,Z1247⟩⟩,⟨⟨Z287,(R (R Z1657 u95 95) u128 128),Z3561,Z287⟩,⟨(R u79 Z646 79),(R u98 Z2151 98),Z3901,(R u79 Z646 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2359 109),(R Z4018 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),Z4101,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1739 98),Z3639,(R u1 Z414 1)⟩,⟨Z701,Z2223,(R Z3922 u87 87),Z701⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R (R Z2484 u111 111) u128 128),Z4036,(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z1427,(R (R Z3092 u59 59) u64 64),Z4123,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1504,Z3222,(R Z4163 u120 120)⟩,⟨Z522,(R u98 Z1937 98),Z3769,Z522⟩,⟨Z790,Z2262,Z3947,Z790⟩,⟨(R (R Z1154 u31 31) u55 55),Z2652,(R Z4061 u120 120),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z185,(R Z1547 u90 90),Z3385,Z185⟩,⟨(R u79 Z557 79),(R u109 Z2091 109),Z3854,(R u79 Z557 79)⟩,⟨(R u79 Z812 79),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3994 u103 103),(R u79 Z812 79)⟩,⟨Z1277,(R u117 Z2789 117),(R Z4080 u103 103),Z1277⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),Z3578,Z310⟩,⟨(R u109 Z653 109),(R u98 Z2161 98),Z3905,(R u109 Z653 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2367,(R (R Z4022 u87 87) u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R Z4107 u103 103),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1746,Z3686,(R u65 Z437 65)⟩,⟨Z705,Z2230,Z3926,Z705⟩,⟨(R Z1048 u53 53),Z2488,Z4041,(R Z1048 u53 53)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3113,(R Z4137 u120 120),(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1515,(R (R Z3226 u125 125) u128 128),(R (R u65 Z34 65) u66 66)⟩,⟨Z541,(R u40 Z2013 40),Z3787,Z541⟩,⟨Z794,Z2268,Z3952,Z794⟩,⟨Z1187,(R u119 (R u117 Z2729 117) 119),Z4065,Z1187⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1629 u31 31) u64 64),Z3495,(R u65 Z231 65)⟩,⟨Z588,Z2106,Z3864,Z588⟩,⟨Z817,Z2341,Z4000,Z817⟩,⟨(R Z1286 u90 90),(R u61 Z2917 61),Z4086,(R Z1286 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 (R u65 Z1694 65) 98),Z3615,(R u79 Z328 79)⟩,⟨(R u79 Z658 79),(R (R Z2195 u47 47) u59 59),Z3911,(R u79 Z658 79)⟩,⟨(R u82 Z902 82),Z2371,(R Z4027 u87 87),(R u82 Z902 82)⟩,⟨Z1394,Z2992,(R Z4112 u103 103),Z1394⟩⟩,⟨⟨(R u65 Z447 65),Z1799,Z3716,(R u65 Z447 65)⟩,⟨Z721,Z2241,Z3931,Z721⟩,⟨(R Z1070 u87 87),(R u34 (R u18 Z2557 18) 34),Z4047,(R Z1070 u87 87)⟩,⟨(R u61 Z1454 61),(R (R Z3122 u123 123) u128 128),(R Z4141 u115 115),(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1530,Z3321,(R u65 Z125 65)⟩,⟨Z546,(R u40 Z2019 40),Z3813,Z546⟩,⟨(R u79 Z804 79),Z2275,Z3958,(R u79 Z804 79)⟩,⟨Z1202,(R u119 (R u117 Z2739 117) 119),Z4070,Z1202⟩⟩,⟨⟨(R u65 Z239 65),Z1649,Z3539,(R u65 Z239 65)⟩,⟨Z612,(R u34 Z2125 34),Z3895,Z612⟩,⟨Z822,Z2345,(R Z4010 u120 120),Z822⟩,⟨Z1341,Z2932,(R Z4095 u120 120),Z1341⟩⟩,⟨⟨(R Z401 u104 104),(R u98 Z1732 98),Z3619,(R Z401 u104 104)⟩,⟨(R u109 Z664 109),(R (R Z2219 u111 111) u123 123),Z3916,(R u109 Z664 109)⟩,⟨Z922,Z2435,(R Z4032 u87 87),Z922⟩,⟨Z1406,(R Z3015 u90 90),(R Z4118 u115 115),Z1406⟩⟩,⟨⟨Z460,(R u98 Z1840 98),Z3724,Z460⟩,⟨(R (R u79 Z772 79) u111 111),Z2253,Z3937,(R (R u79 Z772 79) u111 111)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),Z4051,(R u82 Z1109 82)⟩,⟨Z1481,Z3177,Z4148,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1499 u95 95) u125 125),(R u61 Z3187 61),(R Z4155 u115 115)⟩,⟨Z515,(R u117 (R u109 Z1898 109) 117),Z3763,Z515⟩,⟨Z777,Z2258,Z3944,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2619 u55 55) u59 59),Z4057,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1541,Z3335,(R u65 Z130 65)⟩,⟨Z554,(R u40 Z2031 40),Z3830,Z554⟩,⟨(R u79 Z809 79),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3988,(R u79 Z809 79)⟩,⟨Z1260,(R Z2778 u53 53),Z4077,Z1260⟩⟩,⟨⟨Z289,Z1659,Z3572,Z289⟩,⟨(R u79 Z647 79),(R u98 Z2154 98),Z3902,(R u79 Z647 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2361 109),(R Z4019 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1369,(R (R Z2960 u123 123) u125 125),Z4102,Z1369⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1740 98),Z3641,(R u1 Z420 1)⟩,⟨Z702,Z2224,Z3923,Z702⟩,⟨Z1023,(R (R (R Z2485 u104 104) u111 111) u128 128),Z4037,Z1023⟩,⟨Z1430,(R (R Z3093 u59 59) u64 64),Z4133,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1510,Z3223,(R Z4164 u120 120)⟩,⟨Z528,(R u98 Z1948 98),Z3773,Z528⟩,⟨Z791,Z2265,Z3948,Z791⟩,⟨(R (R Z1155 u31 31) u55 55),Z2654,Z4062,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1551 u90 90),Z3439,(R (R Z191 u66 66) u84 84)⟩,⟨Z558,(R u109 Z2096 109),Z3858,Z558⟩,⟨(R u79 Z813 79),(R (R u109 Z2327 109) u125 125),Z3995,(R u79 Z813 79)⟩,⟨Z1280,(R Z2805 u120 120),Z4081,Z1280⟩⟩,⟨⟨Z316,(R u34 (R u1 Z1669 1) 34),Z3579,Z316⟩,⟨(R u109 Z654 109),Z2170,(R Z3906 u103 103),(R u109 Z654 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2368,(R Z4023 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1391 u123 123),Z2965,(R (R Z4108 u103 103) u115 115),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1763,Z3688,(R u65 Z440 65)⟩,⟨Z706,Z2231,Z3927,Z706⟩,⟨Z1057,(R Z2513 u53 53),Z4043,Z1057⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z3118 u123 123) u128 128),Z4138,(R (R Z1444 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1516,(R (R Z3227 u125 125) u128 128),(R u1 Z99 1)⟩,⟨(R u79 Z543 79),(R u40 Z2014 40),Z3789,(R u79 Z543 79)⟩,⟨Z795,Z2269,Z3954,Z795⟩,⟨Z1190,(R u119 (R u117 Z2730 117) 119),Z4066,Z1190⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1630 u31 31) u64 64),Z3496,(R u65 Z232 65)⟩,⟨Z594,(R u109 Z2109 109),Z3866,Z594⟩,⟨Z818,Z2342,Z4004,Z818⟩,⟨(R u18 Z1290 18),(R u61 Z2918 61),Z4090,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R u65 Z1695 65) 98),Z3616,(R u79 Z331 79)⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z2196 u47 47) u59 59),(R Z3912 u115 115),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z912 82),Z2374,(R (R Z4028 u87 87) u115 115),(R u82 Z912 82)⟩,⟨Z1400,Z2994,(R Z4113 u103 103),Z1400⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1827 98),Z3719,(R u65 Z449 65)⟩,⟨Z723,Z2242,Z3933,Z723⟩,⟨Z1076,(R u34 (R u18 Z2560 18) 34),Z4048,Z1076⟩,⟨(R u61 Z1465 61),(R u63 (R u61 Z3125 61) 63),(R Z4142 u115 115),(R u61 Z1465 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1534,Z3325,(R u65 Z126 65)⟩,⟨Z547,(R u40 Z2020 40),Z3823,Z547⟩,⟨(R u79 Z805 79),(R u109 Z2307 109),Z3960,(R u79 Z805 79)⟩,⟨Z1222,(R u119 (R u117 Z2742 117) 119),Z4072,Z1222⟩⟩,⟨⟨Z249,(R (R Z1654 u95 95) u128 128),Z3540,Z249⟩,⟨Z613,(R u34 Z2137 34),Z3896,Z613⟩,⟨Z823,(R u109 Z2356 109),Z4012,Z823⟩,⟨(R (R Z1363 u31 31) u59 59),Z2946,(R Z4096 u120 120),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z403 u104 104),(R u98 Z1735 98),Z3620,(R Z403 u104 104)⟩,⟨Z671,(R Z2220 u123 123),Z3917,Z671⟩,⟨Z934,(R (R Z2458 u47 47) u64 64),(R Z4033 u87 87),Z934⟩,⟨Z1407,(R Z3016 u90 90),(R Z4120 u120 120),Z1407⟩⟩,⟨⟨Z471,(R u98 Z1841 98),Z3756,Z471⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2254,Z3938,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),Z4052,(R u82 Z1113 82)⟩,⟨Z1490,(R u61 Z3183 61),Z4150,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
