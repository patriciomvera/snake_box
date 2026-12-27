import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 155655) (lf 118211393167559) (lf 13872528070709319761976) (lf 155655)) (node (lf 7674638256168252833928) (lf 113813011087502) (lf 3473723) (lf 7674638256168252833928)) (node (lf 12081004712) (lf 16980336797) (lf 3539325) (lf 12081004712)) (node (lf 133602810945683) (lf 62129722712141) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 13355901063) (lf 7047094345) (lf 1056863) (lf 13355901063)) (node (lf 5838659603) (lf 63228026216531) (lf 3490127) (lf 5838659603)) (node (lf 12416524425) (lf 15705358563) (lf 1277980) (lf 12416524425)) (node (lf 170428060712982) (lf 1135037413930401964) (lf 170428060712982) (lf 170428060712982))) (node (node (lf 10403045515) (lf 129207314784459) (lf 3482023) (lf 10403045515)) (node (lf 6107144219) (lf 1744981) (lf 3309923) (lf 6107144219)) (node (lf 15906218155) (lf 66528037642343) (lf 1785946) (lf 15906218155)) (node (lf 172627352502314) (lf 1990771) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 5301723143) (lf 14027432077) (lf 3326245) (lf 5301723143)) (node (lf 1812127759) (lf 66526426882133) (lf 3359091) (lf 1812127759)) (node (lf 7583703081) (lf 1117020816129196200) (lf 136355146301546) (lf 7583703081)) (node (lf 4094042145) (lf 13724936101522781667380) (lf 4094042145) (lf 4094042145)))) (node (node (node (lf 1204363) (lf 118210990497927) (lf 16712106168) (lf 1204363)) (node (lf 10403111059) (lf 12396716465226405969936) (lf 3375425) (lf 10403111059)) (node (lf 1324114368224616454) (lf 138552693850268) (lf 3441023) (lf 1324114368224616454)) (node (lf 7852236853) (lf 68727060930605) (lf 7852236853) (lf 7852236853))) (node (node (lf 110511187435657) (lf 15638077641) (lf 1056893) (lf 110511187435657)) (node (lf 118207768879251) (lf 12470512453668838203410) (lf 3342675) (lf 118207768879251)) (node (lf 7181017131) (lf 1612345848116297798) (lf 138548935098396) (lf 7181017131)) (node (lf 466985) (lf 13577380161132188991568) (lf 466985) (lf 466985))) (node (node (lf 13624369291) (lf 120410416439435) (lf 3244303) (lf 13624369291)) (node (lf 6107127819) (lf 1745107) (lf 3424615) (lf 6107127819)) (node (lf 15906218125) (lf 66528037642313) (lf 136354072559706) (lf 15906218125)) (node (lf 1548349) (lf 1666395641519685682) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 43435743043599) (lf 3162411) (lf 9731956871)) (node (lf 1288081172219478030) (lf 12691900403601361141784) (lf 3178869) (lf 1288081172219478030)) (node (lf 16174686381) (lf 1630362445917470794) (lf 138555109113976) (lf 16174686381)) (node (lf 1441222253529661472) (lf 136905641320629) (lf 1441222253529661472) (lf 1441222253529661472)))) (node (node (node (lf 2617368583) (lf 127007486173319) (lf 68727329366077) (lf 2617368583)) (node (lf 14161240211) (lf 114912858284177) (lf 3547567) (lf 14161240211)) (node (lf 3288670247) (lf 6376054863) (lf 1179664) (lf 3288670247)) (node (lf 12685090997) (lf 132507057873069) (lf 12685090997) (lf 12685090997))) (node (node (lf 1812062219) (lf 50033081294923) (lf 3162371) (lf 1812062219)) (node (lf 1253401) (lf 133605361361107) (lf 3342681) (lf 1253401)) (node (lf 15771984011) (lf 128108608643271) (lf 128656685744206) (lf 15771984011)) (node (lf 8120639529) (lf 132507057856689) (lf 8120639529) (lf 8120639529))) (node (node (lf 112709673787531) (lf 1053962173263995018) (lf 3473695) (lf 112709673787531)) (node (lf 85772310036618) (lf 1761367) (lf 3342697) (lf 85772310036618)) (node (lf 1400999) (lf 132506789404873) (lf 1966192) (lf 1400999)) (node (lf 1024061) (lf 134156727763122) (lf 1024061) (lf 1024061))) (node (node (lf 13892706439) (lf 12322848423038629232654) (lf 3359031) (lf 13892706439)) (node (lf 270361) (lf 1558297154224209946) (lf 3375481) (lf 270361)) (node (lf 132503030833297) (lf 130307900137643) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745097) (lf 139104933028021) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355786375) (lf 1035945575462789254) (lf 1711438235534458940) (lf 13355786375)) (node (lf 117108525703317) (lf 1080978823360118984) (lf 3342667) (lf 117108525703317)) (node (lf 12416524455) (lf 63229100089443) (lf 1245208) (lf 12416524455)) (node (lf 3825623063) (lf 139104396091597) (lf 3825623063) (lf 3825623063))) (node (node (lf 5033385995) (lf 12175328519691929477130) (lf 3293443) (lf 5033385995)) (node (lf 828750302635262088) (lf 133605092909203) (lf 3539291) (lf 828750302635262088)) (node (lf 4094009387) (lf 127558852821158) (lf 138552290541646) (lf 4094009387)) (node (lf 4094058539) (lf 132506990739632) (lf 4094058539) (lf 4094058539))) (node (node (lf 1171471) (lf 1679563) (lf 3195173) (lf 1171471)) (node (lf 6936696433977169445004) (lf 14430126278) (lf 3342701) (lf 6936696433977169445004)) (node (lf 1450033) (lf 136905372803273) (lf 128658296356966) (lf 1450033)) (node (lf 139100905906333) (lf 66528306159701) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674566190327676371080) (lf 114363102478534) (lf 3506487) (lf 7674566190327676371080)) (node (lf 160532187676712) (lf 16980336853) (lf 3219847) (lf 160532187676712)) (node (lf 7717953587) (lf 129758144315562) (lf 7717953587) (lf 7717953587)) (node (lf 56630151028807) (lf 1135043461982617780) (lf 56630151028807) (lf 56630151028807))))) (node (node (node (node (lf 141838208024582) (lf 127007486189767) (lf 136905641238713) (lf 141838208024582)) (node (lf 5570224147) (lf 1712209) (lf 3506491) (lf 5570224147)) (node (lf 1368103) (lf 16980287645) (lf 3359103) (lf 1368103)) (node (lf 12081062034) (lf 62129722712109) (lf 12081062034) (lf 12081062034))) (node (node (lf 13356032135) (lf 14027399367) (lf 25636634718) (lf 13356032135)) (node (lf 188423) (lf 50033618214931) (lf 3211601) (lf 188423)) (node (lf 15637881001) (lf 16242229475) (lf 126454307012636) (lf 15637881001)) (node (lf 170427658059798) (lf 1135039063399170220) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 11476787339) (lf 120410282221707) (lf 3514795) (lf 11476787339)) (node (lf 221203) (lf 5973385299) (lf 3342691) (lf 221203)) (node (lf 12685025453) (lf 62129454243913) (lf 126458467762266) (lf 12685025453)) (node (lf 172627352502298) (lf 63228563054643) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 9961593089371192508422) (lf 1941709) (lf 3162407) (lf 9961593089371192508422)) (node (lf 1288081172622163990) (lf 66526426882121) (lf 3391859) (lf 1288081172622163990)) (node (lf 7583703057) (lf 1117024664621220008) (lf 138554169589866) (lf 7583703057)) (node (lf 3825606689) (lf 13724936103172250435636) (lf 3825606689) (lf 3825606689)))) (node (node (node (lf 9799024774) (lf 127007083520135) (lf 16712007864) (lf 9799024774)) (node (lf 12013723795) (lf 132505178595533) (lf 3408193) (lf 12013723795)) (node (lf 15503532199) (lf 6376087639) (lf 3473791) (lf 15503532199)) (node (lf 12416622771) (lf 13429788193594314162220) (lf 12416622771) (lf 12416622771))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 8658034801) (lf 900812294115631238)) (node (lf 118207768879239) (lf 120410953392339) (lf 3424599) (lf 118207768879239)) (node (lf 7181000715) (lf 1612345848116297766) (lf 119860592590926) (lf 7181000715)) (node (lf 466969) (lf 13577380161132188991536) (lf 466969) (lf 466969))) (node (node (lf 13624500363) (lf 129206509461643) (lf 3359007) (lf 13624500363)) (node (lf 745499) (lf 16443416787) (lf 3457383) (lf 745499)) (node (lf 1450155) (lf 66528037642281) (lf 138553095848026) (lf 1450155)) (node (lf 499765) (lf 1666395090623021106) (lf 499765) (lf 499765))) (node (node (lf 113809185431687) (lf 12322848423588720623686) (lf 3244331) (lf 113809185431687)) (node (lf 1318945) (lf 1794139) (lf 3277173) (lf 1318945)) (node (lf 11879653521) (lf 1630362445917470762) (lf 11879653521) (lf 11879653521)) (node (lf 1441222253261226016) (lf 139104664576213) (lf 1441222253261226016) (lf 1441222253261226016)))) (node (node (node (lf 4764852231) (lf 127008023044231) (lf 1711438235534524524) (lf 4764852231)) (node (lf 14161436819) (lf 132505178595473) (lf 3195205) (lf 14161436819)) (node (lf 3825541159) (lf 778327) (lf 138548129792016) (lf 3825541159)) (node (lf 12416622741) (lf 139104127639757) (lf 12416622741) (lf 12416622741))) (node (node (lf 2885804043) (lf 58829979639883) (lf 3187075) (lf 2885804043)) (node (lf 720660063086346376) (lf 133604958691475) (lf 3359067) (lf 720660063086346376)) (node (lf 128654404575370) (lf 128108608413863) (lf 131955220676686) (lf 128654404575370)) (node (lf 136901614280857) (lf 132507057660081) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 95118293082253) (lf 5436448843) (lf 3490079) (lf 95118293082253)) (node (lf 119857170497674) (lf 12617996333166656798742) (lf 3359083) (lf 119857170497674)) (node (lf 1400975) (lf 132506789404841) (lf 1982578) (lf 1400975)) (node (lf 8389107757) (lf 133605831098546) (lf 8389107757) (lf 8389107757))) (node (node (lf 1187857) (lf 114912858300615) (lf 3408183) (lf 1187857)) (node (lf 270353) (lf 12765570287405265141786) (lf 3424633) (lf 270353)) (node (lf 132503030800529) (lf 129758144512202) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745101) (lf 136905641074869) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 1646665) (lf 16980549869) (lf 10134610055)) (node (lf 1237015) (lf 941365585509941392) (lf 3408207) (lf 1237015)) (node (lf 15637749927) (lf 194620672491619) (lf 136349643374616) (lf 15637749927)) (node (lf 3422871575) (lf 139104396091565) (lf 3422871575) (lf 3422871575))) (node (node (lf 5033517067) (lf 120410416455883) (lf 3326211) (lf 5033517067)) (node (lf 1269787) (lf 133605361344659) (lf 3318163) (lf 1269787)) (node (lf 4094042157) (lf 127558852591782) (lf 119861129461846) (lf 4094042157)) (node (lf 4094058523) (lf 132506990543024) (lf 4094058523) (lf 4094058523))) (node (node (lf 1140973579) (lf 15906480331) (lf 3227941) (lf 1140973579)) (node (lf 2214813719) (lf 14430126230) (lf 3285391) (lf 2214813719)) (node (lf 3288702993) (lf 136905372803241) (lf 131956831289446) (lf 3288702993)) (node (lf 103915929829532) (lf 66528306159669) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 7674638247921714299016) (lf 936862535504150670) (lf 3522871) (lf 7674638247921714299016)) (node (lf 1417385) (lf 14698586269) (lf 3375485) (lf 1417385)) (node (lf 417811) (lf 129207784521898) (lf 417811) (lf 417811)) (node (lf 56630687899719) (lf 2039929) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1138823) (lf 113812943986823) (lf 16712106216) (lf 1138823)) (node (lf 5570256915) (lf 62127843434573) (lf 3522875) (lf 5570256915)) (node (lf 6912548903) (lf 16980222109) (lf 3383707) (lf 6912548903)) (node (lf 7852171315) (lf 68726792478765) (lf 7852171315) (lf 7852171315))) (node (node (lf 84122371432583) (lf 15638012103) (lf 8658067577) (lf 84122371432583)) (node (lf 5838659591) (lf 63227757748243) (lf 3342673) (lf 5838659591)) (node (lf 15637749897) (lf 16242262243) (lf 128653330300956) (lf 15637749897)) (node (lf 1515577) (lf 1974385) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 129206375243915) (lf 3547567) (lf 13624270987)) (node (lf 6107127827) (lf 7852433491) (lf 3359079) (lf 6107127827)) (node (lf 15906250925) (lf 62129454243881) (lf 128657491050586) (lf 15906250925)) (node (lf 172627352436762) (lf 1666395641519816786) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 9731956875) (lf 15906480269) (lf 3211559) (lf 9731956875)) (node (lf 1288081172622163982) (lf 66526426882073) (lf 3424627) (lf 1288081172622163982)) (node (lf 11216124826914660876304) (lf 1925227) (lf 138554572243056) (lf 11216124826914660876304)) (node (lf 1441222253529727024) (lf 139104933028083) (lf 1441222253529727024) (lf 1441222253529727024)))) (node (node (node (lf 1105927) (lf 127008023109831) (lf 136905574121656) (lf 1105927)) (node (lf 14161207443) (lf 114912858316945) (lf 3440961) (lf 14161207443)) (node (lf 15503515783) (lf 6376087631) (lf 3506559) (lf 15503515783)) (node (lf 12685058227) (lf 139104396091627) (lf 12685058227) (lf 12685058227))) (node (node (lf 900812294652502150) (lf 1044949476249747592) (lf 1056889) (lf 900812294652502150)) (node (lf 83573018345606) (lf 133605092925651) (lf 3490135) (lf 83573018345606)) (node (lf 1342130966025822218) (lf 1612345848116068390) (lf 1687630) (lf 1342130966025822218)) (node (lf 991289) (lf 13577380161131920359472) (lf 991289) (lf 991289))) (node (node (lf 7453250302387237781643) (lf 129207314768011) (lf 3408159) (lf 7453250302387237781643)) (node (lf 120407060603027) (lf 2007253) (lf 3506535) (lf 120407060603027)) (node (lf 11879669903) (lf 13282196226605859799080) (lf 1884262) (lf 11879669903)) (node (lf 499757) (lf 134156727894226) (lf 499757) (lf 499757))) (node (node (lf 13892722831) (lf 12322848423588720623630) (lf 3309867) (lf 13892722831)) (node (lf 270365) (lf 1558297154224275530) (lf 3342709) (lf 270365)) (node (lf 16174686377) (lf 1630361895557480490) (lf 16174686377) (lf 16174686377)) (node (lf 178126521466952) (lf 139104664576181) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 2617434119) (lf 963883583378350214) (lf 14020102025498824900668) (lf 2617434119)) (node (lf 86321931657363) (lf 132505178579089) (lf 3293509) (lf 86321931657363)) (node (lf 3825606697) (lf 778319) (lf 85772107743256) (lf 3825606697)) (node (lf 16443187381) (lf 139104127639725) (lf 16443187381) (lf 16443187381))) (node (node (lf 5033287691) (lf 58829174300683) (lf 3195139) (lf 5033287691)) (node (lf 828750302635278484) (lf 133605361377491) (lf 3391835) (lf 828750302635278484)) (node (lf 1417261) (lf 127008828350631) (lf 133054732320846) (lf 1417261)) (node (lf 136901614182553) (lf 132506789224625) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 112710479126669) (lf 7315497035) (lf 3522847) (lf 112710479126669)) (node (lf 1286173) (lf 12617996332616565440534) (lf 3391851) (lf 1286173)) (node (lf 1368207) (lf 136904835915977) (lf 2031736) (lf 1368207)) (node (lf 8389107741) (lf 2007157) (lf 8389107741) (lf 8389107741))) (node (node (lf 97316511015053) (lf 114912858300559) (lf 3424567) (lf 97316511015053)) (node (lf 88521223381137) (lf 14698569931) (lf 3449251) (lf 88521223381137)) (node (lf 1466419) (lf 129758144512170) (lf 1466419) (lf 1466419)) (node (lf 14228750536) (lf 1117027414004367540) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355835527) (lf 5973286983) (lf 16980484285) (lf 13355835527)) (node (lf 204823) (lf 1728595) (lf 3440975) (lf 204823)) (node (lf 12416589993) (lf 194621209395299) (lf 138548666662936) (lf 12416589993)) (node (lf 170428060811302) (lf 132507057627309) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 11476770955) (lf 129206509478091) (lf 3350935) (lf 11476770955)) (node (lf 237595) (lf 981902380739747986) (lf 3514795) (lf 237595)) (node (lf 11879686315) (lf 127008761233574) (lf 1753174) (lf 11879686315)) (node (lf 4093992987) (lf 132506722107568) (lf 4093992987) (lf 4093992987))) (node (node (lf 5301739535) (lf 1712333) (lf 3260709) (lf 5301739535)) (node (lf 2214813711) (lf 118211594469526) (lf 3375473) (lf 2214813711)) (node (lf 7583703085) (lf 132506789159081) (lf 138553901154406) (lf 7583703085)) (node (lf 4094107697) (lf 68727597867093) (lf 4094107697) (lf 4094107697))) (node (node (lf 7674638256168252850316) (lf 114363102478478) (lf 3359035) (lf 7674638256168252850316)) (node (lf 1482921) (lf 16980336845) (lf 3391869) (lf 1482921)) (node (lf 942131) (lf 1941613) (lf 942131) (lf 942131)) (node (lf 56630687948871) (lf 13872528070710125199448) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204359) (lf 127008023060679) (lf 136905574121656) (lf 1204359)) (node (lf 5570453523) (lf 62127843434569) (lf 3350935) (lf 5570453523)) (node (lf 6912532487) (lf 119860996178076) (lf 3408255) (lf 6912532487)) (node (lf 7852204085) (lf 68727060930637) (lf 7852204085) (lf 7852204085))) (node (node (lf 92919001391241) (lf 13490512009) (lf 8658067569) (lf 92919001391241)) (node (lf 712727) (lf 12470404365078758055954) (lf 3162451) (lf 712727)) (node (lf 1400875) (lf 1892455) (lf 136349911810076) (lf 1400875)) (node (lf 466997) (lf 62129722695729) (lf 466997) (lf 466997))) (node (node (lf 11476885643) (lf 129207314800843) (lf 3383707) (lf 11476885643)) (node (lf 221195) (lf 7852466261) (lf 3408231) (lf 221195)) (node (lf 15906349229) (lf 66527500754985) (lf 131956025983066) (lf 15906349229)) (node (lf 172626681348122) (lf 1666395641519816754) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 113809185431691) (lf 1695823) (lf 3309863) (lf 113809185431691)) (node (lf 1288081172622131214) (lf 12691760790363645214744) (lf 3506547) (lf 1288081172622131214)) (node (lf 11879686289) (lf 58830516477995) (lf 138554706460786) (lf 11879686289)) (node (lf 1441222253529727008) (lf 136905641320661) (lf 1441222253529727008) (lf 1441222253529727008)))) (node (node (node (lf 1543626759) (lf 118211393151111) (lf 2072701) (lf 1543626759)) (node (lf 12013756563) (lf 132505178595529) (lf 3522881) (lf 12013756563)) (node (lf 126455112851590) (lf 778331) (lf 3539327) (lf 126455112851590)) (node (lf 16443154611) (lf 132507057873101) (lf 16443154611) (lf 16443154611))) (node (node (lf 1138699) (lf 1663051) (lf 1056881) (lf 1138699)) (node (lf 117657878806662) (lf 118211795902611) (lf 3211609) (lf 117657878806662)) (node (lf 15772000427) (lf 1612345298024710182) (lf 126457662455886) (lf 15772000427)) (node (lf 8120639541) (lf 132507057856721) (lf 8120639541) (lf 8120639541))) (node (node (lf 86321394720907) (lf 981897982156300426) (lf 3440927) (lf 86321394720907)) (node (lf 120407060603019) (lf 1745045) (lf 3539303) (lf 120407060603019)) (node (lf 1450151) (lf 136905372803303) (lf 1917034) (lf 1450151)) (node (lf 499741) (lf 134156727894194) (lf 499741) (lf 499741))) (node (node (lf 13892706443) (lf 12322848423588720590862) (lf 3211569) (lf 13892706443)) (node (lf 2214797329) (lf 1558297154224275482) (lf 3252619) (lf 2214797329)) (node (lf 16174686353) (lf 130307900334283) (lf 16174686353) (lf 16174686353)) (node (lf 1679561) (lf 139104933028053) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4765048839) (lf 1035941177416278150) (lf 1711438235534524476) (lf 4765048839)) (node (lf 99516339658901) (lf 132505178546321) (lf 3244363) (lf 99516339658901)) (node (lf 7046832169) (lf 1859683) (lf 117657945423896) (lf 7046832169)) (node (lf 3825623079) (lf 130307900154029) (lf 3825623079) (lf 3825623079))) (node (node (lf 2885902347) (lf 58829979607051) (lf 3227907) (lf 2885902347)) (node (lf 828750302635278472) (lf 120410953375891) (lf 3490139) (lf 828750302635278472)) (node (lf 3288703019) (lf 127558852821190) (lf 136353267253326) (lf 3288703019)) (node (lf 101716906541208) (lf 132506990739664) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 918828892453707914) (lf 14027432139) (lf 3178789) (lf 918828892453707914)) (node (lf 10537312397) (lf 118211661586583) (lf 3457387) (lf 10537312397)) (node (lf 96768433111182) (lf 136904835915945) (lf 2064508) (lf 96768433111182)) (node (lf 139100905971869) (lf 68727597867123) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 6493974569610265067656) (lf 113813078204559) (lf 3473719) (lf 6493974569610265067656)) (node (lf 10805805200) (lf 120410617757850) (lf 3187075) (lf 10805805200)) (node (lf 434227) (lf 1062978719843958954) (lf 434227) (lf 434227)) (node (lf 1630279) (lf 1135041812513849524) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208417415) (lf 7047028807) (lf 139104597409980) (lf 11208417415)) (node (lf 188435) (lf 50033618231379) (lf 3457359) (lf 188435)) (node (lf 15637815465) (lf 133606435250403) (lf 113260167282716) (lf 15637815465)) (node (lf 170428060811286) (lf 1080994218401956012) (lf 170428060811286) (lf 170428060811286))) (node (node (lf 13624254603) (lf 113813212455051) (lf 3449251) (lf 13624254603)) (node (lf 6107144219) (lf 1089990970819895442) (lf 3260771) (lf 6107144219)) (node (lf 12684992683) (lf 1908841) (lf 128657222615126) (lf 12684992683)) (node (lf 1414163271698956314) (lf 1085497268139327664) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 5301723147) (lf 15906513101) (lf 3309861) (lf 5301723147)) (node (lf 2214780943) (lf 14430027926) (lf 3482023) (lf 2214780943)) (node (lf 3288670225) (lf 1080992019110232232) (lf 131957099724906) (lf 3288670225)) (node (lf 4094107681) (lf 68727597867061) (lf 4094107681) (lf 4094107681))) (node (node (lf 7674638256168252850312) (lf 114363102445710) (lf 3391803) (lf 7674638256168252850312)) (node (lf 1482925) (lf 14698520733) (lf 3416479) (lf 1482925)) (node (lf 7717937171) (lf 68727060930667) (lf 7717937171) (lf 7717937171)) (node (lf 47834057990151) (lf 13872528070710125199416) (lf 47834057990151) (lf 47834057990151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ae140822304f9 0x112a262c5050989 0x1552225c4890a0a 0x12222b6c54d0682) (w 0x32c071456f8a0a 0x15ce146827c8ae3 0x1114247457580da 0x123427a84f2891f)) (q (w 0x13ce18f8336891b 0x108a2bbc0cb0a85 0x140a2bcc4470a06 0x141423e457b8a0a) (w 0x125425d845e88fb 0x132a2bec1ed01f2 0x1606197857f8882 0x15ee211857b09e1))) (q (q (w 0x7d22c1c01b04fd 0x1152146c28d0522 0x14342114585888a 0x108c222850e8b0f) (w 0x2ac16f445588aa 0x162e06580e48b13 0x14422c6c30f0a81 0x6b40ce458f81e6)) (q (w 0x164e0e881e48b23 0x60a2cac22305bd 0x50420f418b8316 0x11f42444597827e) (w 0x166e1c683b68b33 0x10122cec38d06e5 0x111c27d459f86b2 0x127e26f849e888f)))) (q (q (q (w 0x11d2250c4bd0941 0x13fc245443f887e 0x1414259447589fa 0x120e22184828917) (w 0x12da23fc4ff08fd 0x10a42ab44838906 0x168618085568967 0x108a2d1c20d04f1)) (q (w 0x141423845098a12 0x12aa2d2c48908e3 0xb4c22784ab89ea 0x113e21f844e8b4f) (w 0x13f22d4c2fd03e9 0x110c22945ab89fe 0x114e0d685548887 0x10f607c843d08c1))) (q (q (w 0xf3a230c3e50811 0x13fc25a45ad87ca 0x16c6100827e8b5f 0x11422d9c3e50809) (w 0x10ac2aa45b5893e 0x16e621685548b6f 0x14a22ddc1a50811 0x140a2dec1d1039e)) (q (w 0x140e21181e90ade 0x14f22b7c3410659 0xc642a745bf8626 0x15022e1c5530b83) (w 0xdda05fc521017e 0xdde11e812f072e 0xd82157c2af05b5 0xe5e1dd83b90452))))) (q (q (q (q (w 0x39a286c4bd0a19 0x16dc2a845c588aa 0xa3c1a8822c8b6f 0x4fc0a383788b8f) (w 0x134e28284d28b93 0x942272c4f509c9 0x172e13f828104ae 0xf601e804300ed)) (q (w 0x79a282c50509c1 0x134c27d447588ea 0x13fc23944d386d2 0x111c27045cd89c6) (w 0x115c27b8430888f 0x138a270c0f90006 0x6b42b044e389fe 0x10cc21880028ac3))) (q (q (w 0x9f411182188863 0x6b428d44338502 0xa3c0fa451b8356 0x111622284848b9f) (w 0x11da242c47d09f5 0x91c14044418882 0xeec114829a88ef 0x1141bd45d18772)) (q (w 0xe341ba45d38086 0x175e18a852c8bab 0x16a22ecc58d048e 0x13dc22b45a985f2) (w 0x135a253c0f9094e 0x110426544d789be 0x132e0be81c28883 0x9fa26ac4ff09a9)))) (q (q (q (w 0xc641b644df851e 0x177622281c08bb7 0x14e22efc351076d 0x91c17b45e187ae) (w 0x17961bf84188bc7 0xbda2f3c2c903e9 0x13d426445e9856a 0x13d610682808993)) (q (w 0xb6a2f5c04104f9 0x47c1b045ed8112 0xfda2f7c3b70776 0x17c6202840b032a) (w 0x1014204812306bd 0x108426984188be7 0x5dc0bd84e089a7 0x17de15a82da8beb))) (q (q (w 0xac42fcc2cd0799 0x17f612382788bf7 0x17fe20281230811 0xc8a300c25905ed) (w 0x13fc2264335866a 0x18162d785068c07 0xf32303c42305da 0x98c1d04609863e)) (q (w 0x64113802c8c17 0xef2016c1210033 0x180c25a4227869e 0x142e2858422896b) (w 0x180e25b84bd0b0d 0xaa024c0490bd5 0xe4c1b9402b8242 0x67a1c9c23d0243)))))) (q (q (q (q (q (w 0x169c07145eb889e 0x13c02645a7814e 0x108c28684ac8c1b 0x11542b8450d85a6) (w 0x184628384228c1f 0x108c27e84ff0a0d 0x1052209c41309fb 0x115407144ff89f6)) (q (w 0xebe1d7840488ab 0x141e194833f0809 0x1432256c4bd0959 0x1114287450d814e) (w 0x185621181c70c27 0x7540e184850831 0x11ee248847a8c2f 0x1246211819f0a1e))) (q (q (w 0x186616c802105b5 0x186e13e801d04f1 0x187630c821705b1 0x187e13c861b0431) (w 0xca2310c0a701c5 0x46420546238682 0xaf208cc3570672 0x8c10a46258592)) (q (w 0x18a619b86278672 0x1012108c2110679 0x7dc16e462b869e 0x18b611e861e85bb) (w 0xca2317c3d50be5 0x32c1784631862e 0x125624a81ec8c67 0xf341e9818f07f1)))) (q (q (q (w 0x15ee2bd840087f3 0x79a31ac2950775 0x12f425b45bb8b76 0x12f63098422896f) (w 0x70a309c0a7033d 0x12c12744bd897a 0xbba31bc37506e6 0x9aa302c4230c0a)) (q (w 0x83416c463983fa 0x18f61a783b68c77 0xaba31fc05d01c9 0x80c2e342af8152) (w 0x15c618785708b8f 0xa21cc4390005 0x10d4001443b8876 0xe21b8002886b))) (q (q (w 0x3e221bc45701f1 0x116c07c445788b2 0x116e22e80f888b3 0x7b207cc45f01f1) (w 0x143c21141ed8926 0x117627b84628847 0x10d222fc4f708d1 0x13e422b443589f2)) (q (w 0x7b627c81ec88af 0x1162001c4ef0005 0x136c25f445989de 0x116e26d845a88c7) (w 0x125221cc4bb0871 0x121c21d44698976 0x121e21485928877 0x1432249c3130c41))))) (q (q (q (q (w 0x9641b944958626 0xb8c17084688977 0x12fe12c85e688d3 0x79a26dc2330c71) (w 0x24c1e744ef839e 0x98c1dd44f7857a 0x14361cc85ee89f3 0x70a287c5790911)) (q (w 0x2f40e1459383a2 0x8ec30f4621839e 0x17e616485f88c73 0x19061e782cb07a5) (w 0x9fc13c804504a1 0xef40a283a08c87 0xf9c3154645876e 0x1926156863a8c8f))) (q (q (w 0x12a2287c50f03d5 0xa741e8464b8876 0x712327c1750c9b 0x12dc2664485890a) (w 0x8cc0fe832905da 0x1410c827e899b 0x187c1288651808a 0x19560a083a28ca7)) (q (w 0x15f232bc38d0c6d 0xb6a1c4c389070e 0xf542044659853a 0x12ee25d86368cb7) (w 0x7d2303c2330c0d 0xafa32ec303060a 0x197e16f82d9011a 0xd4419b4661840e)))) (q (q (q (w 0x19860f886608cc7 0xb7a332c207066d 0x7bc31b4667840e 0x89411183b68cd3) (w 0xeec11483b88cd7 0xfe618f83f88cdb 0xf82337c31f06e5 0xf32338c401030e)) (q (w 0xff2339c3eb055a 0x81c19d43fd8ce2 0xfb61f683ce8ce3 0xf1c1e28087054d) (w 0xe3c1208372854f 0x19de06785e88ceb 0x19e619e82250671 0xc7c33782590c6d))) (q (q (w 0x19f610982de8cf7 0x19fe1c6866b05b1 0x121a340c48903d5 0x140a341c1610362) (w 0x5840f2468583a2 0xf7c1ee83890362 0xea21c4c419082e 0x197a1c3c285070e)) (q (w 0x19621eec1f10446 0xbec0fa43df8136 0x98c32a42ff85fe 0x4b232ac37306f6) (w 0x102a22cc45908d6 0xf542dd446b823a 0x18ac16585f08b77 0xe3c1b942cb869e))))))) (q (q (q (q (q (q (w 0x1a1e1ac81f48cb3 0x1992344c355066d 0xb342f8466586aa 0x1a361a7862b0d17) (w 0x16ee0e885bb082d 0x7a2347c1d103cd 0x904090469183a2 0x119623281088243)) (q (w 0xe341ad846b0771 0x12ee1c684ba88d7 0x17cc1af80fd07ed 0x11d623a841687ef) (w 0x7d2349c171077d 0x694205469584ba 0x1a661cd841e8d2f 0x102227bc4f70799))) (q (q (w 0x115c237469b87e6 0x160c16f416582ca 0xfbc2f94457841e 0x1a2c202446f83e2) (w 0x1a2e0b0843c8b07 0x7d234ec3550b51 0x8042d4469f859a 0x91c32a46a185b2)) (q (w 0x7c4100865e8d47 0x1a9e021827c8d4b 0x1962354c24b06f6 0xf5c20b4659847a) (w 0x1ab60f883068d57 0xcaa345c15d0d15 0x39a357c347020a 0x92c13e46b1814e)))) (q (q (q (w 0x1ad61f383cc8d67 0x173a2b9c23d0ae5 0xd6432245cf8516 0xb6a35bc1f5051e) (w 0x7bc31646b98572 0x1aee08e83bc8c5b 0x15c235ec3210bf1 0x44423246bf814e)) (q (w 0x1b061c6866c88cb 0x8ec194833f0c89 0x191613f827d03ee 0x18ea361c12b06d9) (w 0x1b1610682df011a 0xd5e1ab81b50815 0x7d2344c2030d11 0xae416c46c784be))) (q (q (w 0x120c0e246c98402 0x1b2e17a82d88907 0x1b3615a820105b1 0xedc367c41b0809) (w 0x107a369c3590da3 0x71234fc25d0d3e 0x110419446d5888a 0x1b5e06082ee8883)) (q (w 0x2a36cc45307fd 0xdea36dc01f011a 0x31c21d46dd863e 0x8f42ba46df8186) (w 0xb4092840a8aeb 0x53c19d40198032 0x1b860378280805b 0x43a19ac3c10669))))) (q (q (q (q (w 0x50c1dd411b8236 0x1b96037800a8dc7 0x16fc2c682b70bd9 0x105c09384848bdb) (w 0x121619083d506f2 0x17f41b985950d8d 0x1b1e044800a8bfb 0x17c2373c2d90b7d)) (q (w 0x186c37243f787ee 0x97c354461b84fa 0x83c100800b03ea 0x17642eb83730b7e) (w 0x6c021800a8d53 0xdec35485fd0502 0xadc15a82ab0646 0x175c2df85d90d42))) (q (q (w 0x17340d040438b1a 0x102c1ea81a5078a 0x18ec2df43c5880a 0x75424245fd8bae) (w 0x2c04783d307a2 0x97417f80490a42 0x98c2d480bb0aae 0x17f4210823b0c02)) (q (w 0x175c3738201041e 0x185a242c58d0b7e 0x2c023837906fa 0x2ec290808902ea) (w 0x155c17d82db07a2 0x176402182cd0bd2 0x163410785fd0842 0x1b9c100848503ea)))) (q (q (q (w 0x7d435e85bf0bae 0x1b9c10085fd090a 0x1542021c5bf0bae 0x12041bf857f0c8a) (w 0x5f40ea81c309a6 0x154c2c685d7017a 0x155c2a685c30a9e 0xbdc117827704e6)) (q (w 0xbec16d85210112 0x17f402182010b52 0x175c373820f0016 0xe5a13bc5bf0b1a) (w 0x1482240c0fb02d2 0x121617d841703aa 0x8042d485570842 0x16ac2c685bf0bae))) (q (q (w 0x170c19f8329098e 0x153437381f70086 0x134e205865b0bfa 0x49c300c10f02ad) (w 0x2f417d85208c2f 0xdac20881c48c8b 0x131c26a84cf088a 0x9f41da86168823)) (q (w 0xca42f9841100de 0x9242a6833f0246 0x10461ea85d70b1a 0x8042d480430b05) (w 0x16342df85d70dce 0x131c2d58484899f 0x133c19f84110652 0x7dc21084d30c8a)))))) (q (q (q (q (q (w 0x10c2e1854f041e 0x16a42ab85fd0a9a 0x175c373820104ee 0x129a13bc5bf0b1a) (w 0xa9c0948179068e 0x14140e281c30652 0x13ec0ea8445098a 0xbec24285210a02)) (q (w 0x163417583130842 0x9dc2aa83d70582 0x170c2d485570c8a 0x17f42a6858d0a9e) (w 0x175c373820103ee 0x5e602185530b7e 0xbdc16d80470d8d 0x16340bc85d906f6))) (q (q (w 0x175c2df86e7041e 0x10e2fe80430646 0x97402485ed0015 0x7d411d82f7041e) (w 0x175c37382010086 0x1b92021c5bf0b1a 0x80416f82810036 0x175c15b861a82f3)) (q (w 0x16fc2c6804305ea 0x9740bc81f483ab 0xadc15582f503aa 0x16fc2eb858d0086) (w 0x5e6045800a8087 0x75617b82c90d29 0xf3411dc18f0305 0xe1420a427787a6)))) (q (q (q (w 0xaae15a83d2854f 0xad41e6818f07a5 0x63c0c183d2831f 0x25405a418f856a) (w 0x9f411181d4856b 0x98c18341d58502 0xdf41bc42f7883e 0x5f40ce4347845e)) (q (w 0x105610682de8823 0x137a210c22505bd 0xd3c19c4205840a 0x129e18c8544890b) (w 0xeda262c319078d 0x62c20444c786b2 0x133e1e783cd0126 0x96c1bd44d387ca))) (q (q (w 0x2042c744df86ea 0x1774211450181d6 0x97c1d0450583a2 0x8522c6c3b9077a) (w 0xc7c19c42158cf2 0xfd616683f48b7f 0xdd2240c39b0901 0xee22e1c12f072a)) (q (w 0x8cc13545d7871a 0x14d62f085348bb3 0xe7a2eec3e5083d 0xf54326439f84c6) (w 0xe7e1cf841e8bc3 0x17b616d86190159 0xa6a2fec39106f1 0xd041d541f383e6))))) (q (q (q (q (w 0x185e01480b28537 0x1b8a30cc34f0771 0xfc4202461b8736 0x19361ad86ba8c8b) (w 0xbc232dc38d083d 0xa5c0fa46a18466 0x197c00382168d53 0xd440fa46bd857e)) (q (w 0x160428546c7871e 0xb9428c45818632 0x89430e42e58aaa 0x22c11d46e385b2) (w 0x190415682db079a 0x1b9e04b80b88477 0x8ac05c46e98366 0x10a434846eb86c2))) (q (q (w 0x18ce18786328d23 0x1aaa263c28f098d 0x109c2f246ab884a 0x4be09785fc8bcb) (w 0x18fa26dc30d09b5 0xc3c2c54315862a 0x17f618986b08b17 0x11d231cc1ef0c71)) (q (w 0xc4426644758852 0xe1e2138386899b 0x1a12303c30d0c0d 0x10a4282463f8852) (w 0xc22480628a0b 0x1400380d080c7 0x13cc18f862681a3 0x189e18c832a8893)))) (q (q (q (w 0x46a342c24703a9 0xb7a011c0230666 0x12c219411b842e 0xdd426f83a28667) (w 0x85610a833c8d63 0x1a6202bc26500ad 0xb341fb426587ea 0xfde1a083fe87eb)) (q (w 0x102a376c3ef0811 0xa8426646ef8452 0x111e22386aa899b 0x13f621284fd0d55) (w 0x13ec17785e1082d 0x17862c38579096e 0x17a2378c17d033d 0x102a379c0470096))) (q (q (w 0xc6426646f586b6 0x14b41198540899b 0x29c04e85168def 0x3be07785108a2f) (w 0x68237cc2930779 0x61c07c46fb814e 0x2ac00541878226 0x2b237fc0a90dfb)) (q (w 0x1c0600480050366 0x1c0e25983f10b71 0x9b40fe82330ab1 0x6b4287455984de) (w 0x9be0fe826e8a1f 0x1f2241c48305e1 0x1062382c149028a 0x9341bd47078852)))))))) (q (q (q (q (q (q (q (w 0x43608682108e13 0xdaa108c0150211 0x92413e470b89ae 0x31c218470d80ce) (w 0x101e1a784068e1f 0x1022388c31f0231 0x1b5421147138366 0x141602185048dab)) (q (w 0x1c561c7824106f1 0xaf238bc34f0815 0x178a15ec3d30c82 0x28c21840cd819a) (w 0xd4e1a985d68c83 0x1c661cd866d0cb9 0x17fa38dc66d0b51 0xb141f1471d87ca))) (q (q (w 0xf8e22e8436858b 0xfda37ac1b50de9 0x87c1a643f78856 0x1c3a10fc32b065e) (w 0xd3621b832b8186 0x7d2320c09f0c81 0xb141e5470f8732 0xc7c26942c5878e)) (q (w 0xc6c1ed83c68e3f 0x60a18dc4c101f2 0xe341dd40938126 0x1c8e18f82148e43) (w 0xdec2e9804703a9 0x4f40a283788ba7 0xef41ce86868e4b 0xa54354439d8776)))) (q (q (q (w 0x1f21cec39d052b 0x64420f46a980a6 0xa5c2ef4727832a 0x100416383e08bbf) (w 0x9541c543e187fe 0xd4414b83bc84ab 0x10062ef865c8717 0x7aa394c4d1043d)) (q (w 0x17ac249472b82be 0x69c21b45eb814e 0x51c0a186188e5b 0xd6c0b983bc828f) (w 0xfc4389472f8526 0x1cc60ba84bc8e27 0x40229dc0a70a75 0x5c435447338366))) (q (q (w 0x7642ee46a98526 0x25c05a4735872a 0x5cc1ae86f88e6f 0x1cee02780788e73) (w 0x102239ec17d0979 0x2ca39fc1b307d2 0x6b42934741859e 0x1d160d685368e87)) (q (w 0x1d1e0be82a10795 0xbca3a4c3990c79 0x402064c0c9046e 0x47e08f813d827a) (w 0x152a3a5c58b0a95 0xd042bd474d8196 0x1d4612086548e9f 0x9ba02bc14900ad))))) (q (q (q (q (w 0xc342ec41498622 0x32618780c884df 0x99214dc42b0535 0xc4c2d3426581fe) (w 0xc2e1858558861f 0x1a82188c42f0711 0x10b4287430d861a 0xe260b8839c8627)) (q (w 0x7ca1cec6750ea1 0x3042a141f383e2 0x53413e450f8a46 0x193c36b414d86f2) (w 0x122e23e848b0386 0x9fa2acc66703e9 0x19c35945a780da 0x193e014865c8bb3))) (q (q (w 0x362350c1310e11 0xa403c46b381ea 0xafc0f8811a8e13 0x12e02586a68237) (w 0x1caa08dc11b05b5 0x14340fa41b18362 0x7bc12d85ee8a1b 0x1c6a12dc64304f2)) (q (w 0x2441e94279883a 0xa4c386408f811e 0x1a9e15682da8123 0x2a386c225042d) (w 0x1b1613f80450d8a 0x19f4109801f0679 0xd4401683bc803f 0x84e1fa85f2805b)))) (q (q (q (w 0xb24166863b0be5 0x7400d82de867b 0x10c06582ee803b 0x3be077851885df) (w 0x17921a8c0f10a29 0x1cc42f041bd837a 0xfa431543f58086 0x178630182ee8a2b)) (q (w 0x10c31f467d853a 0x1c6e25a830c8c7f 0x16321fac0cb07e9 0x16361a786470712) (w 0xfd2395c2c90c39 0x13e21fac4b303a2 0xfd42a044f984ba 0x96439284f887eb))) (q (q (w 0xfd61fa85568e63 0xf323a8c08b0315 0x1b5a3a9c4050662 0x3b41a846038c06) (w 0x826104858886a3 0x18ca2c4c0ed0a41 0xf4a319c54f0dee 0x1b5e16d82770116)) (q (w 0x16e430885af0c65 0xe2a319c5410086 0x2a4059438b82de 0x19cc1834755812a) (w 0x1d5e33d831f04c6 0x19ec20d867d0c11 0x1ab2304c04307ea 0x6bc21b467b83de)))))) (q (q (q (q (q (w 0x10c3018520835f 0x1d5c33d861d053a 0xbba301c63307ea 0x1b5a33ec67f053a) (w 0xa7416c81f70c62 0x19f42a8856d05de 0x161c28484b70992 0x180c32e86090a9a)) (q (w 0x1504021863307ea 0x10bc0f346038b72 0xc841a785510b12 0x11140e181750b5a) (w 0xc3424584b90912 0x14b429080c1039e 0x10c1f2854f0a82 0xf942028461034a))) (q (q (w 0x62a25cc3f50c06 0xc8437183cf0572 0x118425c865d06aa 0xfd430183e5080a) (w 0x6442e481da8973 0xf9433d82f7097e 0x17820edc2c908c2 0x10c2a08551085e)) (q (w 0xa740ed865d06b2 0x101425c871f0dc6 0x76e1fa860307ca 0xfd602180c10915) (w 0x122e021871b01c9 0x181216ec29d05b9 0x1cac35e44b98086 0x14da25fc1db0c3a)))) (q (q (q (w 0x40c0ab45358a6a 0x38e02180e28bc3 0x392073c04301cd 0x10c07440e58086) (w 0xbc602182f081d3 0xb4a176c04305d9 0x10c16a42d38086 0xbce02182f285ab)) (q (w 0x9aa136c04304d9 0x10c138426b8086 0x171602185c484e3 0x15e2248c0430921) (w 0x10c21145798086 0x142602185088847 0x161a301c0430c21 0x10c28545878086))) (q (q (w 0x181602186148a17 0x160222ac04308a9 0x10c20945818086 0x13f602184fc8827) (w 0x120a25ec0430979 0x10c18944838086 0x140e02185028627 0x1cf2304c0430da9)) (q (w 0x10c3a746118086 0x15ee021857a8c2b 0x161a021c0430c1d 0xd64367460f896e) (w 0x18ce25682d28c3b 0x13de27b83e90201 0x18c2241c0c10905 0x9ac24e85f90992))))) (q (q (q (q (w 0x242f64631845e 0x8cc185853e8bdb 0x8642f682508617 0x6da29fc27f04fa) (w 0x95c14c41b7832a 0xd7e210835e8bdb 0x89a33ec3ef0c55 0x1c220a2c63d028a)) (q (w 0x19fe181865d052a 0x3a4356c5850845 0x123c27d83108d7b 0x10a40e884230af2) (w 0x1b56033873a8d9f 0xc8a38dc5ab0c05 0xa5c2d446318c62 0x1cf605e85ea8e77))) (q (q (w 0x10223a7c17d0bd5 0x12d417947578e4e 0x160e1e08582896b 0xbb624d85af05d9) (w 0x9f403d803f00ad 0x1ee0b4810080af 0x102c204835b0e06 0x101438181008937)) (q (w 0x131c1ac87598736 0x1c9c080475b8966 0x1d6c0fa83990ebb 0x16e424d84b3023a) (w 0xd64387449b82d2 0x173c24d83bd0776 0x154224dc4b30b72 0x126e24d842f885e)))) (q (q (q (w 0xcf60f8833d0b6d 0xb6430d82730b91 0x1c9c164841f0202 0xfbc20485ff071a) (w 0x9ce19e85b90966 0x154c18c84410de1 0x101419f854d0a9e 0x7dc04d8409034a)) (q (w 0x19cc16482db05b2 0xfbc33e82730642 0x12cc24d833d0b72 0x12cc1f7859684e7) (w 0x140378332867b 0x19f4139833d0266 0x16e421784b30b9e 0xd64128861e8667))) (q (q (w 0xeec1de804b0732 0x644080433d844e 0x10ba24dc4090883 0x12cc0a58333067a) (w 0x126a199c5b904e6 0x126e20f833d8bfe 0x18f431645978b2e 0x18b626385cf03ea)) (q (w 0x16e431683ef0b2d 0x12cc217838d04e6 0x1d3c2a943338666 0x17e40d2858f0196) (w 0x1504139853d0dda 0x7d433e84b30642 0x16e414784b30516 0x62c00386008b2f))))))) (q (q (q (q (q (q (w 0x10141e88275076a 0xde416486ed08d6 0x165c2ea838d0646 0xa2c0fa83ef0cfa) (w 0xccc2dc84b3051e 0xe641ac86528317 0x1c841dd8227077a 0x12cc30d844084eb)) (q (w 0xec4201841e876b 0x1d641db440384ea 0x12cc13983b50806 0xed62dc818b0c9a) (w 0x1032220c61d098d 0x165e25983b10836 0x19442ea825904a1 0x131c31e861f0646))) (q (q (w 0x9d41da84610b2e 0x16e413984b30316 0x16a20c5c42f0666 0x10bc25982598882) (w 0x1c0c0d9840c84e7 0x16e4139818a8667 0x62c149842e8317 0x404381875684e7)) (q (w 0x9cc25983bb02e2 0x16e40c5842f0e5e 0xec40368056876b 0x190c20287130032) (w 0xe641c6841b0202 0x96432e83b50736 0x1cbc13984b30eb6 0x662dc818b085e)))) (q (q (q (w 0x5c408040578a5a 0xa84176826a8317 0x24127426b83fa 0x1c0c393840c849f) (w 0x5b421742738966 0x1b0403dc27300f6 0x5a43364273871a 0x10bc1ac85e685db)) (q (w 0x16d418a43b58b72 0x4bc24d440d84da 0xcfc318412f871a 0xfbc2eb812f0cae) (w 0x9ac2a9412f8cfa 0x153c1908233079a 0xb242a681fd025e 0x97414a83ef0cfa))) (q (q (w 0x16e400c84b30506 0x4be217816f0a82 0xb241e684cd0aa5 0x106c2a7832103ea) (w 0x1c842a6833f06b2 0x89c1de84f90776 0x15042dc84b3025e 0x174288842f02de)) (q (w 0x1b8c1cc83b4825f 0x12cc11383bd0776 0x9ae2dc842f0032 0xa5c14a867d0e55) (w 0x174288816f04d6 0x10bc00c84b30a7a 0xeba097c12f0b72 0xd641de426b87de))))) (q (q (q (q (w 0xbe42d48295075f 0x4bc02e851102de 0x4be2dc842f0966 0xbf417c86d303e9) (w 0xed625985b9085e 0x16e421783b300f5 0x10bc1ac83b880f7 0x101420d807b0b72)) (q (w 0xbe40fa8359076a 0x12cc2dc842f05fa 0x3c6078851880f7 0x16cc08c846b0649) (w 0xf7435d43b586b6 0xd6c2d984bf0816 0xc2c2a043dd876a 0x39c228849f04da))) (q (q (w 0x6d41df85170506 0x17fc205841b023a 0xed41ad812f08d6 0x10bc2dc807b07ba) (w 0x3c200cc4b30032 0x642dc842f0dea 0xccc0c583bc8033 0x12cc32e8359052e)) (q (w 0x163c00c85b9085e 0x16e20c5c0f10b12 0x172419e41b5880a 0xe34178841f045e) (w 0x122c226854f0b5e 0xd6432e80bf01ca 0x16e421784b3036a 0x1ec2a0818b025e)))) (q (q (q (w 0x1cc4245854e836b 0x10bc32e81f5017e 0x1ec2a0818b025e 0x6d41f8810107de) (w 0x6600c84b30b72 0x641ac82730965 0x122a00cc42f0b72 0x62c00c854f0196)) (q (w 0x15c03d8541025e 0x15e0b486188033 0xfc41da81010736 0x15e4340407b8c56) (w 0xd6c1cd8100825f 0xd6c080418b8da2 0x62c1dd81690da2 0x6d60b483ba8317))) (q (q (w 0xd4429f80590b89 0x9d416d809b0032 0xec412c865d0592 0xe341ac839903ea) (w 0x1c9c368818b0e26 0x6442d4840308ae 0xd640c583f10812 0x12220c5c07b0da2)) (q (w 0x640c8c1e70af2 0xa4c0e4858f04b3 0x1bb42e7426d8316 0x9b60c5826d034a) (w 0x9ce00c84ef0a41 0xa3c34f826b0b9d 0x1a7a0c5c18b04da 0x95c31b426b871a)))))) (q (q (q (q (q (w 0x62c296425786e6 0x18a4111833684db 0x7ee0fd832884eb 0xf2c27384b705dd) (w 0xbbe25682d4851f 0xb52185c2a10c0d 0x9a617980e904d2 0x1fa199c2930775)) (q (w 0x8b2034c069004a 0x6dc205422d8042 0x135c28541b7880a 0x109c2bc84fe866f) (w 0xfc41cf433d86fe 0x65c10f435181fe 0xe662508586843f 0x10321cfc71b0831))) (q (q (w 0xe6426d43b580ba 0x7f43198586877f 0xe7e0e8839e87bb 0x6ba201c3d70825) (w 0x7a40f3815b02be 0x57e07684ee82b7 0xdb20d7c0190c05 0x640974337866e)) (q (w 0x1036065854686db 0xe5a19ec1d10679 0x181207dc0fb0736 0x1694347439782fa) (w 0xdc409944138de2 0x5060ab804b0282 0xb4c16a82c30551 0xdc60e580f885a7)))) (q (q (q (w 0x9f413f80230281 0x5bc03686f90666 0xd3407241418526 0x28c0d381a9039a) (w 0x171409785030b0a 0x10da097c0190846 0x38432081c30396 0x1244195872c81c3)) (q (w 0x11142fa80e108aa 0xdea070c0190846 0xb220cc24b0262 0x382213c595040e) (w 0x6a4217c05f00c2 0x7a40f5812f039a 0x4be00c85790912 0x4b2220c2470ba5))) (q (q (w 0x274021444d88da 0x11ae07a861688a3 0x1532236c2470ad5 0x1314292448b8b82) (w 0x8a611485ec8937 0xef224fc6ad0b15 0x1ac102435b86b6 0x816180858880d7)) (q (w 0x1a3a259c3e50799 0x10b40d844c58852 0x486090839c8363 0x104a1cec1f10e55) (w 0x3d433f44138852 0x7a600c81e8885b 0x100a215c42b0c29 0x10a41cf4403884a))))) (q (q (q (q (w 0x98e13185dc873f 0x10960ed856b0cb9 0xed20e9c1d3054d 0x99c2a086f70196) (w 0x1d441e842a78a22 0x10a61f38752876b 0x95c1dd811f076d 0x14aa08fc4df071e)) (q (w 0x114428c42578196 0x10406944518a82 0x14b4153854e8083 0x15542b686d881a7) (w 0x1312153c5b70aa2 0x58c28144cd835a 0x7440be856689af 0x19da26dc1c5038e))) (q (q (w 0x17242ee44e7849a 0x5b41ad44f9872a 0xfa61f484ce86b7 0x70401b813708b1) (w 0x16ac0d744ff8386 0x14fe307830c8a2f 0x64e05b81930165 0xd4a2a3c71d0201)) (q (w 0x7fc169435382da 0x115c36285a283ff 0x159e2f481da88af 0xebe0fa85cf075d) (w 0x47a047c31f011d 0x1284138411f8cea 0x165612586e08b17 0x3422cbc26b0b35)))) (q (q (q (w 0x3460f8868505fe 0x168e262844b0ae1 0x13212dc5cf04b5 0x12411f80510096) (w 0x4941b1404980ce 0x83422b404d8456 0x19242e7405183b6 0x1022028c1db00a2)) (q (w 0xab41f382db076a 0xeea106c1f5024b 0xa2c11e838f029a 0xb6419886d6829b) (w 0x153c29f852c8457 0xa2e1bf839e847b 0x31422a808305e5 0x9aa179c587096e))) (q (q (w 0x284134426b8d82 0x9ac39042698546 0x83c038828084d7 0x724135420f848e) (w 0x6440dd84908547 0xb4a0c8c01908aa 0xb241e843318952 0xe64137438f859a)) (q (w 0x58c079863e84df 0xffc0f183ac8733 0x115e00c8578876b 0x154a29fc16f0df1) (w 0x134c2a9426384c6 0x16961be839e89a7 0x154a155c2ab0aa5 0x89412d43d387a6))))))))) (q (q (q (q (q (q (q (q (w 0xf4a0f8c36103e2 0x89614e83170786 0x4021b0c6b90aa5 0x2e20a2c1450a2a) (w 0x13602683630246 0xa1c1d681e30af5 0x642bc84dd0692 0x600081fe8173)) (q (w 0x164a091c1b30d35 0x31413441ff8196 0x5f40d384fe818b 0x1943064269822a) (w 0xd2618f83e880cb 0x154a0c0c1810aa5 0xf342a94363879e 0xf361e885528787))) (q (q (w 0xc9218fc31f0aa5 0x640f543258782 0x79600c81e483d7 0x154a15fc3c1057d) (w 0xfac2a943cf87ca 0xf9600c83fe87a3 0x154a156c2ad0aa5 0xacc2a942b18562)) (q (w 0xaee15d85528567 0xea215cc2b90aa5 0x641d543a98032 0xfa600c84168757) (w 0x79a1f3c3e70aa5 0x641d641e78032 0xfae00c85c4875b 0x17c2191c3c10645)))) (q (q (q (w 0x17ec2a943ff8782 0x124600c8490882f 0x154a24ac0190929 0xf0432f43f987f2) (w 0x15e632385528a2b 0x154a2c9c6730aa5 0x6421144f389e6 0x142600c85088847)) (q (w 0x142a2c3c0190b0d 0x64303450b8032 0xff600c83fc8b57 0x11522dac0190c09) (w 0xf0434644558032 0x16e633785528b6f 0x1a922e0c3c10cc1 0x1b242a945c58782))) (q (q (w 0x174e36685528b93 0x154a0c7c18f0aa5 0x642c044cf899e 0x16b62d685528b03) (w 0x992224c4490aa5 0x17742a942658782 0x8ee11d85528bbb 0x154a1f6c3ed0aa5)) (q (w 0x1bcc2a9427784ee 0x12f600c84bc8bcf 0x140a2f4c5f70aa5 0x11842a945038032) (w 0xaf615e855288c3 0xf822f6c71f0aa5 0x1b742a943e18032 0x17de38885528be3))))) (q (q (q (q (w 0x18422fcc0190c11 0x642bd45fb8032 0x10e00c80428af7 0x154a08dc3c10235) (w 0x1b5c2a941db83b6 0xfd61fa85528bff 0x12e2300c7350aa5 0xf0410944b98032)) (q (w 0x14d61e085348427 0x154a165c3c10595 0x12cc2a944f789ee 0x16ce2d985528967) (w 0xe5a0afc01902bd 0x6427743978032 0x16fe2df855289df 0xf720adc01902b5))) (q (q (w 0x6418543dd8032 0xcde00c83368617 0x1af21dfc019077d 0x16342a946038032) (w 0x74e00c81d28b1b 0x154a212c4250aa5 0x1ad42a944298852 0x13e627c85528c0b)) (q (w 0x154a2a3c5470aa5 0x6426b45678ace 0xf061e084da89af 0x154a24fc019093d) (w 0x139c2a944db8e3a 0x114600c845089cf 0x154a028c0510aa5 0x6411e408f811e)))) (q (q (q (w 0x4960928552847b 0x154a303c6a70aa5 0x64179422b8456 0x1826391855285e7) (w 0x9ba1c7c38f0aa5 0x641da426f8032 0x6600c85ba876b 0x154a106c20d0aa5)) (q (w 0x1cfc2a94145828a 0xd261a485528b77 0x7340df813703d1 0x6a40d38199086e) (w 0x9620dfc445091e 0x59c08041e98356 0xc64385416b82d6 0xd0431345538a16))) (q (q (w 0x183e0be84908c1b 0xbb2308c06101d1 0x1a4a176c5a90736 0x76433d4297852e) (w 0x162230ac2ed04ca 0xc1a30ac6150cba 0x100424046178c6a 0xbb42c781710c2e)) (q (w 0x18541cd841f07a2 0xf440ec858887a3 0x19741ac829683b3 0x7642c4858f0736) (w 0xa5e335866283b3 0x9621acc1690e31 0xb121e8c51f039e 0x10f427584d1043e)))))) (q (q (q (q (q (w 0x87e0d381a908b6 0x1006398818b0cad 0x143c29181cf0bf5 0x1754253821e88b7) (w 0x7040d680c1024e 0xe940e784ef0996 0xc8c0ec8135081e 0x108c222848f02fa)) (q (w 0x116c28484e50992 0x1492060c2ed06b2 0x100424d44818632 0xe6c20f826507aa) (w 0x6b4240821e8803 0x72409f82590baa 0x139422d80c10802 0xc8c0be85090992))) (q (q (w 0x76409a840f074a 0x992060c2ed06b2 0x9ca02bc39b00ae 0x123c139413f88a6) (w 0x51c132c4530846 0x3041ac81d900ae 0xf9424681e680af 0xee419f8555035a)) (q (w 0x1772060c1d90736 0x60a0a3c39b0c36 0xc841c784f9049e 0x9b4267830704ce) (w 0x18641e7814704ba 0xbb41cd80ff0182 0x3060b4805706b2 0x14f422980bf0bd5)))) (q (q (q (w 0xf340ba80fb00a2 0xeec12e83070592 0xe6c1ac82ed0286 0x15c06083d50d32) (w 0x694230405183b2 0xfd4244827301f7 0xf5402885410a42 0xd640ec82ed0182)) (q (w 0x9740da405180ae 0x72420f82cd060e 0xe6c176835900a2 0x2d4015874080a3) (w 0x8440ce402b859e 0x1c9c3734057833e 0x153a060c02901d6 0xf320a1c52d0b56))) (q (q (w 0x50c14e82a10302 0x1504060838d0836 0xa43aa853d0602 0x3c4075858f0cba) (w 0x7c403a83bc8183 0x171c04480d90866 0x94408086e90326 0x1c1c6839b083a)) (q (w 0xc0c14a83010012 0xc140148755012a 0x1baa03ac65d0e72 0xedc26381710eba) (w 0x1ce403a85df0666 0x163c14a865d01d6 0x30407880950606 0x5c4029808080eb))))) (q (q (q (q (w 0x5cc1ae83bc80a7 0xa403a80530202 0x163c078865d052a 0x1d62c4830301d6) (w 0x35c02786fd0165 0x25c02080d88103 0x10b40b9810103ae 0x14c18080810a02)) (q (w 0xa5407580f10052 0xc1403a81f50b1e 0x8b2020c5890606 0x1b9c39380af0762) (w 0x1d40b981010326 0x3ac2c4802900a6 0x20600d800a80a7 0x1fc06b804f0166))) (q (q (w 0x3ac02080530a02 0x163c14a80f10052 0xc0c182807503ea 0x22c2f440418b12) (w 0x7d2029c18f0556 0x19d41c682f9052e 0xc5c2834075863e 0x16a41e7859e8113)) (q (w 0x30611081fa8117 0x40206bc4e50a11 0x5a438b862b032a 0x6b40f340d982da) (w 0x108c24781e48287 0x5a628b85e4828f 0x9ea0b8c37f0aa5 0x12d20b9c067051a)))) (q (q (q (w 0x63e2a085710196 0xa020cac2ef0b0d 0x2bc00d802105ea 0x860468625011a) (w 0xab416b828d0b4d 0x234372419d8042 0x2a0dac0210156 0x2ac0da82810496)) (q (w 0x6d601082d7011a 0x6d40ce80ef08a1 0x6d61648514833b 0x67601082d7033a) (w 0x11dc00d85950015 0x8416b808d033a 0xa0404680808037 0xb5c370802105ae))) (q (q (w 0x6d2040c2f50042 0x676040802105ae 0xa74370822f031d 0x8416b80810136) (w 0xab4146858e831f 0x6d60c78021033a 0x8fc01f870903e9 0x6d42c7806702e6)) (q (w 0x8416b819d055a 0x3ac0468005015a 0x2ac077403f831e 0x1642e540ad8016) (w 0x23404d80ad07d6 0xfc00d808105ae 0x1b42e5408d8042 0x6c040803f011a))))))) (q (q (q (q (q (q (w 0x76a00dc02105ae 0x196408f4021857e 0x21432582a8807f 0x7f41ee81950586) (w 0xfac22a803100c2 0x18ec00d84148103 0x13141348690810b 0x564151408d83a2)) (q (w 0x2b60d681eb0286 0x142a077c6c10cb9 0xf9c204411f8afe 0x63e2e985a882e7) (w 0x23e04782bb0bc5 0x18120cec2b10c09 0xa541dd41b58566 0x38c22581e683af))) (q (q (w 0x58c079836c83b3 0xca416e83ca82c7 0x7e18f801e83cb 0x137a0f3c6070ab1) (w 0x4c618f81e70262 0xae411581510b7d 0x137c00f81310016 0xffa00fc31f03ce)) (q (w 0x113c071413183e6 0x108433840e3833e 0x79e1ea83e8833f 0x68c0c381070871) (w 0xd820c3c0a70c26 0x8431241f18152 0x9242b585a88043 0x56428141f380de)))) (q (q (q (w 0x2ec2fd41fb82ae 0x84606781f30b7a 0x43c1d183b302ad 0xe3c0c180fd01fe) (w 0x974190830906f2 0x33c0f9821100a6 0x9f40048005008e 0x754037824909ea)) (q (w 0x7ea07ec06f0492 0x16f402385830046 0xac42144023819e 0x1b842b586950046) (w 0x1bc07e843304fa 0x33c2c48249000a 0x924037856b0b52 0xac172830e8047))) (q (q (w 0x15ac04885cf01ee 0x1bc13e86e103ee 0x2405780bb0492 0x14f40118589000a) (w 0x762004c0cf01fa 0x15442ab81690ac2 0x16f4004853d014e 0x2ec07e802303e6)) (q (w 0xe8a004c0cf0b12 0x55c1d987250b52 0xde42f8833504be 0x1b842b580090882) (w 0x924037843304fa 0x75407e8005008e 0x189a002c24900de 0x8d43614009823e))))) (q (q (q (q (w 0x12f40cc84548047 0x5ac04b86b28057 0x15fc272821e808f 0x14241b68319039a) (w 0xc4c31f85030a16 0xcc22c406f8abe 0x16cc26d835e8123 0xb6101802c812f)) (q (w 0xa22057c31f04ed 0x161a07bc1ed0946 0x38a07ec1fd0b16 0x16640a140ff813a) (w 0x4440b2410f8996 0xc4c2c881cb039a 0x59c2c7411f8286 0x2ac012819282cf))) (q (q (w 0x60e04c81f482d7 0x1da066c2b70199 0x3c203bc07f04c2 0x402012c58f004a) (w 0x5ac05b811d02ce 0x7410481f500ee 0x9405580b30132 0x3ac2c7858901e2)) (q (w 0x7040e48046803b 0x11140328127007a 0x13c075817d0846 0xa42c4801d0016) (w 0x159c17f858f01e2 0x7400580cf000a 0x11ac17f40258b12 0x3c401280a9012a)))) (q (q (q (w 0x1622012c58f0b12 0x88c365403d8b42 0xbec0fa802900f2 0x3ac02780450486) (w 0x1162c7858901e2 0x2c17f80290ea9 0x3c400e80eb008a 0x96012858f0b12)) (q (w 0x183a022c1d109f9 0x1d52023c5fb03be 0x111c1e4404f8c9e 0x7c14e817d07ae) (w 0x2ba032c1d105b6 0x19405482d7008a 0xa62032c55701e2 0x2bc2db807784ba))) (q (q (w 0x1942aa80a905ae 0x3c4111801d042e 0x7c165807680f3 0x1942aa807905b6) (w 0x196111801d042e 0xa0c032826f0a9d 0x7dc29680250a82 0x1624111865c80cb)) (q (w 0xb2416c406580ca 0x19401082d880ef 0x58421b4021804a 0x19403b802080f3) (w 0x8405482de8043 0xf32010c0f100ca 0x5d42fd82ad07ce 0x11bc2ab81d103fe)))))) (q (q (q (q (q (w 0x2140d7847f0196 0xb9c10e856e80cb 0x1a2c0ab84b10206 0x17e42bd8185024e) (w 0x5640f081e3097a 0x15b41d683b500da 0x13c426480650aaa 0x32c22b850909ba)) (q (w 0xb04042854d0aa2 0x15040588293051a 0x9416880f10b1e 0x7d2010c0210506) (w 0x2c03e82af00aa 0x74075804b0296 0x12e2c7806d0b12 0x7d415c80490015))) (q (q (w 0x153c18c823b0bfe 0x5641d5837d06ea 0x40c18b804b02ae 0x15441a0856f0c46) (w 0x1b413f81f70282 0x132422b84dd003a 0x1554010858f0a12 0x1d54005404b8a9a)) (q (w 0x162402580290daa 0x842c7801d01d6 0x1bfc15a404b81e2 0xdcc31b82450016) (w 0xfdc0d2840306fa 0xc8c078801d01d6 0x9422b84f10b12 0x15541eb804b0a9a)))) (q (q (q (w 0x154433485ee80cb 0xdf4191802100ca 0x155402585570806 0x5f41e34065804a) (w 0x6bc271854f0632 0x155c032855507ae 0xf642be40658a9a 0x5f435783c707b6)) (q (w 0xe041c1862303f2 0x1de28484c90632 0x18dc122804f0015 0x162400e80eb06e6) (w 0x1dc1b4404f8b1e 0x12ba03bc3190466 0xf9416382e703da 0x78c14282870856))) (q (q (w 0x13c1be829b0752 0xb441a080770a9e 0x15542a083230162 0x135422b84f109ba) (w 0x14b42a681af09c6 0x9402580f100ca 0x76c03280410aa2 0xcf2025c0250096)) (q (w 0x155c2f9855107aa 0xa4080865d0d52 0x176436a854f004e 0x162407880eb00ce) (w 0x7c400540278b1e 0x740ed85bb004e 0xe24399404f81e2 0x2a404a82af016a))))) (q (q (q (q (w 0x12409186b680cb 0x19400585d9004e 0x171432e82130e5e 0x3c42c78589003a) (w 0x183a013c04f01d6 0x46c205809b034a 0xa428a87550e1a 0x13c01384bf073a)) (q (w 0x3c42c78589003a 0x12c010802501d6 0x150406585fa803b 0x170432e855703a2) (w 0x74012808503b6 0xf7c25c401d8b12 0x10e4226402188aa 0xc24b8238804b))) (q (q (w 0x9e03086de8007 0x12600880130b01 0x16ca025c17d0345 0x7440f4404f8d3a) (w 0x19e0ba822480cb 0xc042904077832a 0x42421c8466812b 0x2a606585408133)) (q (w 0x14fa055c1b30e6d 0x29c02540af869e 0x115c244808c8097 0x152a046c1af08fe) (w 0x2a424940b38d7e 0x2d629e85870886 0x2fc29e80a708a9 0x155c145854e819f)))) (q (q (q (w 0x5bc0eb411b8aa2 0x48e1f18056823b 0x55e18e843b0985 0x155a0b3c58904c9) (w 0x19720b5c555099a 0x2a418a85110716 0x59e2c3844302ce 0x5ae211848f02d5)) (q (w 0x11940d0416782ce 0x114c21a81d1028e 0x29c301861100be 0x314211847b0196) (w 0x12b422181af0b5e 0xc9c00e853d0b0e 0x17c426f824e830b 0x17e40ba8127057a))) (q (q (w 0x6142ab419383fe 0x59e2a081670082 0x108c0e8848f0285 0x29c00f853c830b) (w 0x21405a41b38136 0x44409580e0816b 0xe5c20880a3039a 0x10c24f810f0626)) (q (w 0x95c29b85310e8a 0x14f20eac42308f6 0x7341b841d7810a 0x10c421c815b0362) (w 0x1974213853c82b7 0xf440c8809b014e 0xb20ecc1670e8a 0xb6181865d0b9e)))))))) (q (q (q (q (q (q (q (w 0x33a0c0c18107d9 0xb60ec8085005a 0x14e40e8874504b1 0x33e042802d02ce) (w 0x15540d680a70b45 0x33c29e802d0aae 0x33e042853a805b 0x14b2016c02d0a81)) (q (w 0xb42c781670282 0x17c0b080e0805b 0x734051849f0626 0x15440be810f01c6) (w 0x32c29684530aaa 0x2d605a8541005a 0x14f405480a7008d 0x2d605a8167803a))) (q (q (w 0x10c0ebc0a703ad 0x77e016855083b3 0x19040e681cb00f1 0x17c229825906da) (w 0x14b40ef849f0086 0x7660ec80798a82 0x15240d680cf0321 0x182203cc07903b2)) (q (w 0x1bec15e8103000e 0x108c248847b02ea 0x29c05a831f08a6 0x1e03c801d0a7a) (w 0x150400380a90479 0x19e40c1804c800f 0x402026c31f0b7e 0x33e18f85c30302)))) (q (q (q (w 0x7140ae81770121 0x744341848703fe 0x122407480cf0aae 0x11cc238844308fe) (w 0x40c08586fb08f2 0x43420c804d0016 0x154405484530aea 0x3c42aa85410b1e)) (q (w 0x3ac0168365063e 0x29c00380b50b12 0xb603c801d0a7a 0xa7419b831707a5) (w 0x18c064812b046e 0x1bec0088587096e 0x124423d817502f6 0x114c2a786030846))) (q (q (w 0x29c07985410152 0x99c016801d0a7a 0x1e05a8079000e 0xdb2016c27904d5) (w 0x1744026c15908a6 0x1e600382fd071a 0x119c18d85cd00ad 0x7441eb847480af)) (q (w 0x15542ab8453016b 0x177c2d4407980f2 0xd9404640c9871a 0x67c17f40cf8ad2) (w 0x40c04d853d0a52 0x164437886130c42 0x7ac244847108fa 0x108a085c1ad02fa))))) (q (q (q (q (w 0x594088841108f6 0x1cc1d281cd0396 0x10e402b4181835a 0x70400a8111026e) (w 0x11c423e85910de2 0x30c0c081430912 0x5f41b28327018e 0x17c0124015835a)) (q (w 0x110c23f80e50782 0x444208847908e6 0x72c04f80a302ca 0x5408780e3039a) (w 0x1cc1d283650216 0x6b405a81ad02fa 0x1c03c80c9019e 0x14e40e88474802b))) (q (q (w 0x32400a87450a6a 0x48a00ac00700f2 0x4bc0e681cb02c2 0x11ec229817d0286) (w 0x14b422b84230912 0xc9c00a85510aaa 0x5740b0842e802b 0x5aa02bc12f07d6)) (q (w 0x1d600a800700ea 0x1d42a881b300ad 0x148200ac52d002a 0x29c39e84130b42) (w 0x114c0be80850a7a 0x2a03ac007002a 0x1d418f810d011e 0x560038015000a)))) (q (q (q (w 0x1aaa03ac31f082d 0x1e6020855703a2 0xc0410d86cf0aad 0x183a047c58905fe) (w 0x14f422980b5814e 0x33e00a80c9803a 0x13cc10586a10015 0xbd42dc86550d8e)) (q (w 0xbec18083f90576 0x1c18f858905fe 0x5aa00ac0cf002a 0x33e00382650602) (w 0xc04022c0450aad 0x1c06785550b12 0x149c0be862081c7 0x43e09481c08217))) (q (q (w 0x57a09bc1410b1d 0x122405e81cf0056 0x17a429e415f88ae 0x28c073416b814e) (w 0xdac18b836281cf 0x4a40e9838507aa 0x155c243811102ca 0x122407983a50082)) (q (w 0x6bc26a845709f6 0x29c248817702ea 0x14f4284843f0df6 0xd2c1f04165803a) (w 0x17c21d85f509da 0x7340dd86030c22 0x161c221845709e2 0x606248817702f6)))))) (q (q (q (q (q (w 0x12a422e80010211 0x5740b0868b086e 0x62c384ad028e 0x154400081d10301) (w 0x10fc0bb86fb02ca 0x29c22985090922 0x7429e854f0a5a 0x1c1758327019e)) (q (w 0x62aa80e3002a 0x4dc047c08f0aa1 0x155400080cf01c7 0x9c22a4001800e) (w 0x8f42a0400787d6 0x12ec026802c804f 0x14aa016c0010646 0xc5408f404d83aa))) (q (q (w 0x5f402680a90aaa 0x161c22184570912 0x1382026c509087e 0x4140838023013e) (w 0xc640c881cb039a 0x14943a181430b22 0x115c244810b0a46 0x108c2228509087e)) (q (w 0xc0428f815f02fa 0x6bc26a804d02be 0x8e1d28001005a 0x120a016c14b01dd) (w 0x2b42a48527039e 0x2fc0e3847d0912 0x8bc123817d005a 0xc8c2ea859d024e)))) (q (q (q (w 0x18a016c0230002 0x4ac24480e10362 0x115c024809f0252 0x153424f8043072e) (w 0x1504054854f0aaa 0xb401182670002 0x1114180810a8093 0x2f404a404d8846)) (q (w 0x4cc0ac85e0815b 0x114c02883130822 0x10fc05680e500b2 0x1342c385090886) (w 0x8c0168049000a 0x5740b080908047 0xa9c189839707b6 0x2a42aa8551093e))) (q (q (w 0x422b84f10a82 0x4fa016c3650046 0x115c244802d0602 0x8bc1798062805b) (w 0x99c2e58281005e 0x114c0b1402f80b2 0x7dc00b8027005e 0x1544311849f0c1a)) (q (w 0x2a42a785550a9a 0x1424264848b0a82 0x5e0008023005a 0xb7c017c4930a79) (w 0x188c22a81f70136 0x15542a68551015a 0x110c26480170916 0x8c01685870a12))))) (q (q (q (q (w 0xe141b540178002 0x1142aa40238252 0x95419b4017802e 0x13b416281b906d6) (w 0x72c0e6843d09b2 0x22016c50909ca 0xdb401681170222 0x10e2004c31904b2)) (q (w 0x39419b800f006a 0x5fc0dd81b908aa 0x10f407c84ed058a 0x161c22181cb039a) (w 0x164201ac50909ca 0x6ec051834d020a 0x50c0c8813b0396 0x115c2448313035a))) (q (q (w 0x15242a18509087e 0x642022c0010196 0x1362298049814e 0x11602280ad0aad) (w 0x24614685b103e9 0x173c12d82010a19 0x382056c3210b26 0x4bc02f816102ba)) (q (w 0x16c32081be817b 0x2fe22a842302c6 0x161c22181db005d 0x181c0fa40cf802e) (w 0xb7c0a680ef8402 0x16c0ad40ad815a 0x33c056802e80b7 0x161c22a84430136)))) (q (q (q (w 0x33a017c0170002 0x181c04840ad808a 0xcc2da40918ae6 0x27c05f819b00c6) (w 0x99c16f81f70ade 0x3942a8800f0136 0x132422a85870886 0x14f2067c54d0a12)) (q (w 0x2b4067804d809a 0x15540228001005e 0x15401481f4805f 0x76c146807d00fe) (w 0x1474289860701ea 0x56429e852900b6 0x2cc0af809f013a 0x1224221809b0626))) (q (q (w 0x161c22a8059001e 0xbc2a5849f08ae 0xbe02280170aaa 0x5c017809b02d5) (w 0x962017c04508aa 0x7442a480cb0056 0x1160178185005e 0x9c412980390005)) (q (w 0x1bfc2f440038292 0xc843a184e70073 0x74412c805302be 0x74412c851b009a) (w 0x5c0228001005e 0x26c07782de802f 0x1c541ce8308805f 0x1a12022c5e709ce))))))) (q (q (q (q (q (q (w 0x17f4026c0bb00b2 0x32400b40538926 0xbc41a3870680b7 0x17e4093802700ff) (w 0x1504020855703a2 0x161c25b845709f6 0x8c423483fc804f 0x13c425c82f1053e)) (q (w 0x13042c384b708ae 0x7429e846309d6 0xc4423480b88083 0x130402081d1070e) (w 0xd04311830d063a 0x14b40fe80270aa2 0x12242a0801d0a7a 0x12dc22b84fb09ba))) (q (q (w 0x9e28484c90b0e 0x1062a68555026e 0x197204ec06d04f9 0xbc4117809d0522) (w 0x16242ab8587096e 0x153a04ec0170b1e 0x17e4093816900fe 0x1042a8809d03a2)) (q (w 0x161c27d84b7004e 0x15342a0805b08ae 0x5c05485550002 0x14f417180b8804f) (w 0x3da020c6cf003a 0x3f417182e104a6 0x14f402083dd0292 0x16e2c384a1003a)))) (q (q (q (w 0x1e622b84fb00f1 0x1fe2f183210785 0xac4005806b03e9 0x1ae002858f0576) (w 0x13ec1f483d500fd 0x1e403581d108ae 0x2ec2c782930c72 0x2542ab805b0a5a)) (q (w 0x15342aa80db01ba 0x23c00e80f301da 0xf4013405b8aaa 0x10ec198406b802e) (w 0x184416a805f010e 0x1e6256844301d2 0x8e414483670181 0xec21d8499094a))) (q (q (w 0x2840a480fd04a6 0x13f403c80df014a 0x7429e81fd0082 0x13242c384a101e6) (w 0x17e425e854d0a12 0x38c296403b83a2 0x155402d806b0076 0x400b802705d6)) (q (w 0x127425582d2802f 0x30c36f80030952 0x14f40fe80db01ba 0x1bbc2cb4003803a) (w 0xdb428181a50392 0x9e2cd85d702b2 0xdb201dc34f0261 0xec11381590d2e))))) (q (q (q (q (w 0x9e00b834f004e 0x166c20283ef0529 0x16e0b782268083 0x104035c5b7002d) (w 0x9e00b834f004e 0x1d22020c67d03e9 0x5c332804104ba 0x9d406c82268083)) (q (w 0x53c1134079869e 0x121403c80410076 0x9e00b8027064a 0x1ac02d867d0529) (w 0x402013c017004e 0xfc31b81190722 0x16ca01dc349063e 0xd6c0a24041869e))) (q (q (w 0x34a03cc01700d7 0x9c01d80790506 0x16c00b403b802e 0x15e414a405b8076) (w 0x5c013803b00b6 0x127c00780bc804f 0x14b42a0855100ae 0x18405e4027804e)) (q (w 0x16e0b081ea8077 0x10342b281d10bf5 0x16e0d4805a80f3 0x155a030c06101cd) (w 0x2ac262810100a2 0x154407a81bf0dea 0x148405e85110c82 0x26c051805d00be)))) (q (q (q (w 0x10c24f815f0912 0x2a422884570846 0x10e00b852d0a82 0x158a02ec73b0e41) (w 0xa741e2407f811a 0xcec16c809b0206 0x21e1aa82070cce 0x5bc1c584490b19)) (q (w 0x44c04c408f869e 0x5f437880c30346 0x27601880110133 0x6e00d817907a5) (w 0x6941e986db016d 0x40c0d181a102ea 0x9040fa86790052 0x5c2014c31f049a))) (q (q (w 0xd1427040a1837a 0xf1c0f280830312 0x139426481c30796 0x26c21184450a12) (w 0x115c27d80a08107 0x4e409580828143 0x17ec0be83970632 0x92041c4550146)) (q (w 0xe5c04f80330272 0x150a007c00f0bf6 0x34410c40218042 0x96236847703ea) (w 0x24e2d680930965 0xc7a04fc01d0a79 0x92051c3170e8e 0x16ec2a340258ae6)))))) (q (q (q (q (q (w 0x54c1bd40a58c02 0x7d42e2824708da 0x2ae191839308de 0x2ec02c86850151) (w 0x2ac29e84930bfa 0x2ae00b84230b0a 0x172438080710015 0x11842a38425012e)) (q (w 0xbdc1ca836f041a 0x63c1e785dd04c6 0x3ec12c4071824a 0x1c626980710392) (w 0x1c429e80fb0091 0x252024c0170156 0x124021807182be 0x11c04a80a88093))) (q (q (w 0x162406a809f014e 0x3c42c480a50092 0x155a024c0170092 0x25e1b28095811a) (w 0x141409385a506e9 0x1240be80a58aae 0x3c22a40ab8646 0x1614046874b0e9a)) (q (w 0x14c29e400f8846 0x334107800a80a7 0x57c2948053000a 0xfaa002c4230b0a) (w 0x13fc0cc802b009a 0x18fc2628115034e 0x12241b2800503a2 0x136211844508ae)))) (q (q (q (w 0x14f404d80910a25 0x2cc02c8455017e 0x1242b2874b0e9a 0x14e21185850156) (w 0xe9c048c0130659 0x15dc26b839f00c6 0xfac0158031081a 0x74431f85090992)) (q (w 0x5ec22b8489098a 0x69c27f81970332 0x74431f84c5022a 0xd94133804d00a6) (w 0x111422b84890092 0x24429740318846 0xe7c02b8063074e 0x18fc28484c90732))) (q (q (w 0x131401580c707d6 0x1360e884570912 0x18400381570e51 0x31c026855b0a66) (w 0x142426485850056 0x13fc0bd8199032e 0x4542118445034e 0x115c24484c50c7e)) (q (w 0xc41b2855703a2 0x2ac00b804907f6 0x163c0368024800f 0x1dc1974025803a) (w 0xcc03181070026 0x7fc30185f902f6 0x108c22280a70152 0x1cc0e885090992))))) (q (q (q (q (w 0x15342ab858f0a82 0x94133809f0092 0x2242674013800e 0x68c0838002804b) (w 0x79c1e68175097a 0x7440538195053a 0x115c27d836505d6 0x7f42ab842308f6)) (q (w 0xe04f852d0a9a 0xca4258834305d1 0x19c14f805f0876 0x12540ca86030c22) (w 0x29c05481ff018a 0x7f400185410aa2 0x155c078852d0162 0x2ac02483fb0a9a))) (q (q (w 0x11142c28007013e 0x161c25b84ad0846 0x4c00b85090992 0x99c13680048007) (w 0x62c1b2800f011a 0x62003c0170006 0x4e22b84fb0912 0x2cc22a802f0a79)) (q (w 0x108c2c280050e9a 0xc133814d04da 0x5cc1d74005802e 0x18fc2628159034a) (w 0x53422b8489000a 0x1600380170006 0x102a003c1ab01fd 0x1200cc1730d0e)))) (q (q (w 0x196a002c003026e 0x5b409e81c907e2 0x16a409386c10382 0x108c22280950baa) (w 0x5c0be832306ca 0x174052402b8006 0xac2c7817d02de 0x3a015c3230006)) (q (w 0xac25d800f86ca 0x59c00280030646 0x7bc17f402b8056 0x57c0d2851f0032) (w 0x12240028539098a 0x5c001808b08ae 0x33 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031847),(1,16108052710),(2,15772467407),(3,27489938391065),(4,7342539321923665311814897436655648),(7,1135036313344303136),(9,16711131168),(10,16644923623),(11,248),(12,8671005662961958764576),(13,8338860649461973041266),(14,1761313),(15,1058472920454709362),(16,8486484176829505863706),(17,1630371791766306861),(18,13208990287231324053574),(19,127008224428064),(20,421989185740118776859652465369344268714006),(21,15772467315),(22,7342539321923665311814897101152296),(26,307045401760595823043713237024),(28,986406526162911346),(29,62127708831759),(30,14697857057),(31,1085496717980836020),(32,1139547611097522290),(33,14631419936),(34,5111763978252034891167108829372530),(35,63224133402646),(37,170432020537382),(39,1139547610426335346),(40,16980517037),(43,62127708831766),(45,175929444081696),(50,8388870169),(52,7674638256168789745799),(53,1121528813870252146),(55,72544182771079783263895584),(56,16980336672),(58,1058472920723660914),(60,1135039062123372656),(61,139104932995303),(63,1135035756676202528),(64,34458186293667916167774230),(65,64984006064388860014755866),(66,15503909071),(67,9187518998432269099106),(69,1139547611097423986),(71,623997044324473761918780317810),(73,1139547610090471538),(75,138554236624928),(76,93695994230652721111842822),(78,93695994230659318517252111),(79,704545),(80,4612203994514123972635),(81,13651649087466327728215),(84,1785883),(87,1121528813870243985),(90,7718232120),(107,371),(112,1623493640064728121350),(120,1245217),(125,139104931954745),(126,463918595677175822),(134,127008761307271),(135,1414189110893363245),(140,136904701657257),(141,16913400042),(142,132506990575761),(144,129207784661197),(145,93695514408154967579131944),(151,5301993504),(160,16174932113),(179,14630674465),(195,767558189237580618183309672458),(200,3758358550),(201,3501536899980256258043176708946773079834984474),(206,1121520566727778418),(215,416),(217,129208119345175),(218,1121520566324584562),(219,136904768290968),(235,15503843351),(258,16980336673),(266,8523413693231168536710),(271,61484056214735868180431193447038656556),(276,1080992017700995275),(300,4026990624),(313,175932329885728),(327,517967839324946482),(354,921139219441970303187357696050),(383,14698479773),(389,517972787127312463),(399,129208120270962),(402,15705333875),(405,26105569286),(420,1121525515335147634),(424,9335174029561348718773),(425,1139543212648358057),(427,136904701190297),(438,3758489632),(443,1058470171139219629),(452,1121528812594897041),(479,3948067152569081397327),(499,136905641074802),(501,2147663886),(515,1121530463808970936),(518,131956025983003),(520,170432020283430),(524,129207784562827),(529,432),(537,8486466158039661658246),(546,3547451),(555,413),(559,3186987),(566,1058466322848489614),(573,3547447),(585,157236001505306),(606,4026941466),(610,175930249510944),(612,3449191),(615,136905574072434),(617,139104932872306),(618,3416427),(626,3449203),(633,1058473471284658290),(635,616562451916671906465533198450),(639,94904587819736584939773992),(642,8389017642),(644,420),(699,126458467762203),(706,3547423),(708,1277985),(711,1179681),(724,16980336840),(726,1139547610090455154),(729,139104932921458),(731,1135044011470151795),(733,136901345615986),(737,139103993348269),(738,981902930159935603),(749,13355960682153647882282),(758,1139547610694869106),(763,1121525515335049330),(765,7718010906),(766,157236001505294),(773,138554371817644),(777,170430141235250),(791,1121528264047263861),(802,139104932921525),(810,1135039063265132746),(814,16980181149),(818,1121523315976626377),(828,127008761258150),(836,1121523315976560841),(846,1139547610560651483),(849,9298240006267967594703),(856,9298240006267967209642),(863,157236270391328),(890,136905372278937),(898,8744693534779314937998),(905,139104932503705),(918,213309081354280),(921,1121498023584923801),(931,1666395090623094871),(934,138553095847963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xbe04580450071 0x13fc29e81990101 0x14640d481a7005e 0x4bc03281d1098a) (w 0x22c00c854d0aae 0xac002836505d6 0x111422b84890006 0x1402180170846)) (q (w 0xf9c1c481008033 0x132401285bb0dea 0x3c429681fd0a12 0x6404f854d0b1e) (w 0x1400b80030056 0x72c08881228007 0x9641b68411039a 0x160be842308f6))) (q (q (w 0x6da00ac0150005 0x5200cc7130d3a 0x21c2d440258e26 0xae18b8003002a) (w 0xbe0018085004d 0x4642e180190201 0xcea00cc003002a 0xd54101846d02aa)) (q (w 0x29c02b852d0b52 0xc00c802b0a7a 0x40200cc551002a 0x5408c85c3004a) (w 0x2a400385190006 0xa84147400782fa 0x1c18b802f0a7a 0x1e0be80190a82)))) (q (q (q (w 0x1441a986450201 0xc00a8007069e 0x6638980f0800f 0x46400c85c30201) (w 0x660038003002a 0x28a012c205000d 0x64012854101ae 0x1e003809f0006)) (q (w 0x10240d282ff04e5 0x6600a84570912 0x163c07880690429 0xfcc00c80eb003a) (w 0xce433c822903ea 0x4640a8814b0202 0x1a8c35883a306e6 0x16dc0018007002a))) (q (q (w 0x4840018007002a 0x9600380968033 0xf541ab87330811 0x940be80f1078e) (w 0x13940018019062e 0x3a00cc0150a12 0x3e00c8167000e 0x12c30981130e59)) (q (w 0x27c1b2812d08be 0x12f401b847b02fa 0x155c0e885050846 0x3c09a800702fa) (w 0xddc0fa4007804a 0x6c00f81b509ee 0x17dc08684190016 0x17b418f86890d46))))) (q (q (q (q (w 0xc00380150017 0x154401d852c801f 0x1c00781b307d6 0xa432a400f8006) (w 0x3ac18f85ed00ea 0x108c23d8003000e 0x64a00cc015001e 0x111400c85410152)) (q (w 0x155c0d981d10846 0xc7c2f6858f01e2 0x54003801d0016 0x1aa005c00f0006) (w 0xfc1f381f50446 0xd3c1a484cf09e6 0x54003831f0016 0x4a42ed40038006))) (q (q (w 0x10cc0708099045e 0x12c02c80c70022 0x161405385fd0926 0x6bc26a842308f6) (w 0x8c16240078a7a 0x69c27480e10632 0x184c19580c70132 0x161405385fd0926)) (q (w 0x6bc26a842308f6 0x2e28484e502fa 0x1fc22b848900b6 0x56001811a801f) (w 0x18bc1e3401980e2 0x1424272817d0632 0x240ee85fa8037 0x156c2af806f081a)))) (q (q (q (w 0x7e00181af09aa 0x17142a6801b0a9d 0x2c2a2401b8006 0x17f402586bf0022) (w 0x7c02d801b0a7a 0x11ec2c284570912 0x103c1fd80030846 0x1d32005c019002e)) (q (w 0x82008c0830142 0x3a008c0110aee 0x4429e8007001a 0x122403f807900b6) (w 0x5c1fd800308ae 0x64021800b0032 0x61c0638046800f 0x27c211847b014e))) (q (q (w 0x1354011800b82fa 0xf2c15283c7035e 0x5f428484e50632 0x1d1c2a0803d013e) (w 0x27c2a7854d0632 0xc28484e5000e 0x17f404e8492800f 0x9a006c04b014e)) (q (w 0xc9433280850b52 0x3e00380010006 0x1614007800d0a79 0x1c193842308f6) (w 0x60008006801b 0x162400086890cb9 0xc0068007064a 0xc2c10285408003)))))) (q (q (q (q (w 0x3404f854f0a5a 0x600a80010006 0x16b4049818d06a1 0x16ca003c0010006) (w 0x642006c65d06aa 0xc003832103ae 0x3e00b800101f6 0xc84007804f004d)) (q (w 0x5c0008003000e 0x3c0068588801f 0x5c00383210002 0x6001811b0006) (w 0x135400280090a9d 0xc2a74005835e 0x26087821e800f 0x108c2228319006a))) (q (q (w 0x1424272817d0992 0x14003854d0352 0xfec20783a50006 0x22003c0170002) (w 0x108c2228319005a 0x5f40d784d50992 0x260d4850909ca 0xc190800709a5)) (q (w 0x6942034007802e 0x40408183f10822 0x14419281190672 0xc0038041069e) (w 0x5c000842308f6 0x1c05a809e800f 0x1c004854c800f 0xfec2078001074a)))) (q (q (q (w 0x134c001854f002e 0x1ec00b80030642 0x12003c001002e 0x1622b8489098a) (w 0x1400980090ab9 0x41fd83a500fe 0x1600b8003000e 0xf1c1e582a50015)) (q (w 0x155c2a683190046 0x1394002854f013e 0x1c0d784d50a12 0x155a002c17d0006) (w 0x2600b8013000e 0x67408e83890c15 0x1541d0400b8b1e 0xeec02c870500fa))) (q (q (w 0xefc119828301fa 0x5bc296800b0a82 0x16242c7854d0282 0x153c04f80eb0642) (w 0xc00380050002 0x23a001c0170012 0x16da002c58f015e 0x400b8003000e)) (q (w 0x2400e80048017 0x400180070016 0x2e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1777,(R Z3096 u59 59),(R u1 Z9 1)⟩,⟨Z405,(R (R Z2010 u111 111) u119 119),Z3594,Z405⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u110 Z2365 110),Z3879,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1271,Z2756,Z1271,Z1271⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z1811 34),(R u63 Z3235 63),(R u65 Z129 65)⟩,⟨(R u15 Z525 15),Z2076,Z3686,(R u15 Z525 15)⟩,⟨(R u82 Z1010 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3952 u48 48) u112 112),(R u82 Z1010 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2804 u114 114),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1886,Z3335,(R u65 Z231 65)⟩,⟨(R u29 Z628 29),Z2117,Z3773,(R u29 Z628 29)⟩,⟨(R u82 Z1109 82),Z2652,(R (R Z4124 u48 48) u112 112),(R u82 Z1109 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2912,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1944 98),Z3496,(R u15 Z318 15)⟩,⟨(R u15 Z735 15),Z2226,Z3833,(R u15 Z735 15)⟩,⟨(R u32 Z1200 32),(R Z2697 u114 114),Z4160,(R u32 Z1200 32)⟩,⟨(R u32 Z1620 32),(R Z2990 u50 50),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1781,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R Z2037 u48 48),Z3614,(R u65 Z443 65)⟩,⟨(R (R Z940 u17 17) u23 23),(R (R u110 Z2381 110) u112 112),Z3883,(R (R Z940 u17 17) u23 23)⟩,⟨(R u18 Z1306 18),Z2768,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z185,(R u98 Z1837 98),(R u63 (R u32 Z3268 32) 63),Z185⟩,⟨Z542,(R Z2089 u33 33),Z3706,Z542⟩,⟨(R u29 Z1032 29),(R (R Z2615 u55 55) u59 59),Z3960,(R u29 Z1032 29)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z2880 u55 55),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1893,Z3385,(R u65 Z238 65)⟩,⟨(R u15 Z633 15),(R u110 (R u98 Z2148 98) 110),Z3787,(R u15 Z633 15)⟩,⟨(R u82 Z1121 82),Z2664,Z4131,(R u82 Z1121 82)⟩,⟨Z1500,(R (R Z2935 u59 59) u61 61),Z1500,Z1500⟩⟩,⟨⟨(R u87 Z332 87),Z1971,Z3517,(R u87 Z332 87)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2249 u48 48),Z3842,(R (R u15 Z750 15) u31 31)⟩,⟨(R u87 Z1212 87),(R (R Z2721 u55 55) u61 61),Z4167,(R u87 Z1212 87)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z2995,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1791,Z3195,(R u1 Z100 1)⟩,⟨(R u65 Z450 65),Z2044,Z3620,(R u65 Z450 65)⟩,⟨(R u18 Z971 18),(R u63 Z2399 63),(R (R Z3909 u48 48) u112 112),(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z2783,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1854,Z3317,(R u1 Z205 1)⟩,⟨Z565,Z2096,Z3732,Z565⟩,⟨(R u87 Z1065 87),Z2623,Z4109,(R u87 Z1065 87)⟩,⟨(R u32 Z1412 32),Z2898,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z277,(R Z1903 u97 97),Z3464,Z277⟩,⟨(R (R Z665 u79 79) u93 93),Z2170,Z3800,(R (R Z665 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2679,(R (R Z4137 u48 48) u112 112),(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z2961 u123 123) u125 125),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u87 Z345 87),(R Z1984 u55 55),Z3572,(R u87 Z345 87)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2300 u46 46) u61 61),Z3858,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1224,Z2736,Z1224,Z1224⟩,⟨(R u98 Z1736 98),Z3004,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1796 u97 97),(R (R Z3201 u46 46) u61 61),(R u65 Z118 65)⟩,⟨Z498,(R Z2058 u112 112),Z3670,Z498⟩,⟨(R u82 Z998 82),Z2499,(R (R Z3931 u48 48) u112 112),(R u82 Z998 82)⟩,⟨(R u27 Z1344 27),Z2793,(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1877 u33 33),Z3325,(R u1 Z212 1)⟩,⟨(R Z617 u108 108),Z2106,Z3741,(R Z617 u108 108)⟩,⟨(R u18 Z1081 18),(R (R Z2642 u119 119) u123 123),Z4113,(R u18 Z1081 18)⟩,⟨(R u29 Z1452 29),(R (R Z2907 u119 119) u128 128),(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨Z300,(R u110 (R u98 Z1936 98) 110),Z3489,Z300⟩,⟨Z718,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3817,Z718⟩,⟨Z1182,Z2690,Z4153,Z1182⟩,⟨Z1546,Z2968,Z1546,Z1546⟩⟩,⟨⟨Z401,(R (R Z2005 u111 111) u119 119),Z3578,Z401⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u110 Z2361 110),Z3868,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 Z1242 29),(R (R Z2750 u119 119) u125 125),(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨Z1752,(R Z3017 u114 114),Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1778,Z3112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z421 1),Z2011,Z3595,(R u1 Z421 1)⟩,⟨Z917,(R u110 Z2374 110),Z3880,Z917⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2757,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1826 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z130 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2077,Z3690,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u82 Z1011 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3955,(R u82 Z1011 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2805 u114 114),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1887,Z3337,(R u65 Z232 65)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u34 Z2119 34),Z3774,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1113 82),Z2653,Z4127,(R u82 Z1113 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2932,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z323 u23 23),(R u110 (R u98 Z1948 98) 110),Z3498,(R Z323 u23 23)⟩,⟨(R (R u15 Z747 15) u31 31),Z2231,Z3835,(R (R u15 Z747 15) u31 31)⟩,⟨(R u32 Z1202 32),(R Z2699 u114 114),Z4161,(R u32 Z1202 32)⟩,⟨(R u32 Z1623 32),(R Z2991 u50 50),(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1782,(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),Z2040,Z3615,(R u65 Z446 65)⟩,⟨(R u87 Z950 87),(R u63 Z2394 63),Z3884,(R u87 Z950 87)⟩,⟨(R u82 Z1316 82),(R Z2779 u50 50),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),(R u63 Z3269 63),(R Z190 u66 66)⟩,⟨Z547,Z2091,Z3719,Z547⟩,⟨(R u29 Z1043 29),(R (R Z2616 u55 55) u59 59),Z4104,(R u29 Z1043 29)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z2881 u55 55),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1894,Z3460,(R u65 Z239 65)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2151 98),Z3789,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2665,Z4132,(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2938 u59 59) u61 61),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨Z333,(R Z1979 u55 55),Z3521,Z333⟩,⟨Z777,Z2276,Z3847,Z777⟩,⟨(R u87 Z1214 87),(R (R Z2722 u55 55) u61 61),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z2997,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1792,(R (R Z3198 u46 46) u61 61),(R u1 Z101 1)⟩,⟨(R u65 Z452 65),Z2047,Z3633,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),(R u63 (R u15 Z2401 15) 63),Z3917,(R u18 Z972 18)⟩,⟨(R u82 Z1328 82),Z2787,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1866,Z3318,(R u1 Z206 1)⟩,⟨(R Z613 u108 108),Z2100,Z3733,(R Z613 u108 108)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2630,Z4110,(R (R Z1074 u81 81) u93 93)⟩,⟨Z1436,Z2901,Z1436,Z1436⟩⟩,⟨⟨Z287,(R u34 Z1906 34),Z3465,Z287⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2195 u59 59),Z3801,(R (R Z670 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z2680,(R (R Z4138 u48 48) u112 112),(R u95 (R u87 Z1169 87) 95)⟩,⟨(R u29 Z1509 29),(R (R Z2964 u123 123) u125 125),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨Z353,Z1985,Z3574,Z353⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2302 u61 61),Z3860,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1227,(R (R Z2747 u119 119) u125 125),Z1227,Z1227⟩,⟨(R u98 Z1739 98),Z3007,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1799,(R u110 Z3220 110),(R u65 Z125 65)⟩,⟨Z512,(R Z2059 u112 112),Z3682,Z512⟩,⟨(R u82 Z1000 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3938,(R u82 Z1000 82)⟩,⟨(R u27 Z1355 27),Z2794,(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R u1 Z213 1),Z1880,Z3327,(R u1 Z213 1)⟩,⟨Z618,Z2109,Z3756,Z618⟩,⟨(R u18 Z1087 18),(R (R Z2645 u119 119) u123 123),Z4114,(R u18 Z1087 18)⟩,⟨(R u29 Z1453 29),(R (R Z2909 u119 119) u128 128),(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1937 98),Z3491,(R u15 Z302 15)⟩,⟨(R u15 Z725 15),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3823,(R u15 Z725 15)⟩,⟨(R u32 Z1196 32),Z2691,Z4154,(R u32 Z1196 32)⟩,⟨(R (R Z1547 u93 93) u96 96),Z2969,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨Z402,(R Z2006 u111 111),Z3579,Z402⟩,⟨(R u82 Z906 82),(R u110 Z2362 110),Z3873,(R u82 Z906 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R Z2752 u119 119) u125 125),(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1754,Z3071,Z1754,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1779,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u1 Z424 1),Z2014,Z3596,(R u1 Z424 1)⟩,⟨(R u27 Z926 27),(R u110 Z2375 110),Z3881,(R u27 Z926 27)⟩,⟨(R u18 Z1297 18),Z2762,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z172,(R u98 Z1828 98),(R u63 Z3265 63),Z172⟩,⟨(R u15 Z530 15),Z2080,Z3696,(R u15 Z530 15)⟩,⟨(R u82 Z1012 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3956,(R u82 Z1012 82)⟩,⟨Z1394,Z2859,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),Z1888,Z3339,(R u65 Z233 65)⟩,⟨(R u15 Z631 15),(R u34 Z2125 34),Z3784,(R u15 Z631 15)⟩,⟨(R u82 Z1115 82),Z2654,Z4128,(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1950 98),Z3500,(R u87 Z329 87)⟩,⟨(R (R u15 Z748 15) u31 31),Z2233,Z3837,(R (R u15 Z748 15) u31 31)⟩,⟨(R Z1205 u23 23),Z2700,Z4164,(R Z1205 u23 23)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z2992,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩⟩,⟨⟨⟨Z88,Z1789,(R (R Z3123 u108 108) u128 128),Z88⟩,⟨(R u65 Z447 65),Z2041,Z3616,(R u65 Z447 65)⟩,⟨(R u87 Z962 87),(R u63 Z2396 63),Z3885,(R u87 Z962 87)⟩,⟨(R u82 Z1319 82),Z2781,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1850 u108 108),(R u63 (R u32 Z3271 32) 63),(R Z191 u66 66)⟩,⟨(R (R Z559 u79 79) u91 91),Z2093,Z3722,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z2619 u55 55) u59 59),(R (R Z4105 u48 48) u112 112),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z2884 u55 55),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨Z244,Z1898,Z3462,Z244⟩,⟨Z651,(R u110 (R u98 Z2160 98) 110),Z3791,Z651⟩,⟨(R u87 Z1158 87),(R Z2673 u50 50),(R (R Z4135 u48 48) u112 112),(R u87 Z1158 87)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z2959 u123 123) u125 125),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R u87 Z336 87),(R Z1982 u55 55),Z3524,(R u87 Z336 87)⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z2297 u46 46) u61 61),Z3849,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u87 Z1215 87),(R (R Z2726 u55 55) u61 61),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2998,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1794 u97 97),(R Z3199 u61 61),(R u1 Z102 1)⟩,⟨Z486,Z2053,Z3639,Z486⟩,⟨(R u18 Z981 18),(R u63 (R u15 Z2402 15) 63),Z3918,(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),Z2788,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1868,Z3319,(R u1 Z207 1)⟩,⟨(R Z614 u108 108),Z2102,Z3735,(R Z614 u108 108)⟩,⟨Z1076,Z2636,Z4111,Z1076⟩,⟨Z1440,Z2904,Z1440,Z1440⟩⟩,⟨⟨Z288,(R u34 Z1911 34),Z3467,Z288⟩,⟨Z671,(R Z2196 u59 59),Z3803,Z671⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2681,(R (R Z4139 u48 48) u112 112),(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u29 Z1510 29),Z2965,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨Z382,Z1988,Z3575,Z382⟩,⟨Z814,(R u110 Z2307 110),Z3861,Z814⟩,⟨Z1235,(R (R Z2748 u119 119) u125 125),Z1235,Z1235⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3015 u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1801 34),(R u110 Z3223 110),(R u65 Z127 65)⟩,⟨(R u27 (R u15 Z518 15) 27),Z2064,Z3683,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z1007 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3939,(R u82 Z1007 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2795,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),Z1881,Z3328,(R u65 Z226 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z2112 u97 97),Z3763,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1103 82),(R (R Z2646 u119 119) u123 123),(R (R Z4115 u48 48) u112 112),(R u82 Z1103 82)⟩,⟨(R u29 Z1455 29),(R (R Z2910 u119 119) u128 128),(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩,⟨⟨(R u15 Z309 15),(R u110 (R u98 Z1942 98) 110),Z3493,(R u15 Z309 15)⟩,⟨(R u15 Z726 15),(R (R Z2220 u108 108) u123 123),Z3826,(R u15 Z726 15)⟩,⟨(R u32 Z1197 32),Z2692,Z4157,(R u32 Z1197 32)⟩,⟨(R u32 Z1617 32),Z2977,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z403,(R (R Z2008 u111 111) u119 119),Z3589,Z403⟩,⟨(R u82 Z907 82),(R u110 Z2363 110),Z3874,(R u82 Z907 82)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2753,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1763,(R Z3092 u59 59),Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1780,(R (R Z3119 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u1 Z426 1),Z2017,Z3613,(R u1 Z426 1)⟩,⟨(R u27 Z937 27),(R (R u110 Z2377 110) u112 112),Z3882,(R u27 Z937 27)⟩,⟨(R u18 Z1303 18),Z2767,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z184,(R u98 Z1829 98),(R u63 Z3266 63),Z184⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z2086 u33 33),Z3697,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1023,Z2594,Z3959,Z1023⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2872,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1892,Z3341,(R u65 Z237 65)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u34 Z2131 34),Z3786,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1120 82),Z2656,Z4129,(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2934 u59 59) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z330,Z1958,Z3505,Z330⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2245 u48 48),Z3840,(R (R u15 Z749 15) u31 31)⟩,⟨(R u87 Z1211 87),Z2719,Z4166,(R u87 Z1211 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z2994,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1790,Z3177,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),Z2043,Z3619,(R u65 Z449 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R u63 (R u15 Z2398 15) 63),Z3886,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1323 82),Z2782,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z194,Z1852,(R u63 (R u32 Z3273 32) 63),Z194⟩,⟨(R (R Z564 u79 79) u91 91),Z2094,Z3726,(R (R Z564 u79 79) u91 91)⟩,⟨(R u87 Z1053 87),(R (R Z2620 u55 55) u59 59),Z4108,(R u87 Z1053 87)⟩,⟨(R u32 Z1407 32),Z2897,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z275,(R Z1900 u97 97),Z3463,Z275⟩,⟨Z653,(R u110 (R u98 Z2161 98) 110),Z3792,Z653⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2678,(R (R Z4136 u48 48) u112 112),(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z2960 u123 123) u125 125),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u87 Z342 87),(R Z1983 u55 55),Z3546,(R u87 Z342 87)⟩,⟨(R u15 Z782 15),(R (R Z2299 u46 46) u61 61),Z3854,(R u15 Z782 15)⟩,⟨(R u87 Z1218 87),Z2732,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u98 Z1735 98),Z3003,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1795 u97 97),(R (R Z3200 u46 46) u61 61),(R u1 Z104 1)⟩,⟨Z497,Z2056,Z3665,Z497⟩,⟨(R u18 Z983 18),Z2488,Z3929,(R u18 Z983 18)⟩,⟨(R u27 Z1343 27),Z2789,(R u27 Z1343 27),(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z211 1),Z1872,Z3321,(R u1 Z211 1)⟩,⟨(R Z616 u108 108),Z2103,Z3739,(R Z616 u108 108)⟩,⟨(R u18 Z1077 18),(R (R Z2641 u119 119) u123 123),Z4112,(R u18 Z1077 18)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z2906 u119 119) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1932 98),Z3488,(R Z298 u66 66)⟩,⟨(R u110 Z715 110),Z2211,Z3806,(R u110 Z715 110)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2682,(R (R Z4140 u48 48) u112 112),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1545,Z2966,Z1545,Z1545⟩⟩,⟨⟨Z400,Z1997,Z3577,Z400⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z2328 u111 111) u125 125),Z3866,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R Z2749 u119 119),(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1746,(R Z3016 u114 114),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1802 34),(R (R Z3225 u125 125) u128 128),(R u65 Z128 65)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2065,Z3684,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1009 82),Z2525,Z3949,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2802 u114 114),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z227 65),Z1882,Z3333,(R u65 Z227 65)⟩,⟨(R u15 Z622 15),(R Z2115 u97 97),Z3771,(R u15 Z622 15)⟩,⟨(R u82 Z1107 82),Z2647,Z4119,(R u82 Z1107 82)⟩,⟨(R (R u29 Z1468 29) u31 31),(R Z2911 u128 128),(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1943 98),Z3495,(R u15 Z315 15)⟩,⟨(R u15 Z729 15),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3830,(R u15 Z729 15)⟩,⟨(R u32 Z1199 32),(R Z2696 u114 114),Z4158,(R u32 Z1199 32)⟩,⟨(R u32 Z1618 32),Z2978,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z404,(R (R Z2009 u111 111) u119 119),Z3591,Z404⟩,⟨(R u82 Z910 82),(R u110 Z2364 110),Z3875,(R u82 Z910 82)⟩,⟨(R u29 Z1254 29),Z2755,(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨Z1764,(R Z3093 u59 59),Z1764,Z1764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
