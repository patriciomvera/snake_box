import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349106503696) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 12953551024) (lf 110016382146554406048989228)) (node (node (lf 43431850270731) (lf 14362001443) (lf 43431850270731) (lf 43431850270731)) (lf 15906250925) (lf 15906611405) (lf 14020102025498824900700)) (node (node (lf 30238650343447) (lf 639043) (lf 30238650343447) (lf 30238650343447)) (lf 100617462112403) (lf 119311441748167) (lf 3375405)) (node (lf 102815008776331) (lf 136901614297269) (lf 13060754226330580041762) (lf 3162467))) (node (node (node (lf 4764852231) (lf 131951596797976) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 56630687948871) (lf 132507057856721)) (node (node (lf 87420906365063) (lf 100067235512366) (lf 87420906365063) (lf 87420906365063)) (lf 97318524477583) (lf 62127843385361) (lf 3260675)) (node (node (lf 118208171548823) (lf 16643981390) (lf 118208171548823) (lf 118208171548823)) (lf 7852171285) (lf 14564384981) (lf 3473719)) (node (lf 10551960966121102983190) (lf 33539064487979) (lf 1612345848116068390) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 15435874332) (lf 40133852274697) (lf 40133852274697)) (lf 58827026571307) (lf 13490512009) (lf 68727597867061)) (node (node (lf 114910844559503) (lf 12214452278) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 118211795902611) (lf 3211543)) (node (node (lf 48929945346057) (lf 14630748250) (lf 48929945346057) (lf 48929945346057)) (lf 11437233557518980268054) (lf 12765570287955625000986) (lf 3547567)) (node (lf 18143888220177) (lf 35738222026797) (lf 66528037642281) (lf 3539321))) (node (node (node (lf 10403029131) (lf 10604027934) (lf 10403029131) (lf 10403029131)) (lf 8633913991695816810658) (lf 129206375243915) (lf 136905641107641)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 16443416787) (lf 3178785)) (node (node (lf 17044376608779) (lf 16242311280) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558581) (lf 14832853197) (lf 3195219)) (node (lf 1417379) (lf 105565801365676) (lf 59930564976683) (lf 86871082516496)))) (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 680003) (lf 132507057627309)) (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 43435743043599) (lf 1056863)) (node (node (lf 30238650327059) (lf 15704342595) (lf 30238650327059) (lf 30238650327059)) (lf 133602945163411) (lf 118761685926086) (lf 3457327)) (node (lf 120409073868939) (lf 136901614297257) (lf 133056343859362) (lf 3424615))) (node (node (node (lf 10134560903) (lf 10603446300) (lf 10134560903) (lf 10134560903)) (lf 12416524455) (lf 127008023060679) (lf 132506990739632)) (node (node (lf 96217938911367) (lf 117659421818926) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688270) (lf 16174948553) (lf 3350935)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 12148170901) (lf 136903762043033) (lf 3391803)) (node (lf 87421577519247) (lf 1414163272303001626) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 16643981340) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 15638143177) (lf 136905641320629)) (node (node (lf 936845489248256140) (lf 126456051843126) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737416572945) (lf 981902380739747986) (lf 3490073)) (node (node (lf 119307280507029) (lf 1982565) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 121510733439131) (lf 3342661)) (node (lf 10625612834976808763408) (lf 33539064438813) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 11476885643) (lf 16241639454) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 5436448843) (lf 136905573990584)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 14564368533) (lf 3195173)) (node (node (lf 50029725442067) (lf 1982588) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023607) (lf 6376087583) (lf 3424599)) (node (lf 1482925) (lf 35738222010401) (lf 1630362445917274154) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 1679561) (lf 1974385)) (node (node (lf 43433863536651) (lf 16107044899) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 12322848423038629232654) (lf 8658067521)) (node (node (lf 47832447049751) (lf 1015875) (lf 47832447049751) (lf 47832447049751)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3162419)) (node (lf 33537319477275) (lf 106115288604825) (lf 893029) (lf 3391851))) (node (node (node (lf 11208351879) (lf 12214255644) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 126457260597382) (lf 16443662563)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 1080978823225868432) (lf 3547567)) (node (node (lf 118208171532423) (lf 136353804124246) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 16711885001) (lf 3522875)) (node (lf 10671538318) (lf 12685107371) (lf 1044962122311188646) (lf 3309941))) (node (node (node (lf 1138699) (lf 95668115193886) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 50033081294923) (lf 136355885252788)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 6241820755) (lf 3490077)) (node (node (lf 119309428007061) (lf 131956831289446) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 68725718605909) (lf 3342667)) (node (lf 811043) (lf 68723839311925) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 15944059559947) (lf 11678277678) (lf 15944059559947) (lf 15944059559947)) (lf 4094042157) (lf 7315529805) (lf 1990875)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3326245)) (node (lf 50029859659795) (lf 35737953542169) (lf 14832836817) (lf 3359067)) (node (lf 56628540153895) (lf 11806492703664571351088) (lf 1062978719843958954) (lf 9664315408)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 1630279) (lf 13577380161132188991568)) (node (node (lf 43433863667727) (lf 16643981347) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 62127843434569) (lf 3162371)) (node (node (lf 100615582834835) (lf 15435874382) (lf 100615582834835) (lf 100615582834835)) (lf 3557187605) (lf 66526426882121) (lf 3506485)) (node (lf 18144022454295) (lf 9150418326558640242840) (lf 57731273482279) (lf 3244397))) (node (node (node (lf 13356032135) (lf 639004) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 99135754527527676485877768) (lf 16309182643)) (node (node (lf 82209907429036952849072140) (lf 11677958190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189333009) (lf 12470386349580669698066) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 128657491050586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 9150562459341049888920) (lf 3440961)) (node (lf 35736342749213) (lf 12550758555) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 2885902347) (lf 10603749406) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 58829174300683) (lf 13872528070710125199416)) (node (node (lf 3422773267) (lf 12482887738) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 7852466261) (lf 3440927)) (node (node (lf 972878684850667668) (lf 131957099724906) (lf 972878684850667668) (lf 972878684850667668)) (lf 828762948696850582) (lf 68725718605853) (lf 3457359)) (node (lf 1859747) (lf 68723570745373) (lf 1080992019110232232) (lf 3506559))) (node (node (node (lf 112709673787531) (lf 12483584058) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 14832738507) (lf 1794235)) (node (node (lf 116560313360530) (lf 131954281152576) (lf 116560313360530) (lf 116560313360530)) (lf 32439284424723) (lf 12617996333166656897094) (lf 3326247)) (node (lf 50031738707987) (lf 66524816023577) (lf 1802448) (lf 3490139)) (node (lf 88858040197222780681601030) (lf 106115557171377) (lf 68726792478797) (lf 126453501706256))))) (node (node (node (node (node (lf 155655) (lf 9664692240) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 12953518256) (lf 110016824868412175078228012)) (node (node (lf 25839664226311) (lf 14362632278) (lf 25839664226311) (lf 25839664226311)) (lf 12684992653) (lf 14832738445) (lf 14020102025498824900668)) (node (node (lf 47830836387863) (lf 14362001475) (lf 47830836387863) (lf 47830836387863)) (lf 133602945179827) (lf 119311441748119) (lf 3359023)) (node (lf 120407194820747) (lf 106115288719529) (lf 13060772240729089523746) (lf 3260771))) (node (node (node (lf 2617434119) (lf 16241590296) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 47834057990151) (lf 132507057856689)) (node (node (lf 96216999387271) (lf 102266258800686) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 16174948557) (lf 3285391)) (node (node (lf 100615582834823) (lf 1015886) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593337364) (lf 14564384969) (lf 3506487)) (node (lf 10551960966121102983182) (lf 33539064422427) (lf 1612345298024710182) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 15704342556) (lf 40134926016521) (lf 40134926016521)) (lf 58827831877675) (lf 14564335817) (lf 13724918087123332661300)) (node (node (lf 114910844559497) (lf 117659958689846) (lf 114910844559497) (lf 114910844559497)) (lf 35737416605713) (lf 133605361377491) (lf 3375385)) (node (node (lf 48932092846089) (lf 15435874405) (lf 48932092846089) (lf 48932092846089)) (lf 1396146674501828646) (lf 12765570287955624935450) (lf 3178821)) (node (lf 35736342732825) (lf 35738222026781) (lf 66527500509225) (lf 3187075))) (node (node (node (lf 10403045515) (lf 126454441230366) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 128657491853515) (lf 136904835801273)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 14295916693) (lf 3293473)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813337) (lf 121510666338508) (lf 3277139)) (node (lf 1482915) (lf 103916332548268) (lf 58830516477995) (lf 9663963152)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 811075) (lf 131957302050988)) (node (node (lf 43433863553039) (lf 15436374118) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 12322848423588720623686) (lf 25636634718)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3506479)) (node (lf 981886983952621714) (lf 136901614297241) (lf 133056612294818) (lf 3457383))) (node (node (node (lf 11208302727) (lf 286748) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 118210990497927) (lf 132506990543024)) (node (node (lf 711647915559436422) (lf 119858445107246) (lf 711647915559436422) (lf 711647915559436422)) (lf 96768768655502) (lf 14027399313) (lf 3449251)) (node (node (lf 118208171532435) (lf 128657222615126) (lf 118208171532435) (lf 118208171532435)) (lf 16443154611) (lf 16711885013) (lf 3440955)) (node (lf 87421510402190) (lf 1414163272302936090) (lf 127008828350631) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 1015836) (lf 110512261177481) (lf 110512261177481)) (lf 90067113590792198824411146) (lf 14564270217) (lf 134706483601589)) (node (node (lf 936845489248256136) (lf 128655075131446) (lf 936845489248256136) (lf 936845489248256136)) (lf 62126769446953) (lf 1089988771796639890) (lf 3522841)) (node (node (lf 101715094462601) (lf 16643981413) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957927) (lf 14698569883) (lf 3293511)) (node (lf 319523) (lf 68723570860077) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 6241755211) (lf 136904768684216)) (node (node (lf 14161240211) (lf 12483264570) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 16443482325) (lf 3227941)) (node (node (lf 50029725442059) (lf 16644014200) (lf 50029725442059) (lf 50029725442059)) (lf 31339772715033) (lf 6376054863) (lf 3473751)) (node (lf 98967590600866) (lf 35738221944865) (lf 1630361895557480490) (lf 102264245534736)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 1745097) (lf 62129722695729)) (node (node (lf 25840603750407) (lf 16107462768) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 1712209) (lf 8658034801)) (node (node (lf 47832446984199) (lf 14362001486) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 1777753) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 136902151184553) (lf 958565) (lf 3457387))) (node (node (node (lf 13355835527) (lf 12482723868) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 1646665) (lf 16443662547)) (node (node (lf 44531361898505) (lf 131953073193006) (lf 44531361898505) (lf 44531361898505)) (lf 26941189365777) (lf 1728595) (lf 3383707)) (node (node (lf 118209782210711) (lf 14362312790) (lf 118209782210711) (lf 118209782210711)) (lf 12685058197) (lf 14564270233) (lf 3350935)) (node (lf 87421510402190) (lf 12685107355) (lf 127558852591782) (lf 3342709))) (node (node (node (lf 1812062219) (lf 100066161770526) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 58829174317131) (lf 2039929)) (node (node (lf 1812127763) (lf 12214829110) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 7852433491) (lf 3522845)) (node (node (lf 119309428007049) (lf 16242229350) (lf 119309428007049) (lf 119309428007049)) (lf 828762948696850582) (lf 51133398294557) (lf 3359055)) (node (lf 1368227) (lf 68723839311917) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 12214255651) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 7315628109) (lf 1990843)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827363070096) (lf 1761367) (lf 3162407)) (node (lf 32437673615371) (lf 66524816023605) (lf 14765719760) (lf 3391835)) (node (lf 30239724199943) (lf 11806492703664571351072) (lf 1941613) (lf 117657408552976)))) (node (node (node (node (lf 2617319431) (lf 10201374744) (lf 2617319431) (lf 2617319431)) (lf 2751782921) (lf 47834058006599) (lf 13577380161132188991536)) (node (node (lf 81605370723237347941498886) (lf 16644333688) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360112928808026126) (lf 44535523123217) (lf 3187075)) (node (node (lf 118207768879251) (lf 15704342606) (lf 118207768879251) (lf 118207768879251)) (lf 7852171315) (lf 66526426882073) (lf 3359031)) (node (lf 18144022454287) (lf 9150449853405433495704) (lf 57731273252903) (lf 3260781))) (node (node (node (lf 13745036271623) (lf 14362001436) (lf 13745036271623) (lf 13745036271623)) (lf 1400875) (lf 14027399367) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072136) (lf 102266795671606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 12470404363979179180050) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 131956025983066) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772796967) (lf 1794139) (lf 3473729)) (node (lf 18144022437905) (lf 846779546229620890) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 5033385995) (lf 10603839518) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 58829979607051) (lf 13872528070710125068344)) (node (node (lf 5570453523) (lf 117660227125306) (lf 5570453523) (lf 5570453523)) (lf 97318524493969) (lf 7852499029) (lf 3473695)) (node (node (lf 972878684850667656) (lf 16242262122) (lf 972878684850667656) (lf 972878684850667656)) (lf 101167352037526) (lf 68725718556701) (lf 3490127)) (node (lf 434217) (lf 106115557187765) (lf 1117020816129196200) (lf 3539327))) (node (node (node (lf 112161729912970) (lf 12885426211) (lf 112161729912970) (lf 112161729912970)) (lf 15906218155) (lf 14832771277) (lf 133056612221114)) (node (node (lf 1237015) (lf 16241918016) (lf 1237015) (lf 1237015)) (lf 11289650596080848748562) (lf 12617996333166656897046) (lf 3522857)) (node (lf 50031738707979) (lf 66524279021593) (lf 1769680) (lf 3539291)) (node (lf 88859811084653856798556166) (lf 106115490054320) (lf 68726792478765) (lf 128652524994576))))) (node (node (node (node (node (lf 286727) (lf 10200776728) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 581699) (lf 132507057873101)) (node (node (lf 43431850270727) (lf 14630469667) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 44535523139599) (lf 14020102025498824769596)) (node (node (lf 30238247673863) (lf 14630469699) (lf 30238247673863) (lf 30238247673863)) (lf 102816619585683) (lf 119311441649815) (lf 3408175)) (node (lf 120409073901723) (lf 106115288719513) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 79187223900077411688054791) (lf 136349643374616) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 89464347826477860678582280) (lf 98531217785703672605851654) (lf 132506789224625)) (node (node (lf 96217938927759) (lf 105564793733166) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 14027432081) (lf 3293443)) (node (node (lf 118207768879239) (lf 119861129461846) (lf 118207768879239) (lf 118207768879239)) (lf 12416622771) (lf 16711885015) (lf 3522871)) (node (lf 10551960966121102950414) (lf 32439015923739) (lf 128108608643271) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 16107044892) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 15638077641) (lf 13724936101521842143284)) (node (node (lf 792713258540826760) (lf 119858981978166) (lf 792713258540826760) (lf 792713258540826760)) (lf 62126769446957) (lf 133605092909203) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 15704342629) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828630) (lf 12765570287405265141786) (lf 3260741)) (node (lf 35736342732817) (lf 68723839311931) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 11476787339) (lf 128653464518686) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 119860459298954) (lf 136905574121688)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 14832836821) (lf 3326241)) (node (node (lf 50029859676187) (lf 16107143280) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558569) (lf 6376087639) (lf 3293523)) (node (lf 1417385) (lf 1581121) (lf 1630362445917470794) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 696397) (lf 130307833036972)) (node (node (lf 25840603750411) (lf 15704342563) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 12322848423588720623630) (lf 8658067577)) (node (node (lf 47832446984211) (lf 1982531) (lf 47832446984211) (lf 47832446984211)) (lf 8929061901273753084066) (lf 118761685926038) (lf 3522863)) (node (lf 981886983952621706) (lf 106115288703129) (lf 827491) (lf 3342697))) (node (node (node (lf 13355786375) (lf 1335324) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 127008023044231) (lf 132506722107568)) (node (node (lf 783705509597364358) (lf 11677769774) (lf 783705509597364358) (lf 783705509597364358)) (lf 96218677297294) (lf 132505178546321) (lf 3482023)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 12685090997) (lf 14564368537) (lf 3473723)) (node (lf 10671571094) (lf 1414162721943142426) (lf 127558852821190) (lf 3178869))) (node (node (node (lf 900812294115631238) (lf 10603487262) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 15638012041) (lf 136905641074869)) (node (node (lf 936845489248239752) (lf 131953610063926) (lf 936845489248239752) (lf 936845489248239752)) (lf 62125695639569) (lf 1089990970819895442) (lf 3375389)) (node (node (lf 119307280507017) (lf 1015909) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957911) (lf 990912328639266970) (lf 3424585)) (node (lf 352291) (lf 68723570860061) (lf 132506789404841) (lf 3539325))) (node (node (node (lf 13624500363) (lf 10604216350) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 7315497035) (lf 1121530463204868280)) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (lf 132504104607913) (lf 14832803989) (lf 3260709)) (node (lf 50031738724379) (lf 66524279136297) (lf 6376054815) (lf 3490135)) (node (lf 1368103) (lf 35737953509409) (lf 15906726059) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 10201186328) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 1745101) (lf 70926084186193)) (node (node (lf 43432789794823) (lf 1982499) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 62127843434573) (lf 8658034753)) (node (node (lf 84023517546404981246148614) (lf 14630469710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639475) (lf 66526426882133) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 136902151184537) (lf 1892455) (lf 3506539))) (node (node (node (lf 11208417415) (lf 12885426204) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 7047028807) (lf 134706483585203)) (node (node (lf 26940249612303) (lf 16241770542) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688749) (lf 50033618231379) (lf 3424519)) (node (node (lf 118209782145159) (lf 14630559834) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 16711884953) (lf 3375425)) (node (lf 18144022470681) (lf 12550824107) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 2885804043) (lf 102265185058846) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 58829979639883) (lf 66528306077753)) (node (node (lf 3422740499) (lf 105565599039546) (lf 3422740499) (lf 3422740499)) (lf 97318524526737) (lf 5704933397) (lf 3359007)) (node (node (lf 828746454143238280) (lf 136354877866086) (lf 828746454143238280) (lf 828746454143238280)) (lf 101167352135846) (lf 68725718605901) (lf 3408207)) (node (lf 1400995) (lf 68723839311901) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 9887797121270329483274) (lf 12215148598) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 90673421238059478307651596) (lf 7315496973) (lf 1925339)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 48934106587207) (lf 3211559)) (node (lf 50029859659787) (lf 35737953443865) (lf 14765719760) (lf 3440987)) (node (lf 56628540203047) (lf 11806492703664571285536) (lf 68727060930667) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 56630151028807) (lf 13577380161132188794928)) (node (node (lf 87420906365067) (lf 1015843) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510375) (lf 62127843434513) (lf 3195139)) (node (node (lf 87421443301511) (lf 16107044942) (lf 87421443301511) (lf 87421443301511)) (lf 4094107701) (lf 66526426865689) (lf 3408183)) (node (lf 17044242358287) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 3309933))) (node (node (node (lf 40133852209159) (lf 14630469660) (lf 40133852209159) (lf 40133852209159)) (lf 32438747504683) (lf 14564270279) (lf 2007157)) (node (node (lf 97316511015049) (lf 105565330604086) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622097) (lf 120410953392339) (lf 3490065)) (node (node (lf 1253401) (lf 16242131034) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 51133398212635) (lf 3506497)) (node (lf 35736342749209) (lf 1548349) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 5033517067) (lf 117658348077086) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 99740291179273090748661770) (lf 13872528070709319761976)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 14564368595) (lf 3490079)) (node (node (lf 972878684850651272) (lf 136355146301546) (lf 972878684850651272) (lf 972878684850651272)) (lf 100617260679318) (lf 68725718491165) (lf 3539279)) (node (lf 10773348927599370633250) (lf 106115557187757) (lf 1117024664621220008) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 15906513101) (lf 68727329366077)) (node (node (lf 17044108140563) (lf 136352327729216) (lf 17044108140563) (lf 17044108140563)) (lf 11289668610479358230546) (lf 12617996333166656798742) (lf 3162411)) (node (lf 102815008776339) (lf 106115288719541) (lf 14765719760) (lf 3318163)) (node (lf 88859811120682653817520134) (lf 106115490054320) (lf 68727060930637) (lf 131951059927056))))) (node (node (node (node (node (lf 548871) (lf 86871619387416) (lf 548871) (lf 548871)) (lf 100617059360903) (lf 614467) (lf 132507057873069)) (node (node (lf 25840603766799) (lf 14631067738) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 44535523106831) (lf 14020102025498287898684)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 133603213631667) (lf 118211661586583) (lf 3440943)) (node (lf 120409073868947) (lf 136902151184567) (lf 128658297348258) (lf 3342691))) (node (node (node (lf 9597689991) (lf 10201563160) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 98531217821732469624815622) (lf 132506990739664)) (node (node (lf 96217938911371) (lf 11677581358) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 132505178579089) (lf 3326211)) (node (node (lf 118209782161559) (lf 14362124374) (lf 118209782161559) (lf 118209782161559)) (lf 12685058227) (lf 14564384921) (lf 3359035)) (node (lf 10551960965571011592206) (lf 1414163272303001642) (lf 128108608643239) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 1982492) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 14027399305) (lf 136905641320661)) (node (node (lf 936828446616682632) (lf 12214640694) (lf 936828446616682632) (lf 936828446616682632)) (lf 62125695672337) (lf 1089990970954121427) (lf 3424537)) (node (node (lf 84628054252200188107210760) (lf 16107044965) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 14832853203) (lf 3293509)) (node (lf 35736342700049) (lf 68723570860085) (lf 108807751456828358694338600) (lf 3375485))) (node (node (node (lf 13624270987) (lf 131951999451166) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 1679437) (lf 136905574121656)) (node (node (lf 14161207443) (lf 16241868858) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 16443449557) (lf 3178789)) (node (node (lf 32437539397651) (lf 16644980856) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558553) (lf 6376087631) (lf 3342675)) (node (lf 1482921) (lf 35738222010417) (lf 1630362445917470762) (lf 95667175669776)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 11953940565911115726914) (lf 131957301805228)) (node (node (lf 43432789794827) (lf 15704809578) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349391) (lf 12322848423588720590862) (lf 8658067569)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (lf 8929043885775664726162) (lf 118761685827734) (lf 3211569)) (node (lf 981886983751221386) (lf 136902151184565) (lf 860261) (lf 3359083))) (node (node (node (lf 10134610055) (lf 11677319196) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 117661167575174) (lf 1085497268139327664)) (node (node (lf 783713206178758790) (lf 126455514972206) (lf 783713206178758790) (lf 783713206178758790)) (lf 1450033) (lf 16174948497) (lf 3514795)) (node (node (lf 100615985488007) (lf 16242098262) (lf 100615985488007) (lf 100615985488007)) (lf 12416622741) (lf 136903762026649) (lf 3506491)) (node (lf 10671571086) (lf 12685107379) (lf 127558852821158) (lf 3277173))) (node (node (node (lf 900812294652502150) (lf 10940039198) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 1663051) (lf 134706416484532)) (node (node (lf 1204243) (lf 16241836086) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 1744981) (lf 3391773)) (node (node (lf 119309428007063) (lf 128658296356966) (lf 119309428007063) (lf 119309428007063)) (lf 101717107859607) (lf 1810525) (lf 3260747)) (node (lf 417827) (lf 35738221977629) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 11677319203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 6241787981) (lf 1990891)) (node (node (lf 7748434236364146507923) (lf 12885540928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 16443416725) (lf 3309861)) (node (lf 32437673615379) (lf 66524279136281) (lf 6375989279) (lf 3539287)) (node (lf 30239724216359) (lf 11806208974138999439392) (lf 15772442795) (lf 9664225296)))) (node (node (node (node (lf 89070240874630) (lf 117657945423896) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 14228750536) (lf 70926084186161)) (node (node (lf 43433863536647) (lf 1982627) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 44535523155985) (lf 8657969217)) (node (node (lf 87421443301523) (lf 827470) (lf 87421443301523) (lf 87421443301523)) (lf 4094074931) (lf 48934106603545) (lf 3326259)) (node (lf 1302559) (lf 9150449853405433594008) (lf 57731273482311) (lf 3539307))) (node (node (node (lf 13355901063) (lf 548892) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 7047094345) (lf 16309313715)) (node (node (lf 44532435656719) (lf 136351119769646) (lf 44532435656719) (lf 44532435656719)) (lf 35737416622121) (lf 50033618214931) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 126458467762266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3408193)) (node (lf 18144022470673) (lf 12550824091) (lf 1908841) (lf 3375481))) (node (node (node (lf 5033287691) (lf 105563719991326) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 50033081278475) (lf 13872528070710125199448)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 6241853525) (lf 3408159)) (node (node (lf 972861642219094152) (lf 15436054630) (lf 972861642219094152) (lf 972861642219094152)) (lf 101167352135830) (lf 51133398229021) (lf 3440975)) (node (lf 1466531) (lf 68723570810909) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 95117487743115) (lf 12482723875) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 14027432139) (lf 1925307)) (node (node (lf 99516071190675) (lf 128655746220096) (lf 99516071190675) (lf 99516071190675)) (lf 32439284441139) (lf 48934106587159) (lf 3309863)) (node (lf 50031738740763) (lf 66524816023593) (lf 1802456) (lf 3473755)) (node (lf 56628540137479) (lf 11806492703664302850080) (lf 62129722712141) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 128653061865496) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 43435608825863) (lf 13577380161131920359472)) (node (node (lf 96216999387275) (lf 1335420) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 62127843418129) (lf 3227907)) (node (node (lf 100615985504407) (lf 1982542) (lf 100615985504407) (lf 100615985504407)) (lf 7852204085) (lf 66526426767385) (lf 3424567)) (node (lf 86441664234464075638292494) (lf 1531963) (lf 1612345848116297766) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 827420) (lf 22541666230281) (lf 22541666230281)) (lf 25841543503883) (lf 15638012103) (lf 68727597867093)) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446959) (lf 133605092925651) (lf 3522833)) (node (node (lf 48930482233367) (lf 136354072559706) (lf 48930482233367) (lf 48930482233367)) (lf 30239992635415) (lf 12765570287955625001034) (lf 3522881)) (node (lf 35736342749201) (lf 35738222026805) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 9597722763) (lf 119857371365406) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 120410282221707) (lf 136905641238745)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 14832804051) (lf 3522847)) (node (node (lf 1269787) (lf 15704490090) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 14832853205) (lf 3162451)) (node (lf 1384611) (lf 105565801365684) (lf 1925227) (lf 9663905808))) (node (node (node (lf 25839664226315) (lf 1335374) (lf 25839664226315) (lf 25839664226315)) (lf 11879686285) (lf 14027432077) (lf 68726792364093)) (node (node (lf 17044108140551) (lf 12885917760) (lf 17044108140551) (lf 17044108140551)) (lf 102816619602099) (lf 12617996332616565440534) (lf 3244331)) (node (lf 120407194820755) (lf 101717107974297) (lf 1859683) (lf 3514795)) (node (lf 100617059377319) (lf 12953551032) (lf 68727060930605) (lf 16241524752))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22924b6c4c30a11 0x1fb24b7c2c1059e 0x25be4b787e7057e 0x25c6202840b0b39) (w 0x25ce0e581d10b3d 0x1b524bac443082d 0x25de39a86d58fa2 0x1cd2383c7bd0e0d)) (q (w 0x1ac439f49798fa2 0x25ee3de87ba8e7f 0x1ef43d2497d8e72 0x1eee30f87a58f76) (w 0x1c0a4bfc2cf07ed 0x16e432b49818fa2 0x1acc3e7868a9307 0x26163e887b68d67))) (q (q (w 0x1c9a4c3c7d10f9d 0x1ab43c547278fa2 0x261e4c387b69313 0x25e4381498b8d16) (w 0x26361af83568e07 0x25d24c7c22d0bb9 0x1f443d0499188ee 0x1b7a4cac7cf1327)) (q (w 0x1ed43cc49978d62 0x1af2301c6030dd6 0x7d414a46bd8efe 0x266e4c087a09333) (w 0x1f6a3ecc7d90d15 0x1b7e36f868b0d62 0x267638487a90db5 0x20f24cfc3c31089)))) (q (q (q (w 0xd5a4d0c3f30786 0x5dc0d149a381f6 0x269e1238296934b 0x1b9c388c7c30e21) (w 0x6ca4d4c1dd05f6 0xda41a149ab8266 0x10fc2d485da935b 0x26c61e283f0935f)) (q (w 0x26c24d9c3310ca1 0x26d615f82950e06 0x1a3432083c70d05 0xaec2e0861a936f) (w 0x26ee015804e9373 0x26f621d84430a1d 0x16e432e87a50c35 0x68a4dfc68d0bea))) (q (q (w 0xc9418549c1933a 0x271639387349387 0x16ba4e3c5c90c51 0x14a433549c98412) (w 0x27361c681ea9397 0x15ea4e7c53502b9 0x4840d849d18a66 0x47c09088c293a7)) (q (w 0x220c00b49d5835a 0x1d663d4875893af 0xbb420149d98fae 0x2776254857a93b7) (w 0x1c2c3adc77f0eb5 0x1aae355871e93bf 0x27863e487cb0e6d 0x1dc24f1c56510bd))))) (q (q (q (q (w 0x1abc39749e58fa2 0x27a63e5872893cf 0x279c3bc49eb8dae 0x221e443801693cf) (w 0x5a4f6c9e50f8d 0x21f400b49ef913e 0x21e643c801690fb 0x100c4f8c27d07c5)) (q (w 0x1aa43a449f387fe 0x27de378840f13eb 0x10023eac7d50d15 0xe444e649f98502) (w 0x159c2b58924939b 0x27f6356870893f7 0xd1a4ffc73b0532 0x440c54a0186be))) (q (q (w 0x15b4489418b831a 0x15ac42e418d90b6 0x1c6a0c6c18d0ade 0x25f432d471b8fa2) (w 0xd1c35787229407 0x1ef43b44a058dba 0x281e27e86d90ed3 0x5a504c6ab0db1)) (q (w 0x1ea43eb4a0b90ea 0xa64384c68b0e12 0xe1408f8154941b 0x1c36358870c941f) (w 0x1d5a508c76f0532 0xda449847578ed2 0xd72509c8f11186 0x1f2c3e44a158412)))) (q (q (q (w 0x286635786dc942f 0x7aa50dc5290cd1 0xb4c0f54a1d845a 0x288644f88b9143f) (w 0x22ec43a83dd1399 0xa64357870a90eb 0x1a8c38946af8dba 0x22e2351c6ed05fa)) (q (w 0x7aa36eca2105b2 0x1d0c20748839106 0x227e44f81ea939b 0x1aa60ee86a90de1) (w 0x6b2378c0a7035d 0x288e0be8a21822e 0x287250fc2d9143d 0x74c334866b0c92))) (q (q (w 0x74c0eb835c943b 0x289e17083fc944b 0x1c72301c60303b9 0x28ae1d48a2993d2) (w 0x5fc0d64a2d8692 0x28c63e88752945f 0x21b2519c7cb0ee5 0x1a3447e4a358d1a)) (q (w 0xe544e74a378d22 0x258c17088b6939f 0x23f251cc68f0d1a 0x1b6a51dc6930d2e) (w 0x28fe2478a3d8eb2 0x290649685c91251 0x290e10085cd0b65 0x7aa383c7070e3d)))))) (q (q (q (q (q (w 0x19a433583350466 0xb9c200471f84fa 0x209c3478820948b 0x74c0eb8354948f) (w 0x100c29a871f1493 0x3e238fc38507fe 0x29361998a4b89da 0x692527c32706a9)) (q (w 0x3745264a07940e 0x5740ad857701bb 0x15840c5806e94a3 0x293c50f4a5388f2) (w 0x3e250fca490412 0x13a41998a4981be 0x47c5078a51035a 0x2142507c38507fe))) (q (q (w 0x2172527c8a70ade 0x15a449249e393c6 0x16ca4f1c9e30ada 0x8241564a518412) (w 0xf141e1884a94ab 0xfd44bc87ce94af 0xf0c42047cf8d16 0xf0c4734a5991c2)) (q (w 0x19cc4344a5b908e 0x297e33788fa94bb 0x5a530c5b90b41 0x289400b487190e2) (w 0x292e06f8a4a944b 0x3e243fc87f002d 0x96415443298652 0xa644ce81a494c7)))) (q (q (q (w 0x299e260850c94cb 0x176a108c1d30421 0x29a63158629088a 0x238443181631081) (w 0x1b7e36f81a494d7 0x29b622184490c59 0x183a537c6ad0f4d 0x1f443c74a7188fa)) (q (w 0x18643d2865c8f1f 0xf3412383aa8f4b 0xe6c0f383968fa3 0x7940f48398872f) (w 0x29ce15e83f68737 0x18b4314847d0c19 0xf8a53bc23714eb 0x1edc32e4a79865a))) (q (q (w 0x124c315892c94f7 0x17d42dc87a494fb 0x285c3dc47a58d12 0x2a0632c868114ff) (w 0x2a0e1f989c50751 0x1a62542c7070535 0x243738a878f86 0xabc3154a8983ba)) (q (w 0x2a36123829a9517 0x132274c4e901f1 0x1c0c1fa4a8f8896 0xbd41a94a91852e) (w 0x1a6c34c80089527 0x1a6e50b87a28d33 0x1c1254ac27704c9 0x2a663948a978f96))))) (q (q (q (q (w 0x2a6e1b383691049 0xfcc4e2c9c50755 0xff254ec689078a 0x7940f382ed07c6) (w 0x23a412388b6953f 0x1ac635887309543 0x168a398c0fb0365 0x7642c44aa383ea)) (q (w 0x2a9639387c68b13 0x1d4a390c6ad0e41 0x1ab439d49939326 0x28a41a146ad8f4e) (w 0x2a9e1b488568f4f 0x2aa60348065035d 0x1e4a514ca29074d 0x1ea639687938f52))) (q (q (w 0x2aae13c827d0551 0x1e2a556c2270551 0x91c2f447218e42 0x2abe3e587908f17) (w 0x1ea61d587a90bcd 0xa5a558c6b1074d 0x2a5c3c8499b9336 0x2a5e2f986268f23)) (q (w 0x1d0c3afc7c30ebd 0x2ad622580cc9567 0x1ff24bfc68912fd 0xafc55bc8b3057a) (w 0x25bc55b4ab98516 0x2aee0f68346956f 0x23ea55ec5f50d0d 0x23f255fc8f30ce2)))) (q (q (q (w 0x17d430e4ac186de 0x2b162b38abe9587 0xd5a3c4c7bd0f11 0x105a563c2110452) (w 0x2b144774ac98ac2 0x2b2e1e68834958b 0x1442566c5210aed 0x105a567c0350072)) (q (w 0x26f42868ad189ca 0x26143a94ad388f6 0x1304290850a8ea7 0x18ac11985da8a17) (w 0x148c20b49858c4e 0x1c1c14a4ad58a42 0x14c420b4707868e 0x2a2e2f98a8a95af))) (q (q (w 0x235256cc1e50739 0x2b542874adb848e 0x2b7e26f841695bb 0x199433583310c9d) (w 0x2b8e2af8ac895c3 0xd74572c0e90359 0x2ba628d865a95cf 0x1ca639487cb0ea9)) (q (w 0x1c862d08721068d 0x199433482370bb1 0x2bb6119866a95d7 0x17a2577c25d0559) (w 0x166430d4af18f26 0x29c414289f88b33 0x2bce114821093f3 0x5a563cac706b9))))))) (q (q (q (q (q (q (w 0xabc201480b9016 0x100c196840095eb 0xbac02780c695ef 0x1d0a57cc09d0192) (w 0x1d0e2078009150e 0x3d407880410076 0x2a1e0e08145028e 0x2a2257dc32707fd)) (q (w 0x24fa57ec2f705f2 0x15da57fc9210ace 0x2c0e2868b0189be 0x21fa0efc1df002d) (w 0xe62582c8870ace 0x2c1e20083ff045e 0x6ba584c4a9082d 0x159c4604b0b813a))) (q (q (w 0x159c40c4b0d918a 0x11ec2bb4b0f902a 0x105429c8b118af6 0x15944894b138822) (w 0x6c24fdc9fb122a 0x275a58ac1af01c6 0x77258bc87f0ad6 0x9f41ff49f793ee)) (q (w 0x110c2bb4b198806 0x15ac4954b1b8af2 0x15ac3f84b1d9236 0x15ac4544b1f8fe6) (w 0x15ac48e4b21914e 0x5b441d4b23925a 0x15944554b25924a 0x156434345659152)))) (q (q (q (w 0x2ca634485f5164f 0x10ba025c04b082d 0x8dc3344b2b887a 0x1a8c0ee4b2d8cca) (w 0x2cbe16f82a88d47 0x2cc62b681030341 0xd5a599c5ab0b11 0x1f2c36b43018602)) (q (w 0x2cde2528578966b 0x261e34589870cb5 0x14fc59cca330fa5 0xdec0a34b3b8d16) (w 0x115c3a14b3d807e 0x10ec2d94b3f88a2 0x27ac1d54b41888a 0x2d160b18b311687))) (q (q (w 0xfca5a3c5250a19 0xfca5a4c69107aa 0x1832501c6951406 0xbb43144b4b8902) (w 0x2d3e2fa85e4969b 0x8d40168441009d 0x8d62e4862c805b 0x1dca220c1770341)) (q (w 0x150c2208773966a 0x12d43a14b3582ee 0x14b420b4b51896e 0x14ac56b4b538a66) (w 0x2c262518b0895af 0x2d5622a81650a85 0x18b431382811695 0x2d660b181a096af))))) (q (q (q (q (w 0x2d6e3ee81b71009 0x3340648027009d 0x2ab655682ac96bb 0x117435387330ea1) (w 0x28241a247518012 0x8142e685ae9413 0x2d86175840296bf 0x1f4a5b1c7d30d15)) (q (w 0x1a2c3e9c7c90f96 0x103a5b3c68116cb 0x1f1c34147498e92 0x2dae4f0868696d3) (w 0x1db2310c6210cc9 0x1f4c343476d8efe 0x1ac43ed47d38d16 0x2dbe34583ad16db))) (q (q (w 0x1c925b8c73f1691 0xd143ed87258e82 0x41c1b78b738d16 0x2dde1e6882e96eb) (w 0x14325bcc3cd0fa5 0xea25bdc509006e 0xd7c2014b7d879a 0x1f2c3e4868696ff)) (q (w 0x2dec21885088f93 0x2e0e2928aea9703 0x260a5c2c5250ae5 0xd4108498b9316) (w 0x6825c3c35506ae 0x26543454b898222 0x2e2e2dc859c932b 0x10ba5c6c22f06b5)))) (q (q (q (w 0x2e3e2d685af0072 0x263e2d6898f0b69 0xeb25c8c5c90cc9 0x1a3c45c4b9382ee) (w 0x2e5e11685d8972b 0x150a5ccc4930af1 0x124c2be4b9b82ee 0x1d1e3a3840e973b)) (q (w 0x1be620789f50df1 0x103a4fac5251701 0x14bc3344ab39566 0x1de63bf8778973f) (w 0x1dc25b6cb6d0d15 0x4441a2477192f2 0x22bc4c588b292f3 0x2e862908b809317))) (q (q (w 0xff25b6cb6d0751 0x2ce42a04ba3877a 0x13942bd4b398d16 0x16dc3144ba58af2) (w 0x2ea6210848a974f 0x1a2a5d5c5c90c4d 0x2eb624589d993b2 0x68a5d7c0890345)) (q (w 0x2cc25d8c089147e 0xe1c3344bb3836a 0x26ee11589ba976b 0x161a070c0e10651) (w 0x75c188432983b2 0x83e0e9820e8623 0xc3a2c3c1d90b15 0x75412f430f83ae)))))) (q (q (q (q (q (w 0x9860ea826084bf 0x98a132c1d504c9 0x74c109426383aa 0xc360eb830c8427) (w 0x270a185c1d70615 0x28e451b458b83ae 0x28e61f28ab69387 0x93254ac1d51529)) (q (w 0x1a4c4c1424d839a 0x17162c785c49307 0x109a322c5930c89 0x101c22e4427880a) (w 0x171e2c785c688bb 0xbf2321c5930c85 0x73c17d42fd839e 0x7e60e581f885f7))) (q (q (w 0x12ea300c5910c01 0x102425c44bb8812 0x92e0e6824a8973 0x7ea0fec1cb03f9) (w 0x101421241fb8396 0x16060e88580884b 0x21d22c1c1d10b05 0x15a42204875870a)) (q (w 0x2ade0538aee8883 0x26a24dcc6931371 0xfe450f49a9839e 0x1d462038750943f) (w 0x2cfa4dac6971369 0x10245a84aef880e 0x2d462b78bb0967f 0x225d8c1bb0881)))) (q (q (q (w 0x1a9c00446a58d4a 0x1a7634e80088d4f 0x2234fc69f0011 0x1ad401240098d42) (w 0x1a8637381dc804b 0x77235ac6e903b9 0x1bb40ee46e78dd6 0x77637781dc8dd3)) (q (w 0x9d2112c6fb0449 0x1c6419142758e02 0x103e3a2840e8647 0x1a2a21cc74d0871) (w 0x1f5c34546eb8fb6 0x1b3e3e586ce8d17 0x92363c7bd0d8d 0x1ef421c40258f7a))) (q (q (w 0x1b263bf86c88873 0x1afa368c77f0da1 0x1d0436546bf8e82 0x1b4e3a086d28d97) (w 0x1e02112c7410449 0x1f0c37946ed8f86 0x1bce3e186fc8ddf 0x1a7237dc7c50ec1)) (q (w 0x1f1435a469d8f8a 0x1a7e3da869e8d6b 0x1e0a373c7b50dcd 0x1e7c3a746fd8f3e) (w 0x1c663cf879a8e03 0x1ba2004c79f0011 0x1e7c20746e98f3e 0x1b8e3be86e2881f))))) (q (q (q (q (w 0x1d923a0c77d0e95 0x1df435247458efa 0x1d1e3be87468d4b 0x1c5a372c7330dc9) (w 0x1ccc35347178e66 0x74e0e980168d4f 0x5a0f1c1e3002d 0x75400b41d983b2)) (q (w 0x75e0eb801683ab 0x5a0f0c1e1002d 0x222c00b4733909e 0x1d3644b80168e97) (w 0x5a3a7c893002d 0x226c00b4761905a 0x1df644780168ecb 0x7aa00bc7e5002d))) (q (q (w 0x4c0f5400f801e 0x5600a81ea8027 0x160a0f5c40b0b01 0x16340f545818816) (w 0x16062c6858083d7 0x26c22c1c22d135d 0x15b45c4477f8d22 0x1e0e2b48b348f03)) (q (w 0x2d123cdc48314a5 0x14543a3479f836a 0x1e142c047b58a32 0x1f0e22a8ba88f7b) (w 0x16e430c85f51171 0x1d523e2c66f1162 0x1f0c45347559466 0x176c31647cb8926)))) (q (q (q (w 0x2614306828103ca 0x1f6e0b68b7c8faf 0x1f965b189e9105e 0xbd4455882d8aca) (w 0x162a427c8a31172 0x2e84427488b869a 0xca4339863b082e 0x28ac1a2484f8cde)) (q (w 0x20bc083816d079a 0x2034072850d1152 0xe541af88a10b16 0x22942958669070e) (w 0x213c3468691116e 0x19cc17a88b91146 0x22ac20b83290c76 0x13ac2bb484f8cde))) (q (q (w 0x213e20b884f09ce 0x2c02447c68d1171 0x19c420b884f09ba 0x224e0158210909f) (w 0x225e009800f03ad 0x124c25187c51165 0x226e2b388a68f8b 0x22e445182f50fca)) (q (w 0x22ac194863b0ce6 0x153c2bc47e58cde 0x26c61e183f2935f 0x153c2a0816d105d) (w 0x1de43e2857914a7 0x22dc34587d914de 0x19cc451889b0966 0x22ac42788af0fca)))))))) (q (q (q (q (q (q (q (w 0x1f2e3e585788f8b 0x228c58885251059 0x18ec33982f51172 0x19bc455884f0652) (w 0x2c4442747e58f8a 0x41c56388a0905b 0x3b43ec876d09f6 0x1324406800d01ce)) (q (w 0x149429a88a90aca 0x1f94259882d0a26 0x1f1642784150f8a 0xf8a3f2c4810c55) (w 0x198c17383ff064e 0x128c2408b570c56 0x22942518b110af2 0x1a3434888b3116e))) (q (q (w 0x18ec33988b90d1e 0x5b44cb8bb2966b 0x6b4417877b10a2 0x22cc251857914a6) (w 0x19cc45c88a30d1e 0x132440680e701d6 0x20b429285351152 0x2cd4259888f116e)) (q (w 0x105419487c50d12 0x1f1633788ab109e 0x2036251889b1315 0xf345948a7f1305) (w 0x2d5c41788b31316 0x22c440688b9115e 0x16ec2de89f69307 0x20344c185789317)))) (q (q (q (w 0x194445181e70bb6 0x22dc41685130ce6 0x19bc455884f082a 0x1c52328c7c50c7a) (w 0x1d1617d84b90e8a 0x1f2c2a78b770d09 0x1acc34587c70eb2 0x20b429288a90aca)) (q (w 0x194445c86731146 0x19bc45888ab115e 0x1cd22b2c7c50c7a 0x265430e46518d66) (w 0x20361d185e88f97 0x2d5a416c88f116d 0x22cc2518b110cbe 0x128c2bc88b90d1e))) (q (q (w 0x20b445c868f1166 0x68a416c84f0cde 0x1a9438a484f8ee6 0x1f144168564911f) (w 0x128c5ca88b28acb 0x159633885648f8b 0x1244416ca3d0345 0x260e0af81ae915f)) (q (w 0xa043064a5380fa 0x1a2a53fc6270c5a 0x22c44598b4f0f26 0x2cd61e986a89653) (w 0x2d8a5a2c4930af5 0x2df62a18b779466 0x153c4178b8982da 0x150a5d4c4551146))))) (q (q (q (q (w 0x15640b6868713da 0xdc0d84bb3879a 0x122c20c898e976f 0x1f64594875b0afe) (w 0x17d45d9882e9653 0x229c22a88a31166 0x19cc45c86711156 0x2e425dcc66f1162)) (q (w 0x106c3a14bbb8c8e 0x155459f47438846 0x6bc0af85430a8a 0x1f4044808110a2) (w 0x12343f384230836 0x15e424984af0916 0x28cc3ad886f115a 0x14844548b630fb2))) (q (q (w 0x11545d48bb90aee 0x105c33788b1114e 0x19c445586731172 0x2ea633888ab1136) (w 0x263a5dcc55916a9 0x13225dec4190afe 0x1a6c3414bbf81ce 0x2f0e32883f69783)) (q (w 0x2cfa5e2c455114d 0x2f1e04780950932 0x19725e4c21f1351 0xabc2db83f712fa) (w 0x1d9a4bec62b0c4e 0x21c25e5c4b90d4e 0x21c60098015001e 0x10642db81ed0b65)))) (q (q (q (w 0x2f3e20d8b3e979b 0x151427d815f0e61 0x20420d8851167e 0x122c03e80890042) (w 0x28cc3ad876d091a 0x229c5b187d908aa 0x22b424984a50fce 0x144c458846710de)) (q (w 0x1f9e416848c8e63 0x1f9a416c00d031d 0x27da3f3c089093a 0x59459848518486) (w 0x19bc5e288b090df 0x1f4e2fa87d2915b 0x2df25e8c8b11166 0x20bc0b6854f115a))) (q (q (w 0x2ca2456c6731146 0x124c25188a708aa 0x19bc4588ba90aca 0x22b645685791172) (w 0x2ca6184812906ad 0x2c4429287311151 0x1cc63378ba9115a 0x2eca5bec5c916ad)) (q (w 0x2df445985f5178a 0x22e44588579105e 0x263617a898c905f 0x228c4568731105d) (w 0x1cc62b2866f0ce6 0x13ea3e5c5f50f95 0x89c1aa482f8966 0x1cc433888aa915b)))))) (q (q (q (q (q (w 0x226e44d88aa8e63 0x226a5d4c42d0a21 0x2eea398c7310ce2 0x22cc45b8bc58a56) (w 0x105c45c868f0d1a 0x22da5e9c7310aca 0x22e4459868d16fa 0x1f142b2866f172a)) (q (w 0x1f142bc873117a6 0x682398c73117a6 0x10023e2c7d91432 0x2d425cac2af077a) (w 0x1cfc1f94bd3836e 0x2f5e1af83fe97ab 0x2f661c7839310e1 0xabc34385f30c55))) (q (q (w 0x2f7639888b497b7 0x143a5efc1030f89 0xc40e94be181f6 0x268e17a89a297c7) (w 0x2f96211841b15dd 0x1e725f3c6a70f19 0x6c23cec6010e8e 0x11545d64be98142)) (q (w 0x1d462368750975b 0x27da5f5c0fb0361 0x187a5f6c5ff0bfa 0xd7c32a8403055e) (w 0xffc13e82f097df 0x2fbc32e4bf18806 0x1edc32b87a10f6e 0x2fce1de83fe97df)))) (q (q (q (w 0x2fd617383dd0801 0x18625fbc9950c31 0x18f43344bf98bea 0x5942ac854097f7) (w 0x2ffe1c283fe97fb 0x2a1a600c2af0801 0x8c41784c038d96 0xe141ff840304fa)) (q (w 0xcc2884c05941e 0x30262db8626980f 0x2cea559cab30971 0x842134b3b88aa) (w 0x109e090850c8043 0x1332605c5f50d01 0x3036287850901ce 0x2a5a3ccc7990c01))) (q (q (w 0xbbc2004a978b6e 0x30462c385ac981f 0x8624680210915 0x22d2609c2ef0c59) (w 0x742484c158cde 0x22d260bc42309fa 0x4d45d44c198ce2 0x11cc23585e49753)) (q (w 0x11ce354878c88d7 0x1e362da843f0b5d 0x105a60dc42d0a1d 0x1cd41fb442b8856) (w 0x307e5848578983b 0x1dfa610c44914fd 0x1f3a611c2cb06ee 0x30842bd4c25878a))))) (q (q (q (q (w 0x1cc42098b090822 0x150a610cc15116a 0x2f4422a85f5101a 0x228c45c8c151162) (w 0x2abc5198c191156 0x203661088b316c6 0x1cc4406854f1635 0x40c36f480d916a)) (q (w 0x22d4339880c9147 0xddc16583f0901b 0x1a14320863f17da 0x3740ae48ab8d0e) (w 0x186206ec3ff02b6 0x307a458c4950bfa 0x12a45ee4bd1959a 0x104c21d8c0c982b))) (q (q (w 0x104c2148c0c9833 0x10442e58a7e9843 0x30a63388562984f 0xd52615c16b167d) (w 0x28f42464c2d860e 0x30c635487b2985f 0x932619c2ef0805 0x2b8237fc6e70dfe)) (q (w 0x1f40d74c35887e 0x16b401c820e986f 0xc941884c398b5e 0x83461dc35d06b6) (w 0xd7c3334c3d825e 0x16b421e8b8e987f 0x14dc29784169883 0x14de1ca84028a5f)))) (q (q (q (w 0x2e44621c4eb15c1 0x11ec4ba4c458b92 0x174c570497589ca 0xe543354c478826) (w 0x312e1e283f29893 0x2b82626c3c507e9 0x92a627c413088a 0x19a2125c6a10de6)) (q (w 0xcd43274c518702 0x17441c4866a98a7 0x2f762098bdc98ab 0x31425cec54f1739) (w 0x4040d04c518c92 0x31662a7868698af 0x1a8262dc3dd07f9 0x19a262ec5810dda))) (q (q (w 0x1ad4387464d8c9a 0xb2c35442d185a2 0x4440d2470f858a 0x318618a89a898bf) (w 0xffa631c031041d 0x1ec43214c65870e 0x11e456847b18e8e 0x2b462db85b288f3)) (q (w 0x1102417c0fb105d 0x30c43214c67932e 0x1314096850c9863 0x31ae1a6863a98d3) (w 0x6ba636c22f0c59 0x444220406b80d6 0x31c6193830a98df 0x18ac639c2850801))))))) (q (q (q (q (q (q (w 0x17345a64c7585ce 0x31e620c84fc98ef 0x17aa63dc0bd0099 0x13742664c7d8492) (w 0x16b4224898e98ff 0x320e113820e9903 0x32162e883890ccd 0x229a643c1290359)) (q (w 0x279c1d5480d901a 0x279e17a8354914f 0x22d2644c4eb082d 0x22cc2e485d30aca) (w 0x203434688b70d1e 0x199c32488b48acb 0xb9c1768bd910e2 0x1a3c45985650c5a))) (q (q (w 0x1a44452868d116e 0x22cc60a88b9101a 0x159640688b90d1e 0x2ee23cac75b0f29) (w 0x1ac41d5480d909e 0x1dec3928346909f 0x22de3388ae090e3 0x314a45cc3930cd5)) (q (w 0x2b8633483ff09d6 0x199c5ecc4e70c9d 0x314e19a8666982b 0x1772645c11f0361) (w 0x2fb2646c4490466 0x1502647c6410c7e 0x2fec3424c9182da 0x6e40d7885297f7)))) (q (q (q (w 0x32561bc88d09927 0xaaa64bc06903a9 0xf343434c9985be 0x327611d82a89937) (w 0x327e2df85c117d9 0x26a2356c6ad1585 0xf441f94ca181b2 0xc7c3424ca386e6)) (q (w 0x1a82652c3d107e6 0x3132653c2b1056e 0x282a654c3c5138a 0x320a655c0150026) (w 0x32aa641c0310542 0x19bc4674cab801e 0x28e05182aa995b 0xaa2657c2e30551))) (q (q (w 0x19c44674cb185ae 0x13742644cb3918a 0x32b665688ca996b 0x2b2265bc0db1351) (w 0x2a541564ac989ca 0x105460f4a958556 0x32ee13282a69973 0x16ba503c103140d)) (q (w 0x13745df4cbd8402 0x6040be8a0a977f 0x33061c88402997f 0x33411c844d16b9) (w 0x331611682129987 0x32aa663c201054d 0x2612664c3dd07b6 0x5b43e84ccb8902))))) (q (q (q (q (w 0xe341c88caa999b 0x5942b481a2999f 0x334e0f682ac99a3 0xf343e88aa51579) (w 0x33560f68298954b 0x3352621cc430cc9 0xb5c5344cd58e1a 0x1c3414b4cd783ca)) (q (w 0x2b0c123899a99b3 0x336e63f850e9337 0x2a5266ec0e503ad 0x28ba66fc2ad00d2) (w 0x10f42184ce18256 0x338e288850d087b 0x3132672c26b1511 0xd6a356c2cf0d5a))) (q (q (w 0x19c44974ce78412 0x7540e982ac99d3 0x4c4095888699d7 0x16d4116820e99db) (w 0x2a641d54cef8b5a 0xf0c0e283f499e3 0x25fe0e3897e99e7 0xe9a3d3c7a70751)) (q (w 0x17a254cc2971532 0x4ac0d647918f22 0x8a4188835699eb 0x33de61d821103ce) (w 0x186a67cc2c10fd5 0x19a42db863d1782 0x16242f84bc18cd6 0x19c44114cfb8cde)))) (q (q (q (w 0x33fe386829499fb 0x143a680c7030529 0x10f221fc449087e 0x10f6288850d0066) (w 0x33de67b80311875 0x340e01880330b69 0x130626084e50a19 0x275a682c2bd1899)) (q (w 0x4ea683c12f0252 0x279a684c00b0022 0x1ac414a83a703da 0x4bc66e49e78e1a) (w 0x16d2685c35b06aa 0x17242d74d0d8b0e 0xbdc1e383a69a1f 0x344e03e81b09a23))) (q (q (w 0xd5a68ac0df0359 0x4a68bc12915ca 0xee415642898512 0x1c40398a888773) (w 0x5a4078819280e3 0x34662e9862680e7 0x346e04580990fc1 0x346c42d80870fe1)) (q (w 0x347652785649a37 0x1b7a68fc49d0c3d 0x58c41c4d218132 0x2112691c8d910b6) (w 0x3496472886702c6 0x1862693c69712c9 0x2ac43754d298d1e 0x23ea695c3c51563)))))) (q (q (q (q (q (w 0x1d32696c7ff05be 0x3a697c013001e 0x992698c2d905a6 0xa9a699c2a704f2) (w 0x74c009800f03aa 0x21e269ac013001e 0x6c269bc013001e 0x34ee08e8d398152)) (q (w 0x2f8a69ec17f1441 0x2f8e15482a700c6 0xc3a69bc0151a6d 0x34d2187c3bb0ce6) (w 0x137c2664d35802a 0x4c39945498a92 0x21f269fc015001e 0x35060078013002a))) (q (q (w 0xd726a1c2d717c5 0x21f26a2c2070246 0xec41534d478152 0x352e22a88f29a93) (w 0x353605380a903c5 0x23526a3c0a71a8d 0x1e342174d4f8ce6 0x354e2c285b49aa3)) (q (w 0x23c252fca5f11ed 0xa9a6aac8f50842 0xa926abc22f0452 0xab26acc22f0452) (w 0x2ea421e4d5b840e 0x357e261818e9abb 0x2b26b0c1330361 0x2eca21ec43d0412)))) (q (q (q (w 0x10fc2ed4d6388aa 0x3596584862c887f 0x6c26b3c03f00e1 0x9e42004d698062) (w 0x35b601d80709ad7 0xa9c05482290425 0x4145434d6f8552 0x1aa43c381ea820b)) (q (w 0x35ce22a848a9ae3 0x9926bac4130961 0x35660d78d5900d2 0x5a67ac17d19e9) (w 0x5e05480a5014e 0xd726bbc6730ffd 0x2845124d79840e 0xd726bdc133013a))) (q (q (w 0x2c442b14d7d876a 0x19dc1314d7f8aee 0x11fc03d42638776 0x2f3a23fc0c50196) (w 0x22c3f44d818846 0x56c27481549b07 0xffa023c11d008e 0x114459f44e987b6)) (q (w 0x6040d74d8588ae 0x36261d88d569b0f 0x35fa6c5c5130af5 0x158a6bac57b1aea) (w 0x2c6c6c6c4110826 0x36461c984029b1f 0x4da6c9c5f510c9 0xaaa09bc50d16f6))))) (q (q (q (q (w 0x365e6818d958416 0x16ba6cccaaf169d 0x366e33b86730b0e 0x367625284ab082d) (w 0x367e01780350555 0x199c3348449172d 0x104c5cb866a9b43 0x2e5e6d0864f09ce)) (q (w 0x9926d1c29d06a9 0x7946ab82ab00ca 0x186a6d2c22f0452 0x2c246134da78b72) (w 0x17546364c278826 0x36a6584857298db 0x150a6d5caaf0bcd 0xe1c2014dad88aa))) (q (q (w 0x15dc2758d7e9b5f 0x1a3c2fa8bf69b63 0x36ce22485dc97ef 0xbea6dac663046e) (w 0x1bdc38a81fd03b6 0xeac00f80d90d4a 0x1c9c14a8297074e 0x91c1f887351302)) (q (w 0xa5c02983aa83b7 0x1cd4029c9810e4e 0x76e12383f103b6 0x179a029c24700a5) (w 0x17442d74db7848e 0x36ee4ef82989b73 0x36f6020803f13ed 0xf7e1ef81e907c1)))) (q (q (q (w 0xd521f0c38718b5 0x146c4084dbf870e 0x146c4074dc191d2 0x2942584dc391a2) (w 0x371e22285dc9b8b 0x3726405851b0ec9 0x19aa6e5c28514d1 0xe0c2014dcd870e)) (q (w 0x2b9e0948ae69b9f 0x2c442bb84451911 0x19a4644c66b0af6 0x18d407683109ba3) (w 0x105425840ed8656 0x18d62b9832b8826 0x374e0bf818303a5 0x15326eac45512bd))) (q (q (w 0xa9a22fc56108be 0x3941884dd780ca 0x21a26ecc35b06aa 0x8245344ddb8cde) (w 0x79413c8285054e 0x377e223804c9bbb 0x27726ebcdd70555 0x346a6f0c41116a6)) (q (w 0xebc1aa4de3895e 0x6d462b4de59bb2 0x379e1ca83fe98af 0x32aa6f4c0a714c5) (w 0x15ea6f5c2e505d6 0x36741784ded95aa 0x148c5644def9612 0x15ac58688c31be3))))))))) (q (q (q (q (q (q (q (q (w 0x45c08e8a0a9be7 0x2efe2818bbe9beb 0x341a2a4c0eb0a91 0xe146674d078266) (w 0x37d608f8df4999f 0x2e6a626c6911899 0x1a3c5614b9b8ad2 0x225e00a88969587)) (q (w 0x2fa255ec68f1579 0x4d46bc4df7823a 0x2d562b38b549af3 0x2ff23e1c5670f85) (w 0x15bc5d74bfd8ad2 0x2ee62b38bb8975f 0x269260cc4431831 0x6d443749a58ad2))) (q (q (w 0x328e3468ca290df 0x2aca62fc56d18bd 0x3461e4ab38812 0x1ec62c987b0987b) (w 0x1ab2552c68f1549 0xbc6ae46ad8d2e 0x11e0f380469abb 0x305a57cc00b15f1)) (q (w 0x15bc3f34c178ad6 0x2fb62c88bec8fcf 0x329264fc58f193d 0x16446474ca58d22) (w 0x262e2c7898a991f 0x10f2503c56d140d 0x1a4c5f7443d8062 0x25f634a897c97df)))) (q (q (q (w 0x22c25e0c68f1781 0x1a4465448b18d1e 0x34163488d049953 0x2cea023c00d008d) (w 0x1a446124b3b8ace 0x34ae3488d2a984b 0x26a4cdc68f1335 0x301a04dc69f0d72)) (q (w 0x81c61d469f805e 0x2ec6b380b88d73 0xe3c62983fe980f 0x20b6005882c9acf) (w 0x33126fcc39b07f9 0x9926fdc0390b52 0x37f61538dd704f6 0x2ed26ffc67110bd))) (q (q (w 0x10443064e0195ae 0x381656b857a9c07 0xc02703c4210b41 0x11dc2324e098252) (w 0x382e193835688cb 0xc46188800d0421 0x255a706c3271bca 0x143a707c9230842)) (q (w 0x18dc6814e118862 0x3856017835a9c27 0x23ca701ce030bb5 0x8246d04e178ce2) (w 0x4a4184835c9c33 0x9440f04d479a8e 0x386e18183091a82 0x161a70ec06917c5))))) (q (q (q (q (w 0x1e342ee45ef8bde 0x1064528478d8b5e 0x153c5cc4e1f8b6e 0x382670480149c43) (w 0x388e4ab85b912d5 0x38964a98421123d 0x105426f84b10ae5 0x37fc4344e278826)) (q (w 0x38a608f81ac9bff 0x171a715c0850175 0x89c6f2447388e6 0x38b61138dd88b8f) (w 0x74a717c06115f1 0x33aa718cd0b040e 0x15ea719c129025e 0x2940d84e358896))) (q (q (w 0xdf450f83fe9c6f 0x254c2dc8966943f 0x253c2dc895c9c73 0x4c00a8cea9c77) (w 0x38f616982d91a62 0x34c400980150e95 0xdf4698c2d905a6 0x543b24e3f91ea)) (q (w 0x23fa720c00f0026 0x35442da4e439586 0x390e3d08e429aa3 0x2af2722c183035d) (w 0x29c0d84e47935e 0x392e22a85449c93 0x39363428c8f0d0d 0x13f2593cc8f164d)))) (q (q (q (w 0x11542f54e259c4a 0x192e325863a9c9f 0x30ba6a4cd49144d 0x13a0cfc19f08aa) (w 0xf6c69a4c2f889a 0xb9c1f04e5187ba 0x44071826287c3 0x394e33b858684c7)) (q (w 0x2fb272ac12706ad 0xf640ee44a18942 0x34be00a8d2e9caf 0x3c009801503b1) (w 0x396e104878c9cb3 0x74a72ec2ff112d 0xb4c62d4e5f802a 0x1ffc24e891e98b7))) (q (q (w 0x21242ac893e9cc3 0x211c2ac893c9cc7 0x399e36987cc9ccb 0x39a627184e1066d) (w 0x19626e1cdc31185 0x3cc0384e6b8b72 0x3c60ca819301e2 0x21a2736ca6f0c3d)) (q (w 0x285c5fd4e6f860e 0x2af434d8ac297f7 0x39c65378ac28d37 0xd5a739c03706b5) (w 0x80e01a82031cba 0xa9a73ace530b69 0x18c3994e77849e 0x39e633988548e67)))))) (q (q (q (q (q (w 0x385273dc64113ed 0x110c3354e158062 0x14d409c4e7d888a 0xbfc3274e7f8a4a) (w 0x38c1ab464f860e 0x1cca740c3050776 0xb043f04733805e 0x380e7018a749d07)) (q (w 0xd52742c12d06ad 0x81472e4e878412 0x3732744c35706b6 0x37362ea8c15982a) (w 0x2192745c42110b5 0x3a3e4348e8d8cde 0x3a463338bd90cd5 0x372749c3930ba2))) (q (q (w 0x3a5620185770462 0x396274bc3930ccd 0x3a5e3338e97071e 0x2c3a74cc5250af5) (w 0x27fc1f84cfd99fa 0x4c00a880a93ff 0x3c3be480b801e 0xfc274dc0150026)) (q (w 0x752381c2970e06 0x21fa74ec015001e 0x21fe00a8013001e 0x3a7e48c81f51181) (w 0x2694750c1631079 0x1e444d34ea38346 0x5dc7504791848e 0x1e0e22a87829d43)))) (q (q (q (w 0x247a56fcadf16f5 0x40440b4ea58116 0x7d43904ea78222 0x5b40bb88288e43) (w 0x159c2b4885a9d53 0x3aae0b288328ad3 0x204442a810311b5 0x203c08188c29d5b)) (q (w 0x277c2464eaf9d4e 0x33fc37549df852e 0x10ec221896c99ff 0x22be2b788ae92db) (w 0xd1a758c68f0d15 0x58c62b4eb38222 0x3ade27389b29d6b 0x22e275cc2bf07e9))) (q (q (w 0x2645324ebb8ba2 0x3afe3b98bfc9d7b 0xbec32187170f65 0x14d46e847178636) (w 0x111c05f804c9ba3 0x6b406f8157017f 0xa2206fc1170362 0x23e2144c06500be)) (q (w 0x253a760cab912de 0xa644d388cb03ea 0x257c3bf88f69d87 0x1dfc3488b6a9d8b) (w 0x1a5c34a896296d7 0x3b262fa8db69d8f 0x10025e1c3691785 0x375c6854ecb85be))))) (q (q (q (q (w 0x3b3e0528cae9d9b 0x123a768c2e50801 0x7a456c4ed38842 0x1a3c24e87ca95b3) (w 0x229e45385429dab 0x68a76bc1ed0f19 0x6b276cc177010e 0x190462e4edb9a0e)) (q (w 0x2cd61e88b3498bb 0x153c2bac5130ae9 0x3b7e38787b29dbb 0x7aa18fc31f0c86) (w 0x19046b84ee18f0a 0x7f2772c6831dc7 0x3b9e14a8297003e 0x2e6a774c02303f5))) (q (q (w 0x19543414eeb889e 0x19f430d4eed8c36 0x1bbc7734eef8cb2 0x16e44944ef18d42) (w 0x3bd605281ae9de7 0x3bde35086ef03f5 0x249277cc25d0551 0x27c5314efb8ce2)) (q (w 0x3bf63c985e694c7 0x38c277fc2271871 0x5cc34c4f01814e 0x3c0e2e4866682e7) (w 0x36e2782c5350cd1 0x1b9c3cc4db98402 0x1a1c54583f48dcf 0x271c13d8a748f33)))) (q (q (q (w 0x17d477e8eb09517 0x3c1e257862a9dfb 0x213c3754f098fe6 0xb7416b8882909f) (w 0xfcc3b88b9a9e17 0x3c3e0dc883a9e1b 0x1a44359873507e6 0xcf43e24f11878a)) (q (w 0x5dc7888f0f16da 0x230c338892513c6 0x217447883c50d22 0x347a788c8db125e) (w 0x71441d4f13859e 0x3c5e05287f31e2b 0x1aca78cc06913ad 0x374440b4f1b93f6))) (q (q (w 0xd7c5098f1d86ce 0xaa46cf8f189e3f 0x2fac1a34f1981c6 0x1a1c2f0854297d7) (w 0xfcc78d87348bc3 0x230c78f83c50d22 0x2b0a78dc67111e2 0x1cec2a78a6f1732)) (q (w 0x17d41e2877f16d6 0x5241ef833696d7 0xd9c5e08649102e 0x17d45b5835f1426) (w 0xb5416d892d1106 0xabc78a87f305c6 0x3c5c0d881af1e32 0x230c337892b1e36))))))) (q (q (q (q (q (q (w 0x3c4446d88f1078a 0x2f145844149925e 0x10041c68e3c9783 0x2694757807d07fe) (w 0x1f464e4f1b8882 0xffa64ec1a30756 0x7b41534f1f871a 0x265c3588c9c9e43)) (q (w 0x285c2498e469e47 0x24b43478b630f96 0x244a723c2af05c2 0x3c8c3bd883b1772) (w 0x24940bb892b1c8e 0x1baa723c66f0ce2 0x1004170892d0d1e 0x391c1de8f1b132e))) (q (q (w 0x236c338892513c6 0x3c6e0f682a49c8f 0x29e41a182791e41 0x3c86200840306be) (w 0x3c961d589eb034d 0x1fcc793c1b71075 0x58c5154f2985be 0xef446d883b1e42)) (q (w 0x24aa515c85d0802 0x12744894f218cde 0x249449585590d36 0x20ec1e686710cde) (w 0xb8449682af11b6 0x3cae0a482df0fe6 0x19a2796ca6f1d61 0x24ba797c649071e)))) (q (q (q (w 0x2af453e4f2b9e56 0x27943ac87c7091a 0x27ec22a85430eee 0x2aac2ac807d1226) (w 0x220c41d8b25050a 0x19bc492892b1b4a 0x24bc1de88db0ce2 0x3cac200840315ee)) (q (w 0x36742bd41498292 0x3cae29a815894fb 0x3c62798c10f0d31 0x6bc0d887f305c6) (w 0x3372799cf171e2a 0x34ec0d681af014e 0xaa415783f49e6b 0x1c9c6a680690e6a))) (q (q (w 0x3a41d4830b13ae 0xbd479a8d3b02be 0x23c41e286910292 0x2c9279acf1111b6) (w 0x2a409d4f378ce2 0x57c0d681af01ca 0xfcc39a87270752 0x230c79a881706ce)) (q (w 0xf14348814905ea 0x3cd678888db11e2 0x24b42ac8abd1e41 0x1a40c18caf124a) (w 0x6c469d8cdd1076 0x57c1d487270f8e 0xd12657c2f5035e 0x1aac657881706ce))))) (q (q (q (q (w 0x57c07d83a90e56 0x3c540d781b10fe6 0xbd44618f351e2e 0x236c47883c50292) (w 0x220a657c92f1e22 0xffc16c82d3064a 0x19c44f14f118802 0x21747238cae93c7)) (q (w 0x3cd613c82a89c8f 0x3bea723ce47125d 0x3ca45154efb82ee 0xbd4461885d1c8e) (w 0x2b92515ccaf0292 0x3c44193830b01ca 0xc9c1928a2695cb 0x32bc57281489c8f))) (q (q (w 0x1c9c64e41499456 0x5244994a2b8daa 0x1134223862c8293 0x2b965a98576889b) (w 0x5640aa802b151d 0x3312547c32d0666 0x85c77b4caf8062 0x3c4603e82a89def)) (q (w 0x15da794c5d31ac9 0x6ba79ccc1f0a56 0x367278cc1b11e32 0x3cee2bb85790a5a) (w 0x24ba79ec6931cd5 0x3d064958f3f8cde 0x3592790c2471e41 0x24a44968a41178a)))) (q (q (q (w 0x3406680877e9e87 0x29b47a2c481082d 0x307c2bd8f478c56 0x3d2e2578f49974a) (w 0x340415782bd0fe6 0x24cc0fa89b5125a 0x36da4dac92b048e 0x3d3e2fd8f4d83d6)) (q (w 0x1a6435286a10f0a 0x14c1d38d1105f2 0x7cc0f787270f1e 0xf143bf8d010e6a) (w 0x3d1460f4053848e 0x309c257862b174a 0xafc15e892d0fe6 0x26d44948053055e))) (q (q (w 0x240c5098f3f1256 0x22a44618881124e 0x236c0a4893311e2 0xa545fd87048f1f) (w 0x284e1af8f1c936b 0x26d25fdcc891e09 0x205c29a85770a9e 0x1a44680835f06ce)) (q (w 0x330c31749b5878a 0x2b5c29a84810906 0x1fcc257857b0af2 0xabc15f82bd125a) (w 0x7d450980529913 0x24ac1238c89136a 0x240c478878f1e7e 0x22a44618881124e)))))) (q (q (q (q (q (w 0x14e46d89330292 0xa523c7ca290685 0x7bc1de82471802 0xa6c0ce8348936b) (w 0xa6c19f81a69427 0x5be0b78172867f 0x7cc0f781738d42 0xe9c6888a130796)) (q (w 0x1ac4392870d16de 0x278c5b14a138dd6 0x217477d83ab13d2 0x24cc498868d11b6) (w 0x24c4da8afc93c7 0x19bc495833f011a 0x1bac5b78a190e1a 0x220449389030fb2))) (q (q (w 0x3bec0a488a91186 0xf2c498868d10ba 0x14c46d893313c6 0x42479849b5831a) (w 0x22a479089b493c7 0x3d0a4dac8db0292 0xa5c14d82af03ea 0x2e947a385789453)) (q (w 0x244a680c2ef1803 0x1a3c5148f1d8132 0x1cb44f489fd16c6 0x1c3419f4f3190ba) (w 0xcfe3ec86eb1432 0x192411982e71105 0xe547828c4907f6 0x28640d38eaf0a6a)))) (q (q (q (w 0x1a3c4968a290e16 0xef478e88c3067e 0x230c79883ad0756 0x2b5a19fc85d1df6) (w 0x63419f43ad8ac2 0x7cc0f78afc867f 0xcfa624c23d048a 0x24cc45489b51e42)) (q (w 0x24bc46d814900a6 0x26d61c783fe867f 0xeac77dc3cd1075 0x1a1278ecb6313d2) (w 0x91c5584f318636 0x2bf43c38f4e9563 0x7d40f981ef0d4e 0x24ac1238ab10536))) (q (q (w 0x1bac557870d0cde 0x2204493890316c6 0x24944fd817902f6 0x6bc03e89310d1a) (w 0xeaa0bcc67102be 0x5e45b189e91e42 0xcfc49989310d1a 0x236c46181491152)) (q (w 0x3c8615d8c8e82f3 0x6c420180fb1401 0xa6c14a807d055e 0x3d3e33889fa9403) (w 0x15c2f5417982f2 0x1bb41a281eb15fa 0x7bc0d886a101f6 0xa5403e81f503e6))))) (q (q (q (q (w 0x2abc3868725134e 0x3d3c1238b630dd6 0x1004157866f1256 0xef41e583c717ae) (w 0x240c498868d02f2 0x24cc4618881124e 0x22a419f805311b6 0x2b5c4ee41798292)) (q (w 0x27a479b83aa878f 0x57c1d54f378e0a 0x1f438e81af13d2 0x2806123829b1402) (w 0x19bc49582471e6e 0x16c57e4f5183ea 0xad455887930bd2 0x28a43478eb10bea))) (q (q (w 0x57c0d7807d052e 0x7cc44089271206 0x91c79b8a0103de 0x3a5a514c66f1256) (w 0x290417385af0c62 0x3c74347892d1e86 0x3cdc50081ed1452 0x24a4337892b048e)) (q (w 0x3bec4998f4f1ea2 0x22a446181791266 0xcfc02988db0292 0x136c3224053925e) (w 0x24c04686a48293 0x24e2578578811b 0x3d1a0bcceaf10b9 0x264792433f89ca)))) (q (q (q (w 0x28061ca8f049187 0x35424cec99d052d 0x17841d54a298b0a 0x1cdc39389e5142e) (w 0x11545cd4a418e6a 0x19bc791892b0ef6 0x18ea5cdc8db02ee 0x318277dc351177e)) (q (w 0xe9e1d583a701b2 0xd546eb8d9f19b9 0xea2630c20919ce 0x1b5439384411346) (w 0x3c760bb83f50e6a 0xd6265dcdd71975 0x1364322435983da 0xe9a26cc6590cba))) (q (q (w 0x76c39a83770e4e 0x18b2322c24707ea 0x1f3a256c5cb095a 0x344c4d345cb857e) (w 0x5dc64e4f258e1a 0xc9c1968354993b 0x2ca47808f189e6f 0x19c44928c9d10ba)) (q (w 0xd7c49788db00a6 0x1cd450c89e907e6 0x1acc3ec8b63055e 0x24cc1e28691184a) (w 0x318264ec8f111b6 0x31341f982af06be 0x24ba780c3c50d22 0x32764548c9d1e9e)))))))) (q (q (q (q (q (q (q (w 0x91c1468c5d0b3d 0x17cc2db8683074e 0x1fcc257862b0c5a 0xac43c483f3125a) (w 0xabc15f82bd056e 0x1f5439a87c70d62 0x24a435986eb184a 0x14c19c8881124e)) (q (w 0x23c446d83c50d22 0x2c2c3f9459f9262 0x6b45488d07057a 0x5dc42e898300fa) (w 0x1a440298671124a 0x57c47888db078a 0xabc15e8f0898bb 0x240c2f985fb0c8a))) (q (q (w 0x14c19c8881124e 0x23c446d83c50d22 0x1f1c7728db68c8b 0x1c9c15b82b10f26) (w 0x1a441d58ca90e5a 0x191462e8247078a 0x24ac12385cb125a 0x1a4444089270cde)) (q (w 0x24c447888db078a 0x24cc64e859f0b2a 0x191615f8c248b3f 0x24bc7a7859f125d) (w 0x1cb604c89a48b3f 0x1a0c78585f51259 0x35478e87170702 0x154422083a9055e)))) (q (q (q (w 0x1b543938a2b142e 0xce439a87371482 0x14c32983c50d22 0x32da515c8db02ee) (w 0xea41218c9d862a 0x1d9c25c4ee58756 0x25406b8bca9e13 0x28644d28441011e)) (q (w 0x15142a88ee50e5e 0x1dec48984551736 0xfcc157821f1e46 0x240c0bb8a2b189a) (w 0x1a4419c8881124e 0x23c446d8933078a 0x14c79f892b0b3e 0x260c0538eda9103))) (q (q (w 0x20ea481c05302be 0xf143488a410ab2 0x6cc3248efa924f 0x9440348883143a) (w 0x38c40ff80a70552 0xd7c1948b291d9a 0x31341f98f01055e 0x220442e8903124e)) (q (w 0x24cc1e286910cf6 0x14c2cf88f111b6 0x22064928f3f1256 0x32246548c5d0cf5) (w 0x236c44088a9048e 0x24ac2cf893311e2 0x33a44fd8ce91e7e 0x22062eb84168b3f))))) (q (q (q (q (w 0x37623c5c4550f15 0x2b5c2bb490383fe 0x129456b4927894a 0x249e4938578943b) (w 0x1fcc29681c7102d 0x28ae0498577183e 0x29067878f3310b9 0x1f440b83790e05)) (q (w 0x229c0af898313aa 0x19bc495824708aa 0xf143488339125e 0x3c3c42e892511b6) (w 0x1c0e029859f11e2 0x91c22a8b25114d 0x29044548f3f1256 0xf142cf8a2b0a9e))) (q (q (w 0x244c47888db1266 0x33c44d34a41924a 0x274440b4b29848e 0x20ec58484170386) (w 0x2904515855f0ac2 0x20ea515c8f10b3e 0x3cec520c8170386 0x167a5cdcf150fe6)) (q (w 0x3d025e5c8f11e2a 0x2dae40b837916d6 0x31762cf8b9b11e1 0x1c0e45487031225) (w 0x1c0a644cf1511e1 0x3c3c42e811f1c6e 0x2dac029859f11e2 0x28ac4968bcb0fe6)))) (q (q (q (w 0x1c0e2a788f111b6 0x29045b5c38b1ba1 0x1fcc6ce89d09483 0x105c0e181c5102e) (w 0x2f2e2af85611076 0xafc4548f171e31 0x24c45e58703055e 0x3c3c42e8c5d1482)) (q (w 0x24b42cf88f100a6 0x1cea381c9331456 0x2f2c4fd473b9ce2 0x167c47887031736) (w 0x79c54783528b3f 0xb845c34353864e 0x20c2381c3870b92 0x223c17e4a2b86d2))) (q (q (w 0x101420484fe9483 0xa441558564951f 0xa46157807d03da 0x29060e780d91481) (w 0x28260888a090f01 0x210a551c4211545 0xd843504b9b8cde 0xa1413e89c69797)) (q (w 0x17462e885b298bb 0xaa2674c4eb0c9d 0x32544074cf185aa 0x2b044094c959536) (w 0x41c4034ac19536 0x692738c4f31d5e 0x3a7276dc1030132 0x7d45064e9d8026)))))) (q (q (q (q (q (w 0xaf40458a90941b 0x20041b487e89523 0x3bee0e983549dcb 0x3c06477808b0fd9) (w 0x2592277c4ef01c1 0x24ea785c84507aa 0x2422787c84502ca 0x3c5620489051676)) (q (w 0x334266accd506b5 0x5dc3e24f17932e 0x7d46dd8ed29e33 0x1bac07d8cd49b77) (w 0x5b441c4cd58dbe 0x8146ec4f23922a 0x286414789a49e67 0xf143ec8c25109e))) (q (q (w 0x163c32b4f3f82ee 0xd7c1ad4f418b26 0x3d0e14c83f703da 0x2e1a7a3c5c90cd5) (w 0x5dc45d4f4f9cba 0x3d4e026815c9ea3 0x257277dc1d71df5 0x1b0408a4f559542)) (q (w 0xdfc1818e54822b 0x101420388ae8d83 0x3d5e21b87b0915f 0x3d6634a82bf1785) (w 0xd227adcc9f0c3d 0x1a4479f4a85950a 0x172e34b85ca9e7f 0x210a7aec64f0cd1)))) (q (q (q (w 0x381a7afc83908aa 0x13b40ab4f6183ea 0x10842d14f6389ca 0x246c2fa891c8b47) (w 0x28ae51588489ecb 0x3d9e46083691241 0x4c00780150ec1 0x35cc27a8b3a9ed3)) (q (w 0x3c00a874e89eb 0x24144fb4f6b8026 0x27da7b6c935110a 0x3dbe44889471216) (w 0x29d2115c22b1125 0x33ba449c629050a 0xbd43d34f718832 0x2e4e1238b928f4f))) (q (q (w 0x3a727b9c2850c51 0x26448d4f7584ee 0x3c5e78b877a9eef 0x1f9e22a81650fcd) (w 0x238c4328ed90ff5 0x216c76c87f09ef3 0x3a0e74188669db3 0x25ac4248ccd127d)) (q (w 0x1f427bdc8e912ba 0x269c48d4f7d82c6 0x91c4ac4f7f91b2 0x3c5c5dc4f8191ca) (w 0x79c0f482f09e2f 0x236404c88549f07 0x21b44cd88669f0b 0x33e44724f8790aa))))) (q (q (q (q (w 0x1d4e3a9848c99f3 0xb043f581630fbd 0x3de449c4f899a4a 0x3e2e1ee8ed09ef3) (w 0x1a1406884d50e2d 0x285c0c987db17fa 0x1b5c36789e91466 0xf3404381b719a2)) (q (w 0x4c00788869f1b 0x348c5984f8f802a 0x21c0d24f91902a 0xb941778f6a9f27) (w 0x3e4e0818f929f2b 0x30527cbc2eb1b21 0x79c1138233185a 0x2646684c2d8706))) (q (q (w 0x212a7ccc84b1246 0x3e6e413893310de 0x1fd24edc38313b5 0x21127cec9150116) (w 0x3cdc6ec4f9f9712 0x24547ce848c9f43 0x3d943434fa38a86 0x19bc47b4fa59246)) (q (w 0xd5c10681389f4f 0xfea7d4cb8706aa 0x19dc4ad43fb85ca 0x139e273850c9f57) (w 0x6940d080991a45 0x23ac0bb89409f5b 0xb4225850e9f5f 0x5dc3f5402d809e)))) (q (q (q (w 0x6940d080870fea 0x4b409a81d89f63 0x31403385f09f67 0x95c30386290b4e) (w 0x95e177801300ee 0x129c2c1850b082d 0x54303862b0c52 0x12b4016825703a6)) (q (w 0xb6177837d041a 0x95e475824712bd 0x129e61d820d1449 0x34ba285c1e71e65) (w 0xf847a7458387b6 0xd3c3c64f33870e 0x79c1028de49e9f 0x37961c182ed07fa))) (q (q (w 0x37361c181e71b99 0x397a7dac3af07f9 0x29ea72fc013001e 0x3ede2dc8a7b8d66) (w 0x79417685cd14e9 0xf340438b288b9b 0x256469288450ffa 0x36fa7dcc96511ca)) (q (w 0x2caa7ddc01503a6 0x3b5a7dec0370a0a 0x91c77e8cff0afe 0x20cc0b288dc9daf) (w 0xc0608c83009f7f 0x3e327adcf5b0c39 0x2004424893f02c6 0x1f427c6c96b11d2))))))) (q (q (q (q (q (q (w 0x138c0704fc193d2 0x49c72a850d02b2 0xb044ca8d1e81c3 0x2e5e5cb8dd8932b) (w 0x37627e1c327170d 0x369a188cb870622 0x3f163fd87fd0bea 0xc0c44b4fc79006)) (q (w 0x3f2e1458b871f93 0x20f27e6c5f512b5 0x247a7e7cb590882 0x17d45b34fd18132) (w 0x81411985ae9fa7 0x27064e082969fab 0x1baa1fdc3dd07f5 0x18dc7ea4fd793ce))) (q (q (w 0x3f6e55e893a9fb3 0x97a7eecccd079a 0x274722425f9552 0x3bec1068d0a9553) (w 0x1ae04e806a9a17 0x35827efc12f17d1 0x1e2c41c4d619af6 0xd723c5c83d1086)) (q (w 0x3dcc2004d7b8c72 0x18c0564f7385ce 0x341088ae69fc3 0x3f8e031818e8423) (w 0x13a7f2c17f190d 0x3f9e06280c9088e 0x1d2c3b28fb70e9d 0x6b47f081b08e97)))) (q (q (q (w 0x6c27f4c1330ecb 0x4cc1088feb99ee 0x3fbe1728d2e9fdb 0x3fc6400808b1241) (w 0x6ca752cea50ffd 0x834681835d076e 0x8e611c8c2e876f 0x3b0205fc027017d)) (q (w 0x6a43994c2f8516 0x1cce19c8e708353 0x3b4a681c2eb1f29 0x159c6b94e718ad6) (w 0x3b0634b8f129ae7 0x3a4a131c0e504c5 0x15bc75e4e9383ce 0x3a561c88e949d7b))) (q (q (w 0x369a381c5d50e05 0xcb47054da78d26 0x11ce2c784729c17 0x92a713c4dd1c4d) (w 0x16443ce424b839a 0x3b4e0e88ee28f3b 0x1b9a06fc00d01bd 0xcb41a946e78b22)) (q (w 0x3b8e2098f2886a7 0x3b6a624c1cf1891 0x6dc3f34edb8ad6 0x3c4e7c48e828fcf) (w 0x2bf2706c3af1c19 0x15bc6904afd839e 0x30561c38c149a43 0x13d26acc1e51ab1))))) (q (q (q (q (w 0x1a347ad44f58ad6 0x3c60e080f09e53 0x6a2455c6971155 0x159c6d641a981c6) (w 0x313e2218c4e9b5b 0x2f0a769c5931da5 0x1a3c3e54bc38d2a 0x3d6e1be8d2e8f97)) (q (w 0x28927c4c58307fd 0x33d40d683b70302 0xbb469743b78266 0x2fc41ed85c69f2b) (w 0x1d322e3c3ff0806 0xcc66d4ff38302 0x9ec74e4cdb8d3e 0x3fde16089a69feb))) (q (q (w 0x210a6e7c2eb1b9d 0x2ac45b68ff982da 0x33dc1c18d169ff7 0x3fb609981b11fda) (w 0x18c68b8e151449 0x3ff609981ad0362 0x190431f837b0941 0x195c32e861b0c3e)) (q (w 0x12864c98e7086f7 0x20843fe8f9310cd 0x208c04388a29f27 0x228e49788690ffe) (w 0x208c0818d21123d 0x218a7ffc92f10d2 0x333442f4e8b9d16 0x4006339867110aa)))) (q (q (q (w 0x347a801c51b104d 0x40c5ac44a18942 0x3e0416087faa00b 0x27a41d59007848e) (w 0x342a804c3bd0dae 0x124c3dd4d0b9a2e 0x2e9429c47bb8cba 0x12c4806c57b2017)) (q (w 0x2c4c33c8d8f201f 0x403a808c28b180a 0x3e0c716500f9626 0xa2c808840317e2) (w 0x404e6e088da9c5b 0x146c80ace3914f5 0x208c497896712c2 0x3014716901786be))) (q (q (w 0x142c5f84e2d8516 0xe0c7a781ac8a17 0x406e0c1874ca033 0xa2c2858c3d2032) (w 0x40662c3867b1fca 0x17043e383cd164d 0x1acc4c388470b7e 0x25a44b0851b14f6)) (q (w 0x208c497896711ce 0x19d449e890d112a 0x38b4285835f2032 0x2c9e1458c052022) (w 0x373c7ad83fb1f11 0x100a1fdcb271f16 0xe1450781b1017a 0x5b442540bd823e)))))) (q (q (q (q (q (w 0x23742ac8832980b 0x29bc4848f289c5b 0x3ca2808ceb10f96 0x25a44b08eb114de) (w 0x133c486889512ce 0x363c8068493082e 0xfec58983e30626 0x9f41578b27017a)) (q (w 0x1d3280cc3ff0806 0x406480ecaa91fca 0x1d2a80ccb271fbe 0x3f7c80e474b9b92) (w 0x190464f8c9a9b93 0x1acc4c38a7b0f8e 0x105c28d8559099e 0x25a44b0893d108e))) (q (q (w 0x208c497896711ce 0x37246c7890d112a 0x2c4c1fd901906be 0x3e221fdcb27017a) (w 0x2f40264b279eb6 0x378450781b1004e 0x2c9a05ec9db023e 0x37264ed8b2797ea)) (q (w 0x10041be82e71a5d 0xfec7adc9db07fe 0x4bc70a81b09f13 0x2cf43738c9aa033) (w 0x8f436187c708a2 0x2ca442786b31712 0x15640e08ea5123e 0x382c42380fb02da)))) (q (q (q (w 0x34bc49e851b0626 0x259c3ff88e712d2 0x9f444a8823125e 0x276c3088403055e) (w 0xef41fd8dc9017a 0x29b4805501d9f12 0xa145d38a7aa017 0x24bc4b38d2f0a36)) (q (w 0xd7c1be83f91046 0x3e241fd80bd13b6 0x100c177901c974f 0x2d5a5d3c3fb174e) (w 0x15e480684490cea 0x13742a64f898af6 0x6bc033854ca03b 0x13740f1901f8306))) (q (q (w 0x2c22810c5770a72 0x12a481090238abe 0x406413e83e31f12 0x3f9405e83ff0806) (w 0x18bc224900c9f13 0x40742bb50218af6 0x12340c1855f089e 0x30f47f5501d9612)) (q (w 0x1d6480e4feb825e 0x1a2c3a68ea5123e 0x3fac25790210926 0xb9c20082852042) (w 0x3f947c4837d1a5e 0x276c05e8dc9174e 0x158a1fdc28b07f6 0x2e9e5898579174a))))) (q (q (q (q (w 0x3e264368f9b1281 0x219440f81bb0ff5 0x228c33b8f890f96 0x10041578ba70926) (w 0xfec4b087d91432 0xdf41c184011fde 0x6ec40c4ba787fe 0x211a7cdc85f0fea)) (q (w 0x208c497886910de 0x3fbe0dd87de9fd7 0x28644518feb1f35 0x21bc7b448a38fb2) (w 0x34fc7c7880b1106 0xf741ed88a31b9e 0xfec3ec8ba71432 0x21c0db8cd090df))) (q (q (w 0x200c4a0884b1147 0x228c4234ba790da 0x228e43487ff127a 0x21bc14583850b8d) (w 0x3e6e6e78d2e9f1f 0x2ffc1ed83dd1f1e 0xe0c697486f90de 0x28647f5893c97ff)) (q (w 0x247a7c7c3fb0fb2 0x1ffc71c8feb9a3e 0x100c157850b203b 0x1172285c961070a) (w 0x1c4c380840f0932 0x36c2fe8f2905f6 0x2ff464d8543096a 0x34bc423854f0626)))) (q (q (q (w 0x9142858dcf1e76 0x5dc4278b6d048e 0x239c4b48961127a 0x2524497896710d2) (w 0xabc13e890d112a 0xa2c1ff8403077a 0x3e3c1c2886f0672 0x28cc35987c70f42)) (q (w 0x201a207c3fb16c6 0x6d4425445d96b6 0x6d4422470190da 0xb94720486f90ce) (w 0x373c1ff840106fa 0xf741ed8e4096b7 0x40961ee85829f1f 0x2d62813c679081d))) (q (q (w 0x40c4239029836a 0x208c497886911ce 0xfec81387d91432 0x40b65a9857aa057) (w 0x3cec2af85611b3a 0x1e84145850aa05f 0x40bc81590270d66 0x3ffa207c40f2056)) (q (w 0x201c3f088290382 0x6d47f7450b87f6 0xfec7ff8fef88ba 0x103c177850b8a16) (w 0x4084257850a9fff 0x2bdc2018bff050a 0x142e2078f5b1ffe 0x307a7adc1b716b1)))))))))) (q (q (q (q (q (q (w 0x211a7ffc5770a5a 0x3ec47387ff1eb6 0x286461983e306a6 0x100c13e85830fb2) (w 0xe141ff886913b6 0xd4e1fd840f0a16 0x12bc177900b0af5 0x3c0098fba87f7)) (q (w 0xf6c616840f912e 0x8cc60a450b84fa 0x2bc063458383ce 0x38046ce8b370906) (w 0x199c11c8fa90022 0xe1c334852b0e3e 0x36747178b0a815f 0x14ac0578d170e9a))) (q (q (w 0x199c334820d0b9e 0xc9c19a8f37170e 0xa2c38f8bf107c6 0x160c632850b04fa) (w 0x2be1a983870806 0xc9c19a87030ccd 0x17241884703870e 0x160c0578703182a)) (q (w 0xe1c63284030a16 0x39c2057c28b06a6 0x6ec43343538926 0x30563fe88211f26) (w 0x1be2616c38307fd 0x17a477384690816 0x17d41238ac31d92 0x11a43378e9a88d3)))) (q (q (q (w 0x17042dc85bf0c7e 0x29bc4fe87930b1e 0x146c7588a7b130e 0x220c7b5880b1a6e) (w 0x2bc19c889f1c82 0x1be61c2837d06be 0x17042df849f13ed 0xdec3e586410c7e)) (q (w 0x37043f588e315d2 0x237c46b887711ca 0x236c40888e911d6 0xdee35987b70f42) (w 0x16e42df863f08d1 0x261c7a08e230b82 0x1acc3db87a114f6 0x1a2c4fe8b63155e))) (q (q (w 0x209c24987ca88d3 0x11a4289851b0af6 0x17d42cc8ec888d3 0x33fc234896b12aa) (w 0x2abc35987a1048e 0x146c7db446996c6 0x11a44ae881f129e 0x16662fa8da688d3)) (q (w 0x24cc49889291256 0x11a635987a108d2 0x26e44db858d1ae1 0x16ca4fbc5f51d92) (w 0x146c53d85b718f2 0x3ec49987d50ed2 0x200c043886d1e4a 0x1e8437589f7104e))))) (q (q (q (q (w 0x2d8c55786b30f8e 0x1a2c4fe89a70b2a 0x91c67f81cb03da 0x30cc76b896a9867) (w 0x3ca424f87469867 0x18fc2e085bf03ba 0x146c5748a7b0c82 0x2234484881f128a)) (q (w 0x25744af892b0ff6 0x1e8419c84691866 0x109224fc6b30f6e 0x13f43a0859b086a) (w 0x22c041821d03ba 0x33fc53d864101f6 0x146c5748f25134e 0x30543fe89591f02))) (q (q (w 0x24b444889471042 0xdec24f896312ca 0x1edc3b489fd1432 0x1f5434587d90dd6) (w 0x1274738421d8d66 0xb94337821c86f7 0x19cc15786f904ce 0x10041ff835f070a)) (q (w 0x266a212c0af185a 0x20bc1ae449f893a 0x1da40f688970c76 0x261c3ea8cff0c7a) (w 0x34dc74d851b048e 0x202c7208e591106 0xdf41c282af05ce 0x19cc1ff840106be)))) (q (q (q (w 0x2bc61684250cde 0x23945588958884b 0x9f40f383e2905f 0x305605784250ce6) (w 0x363c34d84932019 0x1f4a616c8eb1c5a 0x23ac47186711c5a 0x2bc2128673077a)) (q (w 0x4044242891a8fa7 0x5b42a186850c7e 0x19c414c89390ab2 0xc4c79b884303da) (w 0x3d5412b82471d36 0x28cc4fe89e7039a 0x2d8c34586eb0f8e 0xabc1de87d30d66))) (q (q (w 0xa2c1fc8673182a 0x1f4e057842504fa 0x1f4c4728f811fad 0xfe433982af077a) (w 0x12823e9c0af084a 0x23642dc808b093a 0x23a447287eb11c2 0x153c72644a191b6)) (q (w 0x1f4a60ac4331636 0x30b23e9c0af0cde 0x238c47283bd0ce2 0x1f4c2018673070a) (w 0x2af2616c0af084a 0x1ee43388a171c5a 0x30ce475835f0cba 0x2af40ee846b0e8d)))))) (q (q (q (q (w 0x2abc320863f1da6 0x1acc5b189870f8e 0xaec61985b90b7e 0x238c6e08267185a) (w 0x235c43b88e51a6e 0x236c47488eb11be 0xe0c1af8af7077a 0x1f4c2018673070a)) (q (w 0x27da616c0af084a 0x2d72619cab1039e 0x40442e08493182a 0x146c320863f14f6) (w 0x2234484881f15d2 0x1edc3d08c331256 0x2d8c55786b30f8e 0x30ce3388f7a982b))) (q (q (w 0x11a623485951829 0x57c03e81af10d9 0x212c1d589a70f3e 0x24cc4af8257104e) (w 0x8742348c32982b 0xa0c133835f0672 0x27f41c186f9182a 0x30b45b189e90d16)) (q (w 0x100c1c280af0ce6 0x87621283bd0fa6 0x269c0af8c371a49 0x8744ac8f810756) (w 0x27f45b189e9077a 0x10943398c2d0d16 0x16344d4421d815e 0xeac76489b701b2)))) (q (q (w 0x11a62fa8ab1048e 0x1d1c37cc55d1935 0x29ec0ee85bf193e 0x2ba428d86410c7e) (w 0x24244a28843103e 0x1edc234892b111a 0x2abc4f486b30f8e 0x19cc619446996c6)) (w 0x182b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,788217355763310608),(16,6775131975356348764950071230414920),(18,127242025229758921382625287),(22,22655962938329228897502080622401189485860074209425),(35,828755250840281223),(37,954875282531164297),(41,117660227911766),(53,111611101716619),(56,16616688715103144019930474951534026758),(57,703177750965524787600633831443),(70,122406174417886809864421391),(73,16175038609),(77,1582191371073917348503010435743750),(81,792729752825897095),(87,73147908162443954744967215),(94,1085473625350594713),(95,114910240563337),(110,8154433764214355206280),(111,7969934784534295027859),(112,972895729361543321),(118,134704335896755),(120,3166841946425577600608726120151796729356886022),(130,25577393810342749760629556947743772732714110763015),(138,118477903405421912725274630),(155,65289927304997658451706002),(164,1675407238955245620),(183,117570471193471488694116358),(185,16616688732437931716369072554770653190),(188,7896026205551489368087),(197,119859250970779),(198,14362591327),(207,17780331215455261638169468966365478926),(212,85222285762590),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,1427393350507997788962507854914683611738660898),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(245,23757373539),(252,10846928735012546469894),(253,10847144907794660253702),(254,10847144912192706764806),(257,6899911046515666509959),(263,819750800968704134),(264,8486326528306989752467),(265,1035927981128999046),(270,41210936227057891499094559081384771631),(274,130870057148278909912268808),(277,126455515504777),(282,1121528813870252208),(284,128103306305670),(293,247605539200129040543652315146),(294,10994736874783114616842),(299,1053944575707963435),(303,837765199746654367),(304,1053944579064430763),(305,6936818040514165268627),(306,1053944578930204810),(314,124523344187269095199424524),(324,71333560143779537324466315),(328,51680335159311),(360,2271877479334687806636249575604240),(381,1378131176279400466),(382,1378133375302656018),(384,828762948898070675),(389,837769598330101906),(390,1089973376620331187),(391,56826413423925238221193362),(392,599232499111769452597506064552),(399,2434178864563237361124119297794082),(401,129359342613637189834522644),(404,15705358563),(405,131955691233424),(415,1085489020795486384),(425,12323366350190788861966),(428,828762948696719399),(445,100949475365900790123339790),(459,1116998273120780440),(461,1116994424628682904),(467,6368924221690545855929420603539496),(470,136904030511321),(475,8523413693779649421471),(476,842269348727054478),(483,136905372565705),(495,12886450362),(496,9187564022332975931565),(509,9150670545730831319185),(519,9187347844052834156712),(530,614082944138187988806549618735),(531,972895731106177177),(533,968390481809039495),(540,127243279833567804797796360),(542,532377692250503800826799186058),(543,9150634525731381903510),(544,10551947470165694996502),(550,132504641470601),(558,711652313672196120),(559,986403780873633931),(562,119860794843274),(564,1434575973947564016291928567619019310692821108244187807784),(565,1630361895557636173),(569,297137347494716228791800496162),(572,121510599155912),(575,6494028612805793497224),(591,2535581007247017824929279593553934),(592,41210936217154370926381459462374686767),(595,73148535320217264954949770),(598,1085494517279621265),(604,1522263958689046546),(605,1522266157712302098),(608,995413729444282515),(620,931043344366755122988261507124),(627,1103500120501665942),(628,106115422945461),(631,16443138197),(634,6774641752611875264426149283496015),(645,9187347847351838892209),(663,136903761952921),(667,136902151110809),(676,133055739748507),(690,11677712430),(692,10603978843),(698,14765654105),(704,23757406307),(705,9187568525932334817449),(707,16242262243),(708,16242229475),(709,837771247731761298),(716,111225787635561995961163824),(719,117660630597718),(721,13208332681419566997542),(738,13282160193960348811304),(739,599235521684586417551215804560),(741,4169387534761486311456),(742,1085496168560468137),(744,1121523314097201318),(752,517286689427102108695301729244003095109658),(759,16242204843),(768,13429734148749316948012),(769,2515288693821595256373964144181282),(784,9187577559523492823249),(794,1080984871345234064),(801,1675405039931916340),(802,37783101250491923128770592),(805,8966135550450710519986),(806,1121515068766748853),(807,1103498469489172659),(808,21542994014),(837,28455207006),(844,14351864145614343323654),(845,37783101309053563100954672),(846,14499438098204019736582),(847,118211594018951),(848,14315123789751604543522),(849,247605539200151558541587791890),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,309519165923712737481087778833),(855,1292559484488826894),(856,3547451),(857,27717009502),(858,14499591230488700059682),(860,73146875099735434166681735),(862,3514641),(863,3547409),(864,1094492919233421465),(867,3449113),(868,3514649),(869,3547417),(871,3416349),(872,3514653),(873,3547421),(874,3383583),(878,869293696008290350),(879,4722789838828884639758),(881,3318049),(882,3350817),(883,277331515939561726010775109666),(884,14794739135668052885538),(885,28992077918),(886,3187043),(887,3186983),(888,96217939001483),(889,3186987),(892,114852675792881973459378205),(893,3219795),(894,3285347),(895,2150183021712667094620374800023562),(896,86869740363801),(897,75264524470952838343073969),(899,16926990832651539952484374),(900,20335034462),(902,3547439),(903,123616834470152191827386402),(904,3186995),(907,4427745545029807398930),(908,3285357),(909,3383607),(911,136902151168153),(912,31435871654542306642878486),(914,3547447),(915,3383611),(916,2744635),(918,86441553765684210439553055),(920,133604085973038),(921,711652309847171095),(925,11843372707404541722672),(927,3547457),(928,3318087),(929,16617114724944771795730637837180223498),(930,25995004548547369836634130),(931,14942313105852063088706),(932,15052993570294320398402),(933,337599989490775089974565998746593439440952),(934,133050705985670),(935,1080944184179867760),(936,269902967976462551764787347462),(937,13909268413927742062606),(938,2842959),(939,2810191),(940,3481935),(941,3514703),(943,3187027),(944,80273610948636),(946,783713756404383878),(948,3449175),(950,3514711),(952,2842945),(953,2842911),(956,3514715),(958,1053922586415644778),(959,11806479192865622130736),(960,10551929453568162258970),(961,264946977058585753522872246294),(964,3449191),(965,109416420733194532735541276),(966,9150666051479267508390),(967,18136064262251954405982246),(968,32644945066125572801159182),(969,3481963),(970,2974031),(972,63144820767606640298569235107154460704),(973,66800715536541482602315915),(974,277331515939597768003812868140),(975,26296350451642499535708185),(978,2535600816102068336287974356025400),(979,54101644302786668746031130),(980,32644945174212514352021530),(984,36272091504896278249619508),(986,122408203798455938494070850),(989,517497626512137652817539563568),(990,27112849507),(993,100949254004974105169363023),(994,4722789838828884672534),(996,15385161086952794718268),(997,4612194984015461744688),(999,4722789856972772868128),(1000,94905289007684416478355482),(1001,5030631857609123864522029810827311),(1002,28186771550),(1003,74962293200719307437867208),(1004,28723642462),(1005,11585118278274758623261),(1010,1085489020191482032),(1011,34156102417216046910119953),(1029,810742502202212376),(1030,20771357884727134605634768046089519118),(1046,119859250946183),(1047,4868357717034559942733958706774063),(1063,4722789854223926640666),(1064,145657470096019569166547312004427082432546),(1079,1080950779503976473),(1080,1562779860714438678),(1082,7121294494496553648182),(1084,837749804301860922),(1086,864771402066083904),(1087,98967590600782),(1088,1085495617529675945),(1089,963869287847886934),(1091,981864992377716826),(1093,837771247530205330),(1095,11326598117525976858630),(1097,1085496168627544240),(1099,98968060395688),(1101,119858445148206),(1103,98967590600828),(1105,10552627601129058992175),(1107,232760536037143348928926007322),(1109,4237577169922119083631047376055497164277121058),(1110,828762948696940713),(1111,2914887322415409610766),(1112,13577366650333038239821),(1115,1121523865262686420),(1116,1121523865061171369),(1121,1906742115405528331646885341380630),(1153,73146875104243433854066857),(1171,16711909521),(1206,1094495120404390089),(1207,864786795631353905),(1208,196819561537603),(1209,196819561537571),(1210,14832836817),(1211,2629919),(1212,11437373169657520209951),(1213,3449209),(1214,596758433233301074223644999712),(1215,96718234961208694821560337),(1216,3383599),(1217,10671472667),(1218,9150670557827942711496),(1219,4722911482202540408888),(1220,3481959),(1221,2454431560583041301546289728946210),(1222,100615380738099),(1223,9150666051479267770566),(1224,119311240405195),(1225,3023183),(1226,38689795660254835544285201),(1227,3547423),(1228,11142297321521979711530),(1229,309519165923712734181814820878),(1230,1292559484488859662),(1231,1080925487582650427),(1232,792347516322584215799657332768),(1233,101167351095319),(1234,10551947470165694996494),(1235,11142315338119512449038),(1236,30225137972940911122120722),(1237,968374535870169230),(1238,11437526296992653131814),(1239,1704029),(1240,96718788228419618752167965),(1241,136355885252793),(1242,136902151209141),(1243,14020088512500382261301),(1244,13577348635934796931113),(1245,109962371203209),(1246,118211527385238),(1247,309521583996834513706558095408),(1248,232747236229669978938445873166),(1249,1116990023025008686),(1250,1445688469694529562),(1251,1121528814205984944),(1252,1044962122311065775),(1253,1121523864993988761),(1254,14315123807345938333762),(1255,1121502420356202632),(1256,13960290457),(1257,118208171548814),(1258,716157013415608374),(1259,963850593868234838),(1260,22482518110),(1261,132504104657065),(1262,16175005897),(1263,232756908816962640674497576974),(1264,3121473),(1265,117570471175457090184601610),(1266,3383643),(1267,1072111691360620170398830813226),(1268,3416379),(1269,2580767),(1270,3121499),(1271,80273610948732),(1272,103916332548273),(1273,106115355836596),(1274,1121522765482574024),(1275,4237642543515028428393549876454362307396730914),(1276,131957301846209),(1277,14631485535),(1278,3481903),(1279,316932297315487604913977212942),(1280,136905573802137),(1281,36574286084320138514333728),(1282,1292563883072208918),(1283,26599578080260235488075790),(1284,26296202859679909463449626),(1285,819735405792378934),(1286,38689426680315922522431502),(1287,869295344068010120),(1288,1544761063621574670),(1289,1427417850506677007530128195947216313386287135),(1290,1040432131183337622),(1291,3416445),(1292,3514655),(1293,1121530462063755417),(1294,136903761993873),(1295,8523265057399357448367),(1296,87421510426771),(1297,102815008759955),(1298,824241204979908742),(1299,1085473625686343855),(1300,8966176092743229816966),(1301,1116992767508553756),(1302,18136064257745605194104854),(1303,120407194779795),(1304,3383631),(1305,3416411),(1306,86870076629022),(1307,136352327803005),(1308,1080959577744744497),(1309,136352327802993),(1310,2744607),(1311,10588854480660022738958),(1312,19949416080169151672434694),(1313,1085494517078286505),(1314,132504104698029),(1315,131951596937240),(1316,116560313409685),(1317,121508115734677),(1318,121508719665298),(1319,95668115595310),(1320,1044962120432017583),(1321,10670530575),(1322,1040432130981970062),(1323,4362575931),(1324,1035930175722233917),(1325,133053389742141),(1326,12550651934),(1327,12885770304),(1328,13208413754460270542886),(1329,842269899086766219),(1330,232747236229651964539936358414),(1331,972895731307430035),(1332,9150670557827942449320),(1333,1035930179480633371),(1334,132505715417264),(1335,3481969),(1336,131957301846188),(1337,96718788228417968880746513),(1338,1085496168627437740),(1339,8892384587557446713513),(1340,103916332589228),(1341,4722911475605470642232),(1342,14497251473),(1343,1085496168627699916),(1344,316950433453554850310979813432),(1345,316932297315501120111107112986),(1346,16624574905800796888285198),(1347,3122240455364105195389349438561857214248787978),(1348,2028404384168011861222355525255174),(1349,75264524655624065786445995),(1350,11142315338119445266446),(1351,1540282755446235158),(1352,316936528740341710701602275345),(1353,828762947891413043),(1354,8633913992245169733770),(1355,132505110683753),(1356,18136064235226508149735438),(1357,1116976274834137143),(1358,309513724207903388917081309210),(1359,1085473625552126121),(1360,9150422825756194070571),(1361,108202661326189092844003375),(1362,309519165923766777377276010522),(1363,7084261359569871495198),(1364,120407194738827),(1365,103915594293390),(1366,96218677321870),(1367,3416427),(1368,38689574254271261716135983),(1369,30226318708694410943070226),(1370,8006823787225169404044),(1371,1058442130840871051),(1372,1080943079768596527),(1373,1396207697464320022),(1374,14020088508102268911676),(1375,12885639232),(1376,1116998270905163831),(1377,13577366650333239574576),(1378,12885680192),(1379,8486326530506415587462),(1380,121510733488328),(1381,864759852227338299),(1382,14765711573),(1383,118211594215559),(1384,127006881923177),(1385,995413729243439254),(1386,14564384972),(1387,16711885004),(1388,1116998273120706712),(1389,7084387452663326171179),(1390,118211191816342),(1391,8154433776310325674119),(1392,9187568541327712329912),(1393,14832853192),(1394,14765621401),(1395,100616455315603),(1396,113643749955257344492765209),(1397,9187577558973267247304),(1398,1121515066820534441),(1399,2028466290842674116885172300431366),(1400,1914089222441615402),(1401,1035929630799093894),(1402,12953518129),(1403,12953493680),(1404,515043509754858294182025461899),(1405,106115221594291),(1406,2028404386284037923462673126735878),(1407,136354072559711),(1408,14497259731),(1409,118761685950614),(1410,981864992377716831),(1411,9150454358654328406168),(1412,16174973137),(1413,87421510361227),(1414,119858982019126),(1415,119856968753176),(1416,1769677),(1417,136353804820632),(1418,10671513742),(1419,963850593868234847),(1420,12953518253),(1421,1802441),(1422,128657222615135),(1423,117657408626704),(1424,117659421892654),(1425,131955757547615),(1426,981902372282785819),(1427,8929309605301042208936),(1428,32340979549718945017839630),(1429,119311374540934),(1430,136905573990569),(1431,869290946759630990),(1432,10551929440923711389721),(1433,133056142303399),(1434,123617277192009961460531234),(1435,14765629585),(1436,4722789871818260496410),(1437,4722848418613416312911),(1438,693282995252667918627511648273),(1439,2028466291749516060052333485178886),(1440,127007620407462),(1441,1292566082363932698),(1442,1769553),(1443,136903627784342),(1444,11806479192865420607517),(1445,130307833176236),(1446,1085497268139204777),(1447,13356005721448725102666),(1448,24181431293125797785845777),(1449,14564294809),(1450,104576031414278396255133725),(1451,1085496168627806416),(1452,86441664356061815668711446),(1453,9150454358654395228280),(1454,62871522110316104501043340),(1455,1085494518957400233),(1456,106115221495953),(1457,27918336094),(1458,25569525854),(1459,4722929496601989464156),(1460,15200693646216236204092),(1461,16711606425),(1462,4722789854223926706202),(1463,4722789853673566847002),(1464,15975443353523779272733),(1465,4722789852024635015190),(1466,38690090763120168722120729),(1467,23287824478),(1468,38690238400127003955519517),(1469,118761685926023),(1470,9187564044875917402320),(1471,12953452601),(1472,1035946675981140168),(1473,9187577558973267239112),(1474,136903963369680),(1475,8486331036855090659496),(1476,38689094629935189449990173),(1477,13208413754460270772294),(1478,824256049930616982),(1479,1044962122311319752),(1480,1121530463808970968),(1481,94904624852840169098043423),(1482,12952510513),(1483,616567288431679147526644490420),(1484,1802321),(1485,16308322332),(1486,14496276561),(1487,1121530461929537689),(1488,1035946126091108552),(1489,106115221553213),(1490,1745104),(1491,10552519481751713579055),(1492,1040449725516931207),(1493,1121528814205984976),(1494,38689574254288305555890246),(1495,10551893412126692425745),(1496,86441553675596823252877329),(1497,316950432973840415854866948125),(1498,1121530462130938039),(1499,109412078436487),(1500,104576695564619044209549341),(1501,9187573055923462799573),(1502,9150666051477522112583),(1503,119861331779735),(1504,1121529914053157073),(1505,4464535439940503601184),(1506,1121529914053157077),(1507,153824247044126197521193770264095659122703),(1508,247605237042488138627654451218),(1509,960671696029278924051612762146),(1510,127000640020519),(1511,16617195862012035674647215093927985158),(1512,16175038679),(1513,24181431293125247895814161),(1514,15975456864322930016288),(1515,12953550905),(1516,134706416525492),(1517,940907275311942854472238596145),(1518,14295613486),(1519,38689094607384752834166809),(1520,118761685827607),(1521,792729753094414482),(1522,2028466291749552967052931537059858),(1523,13318846477486608433158),(1524,87421241925767),(1525,11437697476109758029862),(1526,2535581007851665260734022372622370),(1527,124526480408516941180502096),(1528,8855306451275415355536),(1529,12953518141),(1530,132504104689837),(1531,4612194984016132948048),(1532,111225898334040836727963728),(1533,136903694680217),(1534,12765709898993713274909),(1535,8929093428120613453996),(1536,132505715474608),(1537,4828247463051697865716831886419456869456289802),(1538,68175828312091),(1539,203543699298603833271004403441911579062160335296380934),(1540,132506990542953),(1541,114852675792886373922201692),(1542,8929206035155875692742),(1543,132504104698001),(1544,1089999768255258822),(1545,1085495067505336465),(1546,11585672304603553529903),(1547,103375480398456633684475911),(1548,1089990971021205705),(1549,1040450275608019079),(1550,15200693613226860347424),(1551,16175038676),(1552,8929264583050610270409),(1553,96718677800186443045756969),(1554,4612109392530448449568),(1555,132506856513737),(1556,133605495570636),(1557,16617195862012035563948715911860674566),(1558,41210936227057891499094559081384853551),(1559,1080969473349263407),(1560,297140974198442139580014854178),(1562,9187568538578664890567),(1564,8560329705972183711912),(1565,8929061901822569136274),(1566,8929264565456209174663),(1567,136905574121529),(1568,1044962122311344342),(1569,1121529363693281496),(1570,9187568552323835470040),(1571,1121529364297220297),(1572,247607957310063223079140941863),(1573,96718788498638895130804256),(1574,11806479192865622065184),(1575,136905439715529),(1576,1121529912375042229),(1577,1121523863249158325),(1578,1121523315305275561),(1579,86441664338046867269173273),(1580,14020520861914041778236),(1581,869297544769167533),(1582,1121528813870096557),(1583,10551929453568162258958),(1584,1040432681274704047),(1585,819750800968704143),(1586,136902151209143),(1587,15975290227836303171606),(1588,1094493471136735379),(1589,73753441132041179422449815),(1590,1121528812326559913),(1591,86441553801713007995387935),(1592,851282596369686674),(1593,130305081344173),(1594,132505111371949),(1595,1085497268072095913),(1597,7379494858986439647366),(1598,13355924648406880313355),(1599,1089990971155439762),(1600,9150666051479267909830),(1601,100067437764751),(1602,1121530463137489065),(1603,100615985512595),(1604,963875879145185297),(1605,100615985504398),(1606,1117024664621359281),(1607,2535600817311215543840439949131810),(1608,104575551798932480008347677),(1609,55011807029187214829690909),(1610,1116992773347090489),(1611,94018647244934),(1612,869290946491195534),(1613,114852675792881974466011165),(1614,30226207906616834150203432),(1615,2535600816102142132265419658395682),(1616,30225137972940911122120731),(1617,11806479223652350337056),(1618,114859759342597481028821024),(1619,117269494144196338226946082),(1620,37781330205425513064038426),(1621,819754099772031030),(1622,12214681654),(1623,1049465169229701263),(1624,1085463729074946190),(1625,12214550582),(1626,981904030141407378),(1627,30226207893104935756464168),(1628,16175038669),(1629,8633913992795529773222),(1630,1044962122311000233),(1631,6899902026121131114550),(1632,106114684625049),(1633,8597119583838369095820),(1634,1049465169229701254),(1635,1040428282691272873),(1636,7121294495598012334134),(1637,74962293182699961126068424),(1638,94905289007702009469853725),(1639,869296444452053046),(1640,10551947455322220896270),(1641,96218677100583),(1642,3732416491815380238939521087168526),(1643,9150670557827942441133),(1644,1950085030084952078),(1645,73148055835457595490033799),(1646,98416425255046),(1647,8633913992245169840270),(1648,120410952949907),(1649,1035946125889290374),(1650,16616688737389691836617105506075492358),(1651,1040432681274695830),(1652,1103503417291497651),(1653,788210208669253766),(1654,8043748777478558138458),(1655,8523413684433464967302),(1656,788225053955334286),(1657,96718788228419618215272465),(1658,118210050646163),(1659,599232499111764944048062873743),(1660,8855274904080005603375),(1661,1062978720112394410),(1662,10201325592),(1663,4722789847626051567654),(1664,1085486821168128145),(1665,869293696008462448),(1666,96718677547955175890878481),(1667,824246153117778006),(1668,963870386017198219),(1669,1040432681274564746),(1670,1089999768187879590),(1671,1121528813870399654),(1672,11585118260682304167978),(1673,10671538191),(1674,87421241958547),(1675,101167351980179),(1676,1121528814205796553),(1677,86871082655759),(1678,11678236718),(1679,111225898279992691517685777),(1680,4722722293080878473238),(1681,102265185222683),(1682,1080966175754420251),(1683,131950053392449),(1684,13577366650333306880080),(1685,4612109392530448465962),(1686,1089968428347293712),(1687,133052987965608),(1688,8486371567602402451558),(1689,70729134154481968390389898),(1690,810744701695393960),(1691,837768498281513018),(1692,96217938968711),(1693,96217938993287),(1694,120407194804371),(1695,810742502202261534),(1696,864790096045736000),(1697,8892118868581959295122),(1698,824256600088977543),(1699,601696894284332867983982583872),(1700,72844901917268156863602854),(1701,8043645166094993940544),(1702,815247750492995727),(1703,133603548201018),(1704,1040455773099180166),(1705,1094503917571063974),(1706,8486466149785069477952),(1707,101716571013289),(1708,70729023469513376347185294),(1709,824254950485901447),(1710,968389380887666823),(1711,73450176591902203830222986),(1712,968374535870103697),(1713,2596457946922180315549132560752669),(1714,132506722140336),(1715,136904768495797),(1716,91819892457607),(1717,106114684657835),(1718,136123913954124955811270482328714163101705),(1719,69520060742900351029821599),(1721,12322906976431257542726),(1722,1080983771833532560),(1723,12550537232),(1724,968374537145409671),(1725,1094490720210043030),(1726,842273747109200022),(1727,14631502036),(1728,2028466291749516073565333873770506),(1729,6715263404610951700495),(1730,2028466291749516073564784185065478),(1731,102815008669835),(1732,851283146326794409),(1733,1704025),(1734,14832845001),(1735,1786057),(1736,136902151110825),(1737,8633787863964255625246),(1738,1040428282691043463),(1739,1040455770549117063),(1740,15385147569556775780426),(1741,127558852501670),(1742,14228791441),(1743,96768768532615),(1744,9187577558973266985127),(1745,6789226075725338370219),(1746,1053944579802652841),(1747,13577348635934797389872),(1748,132505916866772),(1749,1878060425422848042),(1750,12765628834750780792858),(1751,136902151168176),(1752,16443457752),(1753,1117024664621359272),(1754,131957033476281),(1755,13355929156955920621615),(1756,1121523315976298665),(1757,2089320948200596116642836349575182),(1758,16617053857904990317674203731435069449),(1759,1121502422369714342),(1760,9150422813659485626426),(1761,9150548930945954291766),(1762,72543260834744847966658703),(1763,1117024664621293736),(1764,1090003613928349879),(1765,74962293182682366792278184),(1766,9187568552321285021865),(1767,106115154387089),(1768,16711614617),(1769,986380138286637190),(1770,1053910488633172043),(1771,96768768655499),(1772,8929061902373466046630),(1773,15771877406),(1774,74962292998031483535220909),(1775,941344690761965702),(1776,16174882969),(1777,1085482419764977679),(1778,8929309626192165789865),(1779,136902151209113),(1780,842269899086880907),(1781,7121262966551994310710),(1782,14430109900),(1783,7822360836893427728552),(1784,121510733488343),(1785,8154438261760695328822),(1786,716156463526002742),(1787,87421443252359),(1788,74960522106096258035064984),(1789,128106460790951),(1790,8744810635517526139046),(1791,10603937822),(1792,1121530461325631671),(1793,614091106010991057464523587752),(1794,16711811276),(1795,13208337187767973437478),(1796,6789226072426199376019),(1797,103916131229846),(1798,599232499222449917039696265384),(1799,126452159406151),(1800,8486475169636828758150),(1801,1094501715057696903),(1802,101167351849095),(1803,133603548414016),(1804,75264635363083714307678375),(1805,4929100957977402469016370397888576),(1806,792729752087707787),(1807,1040432130981437511),(1808,761937),(1809,1117019159747502185),(1810,103372086837062067108372502),(1811,131955691249808),(1812,100615985512601),(1813,673463562802440916150167601159),(1814,981886981737521210),(1815,515043509754858295831762706571),(1816,6789226074074862731402),(1817,6752296548333794738314),(1818,13960290441),(1819,96217938968721),(1820,1117025763930808425),(1821,9150639029324163661929),(1822,869293696008708238),(1823,69520060747404500412448832),(1824,1116991675178483832),(1825,124526443478996696596742192),(1826,120407194714251),(1827,1085473625216540847),(1828,96217938968715),(1829,104576031423285595711594522),(1831,13355924648408021327914),(1832,7121294495597609738408),(1833,16242204859),(1834,968375087236792473),(1835,1000293334364073782189368819741),(1836,124806650757288),(1837,74962256293718160435437736),(1838,842273747646120104),(1839,98967590600871),(1840,133050571563089),(1841,1117012562744901725),(1842,133055537717341),(1843,3121437),(1844,7859263338288086687922),(1845,113643749955257346237980728),(1846,15680308985534809243696),(1847,842273747646005278),(1848,12322888959833724805134),(1849,896317493198766215),(1850,1089998116705755302),(1851,842269899086995622),(1852,133601266450462),(1853,170161290407195015609613930756355599433762),(1854,136903225057464),(1855,9187455916698049331334),(1856,6936818046012461760659),(1857,8855148803289835233310),(1858,968375087236792467),(1859,1040432681274720431),(1860,8523238036351483216022),(1861,1035914781552861214),(1862,133601266843678),(1863,10604068894),(1864,1121529363692978356),(1865,1121529363625943209),(1866,118760209195161),(1867,9187577554575019221164),(1868,16711868624),(1869,1053941280395296874),(1870,98967590625448),(1871,1035927975088218151),(1872,119850727104539),(1873,86446239306232926069579790),(1874,133050571022351),(1875,963853886832238615),(1876,86867525984283),(1877,837719562362544155),(1878,7896044219949998620695),(1879,963870386016215063),(1880,233104854622302),(1881,11437373169657520111647),(1882,86441664356074460052430873),(1883,136355885293753),(1884,96718788444595699669393440),(1885,1121523315305357481),(1886,23878056036510077672480790),(1887,10588994098295986184221),(1888,13577312602188029632529),(1889,747786514375139103323181146126),(1890,96722699510146236577939504),(1891,136355549028417),(1892,109412398870107956040917039),(1893,106115489980561),(1894,6789226074625692450975),(1895,1085463728873529489),(1896,106115489964177),(1897,37783396502000237560561704),(1898,37783101309054662545375249),(1900,5801160379221589825298740680187936),(1901,86441406191725022686732313),(1902,13959405657),(1903,112736502093620529255030818),(1904,27112816739),(1905,136905372541104),(1906,9150404794861318774800),(1908,10847144907794660253719),(1909,12766061180315008196639),(1910,63145794043468081231188187460934246448),(1911,62481180045575623294736281731837919280),(1912,411078048925814595148352666896638757109794),(1913,8486466110754688671830),(1914,96217939001489),(1915,2069053383298171102396776995635206),(1916,1058442681200525451),(1917,828762946549137542),(1918,4612194984015730294826),(1919,70126220951324129169359015),(1920,864770297587687439),(1921,1121530463808970936),(1922,136905573728409),(1923,132506990280849),(1924,1837515932604981266),(1925,131948912058429),(1926,21269514139569644596088974782211817503),(1927,1080983764852793371),(1928,96768768688143),(1929,72542412077321079686029339),(1930,8634058081589755764803),(1931,309517351944682983435171766286),(1932,38689094625413994817773590),(1933,792729753094307879),(1934,30575955900950688850275705920032079903),(1935,106115490029721),(1936,20771641895413477735140884063891873826),(1937,119852002402331),(1938,130872086713497819736834095),(1939,963817601472126993),(1940,61147023406922231373257586619848196130),(1941,1121497472553894036),(1942,202868284858462),(1943,1121529912375124149),(1944,114852675792873176225456179),(1945,616566985831122729758635704488),(1946,851277098341736590),(1947,103916131229862),(1948,16712081628),(1949,14765203601),(1950,13872496542763753201720),(1951,309513422935706200340051525663),(1952,1693423836756484184),(1953,53175245572228331539964286925090848782),(1954,130306960687304),(1955,1121528813870317752),(1956,16174940336),(1957,16174678161),(1958,109420847456375717147140143),(1959,614090803558139171387154432151),(1960,6863008500583537827867),(1961,534850550051423518200243028102),(1962,9150639005139001606187),(1963,297140974382909596262176669748),(1964,36574175430877293685628960),(1966,75263602219316446341030067),(1967,128648967970844),(1968,108202698242195238399959087),(1969,995412625906122888),(1970,1080992561818869838),(1971,1116992768381034553),(1972,98967590600732),(1973,1080962878159519856),(1974,539769061058762446553242501160),(1975,594245071879327059109264850984),(1976,8523413675636834746439),(1977,132506721984685),(1978,98967926169768),(1979,1053900590075338767),(1980,47524647472956074956047890093449797664),(1981,94909827478771122207391791),(1982,94905289007684416478371869),(1983,91282533294843413626478606),(1984,8855491099955487432747),(1985,1080963428250927248),(1986,837756396002205711),(1987,4868238866327532901533590650863630),(1988,10552519512538978910332),(1989,106115422855313),(1990,41210489895183208790744993688323481631),(1991,9150454359204419666040),(1992,708157923351705319768492081183),(1994,8929309605300572397740),(1995,136902151053457),(1996,10552096106546590908447),(1997,8929093427020900434065),(1998,981863889644150799),(1999,594249908615704261544725004347),(2000,8929075414271926919334),(2001,57495885682290613087345441253907357722),(2002,114856808354457839905390652),(2003,133603548545088),(2005,16241877098),(2006,708157923351444088996785020950),(2007,981886981669904411),(2008,5801308944721869864786460504481814),(2009,1022435325195247754),(2010,869297544769200304),(2011,38690090848697360352739384),(2012,4868357717035666891503464155045919),(2014,14564253847),(2015,981886977240719387),(2016,126035128862761117727039514),(2017,69520208325863988654358696),(2018,61149356163810470992470466766716665872),(2019,7464521016090145384820854793568272),(2020,1094475326778867880),(2021,73450729872625577051357231),(2022,1089999761073643629),(2023,86446239306232926069579798),(2024,133044061331471),(2025,38690238436166247341867100),(2026,1040455771018895529),(2028,8966158051954092548265),(2029,940906973449409311594649436220),(2030,63144699070676160513763438210832523293),(2031,100615985438855),(2032,783711556978466950),(2033,981886983751221391),(2034,120408805466259),(2035,53198934853679317580349574),(2036,7932924206095099101318),(2037,111230104205200441186058257),(2038,599232500181721142918775160991),(2039,711652313672196127),(2040,1116971880478531599),(2041,8929066392227318743174),(2042,130304208887976),(2043,91278068826982759924899854),(2044,1053900593028358171),(2045,579394627480183383199175819311),(2046,118209849516191),(2047,16175038617),(2048,777499792744494537431679483933),(2049,684615321202139223),(2050,708130115437997659825648148505),(2051,594281947880267333963476230187),(2052,47690922706501800334697931714337300506),(2054,1117010369292337304),(2055,9150666042131673710736),(2057,9150548933144977547322),(2058,5030636814202585928513700313628728),(2059,5030636817228664032215661655621726),(2060,101167351980167),(2061,8929210507415394599046),(2062,911198831244116028097733468208),(2063,990912328638914699),(2064,74962293209717710599356568),(2065,132505984000209),(2066,1089977225380847784),(2068,86441664356061265778647062),(2070,13960315033),(2071,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac41d5831b1941 0x257c12b882715d2 0x3054234894d1266 0xef419c82bb056a) (w 0x1acc3db838506be 0x100c3398b6313d2 0x26a2234c0af084a 0x190406c8a7b0442)) (q (w 0x2ba41d582670a36 0x3e044178f6b1042 0x258c4b2892d128e 0x1edc4f4821d08d2) (w 0xce461686b316c6 0xe0c1af8af7077a 0x1f4c2018673070a 0x2a9210ec0af084a))) (q (q (w 0x323c574422182da 0x16fc40e89071112 0x187430f85c10b72 0x15ec55a8b5c88d3) (w 0x187c2348ef28fa7 0x29bc3db87d30926 0x1eea234ceb10d66 0x209c71187d30a36)) (q (w 0x1d1a234c4691266 0x326c3ddc1dd0aba 0x241c4448841136e 0x163c2dc85bf0c26) (w 0x2bc337821c905f 0x2cf40398d6c843b 0x1b2c36980bb0172 0x1154246875d0d7e)))) (q (q (q (w 0x70424988d90116 0x236c4088dc1201a 0x21dc46b88df11d2 0x6dc0b287c48173) (w 0x38b405c80bd10aa 0x19c407d8c2711ba 0xc0c1ab8b871066 0xbbc69b87eb0626)) (q (w 0xef420182af04fa 0x19bc47188eb084a 0x2bc10e89db0ce6 0x1d4c32e40b98516) (w 0x3dcc46e85b708aa 0x1fac46c808b0ce2 0xa148108493095e 0xe141fc8d371b82))) (q (q (w 0x238c05c835f06fa 0x19bc21288db11d2 0x2bc10e89db0ce6 0x326c25b87508173) (w 0x22c0418c911712 0x7b449c82990ab2 0x1fec79b88430ce2 0x91c122892b1d36)) (q (w 0x27f44f381cd04ae 0x1a2c37587c71466 0xef405786b316c6 0xbbc201827d055e) (w 0x19cc33784250806 0x2e4057821d13b6 0x372c3068a688ea3 0x276c057866f1626))))) (q (q (q (q (w 0x1d441fc8385043a 0x74c6a84753884a 0x39640078013002a 0x2c9427a8f22956b) (w 0x91c4d3884f1f3a 0x13d6345875913fa 0x3056495851b103d 0x26a428d82b90fb9)) (q (w 0xc6c42780d9164a 0x3054558824709ea 0x144c2c985770a9e 0x3dec2db8a7b0cb2) (w 0x124c55a82671ee6 0x19c461383fb201a 0x2d8c3db89e90ea6 0x19cc1de83390d66))) (q (q (w 0x2bc10e866f13b6 0xe141be835f0172 0x24e2057c4250ea2 0x1d2a05ccab11ff6) (w 0x220c0078013002a 0x21040b68936801f 0x24a428d881c843b 0x1096801893287f7)) (q (w 0x211227ac16317bd 0x1d2e4108867200a 0x1323a8ce0314d1 0xf34402444d889a) (w 0x236a3a9cdc10a36 0x1d4e3a9883b079a 0x24f43438559108d 0x100c1ee8bfe91b7)))) (q (q (q (w 0xffa55acaf70802 0x287c72c4b2586fa 0x287e16982d91cb6 0x3faa2e3cdcf0b8d) (w 0x30b63d08bff8b72 0x254c7e3895312c2 0x1ffa619c6b30f42 0xb7c4b086b3185a)) (q (w 0x254c0578565055e 0x259c0578565143e 0x15ec6ef815c985b 0x31e680a8960986f) (w 0x30b42018385202d 0x8242f782a69943 0x100c1c18ca11cb6 0x30b60578565185a))) (q (q (w 0x15941708af71a69 0x37742b24ca193b6 0x30b465082e70802 0x2ec44334c2d815e) (w 0x2394410893b1adb 0x34fa6b8c5b91f8e 0x220c4058f6909ea 0x3f3c43344f59a6e)) (q (w 0x1a143418e2d0bea 0x35c432b8753182a 0x1edc3e38a191f12 0x1acc3ec863d0f42) (w 0x19bc07383290c76 0x81c07d81390ce2 0x13d4181835506ae 0x2f7c43144f5855e)))))) (q (q (q (q (q (w 0x13d4494881d14d6 0x82431b835489eb 0x2fdc5ce8abc8caf 0x305421285130ea6) (w 0x2392212cfb70b72 0x18623a5c92d0e96 0x29bc1de8abd1c42 0x1ee43df8401142e)) (q (w 0x17d44df865d055e 0x389c26447538b72 0x78c31d81af0306 0x406419a83031a9a) (w 0xb4c27a83e31a2e 0x100c1ff82d905be 0x19cc2b2866f0652 0x1eea27acc2d015e))) (q (q (w 0x323c0078c9b04ce 0x222448388e11082 0x17042df86410c7e 0xe0c32e865b1f6e) (w 0x3d0427a835f06fa 0x19cc35987c70f6e 0x19c473147bb985a 0x21242fa880b9936)) (q (w 0xfea4dfc8e912ba 0x13d43dd835f084a 0x1acc3e3866f137e 0x10923ddcc2d0ce6) (w 0x25ac4ab84f506be 0x1acc3e3866f0f76 0x1be23ddcc2d0ce6 0x18fc133898b0bf2)))) (q (q (q (w 0x2ba4007865d0c82 0x13d41af837d0706 0x1acc3e387b7108a 0x25444b2890b1122) (w 0x19cc337895911ca 0x258c410851b185a 0x2c0227ac7bb125a 0x19c407384c9196a)) (q (w 0xcd418183570c76 0x100c1ff82d307c6 0x19cc2b2866f0652 0x11a237ccc2d015e) (w 0xa0c3fc85c1105e 0x70432e863f04ce 0xfec574800f0802 0x238471f881d1082))) (q (q (w 0xf944df84251252 0x1acc3e387b70cde 0x30b405786730aca 0xe0c1be835f09ea) (w 0x10944ab400f8df2 0x1f1c337800f12d6 0xd7c61686730d66 0x3f7c7f3400f8df2)) (q (w 0x10043fe8283014a 0x2114169886f0382 0xe0c0078f6b1042 0x2bc2b286f906fa) (w 0x375c699400f89ea 0x287c212c2090802 0x32d42098f5288d3 0x351431d86710992))))) (q (q (q (q (w 0xcd418183330602 0x100c16f82d907fe 0xffc16983e3070a 0xca400783850806) (w 0x19cc2b2866f08d2 0x1d42007cc2d015e 0xb845138a9f1b96 0x34d46398a688603)) (q (w 0xb84180837d0706 0x13d61168cba88d3 0x159237cca750ea2 0x19bc057867308d2) (w 0xd72234cc2d001e 0x8241558d9f1c26 0x159417084248f77 0x19bc05784690ce6))) (q (q (w 0x1592007cc2d001e 0x2be33786730602 0x21ac180c08719a9 0xc043fe44259002) (w 0xc061578d0310ce 0x2082234cfcd1b4d 0x1c04413482f90de 0x24a6417846910df)) (q (w 0xc0423485c7113d 0xf6c15789531252 0x1acc3d083ff07ba 0x373c0da84248603) (w 0x20947c7884910d6 0x3c7fe83ff0602 0x137c5c04301855e 0x19e46c784259afe)))) (q (q (q (w 0x3c63c85130aee 0x3b54490446986be 0x258c4ae8b5b1002 0xc041fc846912d6) (w 0x19dc55a88b5055e 0x7fc69743018ce6 0x67a1d7c3af06aa 0xf6c1d7419f82ca)) (q (w 0x16647b543af87fa 0xb641578d311d36 0x1acc3d084e907fb 0x259c62d83af18b6) (w 0xff21d7c30112d2 0x3ac5f143fd85a6 0xd3c1a5850d0776 0x1e8400783fd054e))) (q (q (w 0x93c1ee8c790a26 0xd7c1be83831a5e 0xc0618086b3075e 0x25a21d7c41917c1) (w 0x19dc33989670602 0xe1429380e08603 0xc06007830101c3 0xc466ec82270621)) (q (w 0xffc18881e71f85 0x3cb41fe43118806 0xb6414586dd1ed6 0xabc61943fd85a6) (w 0x259c180831105be 0x2d1430c43118806 0x31e428987a11f9a 0xd7c2dc89690d66))))))) (q (q (q (q (q (q (w 0x259c4a989610622 0x11a65dc88d88623 0x16662fa8af51b4d 0x3f2a2e3c9f107fd) (w 0x100c13e85c703ce 0x2ec443645c787fe 0x250441380fb0266 0x19c4360880306ae)) (q (w 0x23ac1fe82df0606 0x24a637589970806 0x3ec0998bb110c9 0x3f141ab8939103e) (w 0xb7c18186710d82 0x100c47182af07fa 0x171c2b289290b32 0x1bac35989970f42))) (q (q (w 0x16661888301001e 0x91c4fb83cb13cd 0x4cc5d888628b8f 0xd5c49b881d01f6) (w 0xc0c33886c10ff2 0x171c2b28d3105be 0x100c4cb8889055e 0x1acc53787930f8e)) (q (w 0x23844a78eb10dd6 0xc04007859912ae 0x19c449b45998622 0x279a2e3cc9b0ab2) (w 0x4cc6b64929848e 0xd5c49d882101f6 0xc0c33886c10ffa 0xff647283fd05be)))) (q (q (q (w 0xff42b28bf31251 0x1bac4cb8959055e 0x3c2cc840311ca 0x2d121fec3110602) (w 0x31ac28645998a26 0x26fe17a863a9317 0x15dc2b184bf1315 0x196431e86711622)) (q (w 0x1acc7db87b70a26 0xc44194800f0b72 0x21021fec3fd06be 0x17d435987c70b8e) (w 0xff44ab88e1129e 0x213a1fec3110602 0x24ec2ac816d0bc2 0x25644b283cd0ce2))) (q (q (w 0x2d8c51986b30f8e 0xc041fe88e5108a 0x202c42443fd8622 0x17d447486b30f8e) (w 0xff44b5896312ba 0x15ea188c3010622 0x2b546ba43fd8962 0x17cc2f881e308c2)) (q (w 0x19d435987c711b6 0x2e1c6bc82df053a 0x89c1f183271d0a 0x100c1de8fa104fa) (w 0x1624188800f07fe 0xc06188866f0602 0xc44180866f12d1 0x187c79086188603))))) (q (q (q (q (w 0x16e44b889730cb2 0x124c411851f12a6 0x31e428983850af6 0x29bc35987b706be) (w 0x11861808eb11312 0x10642488a611231 0xd3c2f8850f089e 0xa9c142807d03da)) (q (w 0xb4c12984010552 0x1d644c484610aca 0x31e428985891d62 0xdf400783111a5e) (w 0x2584180835f0706 0x25b42bd430192d2 0xc02227c5231b1e 0x240a180c3110cde))) (q (q (w 0xc044b3446183ce 0x24f2180c3110cde 0x21a43f383118cf2 0x1ffc48f895b108e) (w 0x127e160849e8b13 0x1ffc48f895b11ce 0x228a2e3c9691a36 0x228e375880b932e)) (q (w 0x1f8442d849d1f0d 0x240e68d88651d06 0xf344b8c1630751 0x217c2ac822092e7) (w 0x88642a88651052 0x10a42828b1107f9 0x8141198e890b62 0xffc201827d17e2)))) (q (q (q (w 0xf6c201827d1f36 0xc0433b858707fe 0x3af448f43fd801e 0x24a47bb82988853) (w 0x6d4423498b8e1a 0x159443484291046 0xc9c7058e5501f6 0xff47d083e303da)) (q (w 0xffc20182af04fa 0x306a1fec00f1ffa 0x6147f08d5d18fe 0x33d40d681b11ac2) (w 0x26f425844298266 0x16244b049f78af6 0x3c18086770852 0x10a47c58d2e8853))) (q (q (w 0x10a61fe838306fa 0x3fa46b0817f0cf5 0x162661e8133035a 0x2ca22e3c5c712c1) (w 0xf340b18ab58132 0x3da474d887f1a6e 0x2c0a5adc2af05ca 0x2c0e2528d9d15aa)) (q (w 0x29e414187d31e9e 0xe141be8b5b0802 0x25a42c385650706 0xc042c485c710d2) (w 0x10a42b2800f07fa 0x2c0c1418b5c8b8f 0x363c69782e51da2 0xdf461e81331fd2)))))) (q (q (q (q (q (w 0x10a41fe8383070a 0x171c00783010cea 0x228e33a88a2973b 0x247c4738a3f2051) (w 0x106403e8823108e 0xd3c09a85b31fce 0x1f4c2498b0301f6 0x34bc17284010506)) (q (w 0x17741c1838506fa 0x2e7443488a31b1e 0x10a42b285c70cea 0xc0400783fd0706) (w 0x886110886687fb 0x204446c81b51d79 0x1b5c7e0891a8853 0x171e0b18fad1d7a))) (q (q (w 0x6d440f8ab51029 0x10a621481630b8e 0x1e5c3c585f51089 0x10a441988431316) (w 0x58c46144298442 0x212c12b886d1246 0x7b407d842911d6 0x1b0479b83570ce2)) (q (w 0xabc13e83e30606 0x3ff41ff8403077a 0x1a7a214c5650cde 0x171e031800d1abe) (w 0x16ac2eeceb70c75 0x2b9c63483090a22 0x18c2e38a25098a 0x171e09981ad0362)))) (q (q (q (w 0x1b061108d1b0dbd 0x238c46c8ed50fd5 0xd7431b878c8f17 0x3a8a360c6c101f6) (w 0x33e478984012012 0x1abc75148a3855e 0x3ee4360878b03da 0x346c1108fef1146)) (q (w 0x200c3f389408d5f 0x257c425886d1246 0x67a357c6af12ca 0x204446c88dd036a) (w 0x3e920cfc83311c6 0x1b6c50b8759091e 0x3a840d346c18dae 0x153c20c819f0d82))) (q (q (w 0x2b5425f85770a12 0x4d47f3807d1b3a 0x124c2528b0301f6 0xef453c82830fa6) (w 0xdf41108b5b0802 0x8862b28383070a 0x1b5c1de89e90755 0xb943808f990802)) (q (w 0x21b4413894102c6 0x23ac4258257113e 0x171c33886af0442 0x10a41be83850706) (w 0xff433786730aca 0x29e2110c301001e 0x100415383b104f2 0x8841048a1f0806))))) (q (q (q (q (w 0x240c43342218602 0xe0c16c8c608603 0xff661e8fe88763 0x882214c5c71ff9) (w 0x3df44ad45c79b92 0x1594357c84711ce 0x3fb443486eb0d62 0xffc7068b868f17)) (q (w 0x176c7b98d2f06fa 0x276c3c586751b1e 0x1e2e2e3800f0442 0x1c040d180991245) (w 0x23ac425882702c6 0x1f6450c88690f16 0x171c2b28fed01c2 0x2c9472045c7801e))) (q (q (w 0x1e2e4ed8bf51f1e 0x1a1431f86410e89 0x24f42ac807317fa 0x285c35789730cea) (w 0x1b5c36789e91466 0x21a41e681630346 0x25a4411884711ce 0x19dc2c383b68d5f)) (q (w 0x129c0168ae6876f 0x18c1db858907fa 0x3ff40d681b1070a 0x2c9a016cde50266) (w 0x3fbc35743b79bca 0x38427983391a36 0x29e21fec3b710d2 0x100c5ae862b050e)))) (q (q (q (w 0x303c17784ad095e 0xedc07083fd050f 0x3c2e3802d1bca 0x34042bd43b78442) (w 0x105a1fecde31a36 0x19d42af8561184e 0x3841438f8c894f 0x129c2a7878b0672)) (q (w 0x21ac110800f17a2 0x37940168565076e 0xb6110800f0b8e 0xf341238ea9109d) (w 0x20a4436886510be 0x21c66843b790aa 0x12b646e88330fd6 0x6c410886711fc5))) (q (q (w 0x1f7a108c133035a 0x3a8c043819d0fa2 0x2e9c7bc8fb1095a 0x1f643758a190d62) (w 0x29e21dbc3b71fde 0x12bc201862b050a 0x3841db8c0f05de 0x276c10886710aca)) (q (w 0xb411086730cde 0x115476c4211801e 0x156439788a71432 0x91c1e690011d52) (w 0x20a4436886510be 0x28cc23443b790aa 0x20cc47184ad0dae 0x7f2234c8eb11ba)))))))) (q (q (q (q (q (q (q (w 0x1ad44d486f50006 0x16446db4003839e 0xc5c10b80030b1a 0x2e4c1d5829b04e2) (w 0x1c4a001c247134e 0xc8417d86010e32 0x1a1c342823d08ea 0xeac0ca819300e6)) (q (w 0x207c1e689730ab2 0xc039c95f1086 0x24e43e8883c842f 0x27f475082171282) (w 0x1b3c4f48aaf142e 0x11a475186d70db6 0x2abc4fe8002842f 0xe36b86db13d2))) (q (q (w 0x201c3f081c1076d 0x3fbc10b43219052 0x3841438d1b0642 0x17342ca86110672) (w 0x38633885650cde 0x382001c1770005 0xb410886730852 0x211a016c221001e)) (q (w 0x3282070c93d02ca 0xb4145822117ea 0x85e1c184608423 0x85c5348c731941) (w 0xb4170828b0422 0x139c31d42118442 0x18b44de8417097e 0x37f41a7834b087e)))) (q (q (q (w 0x1be41c18cd70c12 0x19bc33980af0652 0xb84145800f0422 0x34d2007c221005a) (w 0xec4630837d1ad6 0xb840078209054e 0x2e1a007c221005a 0x7043f0402d915a)) (q (w 0x2be7f7845d1052 0x100a108cf9110b5 0x3a8442f421785b2 0x2d6442042219d52) (w 0x12b442a428790c6 0xd2e04589a68643 0xe04c80030e59 0x3a121c1c45513bd))) (q (q (w 0x7fc6eb43b1860a 0x11761848e84887f 0x2b9a230c09f1df1 0x6b223acd1715e6) (w 0x341c51244ad80c6 0x3b7c26c44e782fe 0x23cc72588ee89b3 0x5441ce458d91ee)) (q (w 0xd7407781ff065e 0xc24262845d18d2 0x1d546b9445d825a 0x104c26e8e108b8f) (w 0x21da266cce3099a 0x18060e681cf16de 0xa9a21fc2dd087d 0x335a304c2dd03fe))))) (q (q (q (q (w 0x355447746af8c0e 0x61c0c4874c8d6b 0x13cc0c184e6830f 0x21946d6885a8313) (w 0xd661af835889cf 0x1cbc1f9898d0751 0xbc54a47198e7a 0x1d162b5891e8e7b)) (q (w 0x24522b6c56d125d 0x15a62b4885f0ade 0x343388d691875 0x389c265478b825e) (w 0x1e2e33c878a9147 0x22b612389c519e5 0x19c42b6878b10d1 0x143c25e842a8adb))) (q (q (w 0x247a215cad516f6 0x2cdc180856f8ade 0x10ac2b086b9149e 0x19c42b68135001a) (w 0x6144d543018cf2 0x3410380a91876 0x152c4d546b9826a 0x3461d8cf7159e)) (q (w 0x19e42b686b9026a 0x32e2180c6710602 0x15b409a842b0ac2 0x130c68643018602) (w 0xc041068ba9085a 0x24ba180c6750ada 0xc044fd442b8ce6 0x15b618085688a97)))) (q (q (q (w 0x6c40188d7b0d3d 0x246234fc54b026a 0x15b235cc9370ace 0x4d40d8469f8d3e) (w 0x336a2b6c56d0a96 0x1a7c2b6878b801a 0xc062a581350602 0x152e49d85671239)) (q (w 0x24f22b6c5670fe9 0x1d8234fc91f0ace 0xc0c32548c3838a 0x240e3238b828c97) (w 0x19c44fd81330ad1 0x18e47248ac692e7 0x15a467184c5144a 0xc0433889fb12e6))) (q (q (w 0x15be2b78868898b 0x15ba271c4e302ad 0x15ac4904639898a 0x47c1ce456b9262) (w 0x74c0eb8efb06ba 0x18e21cec1e303be 0x6240d649739fca 0x391431c41898266)) (q (w 0x262e1808973162e 0x2c8c3448bff12a5 0x269c4c087a10ad6 0x19d416084a1163a) (w 0x1f405386791642 0x60c5858b1f1316 0x1a245918973162e 0x62431c84c50602)))))) (q (q (q (q (q (w 0x12c2250c6390602 0x2b5c2bd856b989e 0x60c58588a308be 0x13141808fe5162e) (w 0x10c222fc4a10c72 0x338c28784bd186a 0x128422f81330a4a 0x117e31c84c50602)) (q (w 0x338c26680eb190d 0x18e422f89fb0266 0x1f5a22fc301098a 0x15e42b08b570892) (w 0x2b242bc44a193f6 0x19d425084c58a62 0x12862bd89fb08be 0x13747f2901f162d))) (q (q (w 0x27ec2af818d0602 0x2c242af8577031b 0x128622f89fb0942 0x15a426ec6710add) (w 0x23642b388dc8adf 0x25042b389228c73 0x23642ac8c9a8faf 0x1a7a451c9151072)) (q (w 0x332c56a49738ce6 0x15e42bd85250a46 0x2b724c5c4a108be 0x128c218856f0266) (w 0x117c250898b0952 0x2cac64044318602 0x19c433a85870af6 0x117e18089fb0862)))) (q (q (q (w 0x117c29885cf116d 0x15e42b0855f082e 0x15e222fc9fb0862 0x10c44fd845f094e) (w 0x14042c3898e88bf 0x62426e44a18986 0x130e22f81898602 0x13762b3849d0fe9)) (q (w 0x228a280c56d0fe1 0x9dc12f456d9eca 0x10f42c487d30be2 0x33d410282091666) (w 0x120c2888a2515ce 0x152403184790902 0x6c4293852315aa 0x4cc180857b035a))) (q (q (w 0x10c422f84c30ad2 0x33d421442058af2 0x6c42928063144a 0xc04102857b035a) (w 0x117c26185690266 0x18c58242058862 0x10f60d681b101d6 0x117e41c85671079)) (q (w 0x2c120c4c1890d3d 0x3fa4031820915ce 0x14846ce81ad0362 0x15bc09982050602) (w 0xc0421e44c38862 0x60c2a6443d8ade 0x3f944c884cb162e 0x15bc1028301031a))))) (q (q (q (q (w 0x6362bb818913f6 0x111421d86751821 0x6342b0855f082e 0x624102843113f6) (w 0x130c2bb41898ce2 0x2b4a0c6c18913f6 0x15bc4fd8133087a 0x626102818d0312)) (q (w 0x2a020bcc73302f1 0x1274356418d8d12 0x230446587e91176 0x127a102c8cd11a6) (w 0xf0c59443018116 0x1fa445088bb0116 0x10c646088311196 0x1f72000c0010209))) (q (q (w 0x4c45f44105838a 0x16ca24fc56f087b 0x4c421681b10062 0x19bc34f44c38ade) (w 0x6246f988c08997 0x15e4564869e8a93 0x16262b389388ad3 0x152c7b285cf8bea)) (q (w 0xf3446b8a868e67 0x1b2c0c686850b22 0x19743dc8a170f82 0x3c54480418d8d12) (w 0x164c54347dd8d12 0x3ec1a381cb031a 0x15bc00580510eca 0x19743e087250d96)))) (q (q (q (w 0x1d920c6c36f0d12 0x228e2b7800d0256 0x2c144c5c1310359 0x14040c688a3031e) (w 0x189c17082ef0b6e 0x33f42a78513067e 0x120423385490a4e 0x263e2b78ad508be)) (q (w 0x2a1c2b685671109 0x1c8c38e86c9142e 0x16dc2d981ed068e 0x1c7622f86890b1e) (w 0x1f0415687251575 0xdbc344865d031a 0x16e438e86b88f83 0x3ec28287c11357))) (q (q (w 0x144c03480630362 0x117c56a846706de 0x14042a587dd0ade 0x26ac0c647c180a2) (w 0x6b437880fb0a0a 0xdbc28980510f82 0x15bc22f8ad508ce 0x636280854b0fba)) (q (w 0x285c2b685cf0d01 0x152c344865b0f72 0x21dc1e6878e8b9f 0x3c232dc1cd039e) (w 0x7741ec86871cce 0x1a240fd865b191e 0x196e320859306de 0x77436283d90f91))))))) (q (q (q (q (q (q (w 0x196c0028001191e 0x16fc4e687470dde 0x164c1b786890b82 0x24e232dc6410c7e) (w 0x15b42b384dd17f2 0x1ee43df8a1714de 0x13762a586890cba 0x6b4145815f0cb5)) (q (w 0x130c582812b1146 0x13742db85b90d72 0x2b542338501031a 0x152c3ee856f08be) (w 0x636289836f0b9e 0x173e49c8aa511b9 0x159c48d8aa511b1 0x38dc0af889b0b9e))) (q (q (w 0x127c582812b035a 0x263c2a5818d15f2 0x153c2b486730fba 0x1f5c57f852719fa) (w 0x2b2456a845f0906 0x132c2b785790a92 0x223224fc5791592 0x152a2b3cc9f157a)) (q (w 0x12043ee856712fa 0x1a1c50186410c7e 0xf542a78737142e 0x2d2439c897b0cba) (w 0x2b1456a845f0386 0x1a2428987d7093e 0x33f45648aff06de 0x132c2bc85490a4e)))) (q (q (q (w 0x246a24fc5791592 0x127c2bd45498b12 0x15a65718578893f 0x205224fc49f13f6) (w 0x71c3ef45898a36 0x41440245cf8386 0x196e291857a820b 0xeaa362c49f13f6)) (q (w 0x196c24f478f9e46 0x196e33886c4893f 0x196c362c745125d 0xf5455e449f893e) (w 0x51c0798dbc8cb7 0x162c31d4745828a 0x1ee632384bf0cd2 0x232c41887d11175))) (q (q (w 0x239432d88ea8f7f 0x27ea3e0c83311c6 0x1f2624f857b0a4a 0x1f2424f84c50af5) (w 0x16ac4df8a2c893f 0x18e415683cd03da 0x57c0c080690cf6 0x62458686f1014e)) (q (w 0x2e04275845f0fae 0x4ac58280fb0a12 0x15bc20b84df15a6 0x11ec2b889fb15be) (w 0x2a4479144c5893e 0x117c1e68689153a 0x1b4448b80f08f93 0x1f44594872f0116))))) (q (q (q (q (w 0x17ec13a48a3879a 0x260417b8afd00e2 0x22c49a89a71532 0x228c791816d02ce) (w 0x1c1c0e581f303de 0x117c1e68189161a 0xe642014071848e 0x1c4157816795ee)) (q (w 0x91c3e48ac50b9a 0x1f5c2a787dd0a92 0x2bfc0c48b0d06de 0x127c25785010382) (w 0x18e2038c45f161e 0x3ec5c0807112e6 0x4ac5828051084e 0x15bc20b84df15a6))) (q (q (w 0x11ec2b889fb15be 0x1c6262889b093e 0x57c0c08aa50c71 0x1c4258854b1616) (w 0x117c3eb854f0a92 0x137c569812b160a 0x27ec56f856f082e 0x226c24f847b0ae2)) (q (w 0x113c60c4071898a 0x1c624f89fb00e2 0x285c7ee8d870c71 0x18643d587a30d62) (w 0x12c42a58733013a 0x4ac5c885b7160a 0x2b4c4fa86651136 0x117c26f84eb098a)))) (q (q (q (w 0x1a2420b8adf0fae 0x153c2a484930ade 0x1c424f847b0ae2 0x18cc284427593f6) (w 0x113e222843b0cca 0x15c403882751832 0x27ea038c9fb093e 0x1cec4bf427597a2)) (q (w 0x16fc7b644c5859e 0x127c24984c48c67 0xbdc3648322898b 0x3db4000864101e6) (w 0x1ea412482430d32 0x2c140d680cf02be 0xdbc4fd856f19da 0x22141e68189161a))) (q (q (w 0x1c72191c905139a 0x62458680fb0a0a 0x140456a84670a26 0x127c4fd85211b3a) (w 0x141425681b08a0b 0x1bb40f5832300a2 0x170448284c3139a 0x156c2c785b70b7e)) (q (w 0x1ccc0c684dd0ab2 0x2b5423386390ade 0x152428987a50d72 0x624586836f0926) (w 0x14846ce85010a96 0x127c4fd80710aee 0x9d457f867308be 0x149c2bb418d80e2)))))) (q (q (q (q (q (w 0x27ec0c68b0f04eb 0x63634f80710fae 0x14945dd84bf13e9 0x63429285768647) (w 0xc2a038c9fb00e2 0x18ea0c6c58b15f6 0x14a185c4df09d6 0x4ec0d8445f8856)) (q (w 0x19c403844ad962a 0x12a45718bd08987 0x1c42618961093e 0x140621d850889bb) (w 0x127c2b88ae30a8e 0x256c26288228a0b 0x32542908d9d0ffe 0x62428282750aee))) (q (q (w 0x130c26e8071093e 0x10b480d854c898b 0x1d4c4a98c810942 0x259c4ad882306de) (w 0x18440c48689119e 0x144c58d82750b0e 0x15dc290849f1322 0x1c42b78ce10a0a)) (q (w 0x130c26e84c5158a 0x29e20c4c4c312d2 0x9d620184010736 0x127c571896d189d) (w 0x62429280710aee 0x62433886c48313 0x4740d8407180e2 0x19d426580708313)))) (q (q (q (w 0x604585407180e2 0x56c19780f8885b 0x3d5465440f982ae 0x127e5e1896b11d2) (w 0x35fc0c7812b0981 0x295c4e188ea8943 0x20c2260c3ef07ee 0x234c46288bb0fb6)) (q (w 0x1cd438d87270682 0x7b419b82f50982 0x2f8c55682ad0026 0x1a4008828b1a86) (w 0xd061f283df00c6 0x57c1a0849f0861 0x229a1a0c071095e 0x1fac22a8247078a))) (q (q (w 0x1fc43fd87f51006 0xabc1548565057a 0x173c082443180e2 0x12bc2188341020b) (w 0x18c034815f0a9e 0xd0664a83e5072e 0x91c218cbc31195 0x16ac15685651eaa)) (q (w 0xea41d582f50616 0x1c9c50b87c114ae 0x153c1fb87350e6e 0x1c476386730cde) (w 0x3c2c7c0884e893f 0xaa42b282bf11ca 0x13060388ec7055e 0x130e40881c31065))))) (q (q (q (q (w 0x130c52b865107e1 0xd0476384c1093e 0x4cc5c08509192a 0x274c26f84ed01f6) (w 0x36346bf8db10362 0x19bc250806900c6 0x1c42bd815f0ce6 0xcdc1e687a68683)) (q (w 0x23fc1cb88bd07be 0x4c0f688d5106a 0x2f8c55682ad05c2 0x1a4008815f1a86) (w 0x1a34427433780c6 0x23f41cbc3cd048e 0x1c441a88f711fe 0x131603886b2893f))) (q (q (w 0x132e4ae8ff11651 0xd1c48489451891 0x213c05c86ab048e 0x2ca205cc0710faa) (w 0x232c3f484dd8116 0x137449145059182 0x2e4346895f1006 0x150226ec4cb0a0a)) (q (w 0x101c7ce86a71e12 0xd1c7d1829703e6 0x27f43ac83a105f2 0x1a2c5b986ab1466) (w 0x1c430087d516c6 0x27a43df88d28743 0x124c2a78b630742 0xe0a1d0c071095e)))) (q (q (q (w 0x248c4a082570116 0xe0e038895f1006 0xe8434683cd1091 0x124c257838309ba) (w 0x13762e38dac8743 0x151e46e88d911c6 0x127c15785cd02cd 0x57c19b85650742)) (q (w 0x22f20b3c07100a2 0x91c40f43379582 0xe0c346836f109e 0xef42b284cb0a0a) (w 0x100c1ff82af05c2 0x12bc0b3835f066e 0x59e038849302be 0x23fc47c83cd0d35))) (q (q (w 0xabc16f883511ee 0x2a94424449f97c6 0x15264ae896b12c6 0x232c4188aa51199) (w 0x1a344b2454b91a6 0x20dc57e456f8d26 0x162e1e683cb107e 0x257c4918dad1281)) (q (w 0xd1c0f7858a8c03 0x1f5435580b916e6 0x2a94402458b80e2 0x162c1b7881f1042) (w 0x18042b6848f012e 0x1a2c3e38a330eb2 0x152c2b784c516c6 0x12c424f85650a92))))))))) (q (q (q (q (q (q (q (q (w 0x142420c854702ce 0x13b407d81331702 0x6c44e984cf09be 0x18c6c68d7f1b62) (w 0x1284008805100d2 0x19bc2a784f30682 0x11ec249815f0ce6 0x1ee20b3c0710af6)) (q (w 0x2b4c28485a50266 0xc8c48186650022 0x105c6d884a109be 0x15ec23d8167089e) (w 0x76418541678ce6 0x35fc095813119ba 0x25021a0c167035a 0x2ddc6d6444f980a))) (q (q (w 0x23fc346816d093f 0x23cc41a88f711de 0x128603888fd11aa 0x1c9c4d384311ef5) (w 0x295c1f787351302 0x2f0c47443ef80e2 0xfbe03883ef1176 0x1cd4300869107e5)) (q (w 0xeac39787270ef2 0x15267ed89388863 0x1f7c51b816d0171 0x2e63f487f51006) (w 0xfbc2e781c51009 0x2e21f7cc95057a 0xfbc40187eb078a 0x24e205cc3e5192a)))) (q (q (q (w 0x1d7438689a71ff2 0xfbe0388f23091e 0x2ca42c5c36f103d 0xffc1de85050996) (w 0x124c1f783a106be 0xe862a780b90942 0x123c1f7c68d13b1 0xe0c1d088d911d2)) (q (w 0x16947b98a75055e 0x2e4250818d0616 0xc8c5c085090832 0x1f426784df0e62) (w 0x12c407d81330242 0x6bc6bf86f10926 0x36342bd8b11035a 0x19cc337854f09e6))) (q (q (w 0xd0458580510022 0x152205cc07102ce 0x285c51986010a82 0x37f4315416780e2) (w 0x2ee43478b768683 0x238c475883311ca 0x1c442a88dd11b2 0x1d8c10f86e88707)) (q (w 0x313465282690b26 0xfcc34284d30972 0x24e4396891a8743 0x32a439a82470daa) (w 0x358a265c69107ea 0x23fc282c5f50d1e 0x20d447988f711de 0x210a2a4c07111f2))))) (q (q (q (q (w 0xf3441c883d1b5a 0x1b5c4f48a330756 0x18e60388ea11f9e 0x2194414850510cd) (w 0x1416038885f10b6 0x24e44218afd0fb5 0x8f412288af128a 0x3dfc4d381f303de)) (q (w 0x27a475082991382 0x3a8c36d89fd0dae 0x36c1d0468980e2 0xeac0b383a9039a) (w 0x285c4f48a570d22 0x59e36b86d50e6a 0x1c42828ea11d46 0x36b43468b768743))) (q (q (w 0x216c432886b1d52 0x1a7e038866f10be 0x285c52b86910f31 0x1ae636a87350dae) (w 0x91c34680731271 0x1ce7508d1d1eaa 0x257c49187831281 0x1a3c4b146c590da)) (q (w 0x1c400786e98d1a 0x1d64247891a8e0f 0x3ec431c86db048e 0x19cc3378de3076e) (w 0x1c7603884af0926 0x2ac54a85ab0615 0x1cc6339866f19ba 0x219443583ef1ae5)))) (q (q (q (w 0x1c4337885f10b6 0x331c226815c87df 0x31341f982af06be 0x375a399ca570d22) (w 0x634170830b0b56 0x8ec39a87330942 0x4dc7e786390daa 0x1c742b287310022)) (q (w 0x2b7c276866f0a9e 0x143407d8b811622 0xc8c1f784af0ce6 0x137c28484191b1a) (w 0x2e42bd84931afe 0x6e43ef413780e2 0x3dcc72c41bf837e 0xc2c61b85a5071a))) (q (q (w 0x6fc250818d1d2a 0xfbc09b80af0236 0x2e4339866f0a9e 0x2c4456f84ed0926) (w 0x142420c850d1702 0xc8c2bd84af09be 0x200a09bcd7f1b1a 0x248c425844f17a6)) (q (w 0x124c257813710da 0x137c28484190af6 0x159209bc0b91afe 0x123c03e8099165e) (w 0x1a3c48e43ef80e2 0x15241f7856d8ada 0x59c11d8a170eb2 0x3f3c31c86d70db6)))))) (q (q (q (q (q (w 0x1b1403885051d42 0x20f45d6884287df 0x358a362c0711072 0x207c40a88190bea) (w 0x1c428281b5105e 0x1ba45b2856c8e63 0x32642b2456d80e2 0x1cce038807d0132)) (q (w 0x15b439986c1034d 0x46c0c6830b0b56 0xf340dc85490e62 0x3ec1f786e90d8a) (w 0x13cc2a786730832 0x1c433785051d42 0x1ee4072830a8237 0x142433986650b4a))) (q (q (w 0x18022d2c4df0a1a 0x248c4a0844f0b8e 0x4dc258811b12be 0x2c4405c866f0a9e) (w 0x1064286857b0926 0x137c5c085a50a12 0x46e6bf8db11b1a 0x237441981650a8d)) (q (w 0x35cc477413790aa 0xb8462688f311ee 0xa9c3ac8735055e 0x1b6c36a823b0412) (w 0x1c747e786390aca 0x19cc24981370d3e 0x200a2a3c0710cde 0x21b4491844f16a2)))) (q (q (q (w 0x12bc19180af0a8e 0x19bc3398493026e 0x16963aa8dac8a8f 0x20e441e84dd1085) (w 0x14143478ea10e62 0x12c41f7886f105e 0x4dc08d81270a8e 0x1424286841901f6)) (q (w 0x35fc24984df1702 0x13cc6c6857b1622 0x2e4339866f0a9e 0x81454d83f28173) (w 0x200a08dc6e9078a 0x2f6c3bf41378112 0x8161e287350f8e 0x18741f7cb951579))) (q (q (w 0x13762fa87a10f8e 0x1cdc4f28a170bc1 0x3c8c2188c4b0e6a 0x1a44490881506f2) (w 0x23bc2928527078a 0x153c48d8923122a 0x294c6d6454780e2 0x115451889e5091a)) (q (w 0x1c461245ab80e2 0x234c5e1896a8b8f 0x261421484a10b8e 0x2d5c19f82af0c46) (w 0x153c2b885250a46 0x1c405c86730cde 0x159417187ec8c73 0x20d442b8ccd175e))))) (q (q (q (q (w 0x1c475482af189a 0xf0c34a83f48d3f 0x1a7c42588ff12d6 0x1dec39f89970d62) (w 0x1a7e1578ea91b5a 0x2ebc2b282e30fe9 0x3a841e286b90996 0xabc42f894111e6)) (q (w 0xb8c3fd46c180e2 0x1ae42658baf0aca 0x21944af88f7078a 0xabc3608ea90d3e) (w 0x153c2b88525067e 0x2e42a3863900e2 0x4c43b044cb8cde 0x5b40d686f10256))) (q (q (w 0x4cc38c463982be 0x1dec3bc873f0236 0xf1451c86391b5a 0xafc7cf411b8b8e) (w 0x46c06480a50aca 0x152424185c7055e 0x28dc22a854f0ac6 0x2784625411b80e2)) (q (w 0x15c4272811a8d3f 0x36b208dc5270a4a 0xde422783f30ee2 0x25ac4138a3b14ae) (w 0x153c08d896511fe 0x326a08dc5270a4a 0x17d41bc883d0d3e 0x23cc49f8819146e)))) (q (q (q (w 0x46c272c9411276 0x46e29385250a9e 0x28dc1bc86511895 0x257c47b895d103e) (w 0x19cc29285270236 0x151c038866f0172 0x46e265866f0172 0x1f411d84c10b8d)) (q (w 0x3aa41e283a1114e 0x153c03884550a92 0x295c1bc8f0c8983 0x25ac413886d1476) (w 0x1154260896511fe 0x13062a784e50a9e 0x1e6c22e802b1449 0x3ec46582ad018e))) (q (q (w 0x3ad42b287fb0476 0x26404484311f9e 0x62c421816700fa 0xf141d083790906) (w 0x257440f8ad51d42 0x1304432895f11ee 0x13cc2b885250a4e 0x2e4339866f0a9e)) (q (w 0x151c265811b00e2 0x20e2015c0b90cde 0x23bc29388150386 0x28dc35982048237) (w 0x1a5453d416780e2 0x59e038816712d6 0x81640f81c31085 0x10a42508c9502cd))))))) (q (q (q (q (q (q (w 0xcfc2db8623130a 0x1494293852316ae 0x19cc337854f0ae2 0x2dda0b3c0b90a26) (w 0xafc3c843a180e2 0x21142b2807d0bea 0x57c0b68639035e 0xe846d6443180e2)) (q (w 0x3b1c22a843108bb 0x20640e1883c8863 0x1494293854f0862 0x209c0e1884a8863) (w 0x152410285270862 0x46c33781670a4e 0x229a0b3c0b90056 0x10c603884551d52))) (q (q (w 0x128642f81b91079 0x215a218ca570862 0x130641a8813036a 0x210a218c2470861) (w 0x130421888650372 0xcfc05782e31a3a 0x46c2a785710a4e 0x10c60de88048237)) (q (w 0x3b1c43787310a0a 0x46c29285270a92 0x2e4337802b02ce 0x20e479183968057) (w 0x1c448d89231242 0x5b41e688a68237 0xdbc53d416780e2 0x21244028831072f)))) (q (q (q (w 0x11540b344cb80e2 0x20641cb88c489cb 0x1c426584e5127e 0x24fc27288488997) (w 0x1dea265c4cb0d1a 0x200c6d6808b19b2 0x91c2658941089e 0x232c34683968997)) (q (w 0x132c4af895d103e 0x176c2b284290236 0xabc17682ef05c2 0x148c5ab833f0b6e) (w 0x153c2b885250a4e 0x2e428986730cde 0x248a08dc02b00e2 0x1ba41d044cb8ada))) (q (q (w 0x151e31c8dac8743 0x24ec41e85f516f1 0x3ac22b6c0710dd2 0x211412385f515e2) (w 0x36b42a3816d0aca 0x1c41d0856d08aa 0x113c2b7849e8a8f 0x1c42a3894112d6)) (q (w 0x18fc2b38686893f 0x29ec4c387c705ee 0x232c1b786b316da 0x1ba438383cd02da) (w 0x25644ae881f1086 0x127c484895f1272 0x149429380710996 0x2af224fc5130a9e))))) (q (q (q (q (w 0x1f1c2f48dad0746 0x1f6435987930ef2 0x1c42fa868f1d62 0x19bc08d849e8a8f) (w 0x46e01580b90ce6 0x285c12b868900e5 0x1b5c4e086cf13d2 0xff41db8ea31d42)) (q (w 0xabc17782e11a3a 0x15c42928527067e 0xac05c86730cde 0x1ce03886110236) (w 0x3a841d08dad0ad9 0x3c46943a18a0a 0x21b43c1856f0202 0xe844a0896b104e))) (q (q (w 0x40478c43b780e2 0x207c37487071196 0xedc432895f1272 0x149429380710996) (w 0x19cc33780730a9e 0x1ce08d802b0172 0x149c19f82ef015d 0x1cc442143b78ae2)) (q (w 0x132c43786e90742 0xedc2a785250a4e 0x19bc015811b00e6 0x190a015c0b90ce6) (w 0xfbc56140738f5e 0x10a45e188ba8237 0x25d419f8985055e 0x149c261852511d2)))) (q (q (q (w 0x19cc56a84810a46 0x2dc43e643a180e2 0x20cc1bc83a10f82 0x149c47488110986) (w 0x23ac337854f0a4a 0xac46a80b90ce6 0x1dc41fb43a18ce6 0x130c41983791772)) (q (w 0x149429388e91022 0x25d419f82af0d22 0x19bc47188dd0172 0x215447588d511b2) (w 0xfbe33983a10056 0x20cc3e089ed1771 0x21541f788eb11c6 0x23742a788d50742))) (q (q (w 0x19cc01588d90cde 0x10a41cb88ba8743 0x23a44c288110d1a 0x23ac28985250a4e) (w 0x19cc5ab84490b6e 0xcfc31180710cde 0xe5e4ba866f16ae 0xfbe34785ab09b9)) (q (w 0x30e45b1857f1b31 0x1c434782df05d6 0x12743f58275191a 0xdbc3a988e107de) (w 0x23a438388111176 0x144c2a785250a4e 0x23ac472868f08aa 0x19cc47188dd072e)))))) (q (q (q (q (q (w 0x11a468e43978cde 0xedc19f82ef05c2 0xe5c42a866f12ea 0x19cc05c88d90742) (w 0xe841cb83830056 0x19bc05c802b11b2 0x19245c8402b8ce6 0xe0e1768d908173)) (q (w 0x1c40fa87090535 0xe8623d87e4872f 0xd1a1dbc4550a8d 0x222a1f7c36d03e2) (w 0xe2c72a40e581ca 0x2af44f68dac87fb 0x1a3c34888f88853 0x11ec2418cc288d3))) (q (q (w 0x132e6c98866893f 0x14161c98aed1b21 0x10c22a3c56f12d5 0xb646c844318372) (w 0x85e1c882168acf 0x3b022b6c455169d 0x12ac2bd45ab8b72 0x1c450281a08bb7)) (q (w 0x19460e287f48c73 0x23e2344c2bf07e1 0x1a5447f469f933e 0x20a234aca3712d6) (w 0x130421888070386 0x130626f8ba08863 0x1ace42581b911fd 0x21b22a3c6e90a8d)))) (q (q (q (w 0x248c425895f16aa 0x250434888f28d73 0x215475f83208d83 0xc8646e88eb1066) (w 0x1b1641c8bfd10b5 0x11544218bfd10c9 0x1b16038853f0d8a 0x25644338f0f1019)) (q (w 0x7d43f446cf80e2 0x367c60d47078ff2 0x28e10580a28e13 0x174238ec5270af5) (w 0x349c47f45d18402 0x2243f5446988d2 0x20a40e287e08e63 0x1cee0388b388e67))) (q (q (w 0xd5a3a9c6d301e1 0x6fc3994771977e 0x1cce2bd84af037f 0xd746bc812d03a9) (w 0xd7c17a8a82825b 0x1e461048ce706ba 0x6920d0c0710341 0x1c427c41a580e2)) (q (w 0x68e03881a289f3 0x150a0d3c071034d 0x1c42a0454380e2 0x14fe038853e8a83) (w 0x13fa27ec07109f9 0x1c427d44ff80e2 0x1516038854489f7 0x123a246c0710919))))) (q (q (q (q (w 0x1c4245448f80e2 0x124603884908917 0x299236fc0710dbd 0x1c45ac479980e2) (w 0x1e960388b728f47 0x261a3d3c07116e9 0x1c437547a980e2 0x1eae03887d48dd7)) (q (w 0x1f623dcc07116c5 0x1c434547c180e2 0x8603880208d17 0x1f123e4c07116dd) (w 0x1c45d947c580e2 0x159603885648fab 0x2e223ebc0711a55 0x1c464847d980e2))) (q (q (w 0x1f960388bf68fbb 0x277a406c07118ad 0x1c45b3486f80e2 0x226e0388ea29117) (w 0x229a451c07116d9 0x1c475a48a780e2 0x25ce0388bc2915f 0x3ac24bec0711da9)) (q (w 0x1c477e497f80e2 0x178603885e0930f 0x1f2a4c7c0711561 0x1c432247cb80e2) (w 0x1f3e03887ce8c8b 0x33fa4c8c0711425 0x1c4506499f80e2 0x26f60388dba9357)))) (q (q (q (w 0x213a148c0710521 0x1c4547484f80e2 0x270e0388f3e937f 0x172a4e2c0711eb1) (w 0x1c44e045cb80e2 0x27660388c789383 0x3f4a4efc0711f6d 0x1c44ca49e180e2)) (q (w 0x67e038819e932b 0x1d2a4f6c0711f9d 0x1c4802474b80e2 0x27ee0388ca093eb) (w 0x3eb2501c07114f5 0x1c40074a0580e2 0x1636038858c801f 0x3c62506c0711c49))) (q (q (w 0x1c41434a1380e2 0xa1e0178d5a80e3 0x125c0408085167d 0x108422a87c30922) (w 0x28960b28310943f 0x3114212cae30849 0x24bc2928b85188e 0x19ec12f8cfa945b)) (q (w 0x281c43483ff07b6 0x198c4a98ea50842 0x189c5d588b51a5e 0xbbc17682e105ce) (w 0x11e456484811046 0x2b5c2988535067e 0x247c2bd85790a26 0x28b44b4869111f6)))))))) (q (q (q (q (q (w 0x24c24f8c1284bf 0x208c0e087ff05de 0x97c2bd8ad70a6a 0x211c4b4869111f6) (w 0x11e6154856484bf 0x84a503c07d0116 0x2aac15380311b5e 0x23ec0f28c5d04f2)) (q (w 0x1932516c9690d22 0x28de7288d2f14f2 0x28da45cc5d51171 0x1a4447d88b9145a) (w 0x97c584852b12d2 0x19361c7864c945b 0x24bc21081070e41 0x233c41185770982))) (q (q (w 0x100c1af8387072a 0x28b445a86290b6e 0x254c14284a9123e 0x22e43268d2f18ba) (w 0x23ec12f8b090a56 0x34bc17389690d22 0x2c2429588b90c9a 0x25a434888fb04be)) (q (w 0x19345228d2e8983 0x1304584852b1172 0x97c4b4869111f6 0x13063b684fc84bf) (w 0x281403881f510a5 0x1dbc38689970532 0x5e4429407189f6 0x1a4447841799d5e)))) (q (q (q (w 0x1a4445e48b99266 0x1a444134a0591a6 0x1a4447a4a2d9026 0xb9c2014a3792ae) (w 0x1dc431d4a3b870e 0x175451d8fc90ee3 0x28ee33883870cce 0x39ca0b3c55902cd)) (q (w 0x2cc24840398072 0x1d6440181470f86 0x1dbc3b582e30d96 0xd9c39084fd0aca) (w 0x1dc2059c455020e 0x284427e47218606 0x23ba3b5c10703ea 0x215a3b7c9230d22))) (q (q (w 0x2ee2508c86d0d22 0x234c46588c11466 0x282436b8831118a 0x15642d24a098342) (w 0x21544148d731d52 0x219442d8e8b10be 0x15643c145a590da 0x10844a78841126e)) (q (w 0x18ec25984ff1c1e 0x1b64504876905ea 0x1e0e19489ed1d42 0x67e3c18731033d) (w 0x7b4398c2ab0ac9 0x39c42d0807d1bc6 0x108424987591312 0x23dc5aa88348f07))))) (q (q (q (q (w 0x28443b786b90d22 0x189c3238f448d73 0x13944774a118cca 0x168403e8cd2947f) (w 0x1d644c48a458922 0x1ad422a8dad0eee 0x28fc11d82470aca 0x23dc41a88d502da)) (q (w 0x1ad63b78a3711fe 0x1d644c48a450ac9 0x229c3bb823b04ae 0x113c22a83c30c02) (w 0x1a444af884b11d6 0x28dc3b786b50842 0x19cc5088b7d0b6e 0x3ce42a7825f0cde))) (q (q (w 0x2d5a508c8b90d82 0x97c50885d30cde 0x19cc35a4a119e72 0x189c2db86c10cde) (w 0x12045d5825f0a9e 0x1ad65088f3915ae 0x257c39080b31409 0xb5c44f866f0652)) (q (w 0x108451685130d82 0x1a4445c8a370ede 0x1c860b688a68167 0x19cc475825714ae) (w 0x212c337895f08aa 0x212c0e180b30aca 0x198c3b786b50d22 0x189c2db85d50cbe)))) (q (q (q (w 0x28b42408bab067e 0x97c508853515ae 0x3a643608f390a9e 0xa24074818e8167) (w 0x1dda144c1b1035a 0x39414486b90f06 0xc2c339832507be 0x16dc312866f0652)) (q (w 0x2cb43348621146e 0x191c5e288b90cca 0x15c458483230ede 0x97c36080b30952) (w 0x227a059cf390a9e 0x8bc1408d410d22 0xa262548ee31a32 0x3c2191c42109fd))) (q (q (w 0x2ca439782b90da2 0xa2215cc3cd0fa2 0x174c332866b0c92 0x97c0598ae30a62) (w 0x67c69140b39e72 0x2bc0bc85a51412 0x63407280e9035a 0xca41af863b05ea)) (q (w 0x2e4433484df00a6 0x36c46bf8a01176a 0x19cc3378f390166 0xac24984af04be) (w 0x19c412f8f390af6 0xe584be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,2170470394864720200476963125854239),(4,14794586003383372562438),(7,136352395354240),(9,98967590600843),(10,98967590600851),(11,788217355763310608),(16,827042477460455760500823244872),(18,127242025229758921382625287),(21,133605495619799),(22,8486331036855090684078),(28,109413756493959),(35,828755250840281223),(37,954875282531164297),(41,117660227911766),(53,111611101716619),(56,21011160253687009953557557255261376679351035281422),(57,1801505829498290228),(70,122406174417886809864421391),(73,16175038609),(77,1582191371073917348503010435743750),(81,1040428282691068039),(87,86871620321313),(89,136905372467329),(92,9187573055923462799541),(94,1085473625350594713),(95,114910240563337),(110,8154433764214355206280),(111,7969934784534295027859),(112,133055536947227),(114,136905372663937),(118,134704335896755),(120,3166841946425577600608726120151796729356886022),(124,7969948287086235893896),(130,83572547919905),(138,118477903405421912725274630),(141,940945658153299779342303985744),(150,64986515114354248252702858),(155,648586521364127759),(164,1675407238955245620),(179,4612095886679368613917),(183,117570471193471488694116358),(185,16616688732437931716369072554770653190),(188,963870386419859479),(195,1089991518897528966),(196,87421443227783),(197,119859250970779),(198,869296994879168658),(208,1288047087694594070),(209,1288047087694594062),(210,1288047087694561294),(211,1288046537603203086),(212,85222285762590),(223,86871082803233),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,1427393350507997788962507854914683611738660898),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(245,23757373539),(252,10846928735012546469894),(253,10847144907794660253702),(254,10847144912192706764806),(257,6899911046515666509959),(258,1053925882802479137),(263,819750800968704134),(264,86445059002893715792052256),(265,1035927981128999046),(267,106114617516185),(270,1035947767908229147),(272,119857371111451),(274,130870057148278909912268808),(277,126455515504777),(282,1121528813870252208),(284,128103306305670),(293,247605539200129040543652315146),(294,10994736874783114616842),(299,1053944575707963435),(303,136905439977601),(304,1053944579064430763),(305,6936818040514165268627),(306,1053944578930204810),(314,9150454357554816745624),(323,824254950485975175),(328,3288653839),(348,93545879696539931983187122636313371220781531943518214),(360,2271877479334687806636249575604240),(381,1378131176279400466),(382,1378133375302656018),(384,37783101309046414865981457),(389,1094498969097773234),(390,1089973376620331187),(391,56826413423925238221193362),(392,16241877082),(399,2434178864563237361124119297794082),(400,539798078008857570835071098912),(401,12618036865013211848726),(404,15705358563),(405,131955691233424),(411,9150449851754151936057),(415,1085489020795486384),(416,72846414644858892733243558),(421,91277847339953085911261201),(425,12323366350190788861966),(428,824256598410469415),(445,100949475365900790123339790),(449,136905372475561),(459,4722830383870988599310),(461,1116994424628682904),(462,74960485190077466081837190),(464,132505983885488),(467,6368924221690545855929420603539496),(470,136904030511321),(471,118761684787223),(472,968376736571383955),(475,37783101309053563839307835),(476,842269348727054478),(483,136905372565705),(495,12886450362),(496,9187564022332975931565),(503,11437526317883373985814),(509,8486466127797655748697),(510,1121514516997619865),(519,9187347844052834156712),(530,1035949424827359432),(531,972895731106177177),(532,309519165923766794971609792538),(533,14362828886),(534,102815008694411),(536,105563720712225),(540,127243279833567804797796360),(542,118208171483271),(543,1085468127255666827),(544,10551947470165694996502),(550,8892123369431062618246),(551,119855089410075),(558,4722848418613416288282),(559,14362787926),(560,1058442681200550027),(562,119860794843274),(564,16107700353),(565,1630361895557636173),(569,297137347494716228791800496162),(570,8486326528306385674374),(572,96768432914478),(575,6494028612805793497224),(581,1504246261309063238),(582,1504246261309063182),(583,1504246261309030414),(584,1504245711217672206),(591,8597178146578054185105),(592,981871586225692705),(595,132506655105243),(598,7896026206101245640838),(604,1522263958689046546),(605,1522266157712302098),(608,1932092624492609558),(609,837753097937174561),(610,3383424),(613,8855491084563197567006),(614,73148498570861897797746822),(620,4192714342501109057136130804634706073449013282),(622,1020120927764879247327212830800),(625,7969952822571901829256),(626,309517351981630540618521722909),(627,104580717184511244448808986),(628,106115422945461),(631,16443138197),(634,70730757467960454830981289),(636,1540279456911474758),(637,1540279456911474710),(638,1540279456911376406),(640,972895731106586825),(642,136903694753961),(645,9187347847351838892209),(663,136903761952921),(667,136902151110809),(671,1558296054712647754),(672,1558296054712647706),(673,1558296054712582170),(674,1558295504352788506),(675,16644964481),(676,8855491117553042325563),(677,594281947732459194193512095770),(690,1425454),(691,136902151102633),(692,14698545352),(693,9187568551772603121808),(694,109412398870107956041179215),(695,16107184249),(698,14765654105),(704,23757406307),(705,9187568525932334817449),(707,16242262243),(708,684613669787197518),(709,8633760840166997958711),(710,104580717454782197068726298),(716,729169),(719,117660630597718),(721,13208332681419566997542),(725,111225640025575109828288529),(738,13282160193960348811304),(739,562985691509030944),(741,508942496047685664),(742,1085496168560468137),(743,79169199546393),(744,1121523314097250473),(749,14497161361),(750,74962366951659658565591218),(752,63145347830456800377835441619514777626),(759,16242204843),(768,12766200861174904094746),(769,2515288693821595256373964144181282),(772,1085468127255675049),(793,36223917336507185890803143574433398824),(794,1080984871345234064),(796,16926990787607296603275286),(801,1675405039931916340),(802,4612194960923368480800),(805,8966135550450710536373),(806,1121515068766822581),(807,1103498469489172659),(808,8043428983966091452445),(811,8966158076143683952815),(813,114852565058373786924490781),(836,96718788444595699669467183),(837,3473536),(842,16644571265),(844,14351864145614343323654),(845,37783101309053563100954672),(846,14499438098204019736582),(847,1080969471201878075),(848,14315123789751604543522),(849,247605539200151558541587791890),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,309519165923712737481087778833),(855,9150670557278186627245),(856,3547451),(857,105561438035999),(862,3514641),(863,3547409),(866,104580717184529386458275922),(867,3449113),(868,3514649),(869,3547417),(871,326709956584934154145664735579051183546382),(872,3514653),(873,3547421),(874,3383583),(878,869293696008290350),(879,576478346570022926),(881,3318049),(882,3350817),(883,277331515939561726010775109666),(884,136355549028477),(885,3539072),(886,3187043),(887,3186983),(888,96217939001483),(889,3186987),(892,614091105900292554434501009580),(893,3219795),(894,3285347),(895,2150183021712667094620374800023562),(896,86869740363801),(897,75264524470952838343073969),(899,8486322008206566809616),(900,8523368657782637453447),(902,3547439),(903,123616834470152191827386402),(904,3186995),(907,4427745545029807398930),(908,8681324441756734285428465414176794),(909,3383607),(910,14430109849),(911,136902151168153),(912,27808651491857247890653213),(914,3547447),(915,3383611),(916,2744635),(918,86441553765684210439553055),(920,96768164479022),(921,1085486268055822369),(925,576511335945879578),(926,70729023424472431063023751),(927,3547457),(928,3318087),(929,16617114724944771795730637837180223498),(930,209530010094338696736556621852831749666599765115322385),(931,14942313105852063088706),(932,15052993570294320398402),(933,708174245916458614942780489760),(934,133050705985670),(935,1080944184179867760),(936,74962293200719305290121384),(937,4828247463716109024653137131464099661552427014),(938,2842959),(939,2810191),(940,3481935),(941,3514703),(943,3187027),(944,80273610948636),(946,783713756404383878),(948,3449175),(949,2089306092919755649107823954173966),(950,3514711),(952,604188189753717388217981264050),(953,2842911),(956,3514715),(958,1053922586415644778),(959,11806479192865622130736),(960,10551929453568162258970),(964,3449191),(965,8929206034601757237383),(966,9150666051479267508390),(967,11585537105893345681450),(968,38385170492571267276562905856058064922),(969,3481963),(970,2974031),(972,14508844000472858901004302),(973,66800715536541482602315915),(974,277331515939597768003812868140),(975,26296350451642499535708185),(977,10551803340134145040406),(978,576491542320398358),(979,4722911466257004249113),(980,576527280542253112),(981,3440768),(984,36272091504896278249619508),(986,122408203798455938494070850),(988,3408000),(989,8966158051953891205255),(990,27112849507),(991,777497073694674787718605955098),(992,3506304),(993,100949254004974105169363023),(994,576478346570055702),(996,576493191252230170),(997,563012083009585200),(999,576496490458251296),(1000,94905289007684416478355482),(1001,7674638260566769148044),(1002,38690238400125353480118301),(1003,562985691509047338),(1004,4722780864068108902429),(1005,11585118278274758623261),(1006,12765561280206010277917),(1010,563012083009781840),(1011,34156102417216046910119953),(1029,15975970358799667167279),(1030,10551785325185745502233),(1046,119859250946183),(1047,1080950782188978209),(1063,576493741612023834),(1064,145657470096019569166547312004427082432546),(1079,24181431311148993462222862),(1080,1562779860714438678),(1082,7121294494496553648182),(1084,837749804301860922),(1086,864771402066083904),(1087,98967590600782),(1088,1085495617529675945),(1089,963869287847886934),(1091,981864992377716826),(1093,576529479565672540),(1095,11326598117525976858630),(1097,1085496168627544240),(1099,98968060395688),(1101,10552519427318371049486),(1103,98967590600828),(1105,576493741612089370),(1109,4237577169922119083631047376055497164277121058),(1110,21269818311336585866521929815190355985),(1111,10551803352778528759833),(1112,13577366650333038239821),(1115,1121523865262686420),(1121,5387070839943407607825),(1133,114856882069376542920507452),(1153,75264598469620857803808968),(1171,16711909521),(1172,1072111691360831840131811246127),(1206,1094495120404390089),(1207,864786795631353905),(1208,11584825526706189361181),(1209,544971292731113504),(1210,14832836817),(1211,2629919),(1212,11437373169657520209951),(1213,3449209),(1214,4612194984014454849553),(1215,28455182449),(1216,3383599),(1217,10671472667),(1218,9150670557827942711496),(1219,563012083009732650),(1220,3481959),(1221,118208171556999),(1222,100615380738099),(1223,4722848401019082522671),(1224,174245343079359018887799839951105105870879),(1225,3023183),(1226,4722875446807444709393),(1227,3547423),(1228,11142297321521979711530),(1229,309519165923712734181814820878),(1230,1292559484488859662),(1231,576487143736950822),(1232,792347516322584215799657332768),(1233,101167351095319),(1234,10551947470165694996494),(1235,11142315338119512449038),(1236,30225137972940911122120722),(1237,4722830383871055749134),(1238,11437526296992653131814),(1239,1704029),(1240,96718788228419618752167965),(1241,136355885252793),(1242,136902151209141),(1243,14020088512500382261301),(1244,13577348635934796931113),(1245,109962371203209),(1246,255041945181199821217651351566),(1247,188022327369750),(1248,14508844018487257410519054),(1249,37782289463144991374442527),(1250,4464621008333423632416),(1251,1121528814205984944),(1252,1044962122311065775),(1253,1121523864993988761),(1254,14315123807345938333762),(1255,1121502420356202632),(1256,13960290457),(1257,118208171548814),(1258,716157013415608374),(1259,963850593868234838),(1260,614091408353108355086780399672),(1261,132504104657065),(1262,16175005897),(1263,4722911480553876947000),(1264,4722929496602325114972),(1265,117570471175457090184601610),(1266,3383643),(1267,1072111691360620170398830813226),(1268,3416379),(1269,2580767),(1270,10552519427318371049494),(1271,80273610948732),(1272,103916332548273),(1273,106115355836596),(1274,86441406101644783734988825),(1275,8855410051111288225936),(1276,131957301846209),(1277,1085473625350701102),(1278,3481903),(1279,316932297315487604913977212942),(1280,136905573802137),(1281,576527279736946744),(1283,792726998207307791),(1285,819735405792378934),(1286,12618662943976900452374),(1287,869295344068010120),(1289,4722776342873476685846),(1290,1040432131183337622),(1291,3416445),(1292,3514655),(1293,1121530462063755417),(1294,136903761993873),(1295,454635022720153215127120197213664087130129),(1296,87421510426771),(1297,102815008759955),(1298,1089973916241469467),(1299,1085473625686343855),(1300,8966176092743229816966),(1301,1116992767508553756),(1303,120407194779795),(1304,3383631),(1305,3416411),(1306,86870076629022),(1308,1080959577744744497),(1309,616567893005318980871837458615),(1310,2744607),(1312,19949416080169151672434694),(1313,1085494517078286505),(1315,131951596937240),(1316,116560313409685),(1317,121508115734677),(1318,121508719665298),(1320,1044962120432017583),(1321,10670530575),(1322,1040432130981970062),(1323,4362575931),(1324,1035930175722233917),(1325,133053389742141),(1326,12550651934),(1327,12885770304),(1328,13208413754460270542886),(1329,842269899086766219),(1331,972895731307430035),(1332,9150670557827942449320),(1333,1035930179480633371),(1334,132505715417264),(1335,3481969),(1336,131957301846188),(1337,96718788228417968880746513),(1338,1085496168627437740),(1339,8892384587557446713513),(1340,103916332589228),(1342,14497251473),(1343,1085496168627699916),(1346,16624574905800796888285198),(1348,2028404384168011861222355525255174),(1349,75264524655624065786445995),(1350,11142315338119445266446),(1353,828762947891413043),(1354,8633913992245169733770),(1355,132505110683753),(1359,1085473625552126121),(1360,9150422825756194070571),(1361,108202661326189092844003375),(1363,7084261359569871495198),(1364,120407194738827),(1365,103915594293390),(1366,96218677321870),(1367,3416427),(1369,30226318708694410943070226),(1371,1058442130840871051),(1372,1080943079768596527),(1373,1396207697464320022),(1374,14020088508102268911676),(1375,12885639232),(1377,13577366650333239574576),(1381,864759852227338299),(1382,14765711573),(1384,127006881923177),(1386,14564384972),(1387,16711885004),(1388,1116998273120706712),(1389,7084387452663326171179),(1392,9187568541327712329912),(1393,14832853192),(1394,14765621401),(1395,100616455315603),(1396,113643749955257344492765209),(1397,9187577558973267247304),(1399,2028466290842674116885172300431366),(1400,1914089222441615402),(1402,12953518129),(1403,12953493680),(1404,515043509754858294182025461899),(1406,2028404386284037923462673126735878),(1408,14497259731),(1409,118211526967441),(1411,9150454358654328406168),(1412,16174973137),(1413,87421510361227),(1416,1769677),(1417,136353804820632),(1418,10671513742),(1420,12953518253),(1421,1802441),(1426,106115490046133),(1428,32340979549718945017839630),(1432,10551929440923711389721),(1433,133056142303399),(1434,123617277192009961460531234),(1435,14765629585),(1437,4722848418613416312911),(1438,693282995252667918627511648273),(1439,2028466291749516060052333485178886),(1440,127007620407462),(1441,1292566082363932698),(1442,1769553),(1443,136903627784342),(1444,11806479192865420607517),(1445,130307833176236),(1446,1085497268139204777),(1447,13356005721448725102666),(1449,14564294809),(1451,1085496168627806416),(1455,1085494518957400233),(1456,106115221495953),(1460,15200693646216236204092),(1461,16711606425),(1470,9187564044875917402320),(1471,12953452601),(1472,1035946675981140168),(1474,136903963369680),(1477,13208413754460270772294),(1478,824256049930616982),(1479,1044962122311319752),(1483,616567288431679147526644490420),(1484,1802321),(1485,16308322332),(1487,1121530461929537689),(1489,106115221553213),(1490,1745104),(1493,1121528814205984976),(1495,10551893412126692425745),(1496,86441553675596823252877329),(1498,1121530462130938039),(1499,109412078436487),(1500,104576695564619044209549341),(1502,9150666051477522112583),(1503,119861331779735),(1504,1121529914053157073),(1506,1121529914053157077),(1507,153824247044126197521193770264095659122703),(1508,247605237042488138627654451218),(1509,960671696029278924051612762146),(1510,127000640020519),(1511,16617195862012035674647215093927985158),(1512,16175038679),(1514,15975456864322930016288),(1515,12953550905),(1516,134706416525492),(1518,14295613486),(1522,2028466291749552967052931537059858),(1523,13318846477486608433158),(1525,11437697476109758029862),(1526,2535581007851665260734022372622370),(1527,124526480408516941180502096),(1528,8855306451275415355536),(1530,132504104689837),(1533,136903694680217),(1536,132505715474608),(1537,4828247463051697865716831886419456869456289802),(1539,203543699298603833271004403441911579062160335296380934),(1540,132506990542953),(1541,114852675792886373922201692),(1542,8929206035155875692742),(1543,132504104698001),(1546,8634040080387332194393),(1547,103375480398456633684475911),(1550,15200693613226860347424),(1551,16175038676),(1552,8929264583050610270409),(1553,96718677800186443045756969),(1555,132506856513737),(1556,133605495570636),(1557,16617195862012035563948715911860674566),(1559,1080969473349263407),(1560,297140974198442139580014854178),(1563,65288783417697960520188038),(1564,8560329705972183711912),(1565,8929061901822569136274),(1566,8929264565456209174663),(1567,136905574121529),(1568,1044962122311344342),(1569,1121529363693281496),(1570,9187568552323835470040),(1572,247607957310063223079140941863),(1573,96718788498638895130804256),(1574,11806479192865622065184),(1575,136905439715529),(1576,1121529912375042229),(1577,1121523863249158325),(1578,1121523315305275561),(1580,14020520861914041778236),(1583,10551929453568162258958),(1584,1040432681274704047),(1585,819750800968704143),(1586,136902151209143),(1587,15975290227836303171606),(1590,1121528812326559913),(1591,86441553801713007995387935),(1592,851282596369686674),(1594,132505111371949),(1595,1085497268072095913),(1597,7379494858986439647366),(1598,13355924648406880313355),(1601,100067437764751),(1602,1121530463137489065),(1604,963875879145185297),(1605,100615985504398),(1607,2535600817311215543840439949131810),(1609,55011807029187214829690909),(1610,1116992773347090489),(1611,94018647244934),(1612,869290946491195534),(1613,114852675792881974466011165),(1614,30226207906616834150203432),(1615,2535600816102142132265419658395682),(1617,11806479223652350337056),(1618,114859759342597481028821024),(1619,117269494144196338226946082),(1621,819754099772031030),(1622,12214681654),(1623,1049465169229701263),(1624,1085463729074946190),(1625,12214550582),(1626,981904030141407378),(1627,30226207893104935756464168),(1630,1044962122311000233),(1631,6899902026121131114550),(1632,106114684625049),(1634,1049465169229701254),(1635,1040428282691272873),(1636,7121294495598012334134),(1637,74962293182699961126068424),(1638,94905289007702009469853725),(1639,869296444452053046),(1643,9150670557827942441133),(1644,1950085030084952078),(1646,98416425255046),(1647,8633913992245169840270),(1650,16616688737389691836617105506075492358),(1651,1040432681274695830),(1652,1103503417291497651),(1653,788210208669253766),(1655,8523413684433464967302),(1656,788225053955334286),(1658,118210050646163),(1660,8855274904080005603375),(1661,1062978720112394410),(1666,96718677547955175890878481),(1668,963870386017198219),(1669,1040432681274564746),(1671,1121528813870399654),(1672,11585118260682304167978),(1673,10671538191),(1674,87421241958547),(1675,101167351980179),(1677,86871082655759),(1679,111225898279992691517685777),(1680,4722722293080878473238),(1681,102265185222683),(1682,1080966175754420251),(1684,13577366650333306880080),(1686,1089968428347293712),(1687,133052987965608),(1690,810744701695393960),(1692,96217938968711),(1693,96217938993287),(1694,120407194804371),(1695,810742502202261534),(1696,864790096045736000),(1699,601696894284332867983982583872),(1700,72844901917268156863602854),(1701,8043645166094993940544),(1702,815247750492995727),(1703,133603548201018),(1704,1040455773099180166),(1705,1094503917571063974),(1707,101716571013289),(1708,70729023469513376347185294),(1712,968374535870103697),(1714,132506722140336),(1715,136904768495797),(1717,106114684657835),(1719,69520060742900351029821599),(1721,12322906976431257542726),(1723,12550537232),(1726,842273747109200022),(1727,14631502036),(1728,2028466291749516073565333873770506),(1729,6715263404610951700495),(1730,2028466291749516073564784185065478),(1732,851283146326794409),(1733,1704025),(1734,14832845001),(1735,1786057),(1736,136902151110825),(1738,1040428282691043463),(1739,1040455770549117063),(1741,127558852501670),(1742,14228791441),(1743,96768768532615),(1744,9187577558973266985127),(1745,6789226075725338370219),(1746,1053944579802652841),(1747,13577348635934797389872),(1748,132505916866772),(1749,1878060425422848042),(1750,12765628834750780792858),(1751,136902151168176),(1753,1117024664621359272),(1754,131957033476281),(1756,1121523315976298665),(1759,1121502422369714342),(1760,9150422813659485626426),(1761,9150548930945954291766),(1762,72543260834744847966658703),(1763,1117024664621293736),(1765,74962293182682366792278184),(1766,9187568552321285021865),(1767,106115154387089),(1768,16711614617),(1769,986380138286637190),(1770,1053910488633172043),(1771,96768768655499),(1772,8929061902373466046630),(1773,15771877406),(1774,74962292998031483535220909),(1776,16174882969),(1779,136902151209113),(1780,842269899086880907),(1781,7121262966551994310710),(1782,14430109900),(1783,7822360836893427728552),(1784,121510733488343),(1786,716156463526002742),(1787,87421443252359),(1788,74960522106096258035064984),(1789,128106460790951),(1790,8744810635517526139046),(1791,10603937822),(1792,1121530461325631671),(1794,16711811276),(1795,13208337187767973437478),(1796,6789226072426199376019),(1799,126452159406151),(1802,101167351849095),(1803,133603548414016),(1804,75264635363083714307678375),(1805,4929100957977402469016370397888576),(1806,792729752087707787),(1807,1040432130981437511),(1809,1117019159747502185),(1812,100615985512601),(1813,673463562802440916150167601159),(1814,981886981737521210),(1815,515043509754858295831762706571),(1816,6789226074074862731402),(1817,6752296548333794738314),(1818,13960290441),(1819,96217938968721),(1820,1117025763930808425),(1821,9150639029324163661929),(1822,869293696008708238),(1824,1116991675178483832),(1825,124526443478996696596742192),(1827,1085473625216540847),(1831,13355924648408021327914),(1832,7121294495597609738408),(1833,16242204859),(1835,1000293334364073782189368819741),(1836,124806650757288),(1838,842273747646120104),(1839,98967590600871),(1840,133050571563089),(1842,133055537717341),(1844,7859263338288086687922),(1845,113643749955257346237980728),(1846,15680308985534809243696),(1847,842273747646005278),(1848,12322888959833724805134),(1850,1089998116705755302),(1851,842269899086995622),(1852,133601266450462),(1853,170161290407195015609613930756355599433762),(1854,136903225057464),(1855,9187455916698049331334),(1856,6936818046012461760659),(1859,1040432681274720431),(1862,133601266843678),(1863,10604068894),(1864,1121529363692978356),(1865,1121529363625943209),(1866,118760209195161),(1867,9187577554575019221164),(1869,1053941280395296874),(1870,98967590625448),(1871,1035927975088218151),(1872,119850727104539),(1874,133050571022351),(1875,963853886832238615),(1876,86867525984283),(1877,837719562362544155),(1878,7896044219949998620695),(1879,963870386016215063),(1881,11437373169657520111647),(1884,96718788444595699669393440),(1885,1121523315305357481),(1888,13577312602188029632529),(1889,747786514375139103323181146126),(1890,96722699510146236577939504),(1892,109412398870107956040917039),(1893,106115489980561),(1894,6789226074625692450975),(1895,1085463728873529489),(1896,106115489964177),(1897,37783396502000237560561704),(1901,86441406191725022686732313),(1902,13959405657),(1904,27112816739),(1905,136905372541104),(1906,9150404794861318774800),(1908,10847144907794660253719),(1909,12766061180315008196639),(1910,63145794043468081231188187460934246448),(1911,62481180045575623294736281731837919280),(1912,411078048925814595148352666896638757109794),(1914,96217939001489),(1915,2069053383298171102396776995635206),(1917,828762946549137542),(1919,70126220951324129169359015),(1920,864770297587687439),(1921,1121530463808970936),(1922,136905573728409),(1923,132506990280849),(1928,96768768688143),(1931,309517351944682983435171766286),(1933,792729753094307879),(1934,30575955900950688850275705920032079903),(1935,106115490029721),(1937,119852002402331),(1938,130872086713497819736834095),(1939,963817601472126993),(1940,61147023406922231373257586619848196130),(1941,1121497472553894036),(1943,1121529912375124149),(1944,114852675792873176225456179),(1945,616566985831122729758635704488),(1946,851277098341736590),(1947,103916131229862),(1948,16712081628),(1949,14765203601),(1950,13872496542763753201720),(1952,1693423836756484184),(1953,53175245572228331539964286925090848782),(1955,1121528813870317752),(1956,16174940336),(1957,16174678161),(1958,109420847456375717147140143),(1960,6863008500583537827867),(1962,9150639005139001606187),(1963,297140974382909596262176669748),(1966,75263602219316446341030067),(1967,128648967970844),(1968,108202698242195238399959087),(1969,995412625906122888),(1971,1116992768381034553),(1972,98967590600732),(1973,1080962878159519856),(1975,594245071879327059109264850984),(1976,8523413675636834746439),(1977,132506721984685),(1978,98967926169768),(1981,94909827478771122207391791),(1984,8855491099955487432747),(1985,1080963428250927248),(1986,837756396002205711),(1989,106115422855313),(1991,9150454359204419666040),(1994,8929309605300572397740),(1995,136902151053457),(1998,981863889644150799),(2000,8929075414271926919334),(2003,133603548545088),(2005,16241877098),(2007,981886981669904411),(2009,1022435325195247754),(2010,869297544769200304),(2014,14564253847),(2015,981886977240719387),(2020,1094475326778867880),(2024,133044061331471),(2026,1040455771018895529),(2028,8966158051954092548265),(2031,100615985438855),(2034,120408805466259),(2035,53198934853679317580349574),(2041,8929066392227318743174),(2042,130304208887976),(2043,91278068826982759924899854),(2047,16175038617),(2051,594281947880267333963476230187),(2054,1117010369292337304),(2055,9150666042131673710736),(2057,9150548933144977547322),(2062,911198831244116028097733468208),(2065,132505984000209),(2066,1089977225380847784),(2070,13960315033),(2071,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc68d80710641 0x2efc006876502f2 0xc9c31d84b3196a 0x14c1ff851313e6) (w 0xb842b28403055e 0x198c51d840305de 0x2df45ab83290cbe 0x97c059866f0ce6)) (q (w 0x3942b885350a4a 0x1c612f86711e72 0x34d2018c0310425 0xaa2072c393071e) (w 0x3aaa0cfc2a7195e 0x98a12fc1a10882 0x4e400a83db144e 0x39741ab8dbf0406))) (q (q (w 0x561c383e11b9a 0x80e7b5868f113d 0x25a2131c393071e 0x2240d242898d1e) (w 0x59418888e68643 0xbc3c543e182c6 0x15c61af8f0489ff 0x6c21d7c3af091d)) (q (w 0x91c43745a58256 0x31842b2462188aa 0x25a232fc35f055e 0xfca35ac84707aa) (w 0x197e1fa8eb90cbe 0x14c46738037085d 0xe2662a83890ba2 0x9dc1438e531aa1)))) (q (q (q (w 0x8246738c611bb2 0x100c13e8d2e850f 0x17461c38dcf18ca 0x2be235cc0631a15) (w 0x1b066c78e01094a 0x5b4397c6751279 0x1e0e33a895a8edf 0x2af23c5c321123d)) (q (w 0x17bc2da48a78a9e 0x28161ea88469173 0x692504c1630345 0x2846043899d933a) (w 0x28b600580110271 0x339251bc2190529 0x34c02c80230432 0x6940d18299052e))) (q (q (w 0x8e18e89970e1a 0xa065d582810469 0x88e30d822308e5 0x3bc2239c3d112d1) (w 0x8c1fa4a37946e 0x3d0a011c73f07ee 0xfc251dc73f0e1a 0x1a940ee8361077e)) (q (w 0x7bc0f9823d048a 0x1cfc3868299052e 0x28404e874c947f 0x47408b874c948b) (w 0xe441c68d2e949f 0x55c4ba80cc94cb 0x2a064cb86ea94f7 0x31241a34a83834e))))) (q (q (q (q (w 0x2a3e176833e950f 0x25c01e841f0049 0x93425c811303e6 0x1eb4379875f0d32) (w 0x17fc32187b108ae 0x213c06d831b0bfa 0x1f6c64d86850a86 0x961e6816d0fba)) (q (w 0x9401ec67711cd 0x1e843e3811b12b6 0x13143d587790d62 0x380446787c10dd6) (w 0x247c44a890d0ca6 0x153c26784a50926 0x15dc2af893d09d6 0x211c0e087ff1b3a))) (q (q (w 0xfbc647441f9046 0x196430c813f0a3e 0x24344a98e3913b2 0x259c1b78611112a) (w 0x1edc3d086eb0e4a 0x6442a1413f898a 0x108c64f8d8511b6 0x2fbc27d831b0836)) (q (w 0x41c3d38ae909fa 0x225448689490a36 0x1db41b7893d108e 0x1f1c3db87c10ef2) (w 0xa447944191898a 0xd1c24788e705ee 0x3ec20c8677068a 0x6444978b030a12)))) (q (q (q (w 0x1e843e3811b12b6 0x1bac262875b0e4a 0x3c467836f0f82 0x157c26f841f12ce) (w 0x225448685770a9e 0x36742678493123e 0x208c42381c10ffe 0xabc6cd82748323)) (q (w 0xd1c5f681ed0c3a 0x16dc2e085bf0c82 0x280c3d487250f42 0x243437584c5027e) (w 0x3c467836f112a 0x233c08389671046 0x14ac290800f125e 0x367426781910a26))) (q (q (w 0x211c0e087ff0926 0x125430e413f9046 0x10040ee82af0e8e 0x2fb434383bd07b2) (w 0x17042df86410c7e 0x280c3d487a10f8e 0x3c467836f098a 0x2254486894912ce)) (q (w 0x1a1401287168323 0x1ac43e384b501b6 0x1eac451873b0ef2 0x5b43e086eb098a) (w 0xef41ed88e7076e 0x2254486838f07fe 0x5ac2a140258ca6 0x106c2118d85167e)))))) (q (q (q (q (q (w 0x1db43bc84fd09f6 0x174446781070f82 0x119c2b0893d004a 0x6442928ad7125e) (w 0x15ec2bc85130a9e 0x1ffc44a8949027e 0x247c41188470382 0x1f4a012c28912d2)) (q (w 0x15ec5478d2f0506 0x12bc0498c0f15ee 0x1ffc012896105de 0x9641188470382) (w 0x213c3868c490531 0x252475286eb1146 0x239c0b6813f921a 0x22d41ff83bd204a))) (q (q (w 0xb9c17682e114ca 0x233c19f82af05de 0x24f44b4868d001e 0x14d45718967108e) (w 0x946f0857b0af2 0x56408e8c368323 0xfbe0538cb087b3 0x213c392828d068d)) (q (w 0xfbc45a813f0dd6 0x55a146c0fb149e 0x9e414681b1017e 0x239c20083cd02da) (w 0x259c5fa82e70d1a 0xf641af839514ca 0x21a405e8e95119e 0x211c49e8969036e)))) (q (q (q (w 0x14b42bb855f09da 0x6442578b090ffe 0x327c5014191804a 0x1504289868509a6) (w 0x24f46bf88db0ab2 0x211c1af8895121a 0x1f1c3e0877912d2 0xe544b38693098a)) (q (w 0xa36012819112c2 0x2bf445a82cd027d 0x34f43a680191a76 0xbdc246805d051a) (w 0x1f04451884f0eb6 0x24344a4891f0656 0x259c3498385119e 0x6444b08025072a))) (q (q (w 0x6b4031815f00fa 0x99c24987ff0362 0x79481288e7077a 0x228c17b828c80bb) (w 0x259c3498385119e 0x6444b08025072a 0x2e944e8857915c6 0x13b453d413f804a)) (q (w 0x2fc02e8f3b1b3a 0x409414188e7027e 0x79401283bd04fa 0x1760d6815f0362) (w 0x4fe2bb8a4b02ad 0x259c34985b313b1 0x144c3b2803312c2 0x7a46e380bf027e))))) (q (q (q (q (w 0x6b41ca835f03ca 0x941c28c831da2 0xa360c882d30362 0x134c2e085bf1cf5) (w 0x1cec4b48a030f52 0x2b8c2a78467127a 0x27442bc851316a6 0x174200828d0af6)) (q (w 0x24344a481ad02be 0x1a4c1af8267112a 0x2584012839512ce 0x327c343405d8322) (w 0x1ea417b87c70c7e 0x1a4c3d284c51406 0x7bc57e803c851b 0x256c55b88b503e6))) (q (q (w 0xd1c0f689690236 0x131439287a10f8e 0x153c24987a50dd6 0x53c02885770af6) (w 0x1a4c02e80fb149e 0xe141ca88cf12ce 0x94486894906be 0x2c64133819112c2)) (q (w 0x1bc47c183e280bb 0x1b8c0ee441f9616 0x2c41a381c906da 0x22d4178823d1892) (w 0xbdc44a890d1292 0x1a1c26287c68a43 0xdb437f826f0ba3 0xa2c15681ed068e)))) (q (q (q (w 0xeac1d482f70a42 0x22544a487250d62 0x3ec0cb813d07ca 0x1a4c028811f119e) (w 0x293c4b4819112c2 0x156437585df004a 0x211c4f9893d03ce 0x57c03180690306)) (q (w 0x100c33b88e7083e 0x17453283ff077a 0x25a40c889610d26 0x15e220fc025149e) (w 0x131424987c718b2 0x107c4ad87cb0bea 0xef420182af12d2 0x9402e8a6507fe))) (q (q (w 0x259c0c889610d26 0x293406183d8883f 0x15dc2bd8e9501ba 0x100c08b841f0a6a) (w 0x9402e8a6507fe 0x3a5405f80dc87b3 0x31ea20fc5770af6 0x34bc1998155004e)) (q (w 0x8c452481548a43 0x14cc296852103ce 0xf640d881ad083e 0x174532840307fe) (w 0x6dc423405d804a 0x21a417583d98ffe 0x1d3220fc40300ba 0x213c077823b0f36))))))) (q (q (q (q (q (q (w 0x1142b084c70316 0x14b43ff85211e76 0x1a3c2938b530a66 0x5640aa8163036e) (w 0xccc473884712d2 0x107c6979025064e 0x100c1ff83bd04fa 0x21a40c88961004a)) (q (w 0xb941ec415980ba 0x107e0128a6507b3 0x6dc3ff8a7b1e75 0x107c2008283108e) (w 0x174434815102a6 0x107e012815914ca 0x1d343bc8eeb00dd 0x3bc3e080bf008a))) (q (q (w 0x137c49e818b02ae 0x12ac6ce8ae309da 0xc3442381b70ffe 0xf74141827911ce) (w 0x1002077c54f10d2 0x15dc2bd80ef07b2 0x29944b38693083e 0xe141c88395071a)) (q (w 0x6444b0802502b2 0x21a2077c05d10d2 0x94532805d07b2 0x31403e8a8282b3) (w 0x211c0b181b70ffe 0x10041ee828311ce 0x52c4b3869302b2 0x2584012839514ca)))) (q (q (q (w 0x3ec02e88690322 0x3f440d3402581de 0x239c3e081631432 0xa2417588b5204a) (w 0x211c0db87ff1a5a 0x21a40c8896107ca 0xffc07780fb00ba 0x176a012c0250806)) (q (w 0x1f1c455405d8a66 0xf1437584c50e7e 0x71442340ef8d22 0x1ffc01288fb02b3) (w 0xda428c828c8317 0x1c3c1f8419181de 0x190c78287b306be 0x1a1431e819112ce))) (q (q (w 0x1cec39f87c7096a 0x228c17b86eb098a 0x3ec08f88e7119e 0x57c0c0893d125e) (w 0x2c2c55489d30362 0x22544868949013a 0x211c1ea86910a9e 0x9447d89690316)) (q (w 0xa641ac88ce8323 0x1cfc3868a3f07e2 0x22d447382bf0dd6 0x33c0be80e900fa) (w 0x1d340d881ad1c6e 0x24344a48191149e 0xf546fb8691112a 0x23ec4b4818b108e))))) (q (q (q (q (w 0x6e442340e9804a 0x9447d80e910d2 0x18c685898481d3 0x233c714811f0362) (w 0x12046f0835f06d2 0x15ec29a896716a6 0x211c0dc8869095e 0x9447d80e912c2)) (q (w 0x302432e41918316 0xabc1f8873912f6 0x259c24081910c56 0x144c29a8b5307aa) (w 0x2584257857b108e 0x25a4348818b01d2 0x3872074c02511f6 0x3a479d418b8022))) (q (q (w 0x3a40ac87fe81d3 0x211a074c02511f6 0x23ec07488230386 0x112c0274025804a) (w 0x56612387c881d3 0x3a0c8c0e30e99 0x1d54246428d8e3e 0x74a1acc545061b)) (q (w 0xd6c1ab8207060a 0x2b0c4c9848c840f 0xf6610485b4870b 0x3320d9c3b90365) (w 0x2cfa1dcc27d0506 0x1dcc2a2441f8492 0x131e14c85648897 0x14863ae89970345)))) (q (q (q (w 0x2ce23480b30d29 0x19aa234c1110f31 0x1de46d645ff98da 0x9cc13783aa8d2b) (w 0x9ce64a833684df 0x105c56a84491881 0x1b8e210876a866f 0x3b6a38bcd9d0af1)) (q (w 0x28f45d741bd837a 0x14842464739891a 0x1d562628c1c8a43 0x22ea3b5c0870345) (w 0x1dce76188e11356 0x97e4f6825f11b9 0x16b65c7843b0b59 0x23ba3ccca6f0d15))) (q (q (w 0xb3c30e479b9ece 0x27463478922930b 0x20e24f6c25319e1 0x2640d34a3d8372) (w 0xe1622a8384834f 0x127433b892b1266 0x29265ea86ea947f 0xa9a525c6771255)) (q (w 0x3222526c6250b4e 0x3c7c40b4a9187b6 0x2a660e281c111e2 0x3a54dccc11ca1) (w 0x100c1c389310d1a 0x167c02982ef1266 0x24c547857a9263 0x3e2c57b8883095e)))))) (q (q (q (q (q (w 0x275a547c93105de 0x21745118df7085a 0x23c449881b9085b 0x20ec0e18817151e) (w 0x205a498ca8f11e2 0x20ec02981b5051a 0x2a3e49689330d1e 0x2c2c0308aa90d81)) (q (w 0x345c4f989d7066a 0xa347ef8c65070e 0x1a3c547885d001e 0x24c449680531266) (w 0x10b440b442b8856 0x23c42cf81c30372 0x2bc4345442b8856 0x10ae215883a885b))) (q (q (w 0x220c1738a3f1259 0xffc78f82af0722 0x244c21587f30802 0xe4402346c180a6) (w 0x1b0454883dd1106 0x283c0298185124a 0x6c40d6807d004e 0x6dc478885d023a)) (q (w 0x10ac3f9883b038a 0x205c0e0883a8d83 0x10ac3f986c11263 0x283e793885c8d83) (w 0x2f438f85470519 0x6dc0e0885d102e 0x2f621587f31076 0x10ac3f983951261)))) (q (q (q (w 0x604187428d87fe 0x14c3608a2313ae 0x1fcc5838f75141e 0xffc11780bd0856) (w 0x20ea146c28d0802 0x10ac3f9828d1532 0x244c4be8a4a851b 0x330415782ed125a)) (q (w 0x220c49981c1102e 0xa3454883dd1076 0x10ac3f980bd00a6 0x14e21587f31912) (w 0x1a2a05ec32d18a5 0x13145b4428d8f26 0xd1a187c5f50d1e 0xc4153442b8522))) (q (q (w 0x8a461c40318552 0x1b0633b8d9b0b0e 0xf4440bc0d50d45 0x1c941f98343068e) (w 0x1bac16582c50e7e 0xc5c40b483b8eaa 0x1c941f98343068e 0x1bac16582c50e7e)) (q (w 0xc5c35148178eaa 0x24c62a78f3a9107 0x3d1a4ebc75b0f81 0x10b2507cf0317b2) (w 0x28d4435442d88aa 0x28fe1c68a26946b 0x15da525c4550a89 0x401c67c4a8f95c6))))) (q (q (q (q (w 0x23ca14dc2990536 0x2a224d0c0b31342 0xeac02a801d0486 0x1f0450c87c50346) (w 0x1ce2548c7b913d2 0x275c3e147398112 0x126424a87489533 0x2a961178f74953b)) (q (w 0x1f3a558c40107fe 0xf940e283c30166 0x130626087c0956b 0xf142e84ac18842) (w 0x2b1659f84f88ba3 0x24b43ba876909f9 0x151c49d85250a86 0x1dd6289854f15c6))) (q (q (w 0x1dd4563c5310a8d 0x57c48e8487090a 0x6bc2bc857b01f6 0x2b2603e84930362) (w 0x2bdc55582291d39 0x3b2c15482ab0806 0x2643fe88b305be 0x247403e80b30112)) (q (w 0x2b8a564cac910ce 0x14942a34ac7958e 0x2b4e3378960959f 0x14d449d882f0d9e) (w 0x25942bc857b158e 0x2b2448e8197108a 0x15ea367c5470926 0x1b8c48e4acf959e)))) (q (q (q (w 0x23346cd86e392a2 0x27cc157850b1166 0x89c16c823307fe 0x24b405983931b22) (w 0x2c640594add8a26 0x144c371892c95bf 0x1b0633986c08dc7 0x2ca44ac858512c1)) (q (w 0x1b04472816d079a 0xb4c45986e31872 0x23346da80b3055e 0x4363872a8b0b) (w 0x36b215cc2b90fa2 0xa9c48e81ed10e2 0x19bc4ac82b91166 0x1ff4472816d12c2))) (q (q (w 0x10043e9827907ba 0xe1c46681070b0a 0x2b747b58adf06be 0x24b44a388911216) (w 0x144c2a780b3159e 0x2594563893b108a 0x120c23385351042 0xae62bc857b15ae)) (q (w 0x36b41248c030ef5 0x2584337895909ca 0x5b44a388911216 0x108c3a94585820e) (w 0x11546d687750ef6 0x153c4a388911216 0x2562371cac71276 0xdac371872b95a6)))))))) (q (q (q (q (q (q (q (w 0xb7c48e87fd0b0a 0x14c4289854f0166 0x24ec0b68ad708ce 0x14d44108107158e) (w 0x22cc594872a8b0b 0x2594567892d0b0a 0x5b41de8af7055e 0xe3c1ff83db11ca)) (q (w 0x2b1c49d82b90166 0x1616422857b0af2 0x38640e98af917e1 0x38241aa8357006a) (w 0xcd41938585119a 0x79c0f4838f07fe 0x2b5c29884830572 0x15ec2bc80b30a6a))) (q (q (w 0x1b3c43385470573 0x36322c2cac90926 0x1092367c413116e 0x1d4e5c286e38a4a) (w 0x25823bac1b91361 0x151c007477b8ce6 0x22ce05987b890e3 0x210a250c4a111e5)) (q (w 0x17aa45bc95f0ab2 0xda446a428d851a 0x12844d045eb91d2 0x1c3437549a191ba) (w 0x23f40dc8848958f 0x21a40128c5e9593 0x5dc4724acf919e 0xa145a54ad39276)))) (q (q (q (w 0x2bb603e89aa95bb 0x100a578c2bf0529 0x142e1c38c650a16 0x51a579c68f0f81) (w 0x7f60fe82190436 0x101c20585e51211 0x1a0c26d86428433 0x13143e383c50ba2)) (q (w 0xf040b981a28437 0x265c087836106ca 0x1bac36f87550f9e 0x3d1a0b9c3e50166) (w 0xda441189670a5e 0x1a82297c35f06ce 0x6744f183a9077e 0x1e940b78bca833b))) (q (q (w 0x1ac457e819d0f8a 0x5be1f280b30dd6 0xf041b2808f012a 0x1cd41fa83f702e6) (w 0x5ce1f280b3098a 0x1a344b0807112cd 0x17c03d419d8d1e 0x3e5202fc0cb019a)) (q (w 0x21c4e0407b85ce 0x19e03384649383 0xcfa4f1c0990921 0x19c43b8433f92ea) (w 0x1494782813895f7 0x2c162c18fb495ff 0x176420984491eb9 0x2c3617f83071d22))))) (q (q (q (q (w 0xa9c587c2d7112d 0x193a304c2ff0c12 0x14943348ce90c6a 0xc1c44b8b0d050e) (w 0x9641a6860905fe 0xc1c3a6428786a2 0xed41564635860a 0x2c5e6e68f32876b)) (q (w 0x2c660598d2110d1 0x247a58ec2bf1585 0xd347da4b199632 0x160c73a8b0c963f) (w 0xd441838015163e 0xdc09a8123025e 0x2c6200ac34d0c6a 0x3ec1da85650862))) (q (q (w 0xd340918e1506a2 0xc1c31a812f002a 0x48e12c8608802b 0x15f40ae84af0899) (w 0x202c37541358862 0x1f12174c0b305d2 0xba409a80b301c2 0x3ec3348ce909de)) (q (w 0x175444b8e6f0016 0x283c58b85651d22 0xd34091830705fe 0x38633c8351002a) (w 0xc140708bd915fd 0xd3418380150016 0x2bfc33440e185fe 0xba65608952826b)))) (q (q (q (w 0x144c059891f125e 0xd440918b1701f6 0x283c00a80e10266 0xed6183834d05fe) (w 0x1dc037867908c5 0x225c12a8181013a 0x3a94738425585fe 0x1d6c48f892f12a6)) (q (w 0x15cc5ee84930f82 0x33a4327841504aa 0x2cc33b83b50cd2 0x3a4450785d5162e) (w 0xd3409182ff060e 0x54070813306a2 0x48e05987c081c3 0xd441a68d511619))) (q (q (w 0x5409980e10016 0x9541a68b0484ab 0xa1a12ac3070b0e 0xd4412c82a50466) (w 0xa1e00a81811616 0x398476089930f85 0x24f44b088fb0ffe 0x2c2c4a9895b123e)) (q (w 0x95474885b70302 0xbfc1a6801501c2 0x161c0058d51060e 0xc1c1a880150266) (w 0x22c14388a8876b 0x1e84518848d00fa 0x1fcc22a8ec1093a 0x24b44788913124a)))))) (q (q (q (q (q (w 0x3a442db83b51256 0xbfc1838b0b04aa 0x60409980e1069a 0x38633c8677002a) (w 0x4d473f8ce90aed 0x54005834d060a 0x1dc7f3401581c2 0x2a044d240778016)) (q (w 0x4d65e0828081c3 0x3c0a12ac49d091d 0x3142143c3810c92 0xe0418186490ee2) (w 0xe2c29a866a85ff 0xc1e16f8402860b 0x31921dac10709f9 0x36bc0074463866a))) (q (q (w 0x38642318b9689df 0x118e00783870412 0xe1c2318fa118c9 0x192471e4463801e) (w 0x3f246df8e190542 0x13bc16c82d308c6 0x3f22231c00f070e 0x31942018fa104fa)) (q (w 0x13be6df83871b9e 0x373c193827d112d 0x15f61c38c650806 0x3e0c00789f118c9) (w 0x160e231800f1b5e 0x2ed42d38afb123d 0xb443f8335017a 0x13bc6e7857d04fa)))) (q (q (q (w 0x118c2c18c650806 0x2472231c00f070e 0x118e23184ef93a2 0x15f61be8f3707fd) (w 0x39042c1c68d113d 0x6760ce89688c13 0x248231ac1631381 0x1dc6007864f8d1a)) (q (w 0x100c38182e710fd 0x1dc41c389db18ca 0x228a231c4631246 0x100a3b8c7c51346) (w 0x541ad47f385c2 0x202e2858462802b 0x160e1ed85831f1d 0x202e405819d001d))) (q (q (w 0x21fe30485831649 0x118e23186731015 0xd52405c8811ac9 0x17543164015802a) (w 0x215c0db87ec9103 0x27d244bc1bf106a 0x1a44625489f836a 0x98e13180b29153)) (q (w 0x13921f7c25107dd 0x79403b44e58ab2 0x1d2e417874a80ef 0x11d2481c4131205) (w 0x73437f4475801a 0x21fe43f80b28dff 0x197a489c68f13c1 0xc0c57d465f8d2e))))) (q (q (q (q (w 0x236e34688da8d2f 0x3bba26ec68f09b9 0x1400049258d26 0x162b789d88003) (w 0x17c22b7c1c10e89 0x2cc1fa47458b4e 0x96c154492b87ca 0x98e13185469327)) (q (w 0x277a2c1c5830165 0x1a442e849a38d26 0x1a5e32486968ba3 0x24e0c2e10ac9) (w 0x194c0024001800e 0x1e5538852800b 0x10041be82e70c11 0x6721bec54707fe))) (q (q (w 0x9ec53449d18ce2 0x27464e8800e93b3 0x25024efc4af1005 0x1d1a4f0c93f0d1a) (w 0x20022abc5570aa6 0x6724fac8030d1a 0x2aac4fd4a0f8cde 0x15944fa8ecb0a8e)) (q (w 0x1f423180990112 0x2c54030818e94d3 0xa0c2c18d3f035e 0xbbc60780c915ee) (w 0x27442a38dcf095e 0x27ec04589f49503 0x1f45348a8108c6 0x9e46588564954f)))) (q (q (q (w 0x2a9c4fa837d0116 0x29a4540846313b6 0x1002534c54700fa 0x3a540c2d31556) (w 0x11543904a6994d2 0x2a9e425895f04ae 0x21244ae8aa109c9 0x2a861458aa70d1a)) (q (w 0x2a9e474868d11d5 0x1002186c30d0a85 0x212257dc2e71bba 0x27840b6844f0d1a) (w 0x91c50788b695ff 0xc343ae86b10756 0xef45348463091a 0x31d424982e70802))) (q (q (w 0x2bfc57d856513c2 0x27440078bf5154e 0x1a34507895c95f7 0x3c4f08afb08aa) (w 0x257a582c46313a2 0x2bec22a8b05141e 0x2744231800f13c2 0x2a9c45b8aa095f7)) (q (w 0xabc57f8b29141e 0x21fc57b83bd154e 0x3c30489e106fa 0x27ec4ed8a6913a2) (w 0x36b2007c46315f6 0x124c3828a33135e 0x21c21bec621134e 0x7b400a400f801e))))))) (q (q (q (q (q (q (w 0xcd46d0857c90e3 0x16542858c6513e6 0x25a243fc00f070e 0x15f45da85a70d2e) (w 0x31944f98335017a 0x255c00783870a16 0x3a43fc87f0d1e 0x4dc436440f881e)) (q (w 0x31c2418716826f 0x1c2c50c874a935f 0x26ba15cc2990572 0x2fc46f782b900fa) (w 0x149429580e90aca 0x2ed47008e19006a 0xc9c19a81ed06ae 0x27cc38f81e70afa))) (q (q (w 0x31942018adf055e 0x3c1c3887f0a16 0x212c347884481d3 0xdec3ab84fc8573) (w 0x24cc4ab808b1c1e 0x39b23a5c68f1006 0x121e260868b090e 0x6bc6858def1c5d)) (q (w 0x1f404c848710ba 0x16dc157871f01d2 0xd5c07d844908c6 0x14ac2928513064e) (w 0x368470c8bf10aca 0xcd45da80bd0afa 0xe1c201827d081e 0xa62193c00f18ca)))) (q (q (q (w 0x38642b28327158e 0x103c2be81ed066a 0x100c1578c6504fa 0x2584074800f070e) (w 0x2ed46d085a70d2e 0x103c2be8335017a 0x31941c3840304fa 0x79c4f940bd801e)) (q (w 0x3c28580bd070e 0x3a64eb837a817b 0x100c13e8703081d 0x3c1c38c650706) (w 0x3ebc300400f817a 0xde447440bd90da 0xdbc3d4427d9022 0x32f41198cc6864f))) (q (q (w 0x24540bb88d886af 0x5dc525438790b6 0x226c7df81a2881f 0x121e1138b8c88c7) (w 0x142e00680110155 0x12322becdd51281 0x1c43546018336 0x17ae2f588ba800f)) (q (w 0x233447c836912c5 0x218c735886a8d2f 0x1c7e754884e8e07 0x22a23abca190345) (w 0x26be49f887f86d2 0x1e5a3cac7950919 0xb3c3f049d198ce 0x3824edc85710ce))))) (q (q (q (q (w 0x23bc3f688d50112 0x1f3a4fdc0b311e6 0x27ec42b4a0f859e 0x219c04c891c93f7) (w 0x20cc1ea88ea9497 0xb745874a5794ae 0x13e621084f894d3 0x25a218ec31d1cad)) (q (w 0x3c22f4aa19cca 0x41c40e459f8b3e 0x13e627c84fb1192 0x2202335cad70cd5) (w 0x26f44a842dd85ba 0x60c0f14881923a 0x26f60d881af023a 0x21aa51cca390f9d))) (q (q (w 0x34fa57dc80706f2 0x572582c2d505b6 0x146c5604b0d89da 0x15a2587c85d02f2) (w 0x2c3c403456980ba 0x2c5e0388a34961f 0x2b8c2b0896d1bd9 0x28cc2f04b198056)) (q (w 0x13143dc871f0f8e 0x21541e6871f9d52 0x217c2a78b170ce6 0x3a34414886d15c6) (w 0x1f1c64d8e78962f 0x219c265868f098a 0x21b42a7866f162e 0x232a265c8691052)))) (q (q (q (w 0x233441887e90fce 0x2c5e606892e8fcf 0x34a258fc4550919 0xcbc0ab4b218bea) (w 0x3aa4419415782b6 0x56e75088dd02ca 0x2c8e3fd81b71085 0x12e175804b00bd)) (q (w 0x17e41c83c311dd 0x3d1a592c2471235 0x91c4274b278a6a 0x2cb67a888c49657) (w 0x2cbe4778edb1025 0x2ce643381b91089 0x15ea4c2c49d1309 0x201a5a8cdb31b8e))) (q (q (w 0x2f225aac86b0a36 0xfd413680d10632 0x1cfc0ca819307e6 0xf0c427426d8da6) (w 0x41c560431982da 0x13a61c784e88da7 0x67c3ea85c913e9 0x124c315862d0be6)) (q (w 0x1d64154807d163e 0x15943fe877705c2 0x8ec12384291b5a 0x1fac27283cd02da) (w 0x156422a800f1aee 0x15640b6845c96b3 0x1dfa5accb590166 0x263c4cf87350676)))))) (q (q (q (q (q (w 0x2d6e1e28247098a 0x325a5aec2471331 0x3bd47678d3b022e 0x1e245514b639c6e) (w 0x12441cb87ab0bc6 0x35022f1c42113ae 0x31244274b6586fe 0x2a46ca4b679146)) (q (w 0x2db600788fa96d3 0x187a5b7c1770a89 0x21c0114b718f32 0x243443487ff16e7) (w 0x2dce15e8b7296eb 0x39725bbc3791345 0x2de61ad835d046e 0x1baa5bdc35f0071))) (q (q (w 0x25dc2204b7396e6 0x3ebc59849779152 0x12e2598c82710da 0x12043174b8389a2) (w 0x2c0c2bd462f88f6 0x3cec2418b52970f 0x305c5e74b898af6 0x36b422a817513c6)) (q (w 0x9433788430d8a 0x48c3ad876d0ef2 0x144c41c882b107e 0x17454746c58af6) (w 0x18063008542951f 0x1d6430084551735 0x2cc459868b1466 0x124c2a7882907ca)))) (q (q (q (w 0x10c479d857b1072 0x6fe1f284a1037e 0x1d52300c7790a85 0x49c6734b8d857e) (w 0x16bc11b878c9723 0x1ea426b86808f1b 0xfc459a87490c7e 0x16fc26287c70e6a)) (q (w 0x135e26287a10c36 0x184e1f886130d05 0x269c4cc808d1dc1 0xe5c0f54681848e) (w 0x1a840ee86ed011a 0x3b2434082b50576 0x1f94433408d848e 0x22fc54842bb90da))) (q (q (w 0x73406a833d118e 0x228c3e282c9062a 0xf142e38a49109e 0xac5e842c98d22) (w 0x1a460af81ac8d03 0x23da59ac4931709 0x343a5c9c7fb059e 0x16ba5cace5f1cb2)) (q (w 0x17542ff4b979dfe 0x14062808b808bab 0x1fea2ffc02b0aed 0x1f7a5cdc91b0116) (w 0x1da5acc7f516b2 0x35f461d4077813a 0x22e46a8800d006e 0x6cc61e48b98bde))))) (q (q (q (q (w 0xf646a88033006e 0x124c54b40378412 0xee01d8e2a8367 0x7340e88e4f1119) (w 0x2a5e54d840087b3 0x2bdc5fa82371a69 0x7b431c4a9b8806 0x27640cf4b9d854e)) (q (w 0x1c3c3d9821a93b3 0x1ac42fa8d110437 0x6641a24ba18dd6 0xd8417b88a91146) (w 0xf1437587250e7e 0x2e847ab861a8333 0x1ac44bf8a6f1a22 0xf1418784db0dd6))) (q (q (w 0x2e862fa85d108de 0x11bc5d0843710a1 0x1dfc3e5861b06ca 0x1bac39f897f14de) (w 0x17441e2830f09b6 0x226410d84378bea 0x1844374894b121e 0x86e474895d0bea)) (q (w 0x228c43580fb0d21 0xd8417b8199068a 0x1ba437587250436 0x66647483c50c22) (w 0xd7c32a8af50c35 0x1a4c3458a6f0bea 0x86e187836911f6 0x17465e890231bd9)))) (q (q (q (w 0x13562b784d50289 0x6c40d781311fe5 0x60427f874c8cab 0x33d432a81ad030a) (w 0x14942918cca89ff 0x37b42bc896119de 0x124c73084190af6 0x1f043ad8b1f0922)) (q (w 0x19e449e819d08aa 0x29c2c3895b123e 0x13fc017874d0cee 0x33d432a807d148a) (w 0x3dc424844ff801e 0x178c22a875b12a6 0x256c45a891f0f82 0x233c33b80a70b0e))) (q (q (w 0x195649e807d001e 0x2cec6d68c2b108d 0x254c19b854f08ce 0x108c2bd8579174a) (w 0x1244249841b0842 0x1f043ad8779163e 0x252444a891f08aa 0xcde4ad8587127a)) (q (w 0x24bc03e8677033a 0x2a8422e469189fe 0x3ca222ec93d033a 0x2b1c14b46e98f32) (w 0x22458f47999d4a 0xda4454883a90a3 0x27242d788cf03da 0xafc2db8e39116a))))))))) (q (q (q (q (q (q (q (q (w 0x252444a87cb0fca 0x1cfc4b385df0b0e 0x2ee4423483b8dd6 0x25a40ce87c10ef2) (w 0x5a42698ab29133 0x2a8422e8b3b1226 0x6744a484f3108e 0x2cea559c9690a76)) (q (w 0x36b2563c551096a 0x3ec0af82e91dba 0x124403e81b1035e 0x1e140f585950842) (w 0x2acc4978ac70e8e 0x125424c889910d2 0x252448684550ada 0x1f043bc875b0926))) (q (q (w 0x25a40ce868b0f26 0x1ecc20686429133 0x1a1c34286a90dce 0x292450b837906e2) (w 0x10364a488950f72 0xf5420686751541 0x10364ad8969108e 0x2ace05480a70e99)) (q (w 0x366a0bec17d0359 0x4045084af58b6e 0x25a434687c09423 0x40925d0c9671432) (w 0x3e2c53283ff16c2 0x1ffc012876a974f 0x1dae45a8ba1174e 0x1dae3b58a25108d)))) (q (q (q (w 0x1952512cff3035d 0x484346892f0cf2 0x6bc4b4811d149e 0x2994023411d835a) (w 0x6c2023c3dd204a 0x6140c08a4f0d22 0x259c3b58869023a 0x1a3c57681ae823b)) (q (w 0x1d344b089530302 0x11c4b483831d26 0xffc51182af204a 0x3c46788b50a6e) (w 0x24ba023c11d072a 0x254c4e581f508d2 0xabc8128e930466 0x3c467853707fe))) (q (q (w 0x21c42381b7072a 0x2e9c3ff804710d2 0x1b7a023c8b5023a 0x208c00788cf0202) (w 0xa5c11f8008823b 0x1a8c17e82b50e26 0x51c1a380d10036 0x1c9418d85c1028a)) (q (w 0xc9c501870d0d96 0x24bc28d86eb0f4e 0x2524486889509fe 0x22d408e8869073e) (w 0x3c467896706de 0x3eaa00dc0471046 0x15ec4b484930236 0x2c7a068c9270a9e))))) (q (q (q (q (w 0x247c33b895b1132 0x34456b8561127a 0x1ee43ad8a6f142e 0x34649387c10d16) (w 0x254c2db86c10cd5 0x15ec24989ab16e2 0x258400788cf1622 0x36d45f8423f916a)) (q (w 0xa640f685b31d26 0x130438689530832 0x3c46786eb1356 0x258445a87ff0582) (w 0x1ffc160823f0a26 0x6c27f892f01a2 0x11c4b0811d10d2 0x13fc497401b916a))) (q (q (w 0x474434801b020e 0x11c411800f119e 0x3464da8ab08037 0x944b082890035) (w 0xbf41eb8f308037 0xc743218684823b 0x1e943d3836306d6 0x1a943d68715023a)) (q (w 0x12d425b80570d32 0x1de450b85410a86 0x243444a87c10f72 0x2a844b4819d1292) (w 0x211c497893d0032 0x6140c0874d01f6 0x2c540d884ff02be 0xe7c00788cf035e)))) (q (q (q (w 0x6c03e80471046 0x647e888688033 0x348200cc8b50036 0x2bd4501401b8202) (w 0x259c4a981ed0a36 0xd7c1c789ab0532 0x10041ff82af00f6 0x1bac386800f119e)) (q (w 0x146c63b82e880f7 0xe0c34389670be6 0xef481289691542 0x47600788cf020e) (w 0x4746078ea500f5 0x1ee450b84ff125e 0x9400d8869123e 0x3c46788b5123e))) (q (q (w 0x19e400c80471046 0x14d474a4019833a 0x9bc3c28f4c8037 0x1f2417c8afd0d4a) (w 0x1fc43481af02be 0x7cc0f7807d010e 0x22544cf8b5d052e 0x3c4678949121a)) (q (w 0x1bac358870d048e 0x21a2023c68b0f26 0x57c0bb807b835e 0x21c01280e0823b) (w 0x8fe3ff893d10d2 0x2d9c3d283bd17ad 0x1c3414b82991892 0x2d9c1a342898dd6)))))) (q (q (q (q (q (w 0x100420183bd06be 0x1c9414482af056b 0x20b43b242898dd6 0x3a9414480fb035a) (w 0x243411f884702da 0x239c00788cf1292 0x22d400c819d127a 0x7bc1898a88847f)) (q (w 0x34bc122823d03e6 0xbac17282970532 0x25244868895055e 0x12e2174c00f119e) (w 0x1adc3af86990226 0x1a14269845100ea 0x2a8439d87d9032a 0x213c122823d12d2))) (q (q (w 0x33c1748401077a 0x6c4031818f00fa 0x243444a80fb035a 0x1b44058800f119e) (w 0x285c375870d0f82 0x239c423816d0f72 0xad203ac025127a 0x259a0cac6eb0e4a)) (q (w 0xdb415ac8231ba2 0x2bf41a3835f06d6 0x213c4518b67047a 0x3c46786eb0e4a) (w 0x25a2174c90d1292 0x25c04882e9079a 0x252448680750512 0x211c0b6800f119e)))) (q (q (q (w 0x1cb203ac93d11ce 0x239c03a8869004a 0x247c3e08a19127a 0x67400c88b5047e) (w 0x37845718ffe80eb 0x256c0ce8046847f 0x3cec3ff82c10cea 0x1e0a023c23f12c2)) (q (w 0x25a4174c7ff0602 0x25840238ae300ba 0x9d2023c8e7047e 0x190431f86e9055e) (w 0x15dc2498513064e 0x25a448688950af2 0x3c4678967033a 0x6403a80471046))) (q (q (w 0xd1a175c961116a 0x7bc50182250282 0x190431f8c8f193e 0xf3464d82af0d0a) (w 0x2b8c219884704ea 0x22544b082eb0a9e 0x1bac3928969121a 0x239c0ce87b9142e)) (q (w 0x3c467896706de 0x6403a80471046 0x2a1c3cc4141916a 0xabc17781070f4e) (w 0x15842e88275125e 0x1bac3928949121a 0x259c1b788e7033a 0x896411800f119e))))) (q (q (q (q (w 0x108c2e2805b17cd 0x123414482f9086a 0x2b043d384c1167a 0x1ffc7528a03020e) (w 0x24c2498513125e 0x8942bc857717a2 0x259c1b781410c22 0x1b244a4890d112a)) (q (w 0x239c0ce87c10eb6 0x1d40238823004a 0x22d400788cf0032 0x15841e38ae2808f) (w 0x313c2bd41419e72 0x8962b08ae315ae 0x2584112892705d1 0x239c4b480470282))) (q (q (w 0x247c45a801900ea 0x11e1f383a68033 0x9ac47388710529 0x6447d88b50782) (w 0x23ec45a82b10f9e 0x64059868b13fa 0xadc1ba875480eb 0x9ae0598754844b)) (q (w 0x22d400c88fb057a 0x24bc73881fc85d3 0x3ec09986ef0286 0x1a8401d80bb0532) (w 0x1d6c4fe8b751476 0x1bac03a86bd0d92 0x233c4b387c10d16 0xd9c1ba837906e2)))) (q (q (q (w 0x247c75282e906be 0xaf40598949112a 0x208c3ff81c7116a 0x103205dc01911f6) (w 0x71c2ef80b300ea 0x233c1ba835f0ffe 0x259c05d8e6106ce 0x6447d882306f2)) (q (w 0x50e5c689608177 0xaf40e380bb0ea9 0x23ec05988b50ffe 0x23ea05dc8230032) (w 0x7f6012801904d6 0x7f4135c2af1e91 0x22d40a180bb095e 0x6447d80250166))) (q (q (w 0x25a44e188e68287 0x22d433a893d0cee 0x7f600c88fb004a 0x1f3c135c4af04d5) (w 0x60452d85cb12c2 0x3f7c522874d035e 0x233c0fe88691a2e 0x2ec0a1835f06ce)) (q (w 0x208c01280b3116a 0xe9a05dc01911f6 0x2524473824714b6 0x2cc11286eb0d62) (w 0x259c1b388cf00ea 0x22d405d895b06f2 0x23ec411802506be 0x3f7c51240758032))))))) (q (q (q (q (q (q (w 0x1f4752823b1d02 0x1f3c14c8295077a 0x2cc375870d004a 0x1d400a81ed116a) (w 0x259c1b388cf06be 0x6447d882306f2 0x11d452280ca8177 0x1ffc25782350456)) (q (w 0xabc15f82bd12c2 0x259c03a80150176 0xd7c1b38379119e 0x208c00c88fb116a) (w 0x1ffc1358960802b 0x545398b8d0eaa 0x1bac39f88fb004a 0x5600c80b3116a))) (q (q (w 0x329c1b883cf1491 0x3fc42381610d32 0x348401181a301fa 0x5443489970132) (w 0x1bac44a890d1292 0x23ec41180250166 0x5648f88b50032 0x2e9431584810ac5)) (q (w 0x1ffc25785691e76 0xabc15f82bd12c2 0x5400c88fb116a 0x6435a88fa802b) (w 0x2cc47d80150f9e 0x151200ac0250032 0x1de40b887c501ae 0xf9c26c40198f82)))) (q (q (q (w 0x180a03ac949112a 0x186c30f837708e2 0xf041df807507ee 0x16e401e8949112a) (w 0xfd447d40758bbe 0xeec1de90250177 0xabc113803519ba 0x57c03e82a9055a)) (q (w 0x13143e286df0e6a 0x29d207ec0fb002a 0x2ee448f40ff853a 0x24f433b895b12d2) (w 0x1b5c5198847030e 0x57c0c088690342 0x21a20a1c0fb004a 0x37a43ff891f0642))) (q (q (w 0x520b0c01514c6 0xd2446741718de2 0x7b407d82f506a2 0x40943e788fa830f) (w 0x89c0c383bb077a 0x21a436f807d055a 0x1c940b082af02e2 0x3ec3e086eb1432)) (q (w 0x50c0ce801504b2 0x1a440d74143804a 0xd9c52441718cf2 0x233c0b888fb030f) (w 0x21a452781291046 0xef40ce80e301fa 0x38c66e80250776 0x23ea07ec1430e9a))))) (q (q (q (q (w 0x10740f541718802 0x1a6435289cd0f0a 0x1ffc2678081010a 0x12bc5848b1f1ae6) (w 0x252448688950926 0x1ffc190807a83fb 0x25840fe862b05c6 0x10b42f985f50bf2)) (q (w 0x9400a891f1c9e 0x38c067895b01f6 0x3f411d81430e9a 0x286433c893d12d2) (w 0x1a2c3c987c10eb6 0x24ba03dc677033a 0x1b7c434812b066e 0x19e40ce807b00fa))) (q (q (w 0x1d3433b80fb004a 0x117448f407b8286 0x256c0d7815f030a 0x3e2c23f40fd805e) (w 0xf9400a87ff1a5a 0x1f0450c878a8287 0x19dc07e886901f6 0xa40178143004a)) (q (w 0xa60ce807b0016 0x367c1578a050f9d 0x2cc03d8025002a 0xa64b4802911f6) (w 0x5400580350e79 0x5fc034874c80f7 0x121436f88691dea 0x9400a823b0bd2)))) (q (q (q (w 0xabc2e38d2c81fb 0x127404f80fd0552 0x3ec01280151cc2 0xa4473897f0f26) (w 0x3f648f89690bea 0x86c0a1c3cd108d 0x27240f688cf068e 0xabc2db8e391bae)) (q (w 0x259c00a8ac31642 0x256c2c3897f14de 0x3f444c893c830b 0x1bac39280fb030a) (w 0x25a403d891f12b6 0x86a07ec02911ce 0x7b41a3835f1746 0x23ec4e485af119e))) (q (q (w 0x20ec15785b71c72 0x259c00a8ac31642 0x211a0c2c95b0b0e 0x398477a88690f46) (w 0x3f43a680e3030a 0x3ec012801500f6 0x28644b4897f14de 0x239c37587250f82)) (q (w 0x100c47d407b8052 0x3f61a3835f06d2 0xc9a0c2c36f068d 0x12d439d41fd8a3a) (w 0x26f4497893d1542 0x57c0fe882313a6 0x327c6478b15035e 0x21a430e85c10b7e)))))) (q (q (q (q (q (w 0xc8424e8d1f0626 0x243444a8d2d1c7a 0x28644b48025002a 0x23ec00788cf0f82) (w 0x7b45bf834683fb 0x3c46781fd0556 0x3ec01285c711f6 0x1c944b4897f14de)) (q (w 0x5401488e70dd6 0x3f607d80fc83fb 0x23ec41183791151 0x3f4467800f0232) (w 0xaac12e81ed0e9a 0x7f41578d9f0552 0x131439a8969004a 0xa447386eb0e4a))) (q (q (w 0x1bec37a40fd802a 0x18fc0fd8d850976 0x108c1a38b3d09f6 0x146c1bd8ae90836) (w 0x95424688cf06de 0x33c0948823125e 0x293c09587ff1cc2 0x21a405280a71566)) (q (w 0x247c07e807d0dbe 0x1edc3b6872500f6 0x1f0437587590d86 0x22544b4897f098a) (w 0x9400a828b1292 0x1a4c03dc96701f6 0x318446740fd92ce 0x2924157835f06d2)))) (q (q (q (w 0xf140ce80150b8e 0x223a0fdc8e712d2 0x247c18b82fd011e 0x43c08482910686) (w 0x243444a87c50346 0x7f63758725132e 0x43c52081751279 0x7b41a383430cf2)) (q (w 0xe7c00a890d0556 0x5d4188421b86be 0x8961cf890d1482 0x43c1128ef70685) (w 0x225410d807d0dbe 0x542ca828b1292 0xabc375872506be 0x1d5413881fd08e6))) (q (q (w 0x2cc1cf88cf1492 0x2ea0fec35f11f6 0xed205dc2af05c2 0x674427421b8a36) (w 0x9e401841438286 0x100457b83e303ca 0x52112c00f002a 0x1f0c49740bb8176)) (q (w 0x9660f284f4844f 0x25a2138caf71a5d 0x50c47342958286 0x50e00a823b04b6) (w 0x239a12dc3251429 0xba601286771152 0x172454542eb86d2 0xba6174896885fb))))) (q (q (q (q (w 0x264c11d829511cd 0x2f4214ac0150552 0xc062848c0d09be 0xde44678b911045) (w 0xc461af801506d2 0xc444b385251e8d 0x2cc47d875506be 0x24bc012801505c2)) (q (w 0x171c47d4317855e 0x37b218ec2af004a 0x407843378962 0x2fbc36386cd0b82) (w 0x225473087ab098a 0x233c1b78949121a 0x14944118967001e 0x119c58885130a4e))) (q (q (w 0xf9416f8d2d066e 0xc5c4b0892f002a 0x5b41e68d8f063a 0x19d449e88471542) (w 0x6473819d12d2 0x171c47d82df1cc1 0x239c000895b0f96 0x25841578025002a)) (q (w 0x247a000c969062e 0x34b44ad80f192fa 0xabc00a83e50cee 0x88a18ec96912c2) (w 0xf441e983110932 0x1d543e585f50f42 0x22544ad84c50f9e 0x247c33b8595004a)))) (q (q (q (w 0x6744b48961055e 0xc5c000831d11f6 0x2f444974001925e 0x1cfc17588fa8447) (w 0x236c69787cd15ee 0x17c446785f30c0e 0x331c03382091666 0x15ec0a18295054e)) (q (w 0x239c33d816d079a 0x211c284850d0052 0x308420b896709be 0xe8419f8c45127a) (w 0x24bc00a8223094e 0x21a2111c9690002 0x1d3407d825f0256 0x1f042308b031432))) (q (q (w 0x19dc33a8c210962 0x544ba847b0e12 0x674000892f004a 0x9d447d42958446) (w 0x50c15381fb0412 0x14944b3884702da 0x54012857b0a4e 0xa544b48001125e)) (q (w 0x19d449e867711ce 0x211c1ea8170852b 0x1ee450b8abd077a 0x42a7829512b6) (w 0x88c4b0819d12d2 0x36241cc41718aee 0x100457b840304ea 0x400a8295801e)))))))) (q (q (q (q (q (w 0x24bc0b885270a4a 0x20ec44c891e8003 0x6744b4802512b6 0x5c4292822312c2) (w 0x19dc00088fb125e 0x23ec0fd8679127a 0x5c429289670002 0x7ea000c025125e)) (q (w 0x327a0b8c967004a 0x326c342831b096a 0x2fbc1e687db0e76 0x39844238aa102be) (w 0x31bc4348e37035a 0x13144f48a171432 0x233c03d87b90f82 0x25a40b888fb001e))) (q (q (w 0x243444a89670d26 0x24f44738025002a 0x1ee28980010cea 0x2cfc0bd8aa10a85) (w 0x106c25a84b715de 0x41c26084fb0846 0x1da449e8949112a 0x6743dc8a330f56)) (q (w 0x23ec1e2865e82e3 0x1cd40b888cf001e 0x25a40008025098a 0x14d4411891f033a) (w 0x119c473851300f6 0x292203dcb110cea 0x105c275866906be 0xf142bb857b189e)))) (q (q (q (w 0x25a456b88e7004a 0x19c3a24171833a 0x94c54082a700cf 0x27e41c78d2f05a6) (w 0x15dc2bd8c4315c2 0x2b5c0b888fb1d76 0x258403d80150cea 0x3ec31c886882e3)) (q (w 0x7b40b68f631b8a 0xa9c4238d7f1b1e 0x2fc697839904a6 0x14ec00788cf004a) (w 0x2bdc1af857b0aee 0x17bc3c6417b802a 0x12c2111c2291aae 0x5ec15082df1682))) (q (q (w 0x88c4b0807b11ce 0x5ee0b8857b002a 0xb7c111cd8f0961 0x5ec08e81430552) (w 0x258403d88e7002a 0x4762bd853b12d2 0x3f643480fd0359 0xc1c0bdc32b1afd)) (q (w 0x14ec00a857b023a 0x8a66c7900e823b 0x2d4c29d8015060e 0x2bdc16f82288543) (w 0x540a18d571a5e 0xa841cd853b12d2 0x2d4c0b8800109e6 0x3c4b0807b023a))))) (q (q (q (q (w 0x57c0bb80fc80f7 0x5c44b088e700f6 0x7ec47d407b8e5e 0x5c44b3802500f6) (w 0x19dc1ef407b8cee 0x47633b83e281fb 0x18a4315867500cd 0x181c55582a700cf)) (q (w 0xb8457b811d04a6 0x3f603d801501fa 0x2acc07d8a2f1541 0x285c56783470d0e) (w 0x1cd439b86d50e36 0x17cc302852f07e6 0x82403e88cf00ce 0x9415382a903da))) (q (q (w 0x25a41e6819d0002 0x100447d884711ce 0x5407e807b0cee 0x19c3b7814280cf) (w 0x211c33b88e712d2 0x23ec2e3896880cf 0x5403382af05c2 0x19dc473807b004a)) (q (w 0x2cc012818680cf 0xc3a03dc8cf07ca 0x2c9c78289610c7a 0x22a41af836912ce) (w 0x1ec41184c50e6a 0x19c4ad8025119e 0x1ee1e283e50166 0x1ec1048d971aa1)))) (q (q (q (w 0x161c00084f3002a 0x16b411a407b80ce 0x1ec4b440fd8b92 0x82445c82a680f7) (w 0xda42158972823b 0x944678acf0222 0x1c944cb81970002 0x50e1f280b30dd6)) (q (w 0x5407e8967023a 0x19c2c3800109e6 0x272473b8b7881fb 0x3dc795411d8412) (w 0x205c3a683671046 0x93c0f6820b1a5e 0x58415482ab1b72 0x50c088807d12ce))) (q (w 0x47446781fd159e 0x3f44b086eb132e 0x65c03d88e70052 0x540128949112a) (w 0x2cc03385870002 0x7b87ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16242237526),(1,2170470394864720200476963125854239),(2,8929305122037949988920),(3,9150449851754554531870),(4,14794586003383372562438),(7,1581239),(9,98967590600843),(10,1982638),(11,788217355763310608),(12,4722776351119813894163),(13,136902151053465),(16,827042477460455760500823244872),(17,589390329183402365469699661432475378507790),(18,1982497),(20,16241877143),(21,133605495619799),(22,8486331036855090684078),(24,8486322025807343861928),(27,73148535500378294694830239),(28,109413756493959),(29,673463562802440916150704545799),(30,16242270266),(35,52174227236468352044627619082100097064),(37,64080743203950447832670353),(41,14362001441),(46,13490135185),(47,105558351257659),(51,16242270439),(53,111611101716619),(56,16712081537),(57,1801505829498290228),(58,34349392249994391784801570068634291997375765913632),(59,6494033124102673408139),(61,1089998115228360735),(70,2219279538096384769483252632565241283831209154189065445394),(73,16175038609),(77,1582191371073917348503010435743750),(81,1040428282691068039),(87,86871620321313),(89,1572993),(92,9187573055923462799541),(93,96722994878766834965250080),(94,104580717454778903634608220),(95,114910240563337),(104,136902151209131),(110,8154433764214355206280),(111,7969934784534295027859),(112,4722776342873476685838),(114,9187347845152077373612),(116,38689795655747387625971726),(118,134704335896755),(119,20771641885506027784754795814830170146),(120,8928787143758432305169),(124,7969948287086235893896),(127,72846414752939236207714471),(130,83572547919905),(138,118477903405421912725274630),(141,940945658153299779342303985744),(145,3506368),(150,64986515114354248252702858),(154,1121529914053157037),(155,711647914283884559),(159,7969804172997873025160),(160,16712081627),(161,8929264563253024399391),(164,1675407238955245620),(171,972877035583225992),(172,4722848400468722704410),(173,981886983951605787),(179,4612095886679368613917),(183,9135121246392914320891094153031535434934031302662),(185,16616952421097869300463539164922773535),(188,963870386419859479),(189,1080983771833573520),(190,102815008735379),(194,11437526291493953937430),(196,87421443227783),(197,96768768565387),(198,869296994879168658),(200,1089956332109381766),(202,32071195419344213765582636496432873494),(204,614088988508747883508341940279),(206,1982593),(207,8597218666330316988586),(208,1288047087694594070),(209,1288047087694594062),(210,1288047087694561294),(211,10551893420373029634070),(212,85222285762590),(217,132498466873425),(222,86441406191734919298015257),(223,73450287294869245020872732),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,1427393350507997788962507854914683611738660898),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(245,23757373539),(252,10846928735012546469894),(257,1080962878159519873),(258,1053925882802479137),(259,6899911046515867697290),(263,819750800968704134),(264,86445059002893715792052256),(265,1035927981128999046),(267,106114617516185),(268,199027308986435),(269,12618117929805699014681),(270,1035947767908229147),(272,119857371111451),(273,1080983771363770512),(274,1089997566614388912),(275,827017094150409114036457832527),(276,9150666044331636490384),(277,126455515504777),(284,128103306305670),(287,16175030425),(293,247605539200129040543652315146),(294,10994736874783114616842),(298,12322933991431280402446),(299,1053944575707963435),(300,8634125667475641458857),(301,8523229028602338467990),(303,10552519497137359413270),(304,1053944579064430763),(305,131953811882113),(306,1053944578930204810),(309,16174424113),(310,4828285576670959520581101605675689089773576218),(311,1414190210337841178),(312,1089977224508309672),(313,1116998272919207993),(314,9150454357554816745624),(318,9150422813657874776121),(320,1121528813870252205),(323,9187573055923462529205),(324,32070221794348320157681831456136151054),(326,576519582752784426),(328,3288653839),(330,1116998822272557208),(333,747788327911460538984306098190),(346,133053255974936),(348,16107184156),(349,8855148782952561377310),(356,3691708065215589379378009461702673),(360,2271877479334687806636249575604240),(366,1121528812326477993),(372,1441284937436635192),(373,96722994851716649428983863),(381,1378131176279400466),(382,9187564044875917033643),(383,9187573047676252905653),(384,8929309619046883975366),(386,136904768413849),(387,106115221545105),(389,1094498969097773234),(390,27808651518889292021841934),(391,563013732679901244),(396,4722776346173823598621),(399,2434178864563237361124119297794082),(400,10551893412126692392977),(401,12618036865013211848726),(403,4722911482202137485337),(404,15705358563),(405,131955691233424),(415,132505983983792),(416,72846414644858892733243558),(421,91277847339953085911261201),(425,12323366350190788861966),(427,1040455770481967273),(428,27506088022592307956236302),(445,100949475365900790123339790),(446,264946674384318914057694560270),(449,136905372475561),(450,309519165923762285324668370958),(451,981886983951990811),(452,9187518997881305817257),(459,4722830383870988599310),(461,1116994424628682904),(462,74960485190077466081837190),(464,132505983885488),(467,6368924221690545855929420603539496),(470,136904030511321),(471,100953275899579284265820174),(472,968376736571383955),(475,37783101309053563839307835),(476,936852637952909448),(492,1630431714076123171),(495,12886450362),(496,133042987573275),(503,1085463729074856075),(509,8486466127797655748697),(510,1121514516997619865),(519,104576031409769848825667615),(527,145657470238023674397888280710453490106374),(530,1035949424827359432),(531,972895731106177177),(532,309519165923766794971609792538),(534,4722852930459380867114),(536,105563720712225),(539,11693407058576445147532184591507060052734196973602),(540,127243279833567804797796360),(542,118208171483271),(543,1085468127255666827),(544,10551947470165694996502),(549,1292583126337929242),(550,8892123369431062618246),(551,119855089410075),(558,1089990963772383258),(559,14362787926),(561,10552519497137359413262),(562,119860794843274),(565,1630361895557636173),(570,1035928531287400595),(572,96768432914478),(579,100617193595030),(581,1504246261309063238),(582,1504246261309063182),(583,1504246261309030414),(584,1504245711217672206),(591,8597178146578054185105),(592,981890282486972449),(598,7896026206101245640838),(604,1522263958689046546),(609,837753097937174561),(610,3383424),(611,1360182748199043086),(613,121509457936414),(614,73148498570861897797746822),(618,209530010094337335607088938098977896168170038042476561),(619,11693407059937574635498351071363698453276128509986),(622,124526480426531339891343440),(625,7969952822571901829256),(626,37782879876059936313393181),(627,104580717184511244448808986),(628,136902151200949),(631,16107184206),(636,846820506821127387566534443087),(637,1540279456911474710),(638,1540279456911376406),(640,1035946675981140177),(642,136903694753961),(645,86871284777103),(656,24181431311140196295327758),(667,136902151110809),(671,1558296054712647754),(673,1558296054712582170),(674,1558295504352788506),(675,16644964481),(676,8855491117553042325563),(677,594281947732459194193512095770),(683,122407429003680743806222365),(690,1425454),(691,136902151102633),(692,120410483138705),(693,9187568551772603121808),(694,109412398870107956041179215),(695,25577393810344079191474197003519500690074068238353),(696,136905573474361),(698,14765654105),(702,1053962167894270027),(704,23757406307),(705,9150436343705391923329),(706,131950053294161),(707,16242262243),(708,684613669787197518),(709,8633760840166997958711),(710,104580717454782197068726298),(716,729169),(719,14362820694),(721,13208332681419566997542),(722,118208171499662),(725,111225640025575109828288529),(739,562985691509030944),(741,508942496047685664),(742,1085496168560468137),(743,79169199546393),(744,132505849749708),(746,1121528812863619241),(749,14497161361),(750,74962366951659658565591218),(752,63145347830456800377835441619514777626),(753,316944992623153177490748727310),(757,9150449853955188408377),(767,133605294276823),(768,1932094823784333338),(772,1116991675178483841),(777,63144820487807105766540395606845128760),(784,264946674421302480245042307086),(791,1085495068377850032),(793,36223917336507185890803143574433398824),(794,146091433479693359695507202065),(796,16926990787607296603275286),(801,1675405039931916340),(802,4612194960923368480800),(805,8966135550450710536373),(806,1121515068766822581),(807,136348099911758),(808,8043428983966091452445),(811,8966158076143683952815),(813,114852565058373786924490781),(815,96722588789153246367678496),(832,133606837797079),(836,96718788444595699669467183),(837,3473536),(842,15827788350986566361114),(843,9150666030035837517881),(844,14351864145614343323654),(845,37783101309053563100954672),(846,14499438098204019736582),(847,1080969471201878075),(848,14315123789751604543522),(849,247605539200151558541587791890),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3449143),(854,309519165923712737481087778833),(855,9150670557278186627245),(856,3547451),(857,105561438035999),(858,16240877629),(860,8523224525001234538639),(863,3547409),(864,8560329684531908362414),(866,2319538863759768533220673021689091674599579676),(868,3514649),(871,1121523865396904137),(873,38689426653311919024693273),(874,3383583),(878,869293696008290350),(879,576478346570022926),(881,1121522765885268168),(882,3350817),(883,277331515939561726010775109666),(884,21270183533374755186143374811437858850),(885,3539072),(886,3187043),(888,96217939001483),(889,3186987),(892,614091105900292554434501009580),(894,3285347),(895,262473513392659557448776220682),(896,86869740363801),(897,7626800098751578003513517774667806),(899,8486322008206566809616),(902,3547439),(903,123616834470152191827386402),(904,3186995),(907,14765686929),(908,8681324441756734285428465414176794),(910,14430109849),(911,391227742652575789172872675387),(912,27808651491857247890653213),(914,3547447),(915,3383611),(916,2744635),(917,16107044970),(918,86441553765684210439553055),(920,96768164479022),(921,1085486268055822369),(924,24181431311140196295327761),(925,576511335945879578),(927,3547457),(928,3318087),(929,16617114724944771795730637837180223498),(931,14942313105852063088706),(932,15052993570294320398402),(933,4665484090702787615318333681164310),(935,1080944184179867760),(936,74962293200719305290121384),(937,1121522765482557640),(938,576496490189815840),(939,1932061834408574990),(940,3481935),(941,3514703),(944,80273610948636),(946,783713756404383878),(948,3449175),(950,3514711),(952,455617247535904041732648722458),(953,6125867125761287662362824324538382),(954,96718788228419618752159773),(956,3514715),(957,16107659376),(958,1053922586415644778),(959,11806479192865622130736),(960,10551929453568162258970),(964,3449191),(966,9150666051479267647654),(967,11585537105893345681450),(968,38385170492571267276562905856058064922),(969,3481963),(970,1634850650502807566),(973,1116998272918601785),(974,277331515939597768003812868140),(975,26296350451642499535708185),(977,10551803340134145040406),(978,576491542320398358),(980,576527280542253112),(981,3440768),(984,36272091504896278249619508),(986,122408203798455938494070850),(988,3408000),(989,8966158051953891205255),(990,27112849507),(991,777497073694674787718605955098),(992,3506304),(994,576478346570055702),(996,576493191252230170),(997,563012083009585200),(999,576496490458251296),(1000,94905289007684416478355482),(1001,7674638260566769148044),(1002,38690238400125353480118301),(1003,562985691509047338),(1004,4722780864068108902429),(1005,11585118278274758623261),(1006,12765561280206010277917),(1010,563012083009781840),(1011,594281947732693398967999184927),(1017,132504104665263),(1029,1085484072120484009),(1030,10551785325185745502233),(1046,119859250946183),(1047,1080950782188978209),(1063,576493741612023834),(1064,100949253950924861789691921),(1079,24181431311148993462222862),(1082,7121294494496553648182),(1084,837749804301860922),(1086,864771402066083904),(1087,96718677800160054364004384),(1088,4868347791147605219670446240555022),(1089,247606446115877198397983440914),(1091,981864992377716826),(1093,576529479565672540),(1097,1085496168627544240),(1099,105563720646689),(1101,10552519427318371049486),(1103,10551929455767118389273),(1105,576493741612089370),(1107,14020520860263969022012),(1108,11806479192865622130720),(1109,4237577169922119083631047376055497164277121058),(1110,21269818311336585866521929815190355985),(1111,10551803352778528759833),(1112,13577366650333038239821),(1113,3408064),(1115,128649974751323),(1121,5387070839943407607825),(1153,9187573055373639868629),(1161,563013732679901276),(1170,7627097172625338603273428251639856),(1171,16711909521),(1172,1072111691360831840131811246127),(1173,1441187618913386528),(1176,10268844125),(1206,1094495120404390089),(1207,864786795631353905),(1208,11584825526706189361181),(1209,544971292731113504),(1210,14832836817),(1211,309512515282083774287235506198),(1212,11437373169657520209951),(1213,3449209),(1214,4612194984014454849553),(1215,28455182449),(1216,3383599),(1217,10671472667),(1218,111225898279994890541080593),(1219,563012083009732650),(1220,3481959),(1221,118208171556999),(1222,100615380738099),(1223,4722848401019082522671),(1224,174245343079359018887799839951105105870879),(1226,4722875446807444709393),(1227,3547423),(1228,11142297321521979711530),(1229,309519165923712734181814820878),(1230,14508844018487257410486286),(1231,576487143736950822),(1232,96722109214379864981454904),(1233,544997684231733304),(1234,10551947470165694996494),(1235,11142315338119512449038),(1236,30225137972940911122120722),(1238,11437526296992653131814),(1239,6490985157319089344654892337651744),(1240,96718788228419618752167965),(1241,136355885252793),(1243,14020088512500382261301),(1244,13577348635934796931113),(1245,109962371203209),(1247,188022327369750),(1248,132504104607790),(1249,37782289463144991374442527),(1250,4464621008333423632416),(1251,1121528814205984944),(1254,14315123807345938333762),(1255,1121502420356202632),(1256,13392746057516965945366),(1257,118208171548814),(1258,716157013415608374),(1259,2744448),(1260,5030634339232965133009376467329192),(1261,8855301933380122583070),(1262,16175005897),(1263,132505177915408),(1264,136354072633434),(1265,12322780866295170981919),(1266,3383643),(1267,1072111691360620170398830813226),(1268,3416379),(1269,2580767),(1270,1058442131310518414),(1271,80273610948732),(1272,103916332548273),(1273,106115355836596),(1274,136349106577424),(1275,8855410051111288225936),(1277,65893541556477996263014432),(1278,3481903),(1279,316932297315487604913977212942),(1280,136905573802137),(1281,576527279736946744),(1283,792726998207307791),(1284,10551803340134145040398),(1285,819735405792378934),(1286,12618662943976900452374),(1287,4722875425365692776465),(1288,136187913165410317496314175505),(1289,4722776342873476685846),(1290,1040432131183337622),(1291,3416445),(1292,3514655),(1293,1121530462063755417),(1294,136903761993873),(1295,454635022720153215127120197213664087130129),(1296,87421510426771),(1297,102815008759955),(1299,1085473625686343855),(1300,8966176092743229816966),(1301,1116992767508553756),(1302,963857191877664907),(1304,3383631),(1305,3416411),(1306,136350046101534),(1307,411078048925822023393198867443441444667426),(1308,72541969292404120854429728),(1309,8782736489774992637541603795533838),(1310,42885315829791),(1311,8892199941622327533721),(1312,19949416080169151672434694),(1313,1085494517078286505),(1315,131951596937240),(1316,576496490458316832),(1317,1080950779504091151),(1318,72846377854976078946623658),(1320,1044962120432017583),(1321,10670530575),(1322,1040432130981970062),(1323,12482781245),(1324,1035930175722233917),(1325,133053389742141),(1326,12550651934),(1327,12885770304),(1328,13208413754460270542886),(1329,842269899086766219),(1331,972895731307430035),(1332,1085466478256726191),(1333,1035930179480633371),(1334,132505715417264),(1335,3481969),(1336,131957301846188),(1337,96718788228417968880746513),(1338,1085496168627437740),(1339,8892384587557446713513),(1340,103916332589228),(1341,547222695745580433061920735368),(1342,14497251473),(1343,1085496168627699916),(1344,106114617548942),(1345,576477796478664718),(1346,16624574905800796888285198),(1350,11142315338119445266446),(1351,120411020009617),(1352,11693206324639258850398830625206598190873434079250),(1353,828762947891413043),(1354,8633913992245169733770),(1355,869297544232296601),(1356,38689574294820702671994959),(1357,8892380088356604084399),(1358,123314603015258981840576578),(1359,1085473625552126121),(1361,108202661326189092844003375),(1362,101716906614955),(1363,136351925149754),(1364,120407194738827),(1366,96218677321870),(1367,3416427),(1369,1089967327762595983),(1370,292766414593564689),(1371,1058442130840871051),(1372,1080943079768596527),(1373,1396207697464320022),(1374,14020088508102268911676),(1375,12885639232),(1376,4722830402015615115286),(1377,13577366650333239574576),(1378,465522895143708307142464802077541291606022),(1379,38690238395621754725376079),(1380,1116998268757483551),(1381,864759852227338299),(1382,14765711573),(1383,10552627581337849225230),(1384,127006881923177),(1385,8855419042361449373723),(1386,14564384972),(1387,16711885004),(1388,1116998273120706712),(1389,7084387452663326171179),(1390,130307833176253),(1391,12349448321),(1392,9187568541327712329912),(1393,14832853192),(1394,14765621401),(1395,100616455315603),(1397,9187577558973267247304),(1399,2028466290842674116885172300431366),(1400,11142342363015744405542),(1401,28723617905),(1403,12953493680),(1404,515043509754858294182025461899),(1405,9150296712868308394014),(1406,2028404386284037923462673126735878),(1407,1117012563012837403),(1408,14497259731),(1410,6641625099887354978334),(1411,9150454358654328406168),(1412,16174973137),(1413,87421510361227),(1414,8154433775209471484040),(1415,4340886313113935610648314830774302),(1416,1769677),(1417,136353804820632),(1418,10671513742),(1419,8929206035155674251350),(1420,16309264599),(1421,1802441),(1422,111225787599529898595065903),(1423,12322906976431257542670),(1424,13577366650333239771216),(1425,1053921484755705887),(1426,1053885197717987371),(1427,1121528813870055577),(1428,32340979549718945017839630),(1429,4722848401019082498074),(1430,8043618185727237677083),(1431,708159736518781066205496344607),(1432,708167595791306962264604205088),(1434,136903963369553),(1435,14765629585),(1436,1080950779504238625),(1437,4722848418613416312911),(1439,2028466291749516060052333485178886),(1441,1292566082363932698),(1442,1769553),(1443,136903627784342),(1444,11806479192865420607517),(1445,130307833176236),(1446,1085497268139204777),(1447,13356005721448725102666),(1448,136355549880488),(1449,14564294809),(1450,9150296712869919252510),(1451,1085496168627806416),(1452,65891770394299300967833616),(1453,316950432936816305724792897583),(1454,91277847448039477437923375),(1455,1085494518957400233),(1456,106115221495953),(1457,1085463728135282833),(1458,58035265461062774004326464),(1459,2596396037224760788993072257359898),(1460,1040428282691182727),(1461,16711606425),(1462,16241844288),(1463,12765556771658043711519),(1464,576522881690370096),(1465,2596396037224945202379067945639953),(1467,4464621029226359300121),(1469,109413688991801),(1470,9187564044875917402320),(1472,1035946675981140168),(1473,1522267807113961490),(1474,136903963369680),(1475,118761685434513),(1476,114359478132877),(1477,13208413754460270772294),(1478,4722875425365424463904),(1479,1044962122311319752),(1481,8633940996796946661425),(1482,9187564043223227007144),(1483,8560329705972183736494),(1484,1802321),(1485,1053921484755820559),(1486,3570137420637857494384500086620182),(1487,1121530461929537689),(1489,106115221553213),(1490,1745104),(1493,1121528814205984976),(1495,10551893412126692425745),(1496,86441553675596823252877329),(1499,109412078436487),(1500,104576695564619044209549341),(1502,9150666051477522112583),(1503,119861331779735),(1504,1121529914053157073),(1506,1121529914053157077),(1507,153824247044126197521193770264095659122703),(1510,127000640020519),(1512,16175038679),(1522,2028466291749552967052931537059858),(1525,11437697476109758029862),(1526,2535581007851665260734022372622370),(1527,124526480408516941180502096),(1528,8855306451275415355536),(1530,132504104689837),(1533,136903694680217),(1536,132505715474608),(1539,203543699298603833271004403441911579062160335296380934),(1541,114852675792886373922201692),(1546,8634040080387332194393),(1547,103375480398456633684475911),(1551,16175038676),(1553,96718677800186443045756969),(1555,132506856513737),(1556,133605495570636),(1559,1080969473349263407),(1560,297140974198442139580014854178),(1563,65288783417697960520188038),(1564,8560329705972183711912),(1567,136905574121529),(1574,11806479192865622065184),(1575,136905439715529),(1584,1040432681274704047),(1585,819750800968704143),(1591,86441553801713007995387935),(1592,851282596369686674),(1594,132505111371949),(1598,13355924648406880313355),(1601,100067437764751),(1602,1121530463137489065),(1605,100615985504398),(1607,2535600817311215543840439949131810),(1609,55011807029187214829690909),(1610,1116992773347090489),(1612,869290946491195534),(1613,114852675792881974466011165),(1614,30226207906616834150203432),(1615,2535600816102142132265419658395682),(1617,11806479223652350337056),(1618,114859759342597481028821024),(1619,117269494144196338226946082),(1621,819754099772031030),(1622,12214681654),(1625,12214550582),(1627,30226207893104935756464168),(1631,6899902026121131114550),(1632,106114684625049),(1634,1049465169229701254),(1636,7121294495598012334134),(1638,94905289007702009469853725),(1639,869296444452053046),(1643,9150670557827942441133),(1644,1950085030084952078),(1647,8633913992245169840270),(1651,1040432681274695830),(1653,788210208669253766),(1660,8855274904080005603375),(1661,1062978720112394410),(1666,96718677547955175890878481),(1668,963870386017198219),(1671,1121528813870399654),(1672,11585118260682304167978),(1673,10671538191),(1674,87421241958547),(1675,101167351980179),(1677,86871082655759),(1679,111225898279992691517685777),(1681,102265185222683),(1682,1080966175754420251),(1686,1089968428347293712),(1687,133052987965608),(1690,810744701695393960),(1692,96217938968711),(1693,96217938993287),(1696,864790096045736000),(1699,601696894284332867983982583872),(1700,72844901917268156863602854),(1701,8043645166094993940544),(1702,815247750492995727),(1703,133603548201018),(1704,1040455773099180166),(1705,1094503917571063974),(1707,101716571013289),(1708,70729023469513376347185294),(1712,968374535870103697),(1715,136904768495797),(1717,106114684657835),(1719,69520060742900351029821599),(1721,12322906976431257542726),(1727,14631502036),(1728,2028466291749516073565333873770506),(1729,6715263404610951700495),(1730,2028466291749516073564784185065478),(1732,851283146326794409),(1733,1704025),(1734,14832845001),(1735,1786057),(1736,136902151110825),(1739,1040455770549117063),(1742,14228791441),(1745,6789226075725338370219),(1746,1053944579802652841),(1747,13577348635934797389872),(1748,132505916866772),(1749,1878060425422848042),(1750,12765628834750780792858),(1756,1121523315976298665),(1760,9150422813659485626426),(1761,9150548930945954291766),(1765,74962293182682366792278184),(1768,16711614617),(1769,986380138286637190),(1771,96768768655499),(1773,15771877406),(1776,16174882969),(1779,136902151209113),(1781,7121262966551994310710),(1782,14430109900),(1784,121510733488343),(1786,716156463526002742),(1787,87421443252359),(1788,74960522106096258035064984),(1789,128106460790951),(1790,8744810635517526139046),(1791,10603937822),(1794,16711811276),(1795,13208337187767973437478),(1799,126452159406151),(1803,133603548414016),(1805,4929100957977402469016370397888576),(1807,1040432130981437511),(1809,1117019159747502185),(1812,100615985512601),(1814,981886981737521210),(1816,6789226074074862731402),(1817,6752296548333794738314),(1818,13960290441),(1819,96217938968721),(1820,1117025763930808425),(1821,9150639029324163661929),(1825,124526443478996696596742192),(1827,1085473625216540847),(1831,13355924648408021327914),(1839,98967590600871),(1840,133050571563089),(1844,7859263338288086687922),(1848,12322888959833724805134),(1854,136903225057464),(1859,1040432681274720431),(1862,133601266843678),(1863,10604068894),(1866,118760209195161),(1867,9187577554575019221164),(1869,1053941280395296874),(1870,98967590625448),(1871,1035927975088218151),(1875,963853886832238615),(1876,86867525984283),(1878,7896044219949998620695),(1879,963870386016215063),(1881,11437373169657520111647),(1888,13577312602188029632529),(1890,96722699510146236577939504),(1892,109412398870107956040917039),(1893,106115489980561),(1894,6789226074625692450975),(1896,106115489964177),(1897,37783396502000237560561704),(1901,86441406191725022686732313),(1902,13959405657),(1905,136905372541104),(1906,9150404794861318774800),(1908,10847144907794660253719),(1910,63145794043468081231188187460934246448),(1914,96217939001489),(1917,828762946549137542),(1920,864770297587687439),(1921,1121530463808970936),(1922,136905573728409),(1923,132506990280849),(1928,96768768688143),(1931,309517351944682983435171766286),(1933,792729753094307879),(1934,30575955900950688850275705920032079903),(1935,106115490029721),(1937,119852002402331),(1938,130872086713497819736834095),(1943,1121529912375124149),(1946,851277098341736590),(1948,16712081628),(1949,14765203601),(1950,13872496542763753201720),(1952,1693423836756484184),(1956,16174940336),(1957,16174678161),(1962,9150639005139001606187),(1967,128648967970844),(1968,108202698242195238399959087),(1969,995412625906122888),(1972,98967590600732),(1975,594245071879327059109264850984),(1977,132506721984685),(1978,98967926169768),(1981,94909827478771122207391791),(1984,8855491099955487432747),(1985,1080963428250927248),(1986,837756396002205711),(1989,106115422855313),(1995,136902151053457),(1998,981863889644150799),(2003,133603548545088),(2005,16241877098),(2007,981886981669904411),(2009,1022435325195247754),(2014,14564253847),(2026,1040455771018895529),(2028,8966158051954092548265),(2031,100615985438855),(2034,120408805466259),(2042,130304208887976),(2043,91278068826982759924899854),(2047,16175038617),(2054,1117010369292337304),(2055,9150666042131673710736),(2057,9150548933144977547322),(2062,911198831244116028097733468208),(2065,132505984000209),(2070,13960315033),(2071,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc00a818b0321 0x1ec43482a30362 0xad207bc0150416 0xd7c1b480fd86ce) (w 0x208c5118a5a823b 0x1c941a38a49020e 0x3dc1548ab30dd6 0x400a802503da)) (q (w 0x21a408e83e50166 0x2a46a840f780f6 0x13cc00a80f70556 0x21a403385870002) (w 0xdc46740f780f6 0x1ec43480f7006f 0x161c00084f3002a 0xa40be407b80ce))) (q (q (w 0x375c559827904ca 0x100403382ab054e 0x3de00a807b11f6 0x6b40af8dd308b9) (w 0x1bac392834701f6 0x7b4105819d123e 0x54201835f01ee 0x3c467806712b6)) (q (w 0x211a07bc07b11f6 0x100c1af863907c2 0x21a4088802503da 0x3c467800101ee) (w 0x23ea0b0c07b11f6 0x23ec6b5807b04e2 0x540b082a700f6 0x1064521896082e3)))) (q (q (q (w 0x146c36f84fd0d26 0x36e466089671046 0x4440338587004a 0x1b643b488cf10d2) (w 0x584155807d159e 0x1ec47d800f002a 0x1ee0b880f70002 0x19c4ad80f112d1)) (q (w 0x25841f28d2d055e 0x3c600a807b05c2 0x13cc00a811d006d 0x23ec03385870002) (w 0xabc012875501e2 0x3c447d80b300f6 0x35445bd8754806f 0xabc00084f3004a))) (q (q (w 0x3c447d80b300f6 0x19c2c382090b6a 0xd7c07e4001802a 0x446787550286) (w 0x2cc47d803710d2 0x9403d82af01e2 0xde35a87ce8003 0x19e01283e50166)) (q (w 0xb844b087cb12d1 0x54157806711f6 0x224a033c49312b6 0x1650180050b6e) (w 0x208c49786d3123d 0x144b385370a4a 0x100400089530a26 0x160ce840306be))))) (q (q (q (q (w 0x25843148a9b0449 0x15dc2a78add157a 0x67426287c7000a 0x5420083bd12d2) (w 0x16033895b0002 0x17ec1b483651861 0x1a143438a49099e 0x153c35a8417194a)) (q (w 0x252444a85771622 0x1cd447d895b004a 0x19e05984c50f8e 0xb3c71c8a1d0ffd) (w 0x124c00087cb1642 0x208c0838a0c80f7 0x2c245e8852d125e 0x144c4ba807b12c2))) (q (q (w 0x23ec4ad800100ce 0x1f043b684c50f42 0x164b480050166 0x15e419f86b50175) (w 0xf9405980250af6 0x259c29a882280cf 0x943aa897306ce 0x19a078c3e50166)) (q (w 0xf9405984c50e6a 0xb846004067800a 0x1400a806711f6 0x3dc5a5857281ef) (w 0x18b4315819f04f6 0x5403388fb05c2 0x19e00283390002 0x23ec7658e610235)))) (q (q (q (w 0x1f1c55e865b077a 0x67442384c50f42 0x256c00a854f12d2 0x142bc806712c2) (w 0x19e5a48846800b 0x174411836712d2 0x131439a8005004a 0x1ffc167803681ef)) (q (w 0x1d4207bc02501ee 0x25cc15780fd93b2 0x29fc2e985d712ce 0x5407b89611612) (w 0x104419c8001004a 0x3f207bc0050826 0xb8453f8ee31016 0x3f620984111612))) (q (q (w 0xdbc08ecd8b1345 0x25844b3800112a6 0x54000833901fa 0x3dc47d902d1046) (w 0x104470280050822 0x313c71c4143800a 0x25840a184930fca 0x400a896901fa)) (q (w 0x23ec002895b0672 0x1cea002c19d01ee 0x122c0d78d8502be 0x3a43ad807d010a) (w 0x24f458b87c10842 0x44a98949112a 0x124c33a84330826 0x12a44b0843b0886)))))) (q (q (q (q (q (w 0x67425587ff123e 0x2c5a07bcb1b0a9e 0x21a4044867501d2 0x104c000895301ee) (w 0x12a44b0843b0886 0x67425587ff123e 0x19dc00240f7800a 0xb8407888fa81fb)) (q (w 0x544ee8a6d055e 0x50e1b789a281e3 0x40b42bd88230a26 0x3c44b08e0512ce) (w 0x44a9841101ee 0x19dc157822481e3 0x42bd84930c3e 0xbac03a40f7800a))) (q (q (w 0x1edc07b88fb1492 0x131428987350f42 0x9434985b91346 0x1d6002800112a6) (w 0x131439a82eb12d1 0x3de00280b311f6 0x8dc5a685ed1aad 0x1abc57b84031a5e)) (q (w 0x5417080050002 0x194c03a896101ee 0x25fc537901c80eb 0xb844b0869312d2) (w 0x23ec1838403055e 0x400a835f06d2 0x67a03ac0750ca6 0xc64157866d0476)))) (q (q (q (w 0x24f442387cf09d6 0x2c4457186b5082e 0x401280150aee 0x208c29a80fd11ce) (w 0x3c419c835f06ce 0x2cc47d807512ce 0x23ec262873505d2 0x34ba07bc0050166)) (q (w 0xb6416985d91ace 0x3c4000801505c2 0x3c607b807512ce 0x100c018825301c9) (w 0x3c46c880150002 0x1d44b380050672 0x2ddc411400581ee 0x254c56b8b5312ce))) (q (q (w 0x233c00788fb0002 0xea203ac513000a 0x296c0b6831904da 0x23ec012894911ce) (w 0x3c05986eb0d62 0x3964238005119e 0x23ec0598025006d 0xde00288cf001e)) (q (w 0x3c62bc833f055e 0x24f455e8fab01c9 0x13142b087c70d6a 0x153c078896100ea) (w 0x3c47d80b30af2 0x3964b48005119e 0xb3c4ad85c70079 0x12943d087ff00f6))))) (q (q (q (q (w 0x944b08075098a 0x233c00788fb0166 0xf60728969000a 0x13141bc873500cd) (w 0x3ce45a989671046 0x3944ba803d0946 0x3c47d80b3004a 0xf64b48005119e)) (q (w 0x143c33c80390999 0x89c4ad40398762 0x29241af86770072 0x15dc81186b5127a) (w 0x44a980250052 0x1f043ad803d11f6 0x14467800f0166 0xc0201cc91f0926))) (q (q (w 0x24bc20c8b81097a 0x8ec5038e71091e 0x2ec10f82c3008e 0x239c1e285c71152) (w 0x12bc48f87ff0072 0x252424984a91612 0x23ec0008953004a 0x131439a803d12d2)) (q (w 0x1f043ad86eb0d62 0x14467800f0166 0x19a000c03d0af6 0x9400a820706be) (w 0x2cc262873512d2 0x14467800f11f6 0xabc00a8a630052 0x258401b82cf0ffe)))) (q (q (q (w 0x233c00788fb0002 0x28244234029800a 0xaa403e80a510d2 0x239c45480470476) (w 0xb1416587ff0052 0x252401b82af059e 0x286447d8025002a 0x131439a896915e6)) (q (w 0x44b086eb0d62 0x14467800f0166 0x386a002c66f0003 0x31841538d97046e) (w 0x2b6200ac209001e 0x3c13281e10232 0xa670f84fc804b 0x23fc4798f171069))) (q (q (w 0xdfc40981bb0ce2 0x2ac6eb82d70026 0xbc47787ed10ae 0x3c6a34037801e) (w 0x29a431b80148073 0x8dc01b8a15064a 0x2db401c800511ee 0x5600788a50412)) (q (w 0x141c58c84f11b51 0xdfc50a8a2d1f7a 0x4c1818331065e 0x2ac21f8dd705ae) (w 0xe400a8a510066 0x3c452820916da 0x31841818a68802b 0x229400a80379d0e))))))) (q (q (q (q (q (q (w 0x21f200ac00f16da 0x22941048dd70f76 0x385a01ec00f16da 0x347c3d08a31163e) (w 0x23e424e80b30b6e 0x28c472140478fda 0x11c528841904aa 0x2db400288f7055e)) (q (w 0x5447c849d114a 0xf400787ed11de 0x8245b680390a16 0x195a00ac00f114a) (w 0xbcc01ecfd5045e 0xaac52a827716da 0x3c4528209002a 0x19e58c8bd0808f))) (q (q (w 0x15fc3388d4b0519 0x2c47780671aa2 0x1411d88f70166 0x82400a8a55008e) (w 0x11e00788a516da 0x11c033c6731529 0x144528209002a 0x23ba00ac00f16da)) (q (w 0x1f403340478112 0x3c1178b6480cf 0x3a1c7ec8e1a80eb 0xaac13b813900ea) (w 0x2db403380110016 0x5403e8a550412 0x1ee0078005114a 0x1db4146848909f9)))) (q (q (q (w 0x23bc6a887c10afe 0x1ec08f88130a36 0x8ec47b80b301f6 0x8245b680670016) (w 0x229400a807d14aa 0x1ee00788f1000a 0x2db450a84871c35 0x229410482ab14aa)) (q (w 0xa1c17940ab801e 0x23f401e800f1a82 0x19c00580ab00f6 0x295413b8b6d000a) (w 0x82400a807d0556 0x215a01ec00f114a 0x121c023c133008e 0x82403e82ab001e))) (q (q (w 0xc0c0238a1480cf 0x9dc01e80671a82 0x5403e8a550556 0x3c45282090fda) (w 0x2744727401596da 0x19c447988ef0862 0x27c46a8a550476 0x4cc7d9867310ae)) (q (w 0x285407d800511ee 0x8243c6857f00ea 0x2db41818e870702 0xb8c16a82db1a82) (w 0xf600a800f114a 0x1f04501876d0051 0x23f401e88f10a36 0xd7c03a83811026))))) (q (q (q (q (w 0xc0c50a8e8701f6 0x2cc16a82db1a82 0x545b6800f114a 0x9633980248053) (w 0x1e5c4cb84310349 0x23e447f85f50bce 0x941c08ff5138e 0x1f411d8c6111ee)) (q (w 0x3ec002803910ae 0x35442bf8a150232 0x2db443e8309025a 0x82415582a71bae) (w 0x229400a80290146 0x19cc6d24015801e 0x2db40148c61002a 0x5600788a5000a))) (q (q (w 0x2012c16d1069 0x19cc00040298056 0xf633880008073 0xf4023c02917a1) (w 0x17d43ea880480cf 0x209c34680671042 0x204401e881908aa 0x207c29288250072)) (q (w 0x29d2033c815000a 0x3c17088931bf2 0x36a425f850080eb 0x1ee0008b190ae6) (w 0x35ca04fc2f51d0d 0x19c42ff40ab93ae 0x2b8a033c00100ce 0xc8205dc02b12da)))) (q (q (q (w 0x2072c089075e 0x354c00040f19206 0x3f6123899081ef 0x1e4c17b82f90119) (w 0x1bac34580fd0e1a 0x10047c18b06811b 0x41c46640fd801e 0x1c44ae41199042)) (q (w 0x4b64ac895f0d1a 0x4b6096868f12bd 0x6bc684802f0159 0x4ea017c00f035a) (w 0xbc416876501c6 0x22c4404139801e 0x209a09dc8cd0ffa 0x1a3c3a588d3020e))) (q (q (w 0x586059800f08be 0x117c0b085850275 0x248a09dc0b3001e 0x3e2c13141618c9e) (w 0x2ec0b8c56b15c2 0x117c2bd8b110aee 0x5f62a380b3001e 0x11ec2a381710165)) (q (w 0x1a3c3fe41718af6 0x1a3c46641879006 0x646059800f11a6 0x6764a3868f1299) (w 0x67e436868f10cd 0xe47c0868f04ad 0x91c0388aa6834b 0x4b601c81a5025a)))))) (q (q (q (q (q (w 0x696469868d11a1 0x6d4417868f104d 0x19a0ddc2b9033e 0x6dc31a41018202) (w 0x7f620080b283f7 0x1f4a076c0ed0a19 0x81e53e8d9d0a6a 0x696059800f0349)) (q (w 0x2105c0710c11 0x2d0c45742258c92 0x372c304422782c6 0x2cc660853715ee) (w 0xe6c53b422f8b2a 0x1c4059800f0732 0x100c1178235865a 0x1a344aa422f8166))) (q (q (w 0x160c2e6824f92ae 0x94e03880b307ba 0x13944f0823f04e9 0x4b400781611092) (w 0x8bc0598253154e 0x9b6038868d12ba 0xeac04587290919 0x2bfc249892308aa)) (q (w 0x182411f8c7513c2 0x2cc0078af704ea 0x1734136895f154e 0x94c03889f5049e) (w 0xef409680b3045e 0x8d66608234845f 0x3c1a129caf70165 0x8bc129820b050a)))) (q (q (q (w 0x82c11a84028417 0x2572105c1fd0166 0x117a117c95f0d1a 0x108411ac0010d02) (w 0x3c29d84550922 0x39c422f42538166 0x3c2bc8bd10926 0x1124313426d8166)) (q (w 0x408c5718b4b0af6 0x22c12989e104da 0x2664385875b02c2 0x69409682af049e) (w 0x82c17789f505ce 0x696038822f0166 0x2b8c4f08aff1b59 0x2e64310424f8a9e))) (q (q (w 0x19c42c38c3884a7 0x94c4f085790c4a 0xa5c3828a33049e 0xbb4145800f0116) (w 0xbbc4fa812d055e 0x2a9c11780b30416 0x69461380710072 0x17a20b0c07102c2)) (q (w 0x3aa427341a58f2a 0x1a3c4ac420b90be 0x2d84101422f92be 0x2cc1ee83db04c6) (w 0x94e347893a849f 0x9b611784550afa 0x67a138c6150b09 0x20b2043c187010e))))) (q (q (q (q (w 0x149429884ad15c6 0xf6c4938f050cd2 0x80c1ff8bf1066a 0x2cc0d7800f04c6) (w 0x1f444f5880c84ef 0x259469288e51042 0x89c47542a1832e 0xae4150868f104e)) (q (w 0x100410183bd07ba 0x2cc57b8d910a6e 0x8bc0c88547025a 0x264277422782c2) (w 0x98c1ff83bd1652 0x58c0fd818705ca 0x584117812d0166 0xffa0fdc227055e))) (q (q (w 0x2cc172824f04c6 0x44429a817c849f 0x28444ce882702fb 0x93c0c38087036e) (w 0x151c09681fb11d6 0xabc0cb81610322 0x5f441042a1844e 0x21c0db8a11133a)) (q (w 0x7ec472824f030e 0x151c09682a10d1e 0xabc0cb81610322 0x21e0b082b9044e) (w 0x2e5c13686710b0d 0x3c157813b10de 0x584096828b0166 0xf7401e813882fb)))) (q (q (q (w 0x124c045817d03fa 0x144c292866309de 0x67c14585770af2 0x151c1ca80b1010e) (w 0x5f60b082630166 0x14942988ae30271 0x5842a3828b0166 0x4e40bd857a8273)) (q (w 0xe54131817d07ba 0x67c05880b30a8e 0x1b3a0bdc161010e 0x5ec0fdcae3088a) (w 0x67c1ee81390af6 0x151c1ca80b1010e 0x5f40b082630166 0x5f40fd854682f7))) (q (q (w 0x15ec11181610af6 0x21c0cf81391622 0x151c1ca817d0162 0x13ba09cc0b302c2) (w 0x149433186c10276 0x4e433981710a26 0x5f40bd8401055e 0xa2c059800f072a)) (q (w 0x4e605881610a8e 0x67c00d83b3005d 0x2b7c1ff83e3010e 0xa2c09c8bf103ce) (w 0x151c29280b30162 0x2fc42a3850502c2 0x2c414581610272 0x359c05941398166)))))))) (q (q (q (q (q (q (q (w 0x36aa09dc1610a8e 0x354438282710afe 0x320c050829710de 0x4ec2ec827700fa) (w 0x14c457184ef04da 0x4b4145800f0a4a 0x21c0cf8927045e 0x61c20182af0a8e)) (q (w 0x80c05982630272 0xffc19a866902c2 0x151c05982630406 0x63c0d7413b82c2) (w 0x59c49d4171962a 0x69430b896511ca 0x9b40b8807d10de 0x124c2558ae309de))) (q (q (w 0xe5414180770fa6 0x2b7c76882e51f16 0x249c117812d0276 0x4e40c382b90166) (w 0x5842a38087033e 0x2cc09c81871f2e 0x23aa043c1610a8e 0x21a096c8e50d1e)) (q (w 0x94c4a04087800a 0x4ee24e85848273 0x3c304839915bd 0xbbc7a541618166) (w 0x5ee1768cc082cf 0x3a9a0bec6470001 0x17b431441018202 0x100c11b8da51aae)))) (q (q (q (w 0x21c2b2854705c2 0x19dc03a41a58166 0x15942a382e11982 0x79e05981a5010e) (w 0x79c11b822d1a91 0x151c05982e1034a 0x5820d2c0870aca 0x15942a382e115ee)) (q (w 0x5860d280b3010e 0xb84304828503f9 0x2cc04385650a8e 0xc2c2bb41e7834a) (w 0x2d4c2858c710002 0x3c1c52684a31612 0x3dcc66b8a8118ea 0x2bdc30481e704f2))) (q (q (w 0x65c0b08a970802 0x151c05982e1001e 0x79e0d280870aca 0x3d8c153811703a5) (w 0x158c226827907de 0x34ec304823f0742 0x2bdc0b08fff1e96 0x6940f38a3503fa)) (q (w 0x21c2b2854705c2 0x2cc29b81618166 0xccc69d8c36834b 0x67c10185351bce) (w 0xb8416c82d305be 0x21c2b28395034a 0x5820d2c1610166 0x2cc1ff83350cd2))))) (q (q (q (q (w 0xb7c09d818683cf 0x2cc043856505c2 0x1afc01d8c068277 0x15643ae8409113a) (w 0x704186848d06b2 0x7ec002826c83f7 0x7ee0ce853b02da 0x6b423b80e70a99)) (q (w 0x4e4571817f0af2 0x13bc067813b03f6 0x61c157807d1a9a 0x4b415c831305be) (w 0x14c456b83ff07b6 0xb4c101826303ce 0x21c2b282e105b2 0xab20bfc1610166))) (q (q (w 0x5fc0d884ad006a 0x80c13181e70a4a 0xb641698a47033e 0x21c2b2800f05c2) (w 0xd60d281610166 0x22720bfc08708f1 0x3d426a8f6f0d1e 0x119c01f804101e6)) (q (w 0x2b5c0a3814509f6 0x7040ce81610a26 0xfe3b689bf0d92 0x15dc2b5832b1851) (w 0x1c8c01f8b110af6 0x6440b081ed068e 0x159405281870572 0x117c01fc2a7010e)))) (q (q (q (w 0x3c1af80fb0256 0x2a405381e104ce 0x1594201826302fe 0xfa020c0b3010e) (w 0x3ac5a3845f020e 0x29c0f08041035a 0x98c133817f0152 0x6440cf840306be)) (q (w 0x21c2b2800f148e 0xd40d281610166 0x58201ac16100e2 0x58c5ce403f80e2) (w 0xf7415c81bb025a 0x14dc1af82630202 0x21c2b284030802 0xd40cb81610166))) (q (q (w 0x2142020c03f0322 0x1b6c27787590276 0x4e4096822f1762 0x433886730cde) (w 0x149429a8eaf148e 0xfc16f8187006a 0x3c02080870aca 0x201ac1610166)) (q (w 0xb4c10180351e5e 0x2cc02082d9007e 0xd60b080870aca 0x100c16c81e71ee9) (w 0x21c2b2827904c6 0x2bf2020c0350166 0x342079c1f103ee 0xd40b080b30082)))))) (q (q (q (q (q (w 0x98a020c16100e2 0xfc0fe840304f2 0x5c201fc0350166 0x1e7c0cf81b11a12) (w 0xef41ed82b9025a 0x3c22f80350476 0x10429a8a470166 0x3a7433880d102c2)) (q (w 0xb8416c82d3053e 0x58405980870aca 0x584292803f006a 0x360a01ac0010082) (w 0xfe00788c11bd6 0x1f3a020c7570f81 0x239447c869f1672 0xac79d4071806a))) (q (q (w 0x2a3a015c527151e 0x229c47b40878a6a 0xf3447c866f1e76 0x23fc26287c7106a) (w 0x2ce01a8431112e 0x23cc2ac871f1f4d 0x23fc1e680b3047e 0x401a88350862)) (q (w 0xa0405c8b948167 0x34629a857a8173 0x6fa059c0b31a9d 0x14d405981b9010e) (w 0x3a32043c8970862 0x24c426287c70cb6 0x20a442b886710da 0x4b601a88970862)))) (q (q (q (w 0x6e40df4087810e 0x4ee51e88ee8273 0x10c454781390165 0xfb45014139912e) (w 0x14640a2c4990c3e 0x1e843e388ab0b7e 0x24c41ea84c50e6a 0x219c42d886b10da)) (q (w 0x218442c884d10ae 0xac02981391052 0xd40438431112e 0x51e2658f3a8273) (w 0x13143d085bf0289 0x19f426b4145806a 0xfa449287a90b82 0x1e843d5897b07d6))) (q (q (w 0x3bb20b0c035098a 0xfc41b9837717da 0x19043d4417f806a 0x1d240bf83ed0e1e) (w 0x5140b088ab0aa2 0x131439a87a10f8e 0x20ac41b883f1072 0x2cc01a81b91672)) (q (w 0x1acc23385690942 0x4b45648b531b3a 0x225c09c85130a5a 0x5fa043c0870862) (w 0x51a096c7490e1e 0x21c21888971bc2 0xb8c36285648273 0x2d4c23384810c56))))) (q (q (q (q (w 0x14c79d87330a9e 0x8fc015884b0942 0x12bc21881390372 0x21e0598897010e) (w 0x10601a80990081 0x248c48a89c311b1 0xc0c58240b38082 0x215209cce8718c2)) (q (w 0x58642b886d0efe 0x1a220bfc54911a9 0xd45b84187806a 0x73c0e58a848323) (w 0x38ec4ac419d839a 0x5dc1e283a8833f 0x15542fe888a834b 0x2f9424641bb806a))) (q (q (w 0x1c1c0458e9e837f 0x2bf44c1815883cf 0x7c6123899f03de 0x1fbc3fd80390fd6) (w 0x22c04880970fee 0x346c133807d055e 0xd40f4803f05ca 0x1f40f888d883f7)) (q (w 0x246c48b89011a36 0xd43f8807f0106 0x99c15781fb0072 0x19bc0f4803f05ca) (w 0x193453e403f8002 0xc0c000407f8a4a 0x7a631d80008107 0xfc20f8c6310001)))) (q (q (q (w 0xd432e41fb806a 0x80e01a865883fb 0x1862111c0350c39 0xd43434227806a) (w 0x8be01a861a845b 0x1a1211bc0350d05 0xc24000424f806a 0x98e01a83f284a7)) (q (w 0x1b7a136c0350c3d 0xd43d24271806a 0xa065e2800084ef 0x1ea2142c0350989) (w 0xd4375429f806a 0xa8e01a87aa8543 0x1f0215ac0350f71 0xd434542b9806a))) (q (q (w 0xb4e01a8b3a8587 0x1f1216bc0350f91 0xd43ec42d9806a 0xba601a8d1e85cf) (w 0x222a0edc03503b5 0xd44ff42eb806a 0xc0601a88a285db 0x263a181c0350bc1)) (q (w 0xd478e4309806a 0xc3601a87ce8617 0x3d02188c035133d 0xd45394317806a) (w 0xc7601a884e8637 0x280a190c0351329 0xd464d432f806a 0xcce2ee80008663))))))) (q (q (q (q (q (q (w 0x284a19bc0350e31 0x192c0004349806a 0xd6601a879086a3 0x1cea1b1c035072d) (w 0xd40114365806a 0xdae01a8a3a8047 0x1dd21b6c0350ee5 0xd45484371806a)) (q (w 0xdfe01a89b086eb 0xa321c0c0351581 0xd4216428d806a 0xe5e01a8a98871f) (w 0x21d0c0351505 0xd43b84287850e 0x4d609a8000875f 0x2074c03501d1))) (q (q (w 0x2c6400042ff85fe 0xece01a8a388763 0x283a18cc0350631 0xd452443b5806a) (w 0xf1e01a8b0e8777 0x5621e7c0351309 0xd46054159806a 0xf6e01a870287a3)) (q (w 0x382193c035064d 0xd45b940e1806a 0xf8601a88ac87bb 0x2caa0cac0350329) (w 0xd45b343e7806a 0xfce01a8b8c87e3 0x10da1fac0350bc5 0xd437443f7806a)))) (q (q (q (w 0x107601a8612881b 0x135a215cbc10001 0xd4144442d806a 0x10d601a8b5a8513) (w 0x6221bc035158d 0xdc0004019806a 0x10ee5148000806f 0x3bb2055c0350155)) (q (w 0x2ec0004443806a 0xd601a808c8177 0x2015c02b0001 0x21c000408d8172) (w 0x609c8000810f 0x239205cc96f098d 0x14a407641398d3e 0xe2c50d83fd024e))) (q (q (w 0x49e0f28a7681db 0xff62ac86950571 0xeaa222c3670775 0x5b42ac83cd0606) (w 0x1de44f488350607 0xa1415c82b50f8e 0x23fc479803911aa 0x4a1d5c03d11ee)) (q (w 0xeaa16ac2db05aa 0xc0c55f43ab800a 0x2ec5664449906a 0x2ab402780c71b3a) (w 0x3bd403080691b1e 0x173c3b080a51552 0x48409580670386 0x230c00b444d8262))))) (q (q (q (q (w 0x19c293850d01d6 0x29405380a90b9e 0x5e22681ad0362 0xb846eb8cc514e9) (w 0xbf2226c00b001e 0x16ba14ecd0f053a 0x188c2d740ff81fe 0xe3c46e445d9bfa)) (q (w 0xe3c460446191b2 0x11c623088e288d3 0x23dc47784e51069 0x11de1c7883888e7) (w 0x21a23fc559116e 0x1f3439f8263035e 0x11cc52b847f045a 0x994034806508e2))) (q (q (w 0x17b401c803d04f6 0x14fa032c5f30476 0x210a242c7dd1ebe 0x27943e3833108ee) (w 0x169c0f484b3090a 0x28fc03a847f1bae 0x11c4032844d05c2 0xf4305823b0be6)) (q (w 0xc9430684151366 0x36947fa832d04ca 0xe42f6827b04c2 0x257c1c7892280cb) (w 0x17b411d85f300ca 0xc74378822080cb 0x250446e883d079a 0x1a4130823b00ca)))) (q (q (q (w 0xf413d85ed04ca 0x20c6d140658072 0x10fc01b8ff50ea2 0x182c01c826104ca) (w 0x1be2041c27b0bda 0x1134479877f055e 0x167a192c8dd1282 0x1ed428980fb0a1e)) (q (w 0x37ec3c281fd068e 0x11740f585b703da 0x15fc192859501fe 0x1edc39287930bce) (w 0xa1415082c30e6a 0x241449a8939118a 0x984132823b0be6 0x9ec30684670c16))) (q (q (w 0x20c01c803d0bda 0x11a4465406580ca 0x16dc2ba81fc81ff 0x9ec306847d1696) (w 0x23ba192c7b70bda 0x3b141c789230efe 0xabc170845d88e2 0x17cc39a832514ea)) (q (w 0xe4130803d0476 0x19413d85ed0c16 0xe3c47b4065850a 0xe3c3c743258f36) (w 0x22dc242446988c2 0x7a4259846911c6 0x3fd42d38e47066a 0x375c53a8259198a)))))) (q (q (q (q (q (w 0x182c130823b0be6 0x9ec2f682650016 0x1de415086b1077a 0xb8401c803d0572) (w 0x3fc1b48325144e 0x182c130823b0be6 0x20c01c85ed04f6 0x23ca07fc06506be)) (q (w 0x3fc46283690fe6 0xf4032835f0106 0x9ec305803904c2 0xe3c49f40658bda) (w 0x17cc032892112ba 0x19601e85ed0476 0x20e143832905fd 0x117407fc2850e69))) (q (q (w 0x3c0c74b82af06be 0x89414e85c905fa 0x11f413082dd1fea 0x9ec30580650c1a) (w 0x8ec2f68039007a 0x30fc22e42878be6 0x37f439f82af0c46 0xa1c22682130542)) (q (w 0x994005823b0be6 0xb747fa8083044a 0x183423e803904c2 0xf413d860b00ca) (w 0x30fc0fd42878bda 0x37f41e282af0c46 0xa74226821311e6 0x1cfc3c985e70afe)))) (q (q (q (w 0x250446e82a10586 0x89404182871272 0x11f403282dd1fea 0x984306860b0016) (w 0x17cc01c803d04ca 0x19613d85ed0476 0xaaa109c23304b1 0x80610082db014a)) (q (w 0x46c01e85591189 0x1e843e380051196 0x307c24988cd050a 0x20c420a88d30af2) (w 0x5b4002854a844b 0x327c11642339176 0xa1419786410f8e 0xef44628559053e))) (q (q (w 0x9d4200835f0cf2 0x234c45f88730806 0x144c04988cd099e 0x249c2bb871711a2) (w 0x103212cc8311e76 0x9641578deb0626 0x133c466849311a2 0x1c5c0498579124e)) (q (w 0x96646988bf10e6 0x1fa40e08ae5101d 0x896112883104b2 0x96629b80c3139d) (w 0xb940618ccf02b9 0x190406d82fa8187 0x93c0b683010fba 0x100c20083bd10ea))))) (q (q (q (q (w 0x1de412c88d10186 0x13b414282b90f8e 0x153c8168b53082e 0x234c81788c500ba) (w 0x4f40e486e10e22 0x30e1f281970162 0x33620181530199 0x93c31f8a9d0819)) (q (w 0x23341898f1f077a 0x33415782ef1bd6 0x14d414288d10f8e 0x30c23d84831622) (w 0x4f40e486e51182 0x234c45f8873118e 0x20c4112854f07ca 0x2282058c0b1032e))) (q (q (w 0xbbc16f80390466 0x8942b088c50a9e 0x364410340c39062 0x120c0148b130186) (w 0x2c411284150ac2 0x33621d8aea8187 0x282c066812b170d 0x2940508c631196)) (q (w 0x23140b681710852 0x230446688bb00ee 0x33246558ae309d6 0x36442558d9d095e) (w 0x153c4698e0515ae 0x2bdc06180b1044a 0x1de4188401077a 0x1f1c2df8c8f0459)))) (q (q (q (w 0x370c1428bef053e 0x124c25788cd0176 0x22fc4398563174a 0x30c112854f11a6) (w 0x234420083bd06be 0x2bdc03b8399042a 0x12a066c4030162 0x334571855f0956)) (q (w 0x2bdc03b839b0732 0x30c05882250806 0x2e94249840c8097 0x22fc4398563099e) (w 0xabc061822511a6 0x37ac18982ef119a 0x1de01e88d10096 0x12b4571800b02e1))) (q (q (w 0x1fc27484ab0182 0x12c6f580771c0a 0x12e11280b10186 0x111c02680bf0311) (w 0x14d41ca857b01ba 0xff4656401b8036 0x234c0af88c1009b 0x6c46fa8183118a)) (q (w 0x12c3f481c1101e 0x13f203bc831035e 0x230407d84fb1b02 0x2c02880a70eca) (w 0x32b2005c873118e 0x1efa03fc54f1b5a 0x1fc46040b1800a 0x2c6fa81ad02be))))))))) (q (q (q (q (q (q (q (q (w 0x117c15c876d0ef2 0x15842898527118a 0x203c816857b08ce 0x89402587e90382) (w 0x1e72005c0771062 0xb9c247846d0836 0x1de435883310606 0xa8445d87c70eb6)) (q (w 0x18445fa82850572 0x35fc26788c10656 0x153c46988bf0a76 0x333c133849300fa) (w 0x1dc74a80bf01ba 0x203c22f800b12ea 0x89402587e90382 0x275203fccb31062))) (q (q (w 0x1fc2798121027e 0x3a5405f80dd071a 0x203c03b800b12ea 0x89402587e90382) (w 0x594026400b9062 0x25d454788c1118a 0x203c0db87e911a6 0x8942bd804b836a)) (q (w 0x13600588531062 0x332203bc0b111a5 0xc1c450807716c2 0xa84358816507fe) (w 0x8940258569118a 0x6d440781b70fd2 0x12e418800b10a6 0x5440a98deb14f5)))) (q (q (q (w 0x120c025838d029e 0x203c3f4804d16a6 0x2c42981b5036e 0x7ea005c831044a) (w 0xa1453d8735055e 0x53c0a881531712 0x12e1af8f3b12ea 0x153c157869b1959)) (q (w 0x12bc4668f3b0926 0x234c1ea804b0af6 0x7143f481c3101e 0x136418800b117a) (w 0x27406280611615 0x35fc79d8f631bea 0x70c407902f0096 0x6e442988d307aa))) (q (q (w 0x2c45e81c50fd2 0x6c2026c04d1062 0x13402480bf0296 0x234c1ea804b0af6) (w 0x6e442981c3101e 0x2c45e81c50fd2 0x10a4656404b9062 0x2fc4668c9302be)) (q (w 0x153c1ea8ba5095e 0x230446988c51e76 0x7143f48049205e 0x2c45e81c3101e) (w 0x32fc03b40499062 0x6b435888a102be 0x35fc0a682a11c6e 0x1fa481780450092))))) (q (q (q (q (w 0x214c0e1880f038a 0x20c400588bd0372 0x282c68a81548093 0x203c04e80a11bea) (w 0x214c0e287e90386 0x20c400588bd0372 0x3672026c0490096 0x31a03bc975161a)) (q (w 0x12402680771712 0x203c3f48f3b0096 0x2c45e81c3038a 0x2ef42b6400b9062) (w 0x28c407240498156 0x94479404b8daa 0xd147748342804b 0x20f40e08818809b))) (q (q (w 0x71442440778fea 0x28cc15a407f9002 0x2fe15e8ab48163 0x7ea061c36904c5) (w 0x27ca066c2a10e7e 0x23fa06ec3ff066a 0xad2072ca571596 0x109a0a6cabd142e)) (q (w 0x5dc225414f8a4e 0x295c46a41518882 0x138457540e581ca 0x39c5df84c90826) (w 0x54e1af835481cf 0x556002832903d1 0xc4415081e719b1 0x596083818482bb)))) (q (q (q (w 0x6161de815f07cd 0x2bdc2018da51a69 0xabc1de84428313 0x7261af840307fe) (w 0xeec18684db063d 0x123a0f3c30f029a 0x16cc43141bf837e 0x7b420c859b0b6e)) (q (w 0xdbc0b2821b065e 0x1db41508725100e 0x276c49541e98572 0x2d540f4421590ae) (w 0xa320f4c65310ba 0x102c2038565048e 0x1242119c8d7044b 0xa343ad823b1e22))) (q (q (w 0xb8448082598572 0x101c20280390466 0x101412c42338816 0x243a12cc40b080e) (w 0x2dc2f989731756 0x124424582190926 0xae415a875b155e 0x23b42ef8407080a)) (q (w 0xabc17187ef0466 0xda45f540b784b2 0x124c2f98bab121e 0x86442c807d0526) (w 0x2abc4f184910916 0xad4146875b0e4a 0x101c20281230542 0x159447685df0816)))))) (q (q (q (q (q (w 0x2de4808233016e 0x242210cc2e31e91 0x2de05b8233800a 0x966204840716dd) (w 0x167424581b30bc9 0xb0c3c487590f26 0x102c20384050546 0x242405b89070367)) (q (w 0x96205bc901000a 0x2d3c48840b18162 0x2424161879304b3 0x242c2058407000a) (w 0x101c12c40b7816e 0x242212cc9090816 0xe446b8005044a 0x285c1818836844b))) (q (q (w 0x1cd439b872713ca 0xd041af82af03f6 0xf141128209006e 0x3c476803911ae) (w 0x241448880b7117e 0x2de0028909007a 0x241420280ab1201 0x124c0028909007a)) (q (w 0x6cc48040b7816e 0x2de05b89070466 0x1405b82591215 0x241205bc7770f26) (w 0xe446b803d0162 0x2c44c188588163 0x2c405b85448163 0xf44828409080e)))) (q (q (q (w 0x12443ac82c28163 0x2404058807d016f 0x25c2058c407080a 0x5d40d141b38786) (w 0x36745c241fb811e 0x177c23988fe844b 0x1dec4724233848e 0x98613c8e9c84b3)) (q (w 0x2b520d0cb430341 0x70c1bf4265966e 0x25c048869884f7 0x19d46d240918162) (w 0x2bdc20181410732 0x7f204bc2e1001e 0x168c44442878b72 0x1d0a14ec1cb03a2))) (q (q (w 0x28542b242db8162 0x23e409c83ba85f7 0x28641478a0885fb 0x219c15c8071063a) (w 0x2ce409c884511ca 0xcf4180407191f2 0x4e447282d905fa 0xc7e0028f8085ff)) (q (w 0xc9615c875b037d 0x149c249892d1a26 0x154c48e85770af2 0x251c44880cf0a9e) (w 0x211401e81171276 0x1de46d6872a8657 0x57c49d891d0572 0xcae1958a21007a))))) (q (q (q (q (w 0x5b413d898d0601 0x1cd41cf88450272 0xcd600788f9050a 0x393a1a2c36704f5) (w 0x273412486ed03d6 0xc944ac849705b6 0xe0420d84b5000a 0x251c44884fd09f6)) (q (w 0x1e4c15c876d123a 0x926058893b0586 0x4a449d83351041 0x15e219ac03d0656) (w 0x123c249837f8052 0x1f448e85110832 0x1d6c0d6817101d6 0xe7c008812b0572))) (q (q (w 0x124c192438d807a 0x92428985170af6 0xa242b280a50ffa 0xd1447c817100fa) (w 0x24b408c82850e6a 0x22440678011071a 0xe7c1958821128e 0x24ec422816d123a)) (q (w 0x2c419a88cd007a 0x7d40b2411984b2 0x219c52583a08493 0x5f46ce84b084b3) (w 0x28042bd8b111cfa 0x1ed2192c535072a 0x2c4004432b8162 0xcd605886a48013)))) (q (q (q (w 0x1d1a1c6c0b10d4d 0x2c43a4439b8162 0xf560588698873f 0x1ec21f2c0b10d39) (w 0x2c464f44058162 0x10260588c8e880f 0x1e720edc0b103b5 0x2c457e440b8162)) (q (w 0x104e0588a40881b 0x8a20ac0b10add 0x2c407740238162 0xdd6058837481df) (w 0x5ca0b7c0b102dd 0x2c42ab41738162 0x26e058809a8853 0x6521eec0b107b9))) (q (q (w 0x2c41f841958162 0xfde05883f687e3 0xa22216c0b10859 0x2c401a42898162) (w 0x4b6058812c806b 0x2112058c0b101e5 0x65c0ad40f3838a 0x636007818c82b7)) (q (w 0xe72223c00f0959 0x3c13a439d801e 0x20fc41583dc84eb 0x58c18e444b8fbe) (w 0x1176561896a889b 0xc3413182cf1dc9 0x1ba234c2a10e7e 0x2572037c25104fe))))))) (q (q (q (q (q (q (w 0x232c47b88e310fe 0x49c54f425192be 0xaf40458296824f 0x6060c080e484ff) (w 0x287c5628edd0a7d 0x126c24b80850102 0x383c1cb84910926 0x248c2be80471266)) (q (w 0xae43ad876d0ef2 0x250444e894d12be 0x24ca042c00512ae 0x16dc2d080471c1e) (w 0x26241a0862d03da 0x200c16184af05c6 0x144ab8039010a 0x39422783e0810b))) (q (q (w 0x23fc15e88eb1096 0x1c8422a89228683 0x24c2a7884b01ca 0x159412b83411006) (w 0x3c002895f010a 0x2164a0803911d6 0x236442a81bd1021 0xea41af8a92837b)) (q (w 0x3494038434184c6 0xf8622c8c7c80e3 0xcf6180833d05b1 0x8b2236c0550dfd) (w 0x23da116c3cb04de 0xdbc40a43cb95b6 0x1442144719242 0x2de21080b688e7)))) (q (q (q (w 0x159212dc25b19cd 0x5dc46a447793da 0xf9408a447b91e6 0x7ec4d28441012a) (w 0x11f61838564822b 0x2d1c13a80c106fd 0x5c40c781a901d6 0x100a0d4c03d032e)) (q (w 0x140c29283330182 0x76401485770af2 0xf4095818d087a 0xe40d481ad035e) (w 0x63601485768183 0x363c57c84a515aa 0x3045548b0b00c2 0x1fac0e088328183))) (q (q (w 0x20e404582888353 0x6c407d883f0fbe 0xfe47c189f28667 0x2f4429280fd032a) (w 0x1fdc07d828b0aee 0xccc0e0802907f3 0x18c0c181b10352 0x19c007800b02be)) (q (w 0x5b41fc41838182 0x2c01e83b100ee 0x7040c181ad001e 0x1de03380c10352) (w 0x2114160862108e5 0x124c0d4883d1072 0xf41d8857917a2 0x1dc3ef807d00ce))))) (q (q (q (q (w 0x1de0608183035e 0x60e3fe81c11089 0x2ee2bb80bb0af5 0x3f413a8f8313e1) (w 0xa2c30880bb0a4a 0x37c401440fd8182 0x2b4416898a8353 0x6a458885d102e2)) (q (w 0x19c07e818317a2 0x1de03b80c10516 0xc7411e82450819 0x30615086b10752) (w 0x3f640181c11095 0x15e203bc03900ed 0x210a0d4c0bb0352 0x1411ec7fb0382))) (q (q (w 0x3f413a82af0f96 0x6a424984a30306 0x19c05d852515aa 0x3cd453c40fd8072) (w 0xc1c76582df014a 0x1dc2b2803901fa 0x14242d482a680ef 0x109427584df0cca)) (q (w 0x149410389270bb6 0x9d40f282790506 0x3b2c19682df07c6 0x36247b440fd860e) (w 0x3f452e8f8b036a 0x3b2c196807700ce 0x60e03b80af060e 0x148c56a84cb166d)))) (q (q (q (w 0x15dc2ed84ca8353 0xe441941a98352 0x20ac0058701006a 0x3c0c18565107e) (w 0x1dc0d481b51086 0x15da0c1c00500ce 0x127c31741b584ca 0x20bc17784af1bda)) (q (w 0x2bc03b81b50306 0x149c05d407780ee 0x138c286407780ee 0xe445b040af81f2) (w 0x9c293813e8177 0x55a07cc131035a 0x9c09880f90a4e 0x1882013c1310362))) (q (q (w 0x23e447988f7093a 0x1f447788d50fda 0xdf43fd40f9985e 0x71c3f587f10fea) (w 0x2f442b28c2f01f2 0xa403e80a900ce 0x4c403b843d0362 0x9e0af8039004e)) (q (w 0x4143f681c11069 0x1401381ac81f3 0x225a013c03d0262 0x10c2098c02700ee) (w 0x9c03b8131008a 0x9c03b8430808b 0xaac55282ac804f 0x49429380ae8263)))))) (q (q (q (q (q (w 0x36022800d004e 0x13a013c23311ed 0x11606380c90462 0x2be03b80f900cd) (w 0x18c0c780eb029d 0x49609089d3035a 0x2e1a057c03d015e 0x3da209fc1210a4e)) (q (w 0x78c0f081df0386 0x1694006807710fa 0x4ae0958a66829f 0x29c44cd85f11d35) (w 0x77c4f7874f057e 0x75443c81e303c2 0x1594095887d03b2 0x36740a7807d014a))) (q (q (w 0x12bc249800d00ee 0x12942328ad500ce 0x2bc01e813f06fe 0x1dc00b83aa8257) (w 0x210c15f8434802f 0x70c261884b108a 0x2c01e800502fe 0x446b08067095e)) (q (w 0x4ac00b856500ee 0x2c042134011815e 0x12946ce8ad50022 0x1e40224011815e) (w 0x1c742bd852315aa 0x4ac008809d001a 0xf9c4af400d815e 0x6e442a401191d6)))) (q (q (q (w 0x1dc04340179066 0x6644b5400d801a 0x1e6152856480ef 0x9ca057c2e30ac9) (w 0x32095c379002a 0x1074101400d8072 0xafc01182a0827f 0x7b4568832e829f)) (q (w 0x16402d828c82af 0x16e07d833680b3 0x11120c1c091194d 0xf0451b4199878a) (w 0x70608383808373 0x1bda0eac2dd0ac9 0x31bc47541d9866a 0x339a0efc94111a6))) (q (q (w 0xf140f341318262 0x22ec46588cd03c7 0x79645e88c710e6 0x80e479872d11dd) (w 0x24e2103c3171295 0x96c0984231806a 0xde413d41318412 0x96e07283ba848b)) (q (w 0xa2c00a803706be 0x3ec03e813084cb 0xae450c82d90346 0xa0e07d835884f7) (w 0x28cc4758bb91065 0xa9600288e31166 0x77c0888bb91061 0x134400487630972))))) (q (q (q (q (w 0x11542078dad0032 0x2542b2813104a2 0x38439680fb00fa 0x7ec15281770692) (w 0x2abc50c873f07b2 0x22cc15c82a11466 0x260cb8087000a 0x1282152c26b0fe9)) (q (w 0x22a44a042a7832e 0x8a01bc03706be 0x221404c83dd054a 0x2682011c2a1126a) (w 0xdc152c8c506d2 0xa8439f80230aca 0x2374479893f054e 0x27a004c1970012))) (q (q (w 0x27a44bb81a506be 0xf1414184410dae 0x21fc491402382ee 0x23bc46c89211182) (w 0x270c0118564806f 0x20e2011c8ef1246 0x285c04fc91b0606 0x1cdc002872713ca)) (q (w 0x248c01180370e6a 0x2448a800911b2 0x1592004c0090276 0x4ee020802384f6) (w 0x2b4c09d82ff1199 0x1592004c009123a 0x56c09d41318262 0x236402f865e8277)))) (q (q (q (w 0x24150873f0276 0x13408781d88277 0xb2c00c888304ee 0x30c4e28455058a) (w 0x22ec2f588e312e6 0x1c9439f88df11d2 0xf64150899703f6 0x234a026c8b3155e)) (q (w 0x7ac25c856d0222 0x13441c687870ece 0x11542078dad0032 0x3841a4809504a2) (w 0x7ec1ec804d02ee 0x1de415089970e7e 0x1364598aaf0572 0x1cfc0cb82a5127d))) (q (q (w 0xda087c13b0542 0xa8439f810f009a 0x165400480050276 0x163c2c8822e8013) (w 0x540018a5e806f 0x235447985950672 0x36b43b38b828007 0x444128838d0b1a)) (q (w 0x25404780050212 0x3841a4873f0ef2 0xc45e82a10572 0x11ec479887b11de) (w 0x21a001c00911aa 0xe0018009832e 0x11a41dd8f3b1929 0x13641888cd0786)))))))) (q (q (q (q (q (q (w 0x1b652a806d1529 0x58c1e1833d06e1 0xa04ac2850e6a 0x2bc44484003807a) (w 0x3e140a741098396 0x65c46f887711ca 0x2643228922821f 0x9c209dc1971496)) (q (w 0xfa422141cb81f6 0x2c744dc8495085a 0x239447585f5057e 0x237c46c88e911c6) (w 0x76614287c70f42 0x21cc18a80d506e9 0x2540d987a3118e 0xc34515821f02c6))) (q (q (w 0xae450c80e50776 0x1da04ac2a10d62 0x11320d9c69706d2 0x17ec2f341fb8786) (w 0x11b4504422f8486 0x9c615c8a1903f6 0x9ee0cf826d12b1 0x5ba141c03d1f5d)) (q (w 0x5cc04782cb058a 0x5ce1af83ae82df 0x10841bb81f914c1 0xe343b341f99e7a) (w 0x6426882a58972 0x257c05e857d081e 0x65c491808f000a 0x2504070801d113a)))) (q (q (q (w 0x13cc16c82b90ef2 0x36b205ec28311d6 0x16040fc83bf0292 0x1e1c3d986f50682) (w 0x2e2c1c683e503da 0x248c707808f14c2 0x255c4a0889d0166 0x2f42cf810b0672)) (q (w 0x38400e808512ca 0x1edc39a88eb1282 0x1e2415c8779050a 0x3ec15086b10546) (w 0xa0c4b5800305b2 0x5bc5e88964810b 0x22744a689230052 0x77c2cf894101c2))) (q (q (w 0x7450c808511a6 0x250407082b905b2 0x21601e88eb0506 0x104a05ec1730775) (w 0x3acc4bc817503ee 0x237445d85eb0f02 0x92a085c00311c2 0x369c1c782c50596)) (q (w 0x2f44569810f0bea 0x238c47088df0052 0xa1439a8ca30f42 0xe1c46e817511d2) (w 0x15441524149832e 0x11546d680190a8a 0x68c00e8779011e 0x236416c82b91432))))) (q (q (q (q (w 0x21dc46e88e30292 0x13cc00280850006 0xf140ad80bc8007 0x23641fe88328033) (w 0x6446e88e302b6 0x26ba0a4c005010a 0x23120b7cb2d02ee 0x15400e809b022a)) (q (w 0xf9c19e81cf01aa 0xb64180831d0346 0x9cc09e816f0592 0x13cc00183c51152) (w 0x1cd412882b91432 0x5240028085050a 0x23a4651810a8007 0x944001859f012a))) (q (q (w 0xa8c39a8a190d56 0x140a482850572 0xcac3de4003810a 0xe01e800280ab) (w 0x2162c98591046d 0x12e40818f3b1025 0x13442a7838d0ece 0x16346d6808f01ae)) (q (w 0x21ec0cb88ef13f6 0x38400e88f708f6 0x1de446a88f30692 0xc002801d8572) (w 0x115405b4003807a 0x11bc113408f80fa 0x14c28c8144812b 0x190409f409b801a)))) (q (q (q (w 0x2f1c24540d786e6 0x2de2108545016e 0x1592001c0090005 0x175404640098432) (w 0x196032862a811b 0xc2c0d282cb1939 0x1b5c1af824313d2 0x11044bb81a102a2)) (q (w 0x2272070c3c50672 0x7340e8888d130e 0x149c080825e8207 0xa415c8a190aee) (w 0x4440ad82d88217 0x234a085c10b0b3e 0x232c418811587fa 0x42c46288c1165a))) (q (q (w 0x2b8a09ec00f000a 0x4f209fc5770bb6 0x14940c6413d807a 0x5260be8b9e828b) (w 0x5461ca8b270649 0x24820b7c58b12b9 0x27a404f41738b12 0x102a04fca171466)) (q (w 0xeb449341758a32 0x2c6c258413f827e 0x6dc419418d8af2 0x3d2425787ea8343) (w 0x67449a82308347 0x66c0bb8ad31f5e 0x66e00680530222 0x40c48b80351245)))))) (w 0x65c0cd8259034e 0x14c15c8a190222 0x35801a 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69822255308818909634895902),(1,136352328269855),(2,235),(3,9150449851754554531870),(4,132505110978606),(5,12214255649),(6,1761313),(7,1581239),(8,8633913964200508907546),(9,98967590600843),(10,127005874454574),(11,837756396472057889),(12,539798078931109196781846790175),(13,9187473950338549227664),(14,70730204092665331416563743),(16,827042477460455760500823244872),(17,8523219946076536823834),(18,981890276178485275),(19,8633940967656599805999),(20,14832845015),(21,14429659281),(22,8486331036855090684078),(23,64684652576308869406589072),(24,8486322025807343861928),(26,39881586497192806804900269969436319775),(27,202317723639856),(28,187),(29,673463562802440916150704545799),(30,219),(31,869292046471782415),(32,355810211233259546),(34,62871522002217068389302406),(35,16175022295),(36,492770078237738521112480372729886760632399),(37,1022603762376443580140264611857),(38,614090803152112577402919895072),(41,14362001441),(42,36573917203500553495830604),(44,58830448975883),(45,1059731984382879862596017799191),(46,13490135185),(47,105558351257659),(50,132505111232683),(51,14429650968),(53,111611101716619),(54,579425761341856577561457639566),(55,61057284826165919385501835),(56,8855301948774225412143),(57,1801505829498290228),(58,74962293200720405942624408),(59,74962034730069013874352183),(60,792727004046802990),(61,132506587955415),(63,1116971880478679073),(65,9187564044875044675765),(66,208915598712892),(67,12886196257),(70,1121528813870317776),(71,5276250746872016855119),(72,14351922699557398528015),(73,16175038609),(74,13577312604388730839117),(75,8892317037961753780376),(77,4464621016031213133857),(79,15385638468512155025467),(81,1040428282691068039),(85,481935193277063238),(87,132503030603822),(88,255045873415242229076319330314),(89,65893319650552526424760346),(91,31608697285553675907395528999118597752334701551642),(92,91280983714334314741415950),(93,106114214731921),(94,55310754594347282367504410),(95,292766414526455825),(96,247606143921333798935885725702),(97,11806461178467179749408),(102,35738154893360),(104,16711811225),(107,7708246677015855167253122675867701),(110,134703127937208),(111,7969934784534295027859),(112,16717318927372520592075087811672925473450357899286),(114,12886425661),(115,75264487744113822135902359),(116,4169428079254035374094),(118,1121514517198987417),(119,2535600816101810032318700593831970),(120,1121528264047386837),(121,1080925487582421009),(123,129208120033446),(124,864774701002792985),(126,7932969248689516380305),(127,321),(128,83566574952471),(129,15704399907),(130,83572547919905),(132,11142914320168420458531),(133,981886977039400991),(135,72542411658439035206238239),(138,55010072805568401717305370),(140,131952066846832),(141,940945658153299779342303985744),(142,936815250530689080),(145,3506368),(146,981902928750305433),(147,8892384591956164346025),(149,614088082035865699156912095257),(150,284383376665048475588053373827342429686508180879081506),(152,1040432129304018990),(154,136905372786861),(155,711647914283884559),(156,1080969476168351805),(157,72537947519345551409930255),(158,106115354591263),(159,16711901329),(160,16712081627),(161,4464621029226359218201),(162,16711893207),(163,900806797161537566),(164,136903493353625),(166,563012083009683516),(167,279804674422274725315143262222),(168,136904701386905),(169,100617260679225),(170,134155855347890),(171,8523287541306391724071),(172,481917599077490714),(173,119859249930267),(174,8486322008206633984042),(176,96721149956651034312310814),(178,11437526309087280939033),(179,16174817425),(183,9150638986442740015159),(184,981886984019624074),(185,1116976276444995662),(186,2454448893557791741589667474669612),(188,963870386419859479),(189,132504104542361),(190,16712114389),(191,8855491117553043324992),(192,864778550032556093),(193,2028436574538337383301771618828303),(194,851265548905308207),(195,11806425149670160793647),(196,8633945523490546639020),(197,96768768565387),(198,131956160954512),(200,62129386946608),(202,477898051589834387154398298134),(204,4611978784842451255321),(205,39881586497192805033994820095823831067),(207,9150666053128802877545),(208,837701418742964241),(209,1085469776589307920),(211,10551893420373029634070),(212,118208104374302),(217,5030631863653716082620571698274359),(218,14765711505),(220,27586980878749665626088987342541916282733447168034),(221,563013732679770189),(222,708157923351705319767619878959),(223,55497297290311987246705503494408912910),(224,3800425643785434095641),(228,940945658153299783740753281081),(229,83015275634702),(233,91819019944070),(234,1121528812326428718),(235,98416089710726),(236,5030631863653494176687961342754849),(237,17780493410353163441833349192282923042),(238,14905419600110310195234),(240,95117554827398),(241,2535598340221989752000131054714912),(242,4868357718850088809737473149550624),(243,2535598340221989752000131121823776),(244,7895918115859816964126),(245,23757373539),(248,2007267),(253,292766414190927901),(254,1693419987324829752),(256,1040427732532715665),(257,708167596012244501651687473183),(258,1053925882802479137),(259,206724829847640),(261,104580717454763506042101790),(263,819750800968704134),(264,86445059002893715792052256),(265,1053970418393014441),(266,792354167776081625900378226718),(267,106114617516185),(269,12618117929805699014681),(270,1035947767908229147),(272,119857371111451),(273,1657386792527724592),(274,1121517267924451473),(276,9150666044331636490384),(277,126455515504777),(278,114859537981668596111482906),(279,13356005718149585920045),(281,7084031659496670978095),(282,132505782370390),(284,128103306305670),(286,1053921484755705881),(287,16175030425),(290,11806461178467112427545),(292,93696215596118192817561625),(294,10994736874783114616842),(295,1711436585662906428),(296,792356587177400502835592642592),(297,12282388627),(298,12322933991431280402446),(299,1053944575707963435),(301,864793387399053344),(303,10552519497137359413270),(304,103915929821352),(305,1441187618913452064),(306,72846303892336856907767840),(309,16174424113),(310,1657386792259289136),(311,1414190210337841178),(312,144296340242927936836609337193669190737949),(313,1116998272919207993),(314,1116998822943654040),(315,30790016974870),(317,911198831170347113478928072752),(318,9150422813657874776121),(319,11142189240628413808657),(320,136905372786901),(322,413),(323,13872496541113814548536),(324,477875080486610676357930336270),(326,58830449360938),(328,3288653839),(330,1116998822272557208),(333,747788327911460538984306098190),(334,1612415116274950179),(335,66528238829624),(336,432),(337,420),(346,416),(348,428),(349,8855148782952561377310),(353,424),(360,2271877479334687806636249575604240),(361,481935743771099215),(362,810745251450986635),(363,32438948806682),(364,17594266632214),(365,2028456387322359838346022978994186),(371,414381198463688733),(372,13577312602188029493265),(373,68727262249052),(374,19647258430254539801411598),(381,1040432131183132718),(382,8855301948771137945632),(384,32989308665882),(385,940939013525403961419945697309),(386,136904768413849),(387,106115221545105),(388,481918149437308975),(390,35738154827808),(391,563013732679901244),(392,26391433527334),(396,409863304178384925),(397,11806208971939372072977),(398,32989308600346),(399,1080966172666880043),(400,508963937799495697),(401,12618036865013211848726),(402,136905305366681),(403,544999332492271641),(404,15705358563),(405,14942407690241203429452),(407,66527433523256),(408,14020088505352482938909),(415,132505983983792),(418,11806208973589176360985),(421,91277847339953085911261201),(424,1017930627868450997),(425,12323366350190788861966),(427,1040455770481967273),(433,463901001343385614),(434,50583642456090),(437,1072111387911702669827462397966),(438,747786514375157185341655736334),(445,100949475365900790123339790),(449,136905372475561),(450,309519165923762285324668370958),(452,9187518997881305817257),(459,3948067152569081397327),(461,1824012830304206920),(462,9150409306712719835270),(463,1837523629186318408),(464,17044175241230),(467,6368924221690545855929420603539496),(471,55617339480852335115362330),(473,8855220860884947009568),(474,508942496047562769),(475,37783101309053563839307835),(476,936852637952909448),(477,35738154893344),(483,529893348768790964247219265566),(485,8633941019883402027051),(487,13577312604387052888081),(488,14020088509751939129436),(490,1751918947952836614),(493,931005871429635980159749652510),(495,12886450362),(496,13355924648407215857675),(499,481918149437284378),(503,1085463729074856075),(504,30225359365397192252907546),(505,508942495779250208),(506,32342566095827116572925966),(507,170161124172583240076370522944585802842146),(509,8486466127797655748697),(510,4612167953620597448730),(514,4427745545031283966004),(515,309521583996843522005055995938),(516,309521584144435491191459741730),(517,33853944816845430664527916),(518,247605841542286926641138581510),(519,104576031409769848825667615),(522,3122240455364267479424979806590255961794068497),(527,145657470238023674397888280710453490106374),(532,14942313110800872046621),(533,136905372786897),(538,37782879758955350617096239),(539,4612167953621134778447),(540,127243279833567804797796360),(541,1058472920387731590),(543,1085468127255666827),(546,292766964819165209),(547,7896075745697146716294),(548,940939013525705712491657953339),(549,5312955053044800938012),(551,119855089410075),(558,111230325530100528883302448),(559,14362787926),(560,8043618145048864440362),(561,10552519497137359413262),(564,74960116079530312219459616),(565,1630361895557636173),(568,1116976275706552375),(570,1035928531287400595),(571,1058441029919817774),(572,96768432914478),(573,8043645209524696244251),(574,106115221299246),(581,1504246261309063238),(582,1504246261309063182),(584,1504245711217672206),(609,837753097937174561),(613,121509457936414),(622,124526480426531339891343440),(636,846820506821127387566534443087),(640,1035946675981140177),(656,24181431311140196295327758),(671,1558296054712647754),(673,1558296054712582170),(674,1558295504352788506),(676,8855491117553042325563),(690,1425454),(691,136902151102633),(694,109412398870107956041179215),(696,136905573474361),(702,1053962167894270027),(704,23757406307),(716,729169),(719,14362820694),(725,111225640025575109828288529),(739,562985691509030944),(741,508942496047685664),(742,1085496168560468137),(757,9150449853955188408377),(768,1932094823784333338),(793,36223917336507185890803143574433398824),(801,1675405039931916340),(808,8043428983966091452445),(815,96722588789153246367678496),(848,14315123789751604543522),(849,247605539200151558541587791890),(852,15089887040847405711394),(853,3449143),(854,309519165923712737481087778833),(856,3547451),(860,8523224525001234538639),(868,3514649),(878,869293696008290350),(881,1121522765885268168),(883,277331515939561726010775109666),(886,3187043),(889,3186987),(894,3285347),(902,3547439),(903,123616834470152191827386402),(914,3547447),(920,96768164479022),(924,24181431311140196295327761),(927,3547457),(928,3318087),(935,1080944184179867760),(936,74962293200719305290121384),(937,1121522765482557640),(940,3481935),(941,3514703),(950,3514711),(956,3514715),(958,1053922586415644778),(959,11806479192865622130736),(964,3449191),(997,563012083009585200),(1003,562985691509047338),(1005,11585118278274758623261),(1006,12765561280206010277917),(1010,563012083009781840),(1011,594281947732693398967999184927),(1046,119859250946183),(1086,864771402066083904),(1087,96718677800160054364004384),(1091,981864992377716826),(1101,10552519427318371049486),(1103,10551929455767118389273),(1108,11806479192865622130720),(1112,13577366650333038239821),(1113,3408064),(1115,128649974751323),(1161,563013732679901276),(1171,16711909521),(1172,1072111691360831840131811246127),(1173,1441187618913386528),(1214,4612194984014454849553),(1215,28455182449),(1216,3383599),(1220,3481959),(1227,3547423),(1233,544997684231733304),(1235,11142315338119512449038),(1236,30225137972940911122120722),(1238,11437526296992653131814),(1243,14020088512500382261301),(1244,13577348635934796931113),(1245,109962371203209),(1248,132504104607790),(1263,132505177915408),(1267,1072111691360620170398830813226),(1268,3416379),(1273,106115355836596),(1275,8855410051111288225936),(1278,3481903),(1283,792726998207307791),(1284,10551803340134145040398),(1291,3416445),(1292,3514655),(1305,3416411),(1321,10670530575),(1324,1035930175722233917),(1327,12885770304),(1333,1035930179480633371),(1335,3481969),(1336,131957301846188),(1340,103916332589228),(1342,14497251473),(1344,106114617548942),(1350,11142315338119445266446),(1361,108202661326189092844003375),(1364,120407194738827),(1367,3416427),(1371,1058442130840871051),(1372,1080943079768596527),(1373,1396207697464320022),(1374,14020088508102268911676),(1385,8855419042361449373723),(1387,16711885004),(1393,14832853192),(1395,100616455315603),(1399,2028466290842674116885172300431366),(1400,11142342363015744405542),(1403,12953493680),(1405,9150296712868308394014),(1412,16174973137),(1413,87421510361227),(1416,1769677),(1417,136353804820632),(1423,12322906976431257542670),(1425,1053921484755705887),(1426,1053885197717987371),(1430,8043618185727237677083),(1431,708159736518781066205496344607),(1432,708167595791306962264604205088),(1434,136903963369553),(1439,2028466291749516060052333485178886),(1442,1769553),(1448,136355549880488),(1450,9150296712869919252510),(1451,1085496168627806416),(1452,65891770394299300967833616),(1454,91277847448039477437923375),(1455,1085494518957400233),(1457,1085463728135282833),(1460,1040428282691182727),(1461,16711606425),(1470,9187564044875917402320),(1474,136903963369680),(1477,13208413754460270772294),(1479,1044962122311319752),(1481,8633940996796946661425),(1482,9187564043223227007144),(1485,1053921484755820559),(1489,106115221553213),(1490,1745104),(1493,1121528814205984976),(1495,10551893412126692425745),(1499,109412078436487),(1510,127000640020519),(1512,16175038679),(1527,124526480408516941180502096),(1533,136903694680217),(1546,8634040080387332194393),(1547,103375480398456633684475911),(1553,96718677800186443045756969),(1555,132506856513737),(1559,1080969473349263407),(1574,11806479192865622065184),(1594,132505111371949),(1602,1121530463137489065),(1605,100615985504398),(1612,869290946491195534),(1619,117269494144196338226946082),(1627,30226207893104935756464168),(1638,94905289007702009469853725),(1647,8633913992245169840270),(1653,788210208669253766),(1660,8855274904080005603375),(1661,1062978720112394410),(1666,96718677547955175890878481),(1668,963870386017198219),(1672,11585118260682304167978),(1675,101167351980179),(1677,86871082655759),(1681,102265185222683),(1692,96217938968711),(1693,96217938993287),(1708,70729023469513376347185294),(1712,968374535870103697),(1715,136904768495797),(1719,69520060742900351029821599),(1721,12322906976431257542726),(1730,2028466291749516073564784185065478),(1734,14832845001),(1735,1786057),(1742,14228791441),(1750,12765628834750780792858),(1760,9150422813659485626426),(1768,16711614617),(1771,96768768655499),(1773,15771877406),(1786,716156463526002742),(1787,87421443252359),(1791,10603937822),(1795,13208337187767973437478),(1799,126452159406151),(1809,1117019159747502185),(1812,100615985512601),(1814,981886981737521210),(1816,6789226074074862731402),(1817,6752296548333794738314),(1818,13960290441),(1819,96217938968721),(1831,13355924648408021327914),(1839,98967590600871),(1844,7859263338288086687922),(1863,10604068894),(1869,1053941280395296874),(1878,7896044219949998620695),(1888,13577312602188029632529),(1890,96722699510146236577939504),(1892,109412398870107956040917039),(1893,106115489980561),(1894,6789226074625692450975),(1897,37783396502000237560561704),(1901,86441406191725022686732313),(1905,136905372541104),(1914,96217939001489),(1917,828762946549137542),(1920,864770297587687439),(1933,792729753094307879),(1937,119852002402331),(1938,130872086713497819736834095),(1948,16712081628),(1949,14765203601),(1956,16174940336),(1962,9150639005139001606187),(1968,108202698242195238399959087),(1977,132506721984685),(1981,94909827478771122207391791),(1984,8855491099955487432747),(1986,837756396002205711),(1995,136902151053457),(1998,981863889644150799),(2007,981886981669904411),(2031,100615985438855),(2034,120408805466259),(2043,91278068826982759924899854),(2047,16175038617),(2054,1117010369292337304),(2055,9150666042131673710736),(2057,9150548933144977547322),(2071,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246a0cec35f1745 0x4440cd8035034e 0x3402982b91432 0xc740ce8346806b) (w 0xaa4155823b03da 0xa1a0cdc2a30d56 0x2464490847102e6 0xdbc0fe4173923a)) (q (w 0x20440b288e8833b 0x6843f541a583ea 0x69e17082748343 0x2394408814311d1) (w 0xac2cf414391c2 0x56c16c81010222 0x3c08a4101807a 0x232c46288c11062))) (q (q (w 0x56c002800f0202 0xf40854101807a 0x23143f388c08217 0x1400781010216) (w 0x9e478d4101807a 0xb7c1af8a79068e 0x3e12085c3071d96 0x65c0858565006a)) (q (w 0xe8403e82a10e4a 0x340ad80530222 0xf4002800f0016 0x27c49140358202) (w 0x2d6409b409f922a 0x2c8c0d0809f0112 0x44415a83a1006a 0x40400680530016)))) (q (q (q (w 0x3c002819702b6 0xcb41cc4035807a 0xb840cd81a08203 0x1f40b38d1b0aca) (w 0x14c00581110742 0x3c0cb813d001a 0xd601e815b006a 0x14540ba410b9bb6)) (q (w 0x6bc0c284008223 0x2a34188807d055e 0x4de12382a10e1a 0x2da209ec0a51931) (w 0x359c5ca417585c2 0x100a0c2c5c91ee6 0x65e00782e11ade 0x65c57b82610801))) (q (q (w 0xb840c4419785c2 0x259418188448313 0x6860fa81368337 0x27c46c41b78aca) (w 0x20440ce88e8813f 0x7461818dfe833b 0x200c3ef83030fe9 0x3c093803083bf)) (q (w 0x8ec123856505c2 0x7de6d6894e824f 0xa6a0fcc49d072d 0xa8438681371736) (w 0x50e80981428433 0x89e4ae821b103d 0x7de49b821d03ed 0x6e29a801b0aed))))) (q (q (q (q (w 0x23a446c85b91ec1 0x27da118c8e511c2 0x48609085271622 0xdbc1368599065d) (w 0x8de14287a10b72 0x132c0d48533078d 0x12742bc857b0fc2 0x216c2dc82bb0926)) (q (w 0x219c431886b10ca 0x12743f241a9801e 0x9660fa82188497 0x48213cc2df0ac9) (w 0x184062402b8056 0xb7c08b814b031e 0x38dc1838ef5014a 0x2fbc02a8b8a8243))) (q (q (w 0x246c458849d0842 0x25644af819f0ff6 0x1563d0894512ba 0x23ac46c824b0fd5) (w 0x250424e80aa8297 0x2ae40189231c1e 0x1f940e484930239 0x1e842dc80ab0bea)) (q (w 0x24ea055c2850f8e 0x200208ec8e50336 0x2ac490893f03f2 0x1de40908055023a) (w 0x1f1c15086b10572 0x167c1518789050a 0x15601a81a90056 0x4dc0cf8f611235)))) (q (q (q (w 0x1542b2823103ea 0x167c01e82a30f12 0x15601a81a90056 0x253c4ab83031081) (w 0x154055c8e1126e 0xa8435882b90ef2 0x15601e82850f8e 0x9ec08e823708b9)) (q (w 0xae43bc8275055e 0x1f1c3d082a10d62 0x124c02a8067050a 0x48601e80290af2) (w 0x1f2c2e082c71da5 0x1fe45f783270ada 0x24dc48c894f12ae 0x124c090895112aa))) (q (q (w 0x15dc0da85790a26 0x2abc14280670052 0x48602a803d056a 0x3b2c0528d590201) (w 0xf4114800f060e 0x48402a80350352 0x1db42108227036e 0x50c01a81a90572)) (q (w 0x154090859f02e6 0x107a080c2850f6e 0x15542f48c170836 0x11542fa821b09f2) (w 0x255c40e83fb076e 0x250c4aa8937129e 0x5cc14e810112a2 0x154090859f0286)))))) (q (q (q (q (q (w 0xae43b6875b007a 0xa8c3c482850f6e 0x1400782b5155e 0x406052817080ab) (w 0x14d41ca80dd0cd9 0x136c0bc841481bb 0x20a423385130a4a 0xef40c68577061e)) (q (w 0x100c200854f06be 0x127415782c70236 0x218400787e112fa 0x216c4038867109a) (w 0x4fc2a7820a8243 0x21941928121124e 0x1b2401a885510da 0x1f1c3d082b90ef2))) (q (q (w 0x1012090c005050a 0x134c24c849507ae 0x244c169811b029a 0x23ac46e88e31066) (w 0x1f1c3d0865311ca 0xad401e809f050a 0x50e493854f000a 0x40471b80fd1a11)) (q (w 0x41c0ca40fd801e 0x24e42cf816d05ca 0x251440f88431d36 0x7d409b81451ace) (w 0x3740a180fd0aca 0x147cb8d8f0bb2 0x122a06ec03d0242 0x11542b68597093a)))) (q (q (q (w 0x2364471814b0fd6 0x40647288eb11ba 0x257c42187db1271 0x99c05883468287) (w 0x3a6c0748081020e 0x25643fd881f0286 0x20b42234081928a 0xdec08e40b1835e)) (q (w 0x2040ef80b100fa 0x17646b389f306be 0x15942b38d8f013e 0x4040a2859f04b2) (w 0x1de43ad80dd0036 0xa8435887250572 0xad455782850f8e 0x2ac01e8121000a))) (q (q (w 0x1ac415c8779007a 0x1414287c70542 0x207a02ac0550103 0x20a206ec95d0492) (w 0xf442f81018606 0xa143bc86b10f8e 0x21b443282b90542 0x20420b8c03510aa)) (q (w 0xd1c0b7836f024e 0x1f414981b101f6 0xabc0ae836d1eaa 0x25c2b2827502ce) (w 0xa84392870d047e 0xfd204bc00f02e2 0x23744718dad14a6 0x114425a840a824f))))) (q (q (q (q (w 0xb9c3ee8331045a 0x257c421893902da 0x3d842dd8127026e 0x3dec0fa81250b3e) (w 0x153c0cb809f0aca 0xad43088fff02f6 0xa8435882b90ef2 0xa8c3c482850f8e)) (q (w 0x11a0aec09702e2 0x4dc06e4173812e 0xa8439281f5034a 0x65c109807481bb) (w 0x5cc2cf80dd0aca 0x25c055817102ba 0xa143bc86b10f8e 0x15400282b90542))) (q (q (w 0x5046c784ca80eb 0x238204bc0351e72 0x12d403940ab824e 0x1f7417b86fd049e) (w 0x24e40a18581079a 0x684551895f1086 0x1e2404f80ab03ee 0x15942cf86b10f8e)) (q (w 0xa1415182b50ef2 0xae40cb86e30542 0x5041c1854f1b1a 0x194c00280971e72) (w 0x15602a807500e7 0x1d642f810110d9 0x2bba04bc10b02e1 0x7fc2b240ab8b7e)))) (q (q (q (w 0x406145820e81bb 0x1592085c25d0ac9 0xa2c05640a98152 0x49e1048564815b) (w 0x1592053c0a70ac9 0xa2c17840a5814a 0x5c655b856482bb 0x15920b9cceb0ac9)) (q (w 0x35642b241799a76 0x6566eb856482f7 0x15920cbce310ac9 0x38dc2b2419f9c66) (w 0x6a676685648343 0x11d2016c28b0059 0x10fc2b241b78516 0x7de145822a8393))) (q (q (w 0x15920fccecb0ac9 0xe242b240a38146 0x62e0c5856483ff 0x1592104c3ef0ac9) (w 0xc42b2420b842e 0x83e54085648063 0x1592109c28b0765 0x2d8c2b2421786ae)) (q (w 0x8ae77a85648453 0xba118c2950ac9 0x42b2402f8516 0x2e614580b88003) (w 0x1592100c2010ac9 0x337c2b2423785aa 0x1be03785648493 0x1592125cd390ac9))))))) (q (q (q (q (q (q (w 0x6242b241a7834e 0x96613285648313 0x1592036c06d0ac9 0x5d42b2413d827a) (w 0x3f607e856482eb 0x11e2029c00d00a5 0x98413c825d814a 0x7e423e8af702f6)) (q (w 0x397a0bdc279014a 0x29409e8af7041e 0x269a09ec20104f2 0x2f340b2403f807e) (w 0x20446e0819d0436 0x10640ab419d91d2 0xf24206415782ca 0x150c0ac801108b6))) (q (q (w 0x25344a0844f1096 0x207a008c2b90ef2 0x1f41444165847a 0x12740458b1e83f3) (w 0x3e747fb87f48403 0x33e44be420f9276 0x2e3a11ec8e50fd6 0x85e10b8b511b1e)) (q (w 0x3cec769854f05d5 0x85c4dc823d0482 0xa143d085950056 0x17d4230823b11d2) (w 0x236446e856d0afe 0x23ac47282b5155e 0x16fc010421791c6 0x1fac0a5819d093a)))) (q (q (q (w 0x1db43ad87b702f6 0x165415087250572 0x14471828511b2 0xe6a010c05511d2) (w 0xc9c0dd851d0a3e 0x844dc82411da6 0x1e143a082171022 0x118422a856d03d6)) (q (w 0x23642fa803d11ba 0x23ac47188e911ca 0x2abc14287a111be 0x15404b8595056a) (w 0x11642064021800a 0x9b41578a068297 0xc7420381bf0476 0xcc40b683cd096a))) (q (q (w 0x210c17c82f70fba 0xac22f8143116e 0x1d6c14287c70f42 0xa8435882b90ef2) (w 0x22344a28021001e 0x257c01e893912ba 0x25c0bd87fb093a 0x6ee002891b12b2)) (q (w 0xba42a180f50155 0x5b41e681930076 0x210c0b282f9055e 0x207c0a188b70462) (w 0x257c3fd849d0376 0x22344ae89591272 0x1b3435d891b128a 0xae43bc82850f42))))) (q (q (q (q (w 0xf401082a10d62 0xee002809702f6 0x106c21185f7167d 0x113c6b985e50a8a) (w 0xf844a689410afa 0x24fc4db86328157 0xb3441e855d0ab6 0x12408d87e5045e)) (q (w 0x15fc05587cb0bea 0x4745c78103093a 0xac105845f16a2 0x363c557875b0f42) (w 0x1ac414287c703be 0x5ec15c87790542 0x12600782b5013e 0x36b4189842903b9))) (q (q (w 0x1b742df85c104de 0x25ac4a0884b089e 0x25f417482070446 0x47428984930206) (w 0xabc01485770af2 0x27c0248231201e 0x5ec6c7803b03be 0x1f1c3db87a1056a)) (q (w 0x1ac415c8779050a 0x8400280970542 0x93a01dc03d00aa 0xa143e383650746) (w 0x19fc29e83f08093 0x16fc6c284090092 0x64414b848d0446 0x7bc160808b093a)))) (q (q (q (w 0x1e8410c87fb03e6 0x1c3415c875b050a 0x22344a2891b0542 0x16ca024c00512b2) (w 0x1742178b510202 0x117c0248df70176 0x8404b800f0056 0x24e44ae803b00aa)) (q (w 0x126002895f007a 0x117c60a81570435 0xa8439282b90eda 0x102419840ab903e) (w 0x16fc2e08843116e 0x15dc289832f064e 0x207c0b780ab0052 0x256449c895f0092))) (q (q (w 0xa143e3888d12ba 0x840028055001e 0x393c49d4049807a 0x16c4008857f1d92) (w 0x3cec2178b510a9e 0x7cc1238df70176 0x27c6c7802b03de 0xec024813703da)) (q (w 0x2abc02a80970042 0xae002803d056a 0x83c0ef82010335 0xa143e3809f0056) (w 0x1c3415c87790eb6 0xf415a82a10d62 0x8401d80050092 0x77c01481b48057)))))) (q (q (q (q (q (w 0x269c03e808b0162 0xac04f8275055e 0x8401e803b0092 0xa143e382b5012e) (w 0x1ac438682b90ef2 0xb6a010c0050542 0x1f458f8491092e 0x57c0b58169035e)) (q (w 0x117c22a843707fa 0x8fc09288dd1066 0x21dc15c875b001e 0xd442a88d911be) (w 0xf40ce82348057 0x238c0b387eb0056 0x1db414287b711d6 0x3c15087250572))) (q (q (w 0xae02a80050042 0x170c24d80430871 0x1b9c16d840b0222 0x150c25a845708a2) (w 0x5b43ee8331045a 0x210c3fd82f905ee 0x257449c895f0286 0x78201dc945111a)) (q (w 0x31d4104833f01be 0x3ffc0ba81891382 0xc24042814a8087 0x100424983bd091a) (w 0xabc15980111e92 0x22c14b81f303de 0x77c0218247026e 0x132c092845f0076)))) (q (q (q (w 0x3ffc04f81670a9e 0x1f1c15a82a3047e 0xae43bc875b050a 0xd415086b10e1a) (w 0x309c2e68611001e 0xac02a80050042 0x132c5e881e88023 0x11c055403b90d6)) (q (w 0x4401e895d02de 0x14007802100aa 0x1f45db842e8087 0xabc31289a70b66) (w 0x57c1f383bd0802 0x69c09b802f03da 0x59c0218047201a 0xac008803d0076))) (q (q (w 0xa843868021184e 0x4602a8005006a 0xf5c32140218242 0x153c419814d07a2) (w 0x46a015c653124e 0xac3f5849d1c5a 0x15b40f586fd0f5e 0xad43d087c7155e)) (q (w 0x51422f8437050a 0x239446c803d11ba 0x3c00288eb11c6 0xae00880810b2a) (w 0x7e201ac03f02b9 0x3f442180b102da 0x41c49c89450056 0x140408151103e))))) (q (q (q (q (w 0x84008814508be 0x6fa01dc00f007a 0x1f7417c807d096a 0x210c45b81430162) (w 0x24e444689451236 0xae43bc875b08be 0x3c00282a10d62 0x51401d87fb093a)) (q (w 0x1448d895902a2 0xac01080110102 0x46c08c403b807a 0xf9c0f08493089e) (w 0x100c1de8a790772 0x1c344d382af0802 0xa8402787a10f8e 0x1f4050809d050a))) (q (q (w 0x36340a881450162 0x249c09e8f970a9e 0xac01080110102 0xb6a01fc03b007a) (w 0x116426e80cf0ab6 0x250441e888708a6 0x95458f848d126a 0x29c08e8103093a)) (q (w 0x27c0ef807d0152 0xad422f801b0162 0x1de43ad82850f8e 0x3c15086b10572) (w 0xabc1c980348087 0xc741de840107fe 0x10c123802f02be 0x6c0a282a10e1a)))) (q (q (q (w 0xac01e803b007e 0x6e00880050042 0x6c03985cd0309 0x2302008c011000a) (w 0x234c462816d07fa 0x22ec00288cb007a 0x3c008801b9062 0x461e283ba801f)) (q (w 0xe940d5807d06c5 0xac4066402182be 0xd1c06a86a307a6 0x1c942de8641135a) (w 0x7d4150832f053e 0xda443b88df11c2 0x8601080c08057 0x26b41a380fb0226))) (q (q (w 0xadc150872503ea 0x82017c369019a 0xd0c07d8113056e 0xa843928347019a) (w 0x102404a812c8043 0xb2c07783db01ae 0x29bc50b87350f6e 0xa1406685150a32)) (q (w 0x16e44d1897f1166 0xf144318861109a 0x70446c403590ae 0x14c00688112026) (w 0x21040e287f88077 0x38b429f403f8452 0x145428c84f715de 0x23ac01588d911ba)))))))) (q (q (q (q (q (q (q (w 0x1fe2015c11311be 0xabc15e8f49095e 0x3c00b88d48087 0x209c0728444802f) (w 0x3424071818e8093 0x3408281a10456 0x212c0e28802809f 0x1ce328883c80ab)) (q (w 0xd7c1b38dd11021 0x210a040c00f11aa 0x85204ac81f068a 0x1fea04bc86d078a) (w 0x28648d894f01d2 0x422055cdd100cd 0x34426140b1839a 0x30607280c28177))) (q (q (w 0x2354142873511d2 0x3940f340cf801e 0x237c43b80cf0ca6 0x2394475800f11aa) (w 0x922068c00511c6 0x8ac05280fb1576 0xf3c3f580df8342 0x235419c85eb11b2)) (q (w 0x238c47585f5001e 0x8ec12e40e9800a 0x1f2c23087eb055e 0x2364249803d079e) (w 0x1e8439280e90176 0x23ac14282a10bea 0x235400288e3002e 0x5e06888e5001e)))) (q (q (q (w 0x1f2c24980bb03b1 0x34400b82bf11d6 0x21dc47188d511ca 0xd2a00bc005001e) (w 0xf456940d18582 0x3d60f9834681d3 0x14007803d0a91 0x112447b40fb802e)) (q (w 0x46008886c81fb 0x3c19c81b304b5 0x78a080c00501f6 0x219c432884d10c2) (w 0x20240f1410790da 0x664042881f1042 0xd7c5fd4109878a 0x3c29a80e50776))) (q (q (w 0xa143e381088223 0x5c00781110092 0x404329800501f6 0x200c2be87388203) (w 0x21b47d7886d1246 0x46e0a48a7c8213 0x210a08ec53506be 0x1fc2090c7fb038a)) (q (w 0x2102092c7f9072e 0x4940e28839072e 0x16fc197412580a6 0x3b4c235832b073e) (w 0xc3c38781dd09b6 0x35c55e8595058a 0xd40b08c23078a 0x2194426886110da))))) (q (q (q (q (w 0x1c435885710ce 0x2abc00b83390006 0x1cd400788b3142e 0x40402982850f6e) (w 0x3c0434007800a 0x93209bc101006b 0x57c3be831d00a2 0x68411586f3022e)) (q (w 0xb145c980d70d42 0x257c76283c51846 0x1edc39a8103128a 0x4da028c2850f8e) (w 0x14150872501be 0x26c2ae812c81bf 0x136c16787f10fbe 0xc3c06b80cd010a))) (q (q (w 0x37c0728055029a 0x6cc09b817900a2 0x5c081800f0672 0x1e8439a80fb00ee) (w 0x40414287c70f6e 0x71c4134051800a 0x153c077409b9006 0x2c4c807818d0866)) (q (w 0x37c04d83c5010a 0xce40d9800d00a2 0x1dc00b8103001e 0x40414287c701f6) (w 0x3cc3fe4051800a 0x6cc02880df00ef 0x1419c800f01f6 0x2d458f40518202)))) (q (q (q (w 0x35e29a811a816b 0x254413881b07ed 0xfb41b0836701ae 0x14432980df06be) (w 0x40c142873501f6 0x3be0808017000a 0x15c2079cb931d89 0x53412780f30c7a)) (q (w 0x15dc2a78055078a 0x4143e387350a6a 0x14400b800f01de 0x14080828501f6) (w 0xd9c06b882081df 0x3bc03b80df06be 0x14607d80510202 0x37e41081c31089))) (q (q (w 0xf5413b80d305ad 0x7ac1468057081a 0x7bc35486a10f0e 0x2d744d38af1003e) (w 0xefc1e0894d04ae 0xafc0c3877f1d8a 0xa1439a8017001e 0x14150870d0162)) (q (w 0x3d200fc0fb00a2 0x7ac02c840d0226 0xac415b8ca70dda 0x34443eb802f07ce) (w 0x3e044b183c5086a 0x7c4a3896512b2 0xce400780070366 0x2c43588725002e)))))) (q (q (q (q (q (w 0x40402982a10e1a 0x1e07d8051000a 0x35c41384350129 0x26c21a881e80af) (w 0xa1439a80571ba2 0xafc00f835f06ce 0x1440028101002e 0x24ea003c00701f6)) (q (w 0x70c6668821205e 0x256421a8ab9108a 0xa84358800712ca 0x5c080805101f6) (w 0x2445464007800a 0xc2465382f90676 0xd84150870d061a 0x7540328030802f))) (q (q (w 0xc62498396803f 0x14600780c111a9 0x23a4072808104c5 0x2354142873500a2) (w 0x1ac407e4051801e 0x23fc14287c70542 0x3c00282b90ef2 0x3c060896a80af)) (q (w 0x14402b82850e6a 0x164088804880b3 0x1260288057001e 0x8fc4248303127d) (w 0xce40078251104a 0x2052032c007000a 0x207c40c8493072e 0xf400f845f103a)))) (q (q (q (w 0xd7c03280ab0222 0x6642e388a9055e 0xce402b804910fe 0xa143e38735000e) (w 0xae43bc82a10d62 0x32a00fc051000a 0x24c4798ae31c6a 0x1f47808233095e)) (q (w 0x39401283e68093 0xd8c15780488103 0x23dc47a824716ba 0x1c34003800f0093) (w 0x7c02880050542 0x329c04889228137 0x30c4d683bf05f2 0x25ac5ae81f506c6))) (q (q (w 0x91c44e894d12ae 0x21fc0cc80648123 0x3c128809100cb 0xa143e387350672) (w 0xa8435887250e1a 0x14400282b90ef2 0x212a048c09b003e 0x95c01e89410632)) (q (w 0x26c00f8051000a 0x1fec06b881e8157 0x73c00b8f228183 0xf406083e70612) (w 0x6644548d0506be 0x24405583c5010a 0x1cd4028801f0136 0x5e00282850f8e))))) (q (q (q (q (w 0x7e02981f50041 0x7d41f583ed0041 0x14c4a6895716ba 0x3c02b88d480a3) (w 0x24601a801680af 0x26e3f581c51065 0x15c470803b0452 0xee00380170122)) (q (w 0x108411382290241 0x2ae029894f1236 0x154004c4af0011 0xf409280728183) (w 0x1db40558f490926 0x1fa055c0090572 0x2ac157877f06d2 0xec14287350012))) (q (q (w 0x15c04880c1000a 0x237201dc007002e 0x238446c80bb0062 0xe5a018c05311c6) (w 0x48429a803f168a 0x240278073013e 0x14c00282b50672 0xec01e801700ae)) (q (w 0x235201dc091000e 0x1c34003800f0092 0x12601d80050542 0x8fc1a3810d0055) (w 0x69447485eb03ea 0xce4007887711c2 0x1de41508725000e 0xec00b80530572)))) (q (q (q (w 0xf14017402b8092 0xbe4a2895f12ba 0xf141f680850041 0x7d4017805116ba) (w 0x10c21a402180a6 0x1f1c010894f12ae 0xac150870d050a 0x5c00280070092)) (q (w 0x202010c0910076 0x3c46a88f70282 0x7a015c005000e 0x253c0908095023a) (w 0xfb400f402f928a 0xf9c21a8085043a 0x394018802f00a2 0x1cd4003800f0282))) (q (q (w 0xa8438682850f8e 0x840158091000a 0x19200bc0170076 0x1ac414287c70e6a) (w 0x15c15c87790542 0x23ca00fc059019e 0xae01e80218466 0x1ca017c0090135)) (q (w 0x1404f81df016a 0x247a484930242 0x1d6c35887c7056a 0x1dfc15782b90ef2) (w 0xda401e82850e6a 0x7c02b802f0182 0xbe00280070542 0x15c017800900fd))))))) (q (q (q (q (q (q (w 0x23da017c01f000e 0x1400788d50056 0xabc0d1402b805e 0x39441980cd038a) (w 0xda400f8007001e 0x277c7a4403b8056 0x332021c2af057a 0xda4021804981ca)) (q (w 0x1c017800f0056 0x3640c181be8087 0xf9c18487f51a22 0x1f8c267803d048e) (w 0x12bc58481210fe2 0xabc15e8f490926 0x10c1e2877f010a 0x1f1c39a83690076))) (q (q (w 0x1d6c15086b1050a 0xbc00f80530572 0x7e00380050056 0xaf47a484af1001) (w 0x25ac4ae8435055e 0xbc015801f11d2 0x2df200fc007000a 0x1400f8f390856)) (q (w 0x207a003c007002e 0x171a00bc7fb038e 0x9c200fc95f1726 0xeec13482cb062a) (w 0xf0c0fd830d0602 0x2824402402b82c6 0xee00783ca805f 0x2b9a021c11f06d5)))) (q (q (q (w 0xefc0dc404f83da 0xa842e583f30e1a 0xf0c2e54051857e 0x2d7c0f88c8480af) (w 0x15c4184059972a 0x3c45e88bb119a 0x11542904057800e 0x3c477847b11e6)) (q (w 0x1fe08f81a080cb 0x75a040cb2511b1 0x4c417d80a9014e 0x23cc1198a5e810b) (w 0x23842d587ea8123 0x1d3a04ac8e911b2 0x4640ca87310152 0x88407280bc8137))) (q (q (w 0x17c1da40a9801e 0x892055c00f0fe2 0xaa05ac0f10052 0x23145968831022a) (w 0x231c42988cd1182 0x1c00788bd1176 0x914033402b807a 0xa442b8f3b1052)) (q (w 0xa8439f800f10aa 0x2bec5aa89a280cf 0x1740a340bb90d6 0x1f84033859f0176) (w 0xb0c2dc8a6f1d82 0x21ac42b885b10ce 0x17601e800f0006 0x1fb447b808900c9))))) (q (q (q (q (w 0x196007885711de 0x238c16780890709 0x215446c88dd0fd6 0x1fc4356891a80cf) (w 0x1de402d80e08113 0x1fec0bb840f08aa 0xf143f087f50fee 0x2194025873480b7)) (q (w 0x16c16786ad189a 0x12cc03280670112 0x2e1459a81090a02 0x142928029016a) (w 0x215a025c02b007a 0x2da00ec00f003a 0x11541cb815b092a 0x215446c88dd11c6))) (q (q (w 0xb0c3ac887711be 0x2a202dc2b90ef2 0x41c032c02b007a 0x167c00e865300b6) (w 0xf402e80050096 0x23940328866803b 0x76007801d11f2 0x144a781e312ad)) (q (w 0x22244a180030ca6 0x218c4a888f511c2 0x180200ec00f003a 0xae422a816d0a9e) (w 0x23144658831009a 0x22f445d88c1000a 0x12e01e8007001e 0x92a026c00f02fd)))) (q (q (q (w 0x9f40fe405b825e 0x68403f81332026 0x23a447080950b72 0x24ac157847880bb) (w 0x4a40c7806901ca 0x3c0d0822b014a 0x77a032c2a10e7e 0x39400f892b059e)) (q (w 0xa84358873f001e 0xae43bc82850f8e 0x13402e8065003f 0xb0c53782850f6e) (w 0x74025803d000a 0xc041218cb68097 0x5b418c83730a8a 0x2564495821f08aa))) (q (q (w 0x239448e893b12c6 0x4e442282fd128e 0x1cfc003800f0096 0x13415c87790542) (w 0x234a025c03d000a 0x1c007865303ca 0x1e2025c04b000a 0x1a46c780c51376)) (q (w 0x29c115807f00c2 0xb3c00f87ea80bb 0x24ec0cd8958803f 0x65c02e801f11ca) (w 0xeec157835f1a2e 0x3c0bf80e5061a 0x12c01e8005003a 0xa143e382a10d62)))))) (q (q (q (q (q (w 0x17200ec2b90ef2 0x15c00e401f846e 0x17608788548097 0x3c46a820310ad) (w 0x10402f85ca80cb 0x174007822100e2 0xf415c8a1900ca 0x166c12a4041803a)) (q (w 0xf0c41440678172 0x17402088670b96 0x7415c8a1900ca 0x3f7c43e4041807a) (w 0x1fb2034cfe51552 0x23f42dc80690642 0x3c47c88ef11ea 0x2aa47ef839c80f3))) (q (q (w 0x19c19040899fca 0xfca033c7ed1e02 0x74c0eb874f02a6 0x2a67f28aa91fbe) (w 0x2d6007809111a9 0x239405bc5c712c9 0x2ee07285ca8173 0xd4c06440bd801e)) (q (w 0x274157828f00c2 0x1d3c18683191616 0x254449d8139108a 0x2d405e88e5123a) (w 0x3f7c0db8d610b3e 0xf4020801d001e 0x10616187590096 0x23d2025c59b0641)))) (q (q (q (w 0x3c47c88ef00ce 0x9542cd829880cf 0x23843f58ec10116 0x12c52c40bd91b2) (w 0x2ac04582550532 0x29bc05e83c30fbe 0x19c109800f185e 0x10416189fd0eb2)) (q (w 0x30bc03380b9003a 0xb0c4fe87590082 0x4200ec01d001e 0x215400e800106be) (w 0xc003885310ae 0x3fc04b4001801e 0xc42a88570002 0x62c6fa4001801e))) (q (q (w 0xabc13981a10456 0xf0c18683bb08d2 0x22f445d88cd1062 0x922008c007001e) (w 0x29409781330876 0x10609381a10456 0x39414287350cbd 0x74025c015001e)) (q (w 0xbf2033c0010022 0x21408f88210256 0x44033811912c6 0x600e800f0002) (w 0x23ac47182cf12f9 0xaa008c8d90fd6 0x8a033c01d0096 0x219c015801d01d2))))) (q (q (q (q (w 0x62c0b9402380ce 0x8ac05280a301c6 0xabc16787e90342 0x233441883c3061a) (w 0x1c00788bd1176 0x12c015c023003a 0x8ac179404b803a 0x5c4124806d00de)) (q (w 0x4cc3a781ff014e 0x46404d8085025e 0x8c01581270096 0x600e800f0002) (w 0x224048402380ae 0x38a435c8c8a8057 0x322c12288208097 0x2da02bc09d108a))) (q (q (w 0x239400788f9185e 0x286401e806480cf 0x4032c00f0246 0x3a3c09d814e80db) (w 0x2c401b8051048e 0x1c03682bf00ba 0x27f4537801d0b2a 0x8200ec0010586)) (q (w 0x23dc06887ed00d2 0x3c46a88ef000a 0x7400082c313fa 0x400780bb0046) (w 0x860078070803b 0x211449d831f0631 0x239401080670152 0x4011801d11f2)))) (q (q (q (w 0x2640174001801e 0xd4000401d9db6 0x29c420880448043 0x42c0308cfb0c1e) (w 0x3f7c23b819f00d6 0x29403f822b0342 0xd3c73483508047 0x7c6c78249082e)) (q (w 0xf7c1d482f51626 0xad426189e901ca 0xca41ce8089009a 0x294094815f0046) (w 0x3c0d0822b00fe 0x2c0108fdf001a 0x2d200fc0070002 0x4003800b00f2))) (q (q (w 0xd540fb80c48047 0xc041af82f5005a 0xa1439a8181030e 0x184645815f0986) (w 0x6dc1ce809d1616 0x40058fdf001e 0x8400f8023000e 0x207c1bc8ec4803f)) (q (w 0xf4026402d92ba 0x3ac31e8154805f 0x3941ce830f04a6 0x38a46458055014e) (w 0x1401781050242 0x1c005800f00b6 0xbe00f80010042 0x388c49183211005))))))))) (q (q (q (q (q (q (w 0x29bc39a80950efe 0x28201ac2c3050a 0x47c6458f2500fa 0x279c1238016806f) (w 0xa841af83e9006e 0x8c0028011006a 0x3c00f802f185e 0x4005802100a6)) (q (w 0xd7c0244017800e 0xbb200fc00f0096 0x3941ce82bf009e 0x1f4031835f02fe) (w 0x3c7148c8b0096 0x5c02080891fbe 0x1c000800b0042 0xac46a4023800a))) (q (q (w 0xb2015c041001e 0x33439a835f1252 0x130c07282850542 0x14011802b057e) (w 0x5c010800f0082 0x8e00380010016 0x2b9c082811f0109 0xb5a015c127002a)) (q (w 0xb600788d50076 0x441e2815912bd 0x3dc17a802d019a 0xd7c106803306ba) (w 0x12c0af8063015a 0x30bc08f8e291916 0x2c01080170056 0x3c0118001000e)))) (q (q (q (w 0x5e07c88128023 0x440828001001e 0x15a008c0010046 0x23e47ef874f01fe) (w 0x219c08c896311ca 0x4005800f0006 0x3c47c8077000e 0x3bea008c0110002)) (q (w 0x38a46458d1700c6 0x37c47c40238716 0x14ac6ce80c6805b 0xbe33386690472) (w 0x5f46ce8d8f0089 0x2745858061005e 0x8c09f8d171df6 0x198453e402f9fbe))) (q (q (w 0xd340aa403382fa 0x6dc0c7403581ce 0x6840d681b100c6 0x340178033006a) (w 0x84003800b027e 0x812019c0010022 0x1cd44c080b103b6 0xd7c26182bf030e)) (q (w 0x394002802f02fe 0xb401985950082 0x3c7ef813f0046 0x4401080070016) (w 0x41400b40218002 0x440108b6b002f 0x1c000800b001e 0x21940e8886c8003))))) (q (q (q (q (w 0x27a45198a17000a 0x3c00188551166 0xe00780031052 0xe2c0b180e5075d) (w 0x3c46a88bd106a 0x2ebc1684011800e 0x265c134821f062a 0x7ec1dd830d0602)) (q (w 0x20c40b183c30542 0x22ec43988c71182 0x860008611000e 0x7b414881cb06b5) (w 0x236470388e08047 0x348c7038a6a805b 0x2624011802d075e 0x3942cf82c3061a))) (q (q (w 0xe2c18280ed0b6e 0xc008800f0042 0x1fac81784628023 0x40bc05940219f0a) (w 0x112a011cd230fe2 0x264504889b205e 0x265c15e80210046 0x19407282a1061a)) (q (w 0x1d4a008c00f0022 0x1fb405784af1dc6 0x441a8163175e 0xa844cb88ef11aa) (w 0x20d2010c003001e 0x265c010859f113e 0x4440988d50542 0x1ec0004021801e)))) (q (q (q (w 0x203a011c0030a4a 0x1c45d8831113e 0x44756825e805b 0xb401e8b310032) (w 0x8400882a1132e 0x2cba00cc0230b3e 0x286400e4021801e 0x840de82110246)) (q (w 0x167c00781231432 0x4600880190046 0x1401e807510c9 0x1ac414287c710aa) (w 0x3c4598a330542 0x5445e40118022 0x3ce200ac007001e 0x23456b8bab0902))) (q (q (w 0xc00082811612 0xe00780870022 0x463fd80bf1085 0x204791805f0639) (w 0x9f418d4019801e 0xaf4021401d8fd6 0x23643f5801d0116 0x1fd418c87de803b)) (q (w 0x86150870d04fe 0x6b4416823f002d 0x4007812f1fbe 0x5e00180070016) (w 0xeea00cc01911b1 0xf0c000823f04e6 0x22ec00788bd1062 0xc8c2cf4023800e)))))) (q (q (q (q (q (w 0x26a402380d501b6 0x1db4134821f06e6 0xae418683bb0602 0x8c462831902da) (w 0x234446488310786 0x22f445d88c71182 0x8e0008007001e 0x9447b83fd11fd)) (q (w 0x235447788f3106a 0x1d42012c005001e 0x345c0cb80dd0412 0xeec157835f0352) (w 0x1400780e5061a 0xc01e80250002 0x91c010402d8046 0x1cd4150801d0022))) (q (q (w 0x14e200cc019050a 0xe746c6809d1916 0xa40db857b174a 0x647ef8093095e) (w 0x1401e8025005a 0x7600080230006 0x23ca00dc0070035 0x235400a8021804e)) (q (w 0x74002803d001e 0x412c801c802b 0xc3200ec00f0036 0x39400e801904d6) (w 0xf4002800f002a 0x5600180010036 0x47c01f808f0361 0x4140398121013e)))) (q (q (q (w 0x240158025056a 0xc002803d00a6 0x400380150016 0x3c01088d48033) (w 0xabc00f81b6803b 0x1204031862b073a 0x158c08f8e290362 0x24c2578ba5201a)) (q (w 0x6400e8017001a 0x1c0058003000a 0x401e80151b1e 0x6c403180ac801b) (w 0x7e082811f1c52 0x5c00c801d001a 0x54005803d000a 0x4a005c003000e))) (q (q (w 0x65a006c2090392 0x3c12d40139a2e 0x20c006801306be 0x6c01e8025000a) (w 0x5600180010016 0x9400a80090209 0x20c00680130716 0xc0008005007a)) (q (w 0xe9a004c00b0036 0xaf435882470fee 0xa84008821f0562 0x1faa006c3bb061a) (w 0xc341af82bd005e 0x1400e80310776 0xf407280090036 0x46007800b0006))))) (q (q (w 0xeec006835f005d 0x15ec3318b56801b 0x3ce400f84af005e 0x1c008800d002e) (w 0x2400d8005003a 0x2c001803d01ca 0x162001c00f0002 0xf40418003026a)) (w 0x4005801b000a 0x72 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h31 h55 h57 h59 h78 h80 h97 h103 h112 h114 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3916,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2776⟩,⟨⟨Z304,Z3995,Z304,Z304⟩,(R u82 Z1115 82),(R u98 Z1948 98),(R Z3198 u61 61)⟩,⟨⟨Z518,(R Z4079 u103 103),Z518,Z518⟩,Z1264,Z2198,Z3527⟩,⟨Z658,Z1424,(R Z2512 u57 57),Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3936,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z1763,Z2897⟩,⟨⟨Z331,Z4017,Z331,Z331⟩,Z1161,Z2030,Z3323⟩,⟨⟨Z545,(R Z4112 u103 103),Z545,Z545⟩,(R u18 Z1308 18),(R u112 Z2250 112),Z3577⟩,⟨(R Z747 u31 31),Z1452,(R (R Z2619 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨Z159,(R Z3955 u78 78),Z159,Z159⟩,Z1027,(R u98 Z1829 98),Z2978⟩,⟨⟨Z389,(R Z4038 u103 103),Z389,Z389⟩,Z1192,Z2094,Z3424⟩,⟨⟨Z574,(R Z4132 u126 126),Z574,Z574⟩,(R Z1362 u31 31),(R Z2299 u61 61),Z3620⟩,⟨Z788,Z1502,Z2665,Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3973,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1071,Z1888,Z3113⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1217,(R u98 Z2151 98),Z3469⟩,⟨⟨Z620,(R Z4162 u57 57),Z620,Z620⟩,Z1395,(R u112 Z2357 112),Z3699⟩,⟨(R u82 Z902 82),(R (R Z1550 u78 78) u126 126),Z2710,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3920,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R u34 (R u1 Z1668 1) 34),Z2795⟩,⟨⟨Z309,Z4005,Z309,Z309⟩,Z1126,Z1971,(R u63 Z3235 63)⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,Z1277,(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨Z664,Z1429,(R (R Z2538 u97 97) u114 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3940 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z998 82),Z1780,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2054 112),Z3328⟩,⟨⟨Z550,Z4118,Z550,Z550⟩,(R u82 Z1322 82),Z2259,Z3591⟩,⟨Z761,(R (R Z1470 u31 31) u61 61),Z2630,Z3830⟩⟩,⟨⟨⟨Z184,(R Z3959 u78 78),Z184,Z184⟩,Z1043,(R u98 Z1839 98),Z2995⟩,⟨⟨(R Z403 u80 80),Z4044,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1199,(R Z2112 u97 97),Z3437⟩,⟨⟨Z595,(R Z4147 u57 57),Z595,Z595⟩,(R (R Z1367 u31 31) u59 59),Z2309,Z3641⟩,⟨(R Z802 u48 48),Z1508,Z2678,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3978 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,(R u98 Z2158 98),Z3489⟩,⟨⟨Z625,(R (R Z4166 u57 57) u126 126),Z625,Z625⟩,Z1401,(R u63 Z2398 63),Z3719⟩,⟨(R u82 Z910 82),Z1618,(R (R Z2724 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R u98 Z1735 98),Z2859⟩,⟨⟨Z316,Z4009,Z316,Z316⟩,Z1135,(R Z1984 u55 55),(R u63 Z3268 63)⟩,⟨⟨Z531,(R Z4101 u126 126),Z531,Z531⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z674,Z1437,(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3944 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R (R Z1795 u97 97) u103 103),(R u125 Z2943 125)⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,Z1184,(R Z2060 u103 103),Z3339⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,(R u82 Z1329 82),(R u112 Z2266 112),Z3596⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u125 Z1482 125),(R Z2644 u123 123),Z3848⟩⟩,⟨⟨⟨Z194,Z3963,Z194,Z194⟩,Z1052,Z1854,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1205,(R u34 Z2122 34),Z3456⟩,⟨⟨Z607,Z4154,Z607,Z607⟩,Z1381,Z2335,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),Z1513,Z2682,Z3881⟩⟩,⟨⟨⟨Z249,Z3982,Z249,Z249⟩,(R u18 Z1087 18),(R u34 Z1917 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,Z1231,Z2166,Z3496⟩,⟨Z631,Z1406,(R u112 Z2472 112),Z3733⟩,⟨Z926,(R Z1628 u31 31),(R Z2749 u119 119),(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R u18 Z972 18),Z1746,(R Z2880 u55 55)⟩,⟨⟨Z320,Z4013,Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2017,Z3317⟩,⟨⟨Z541,(R Z4108 u103 103),Z541,Z541⟩,(R u18 Z1296 18),Z2231,Z3569⟩,⟨Z725,Z1444,Z2598,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3949 u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),Z1824,(R u125 Z2957 125)⟩,⟨⟨Z377,(R Z4033 u126 126),Z377,Z377⟩,Z1188,(R Z2088 u57 57),Z3385⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,Z1341,Z2273,Z3616⟩,⟨Z780,(R u125 Z1493 125),Z2652,Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3967,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z1868,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z423 1),(R Z4053 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1213,(R u34 Z2131 34),Z3463⟩,⟨⟨(R Z614 u80 80),Z4158,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1391 u123 123),Z2339,Z3684⟩,⟨(R u82 (R u65 Z866 65) 82),Z1520,(R Z2696 u114 114),Z3885⟩⟩,⟨⟨⟨Z277,Z3986,Z277,Z277⟩,(R u82 Z1107 82),(R u98 Z1936 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4075,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1247,(R Z2191 u59 59),Z3506⟩,⟨Z637,Z1413,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3739⟩,⟨Z938,Z1643,Z2761,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3917 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2778⟩,⟨⟨Z306,Z3996,Z306,Z306⟩,(R u82 Z1119 82),(R u98 Z1949 98),(R Z3199 u61 61)⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,Z1265,Z2200,Z3536⟩,⟨Z659,Z1425,(R Z2513 u57 57),Z3771⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3937 u57 57),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1764,Z2898⟩,⟨⟨Z332,Z4018,Z332,Z332⟩,Z1167,(R u112 Z2051 112),Z3324⟩,⟨⟨Z546,(R (R Z4113 u103 103) u126 126),Z546,Z546⟩,Z1311,(R u112 Z2254 112),Z3578⟩,⟨(R Z748 u31 31),Z1455,(R (R Z2620 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨Z160,(R Z3956 u78 78),Z160,Z160⟩,Z1032,(R u98 Z1836 98),(R Z2989 u57 57)⟩,⟨⟨Z398,Z4039,Z398,Z398⟩,Z1196,Z2102,Z3432⟩,⟨⟨Z585,Z4141,Z585,Z585⟩,(R (R Z1363 u31 31) u59 59),(R Z2300 u61 61),Z3632⟩,⟨Z789,Z1503,Z2667,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3975,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,(R (R Z1899 u97 97) u103 103),Z3117⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,(R u98 Z2152 98),Z3473⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,Z1397,(R (R Z2380 u78 78) u126 126),Z3703⟩,⟨(R u82 Z903 82),(R (R Z1551 u78 78) u126 126),Z2719,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3921,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R u34 (R u1 Z1669 1) 34),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z310,Z4006,Z310,Z310⟩,Z1129,(R Z1979 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,Z1282,(R Z2218 u111 111),Z3542⟩,⟨(R Z667 u78 78),Z1430,(R (R Z2539 u97 97) u114 114),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3941 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),Z1781,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z348 u103 103),Z4024,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2055 112),Z3333⟩,⟨⟨Z551,Z4119,Z551,Z551⟩,(R u82 Z1323 82),(R u112 Z2261 112),Z3593⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1471 u31 31) u61 61),Z2636,Z3832⟩⟩,⟨⟨⟨Z186,(R (R Z3960 u78 78) u126 126),Z186,Z186⟩,Z1044,(R u98 Z1840 98),Z3001⟩,⟨⟨(R Z404 u80 80),Z4045,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1200,(R Z2114 u97 97),Z3439⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,Z1369,(R u125 Z2321 125),Z3649⟩,⟨(R u18 (R u1 Z833 1) 18),Z1509,Z2679,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4064 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u98 Z2160 98),Z3491⟩,⟨⟨Z627,(R Z4167 u126 126),Z627,Z627⟩,Z1402,(R u63 Z2399 63),Z3721⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1620,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u98 Z1736 98),Z2872⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,Z1141,Z2011,(R u63 Z3269 63)⟩,⟨⟨Z532,(R Z4103 u103 103),Z532,Z532⟩,Z1288,Z2223,Z3559⟩,⟨Z694,Z1438,(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3945 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),Z1799,(R u125 Z2944 125)⟩,⟨⟨Z360,Z4030,Z360,Z360⟩,Z1185,Z2064,Z3341⟩,⟨⟨Z557,(R Z4123 u126 126),Z557,Z557⟩,(R u82 Z1331 82),(R u112 Z2267 112),Z3613⟩,⟨(R (R Z776 u95 95) u111 111),(R u125 Z1483 125),(R (R Z2645 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3964,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,Z1855,Z3071⟩,⟨⟨(R u1 Z417 1),(R Z4049 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1210,(R u34 Z2125 34),Z3458⟩,⟨⟨Z611,(R Z4155 u57 57),Z611,Z611⟩,(R Z1388 u95 95),Z2336,Z3680⟩,⟨(R u82 (R u65 Z859 65) 82),Z1515,Z2690,Z3882⟩⟩,⟨⟨⟨Z261,Z3983,Z261,Z261⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z471,Z4069,Z471,Z471⟩,Z1234,Z2170,Z3498⟩,⟨Z632,Z1407,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735⟩,⟨Z934,(R Z1629 u31 31),Z2753,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z973 18),Z1751,(R Z2881 u55 55)⟩,⟨⟨Z323,Z4014,Z323,Z323⟩,(R (R Z1155 u31 31) u55 55),Z2018,Z3318⟩,⟨⟨Z542,(R Z4109 u103 103),Z542,Z542⟩,(R u18 Z1297 18),Z2233,Z3572⟩,⟨Z726,Z1445,Z2604,Z3814⟩⟩,⟨⟨⟨Z146,(R Z3950 u78 78),Z146,Z146⟩,Z1023,(R u98 Z1826 98),(R Z2962 u123 123)⟩,⟨⟨Z378,Z4034,Z378,Z378⟩,Z1189,(R Z2089 u57 57),Z3392⟩,⟨⟨Z562,Z4129,Z562,Z562⟩,Z1343,Z2276,Z3617⟩,⟨Z782,(R Z1494 u95 95),Z2655,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3969 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z1872,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4054,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1214,(R u34 Z2134 34),Z3464⟩,⟨⟨(R Z616 u80 80),(R Z4159 u57 57),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1392 u95 95) u123 123),Z2348,Z3686⟩,⟨(R u18 Z891 18),Z1527,(R Z2697 u114 114),Z3886⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z3987,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R u82 Z1109 82),(R u98 Z1942 98),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z512,(R Z4076 u57 57),Z512,Z512⟩,(R Z1259 u57 57),(R Z2193 u59 59),Z3515⟩,⟨Z638,Z1414,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3741⟩,⟨Z940,(R (R Z1653 u80 80) u95 95),Z2762,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3918 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,Z952,(R u34 (R u1 Z1663 1) 34),Z2782⟩,⟨⟨Z307,Z3997,Z307,Z307⟩,(R u82 Z1120 82),Z1962,(R Z3200 u61 61)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,Z1273,Z2205,Z3538⟩,⟨Z660,Z1426,Z2525,Z3773⟩⟩,⟨⟨⟨Z113,Z3938,Z113,Z113⟩,Z995,Z1769,Z2904⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,(R Z1176 u95 95),(R u112 Z2052 112),Z3325⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,(R u82 Z1316 82),(R u112 Z2255 112),Z3579⟩,⟨(R Z749 u31 31),Z1464,Z2623,Z3828⟩⟩,⟨⟨⟨Z172,(R Z3957 u78 78),Z172,Z172⟩,Z1037,(R u98 Z1837 98),(R Z2990 u57 57)⟩,⟨⟨(R Z400 u80 80),Z4040,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1197,Z2106,Z3433⟩,⟨⟨Z588,Z4143,Z588,Z588⟩,(R (R Z1364 u31 31) u59 59),(R Z2302 u61 61),Z3637⟩,⟨Z791,Z1504,Z2670,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,(R (R Z1900 u97 97) u103 103),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1222,(R u98 Z2154 98),Z3475⟩,⟨⟨Z622,(R Z4164 u126 126),Z622,Z622⟩,Z1399,(R u63 Z2394 63),Z3704⟩,⟨(R u82 Z906 82),Z1606,(R (R Z2721 u55 55) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R u34 Z1723 34),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z314,Z4007,Z314,Z314⟩,Z1130,(R Z1982 u55 55),(R u63 Z3265 63)⟩,⟨⟨Z528,(R Z4097 u57 57),Z528,Z528⟩,Z1283,(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨(R Z668 u78 78),Z1432,(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3942 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),Z1792,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z349 u103 103),Z4026,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1181 u95 95) u119 119),Z2056,Z3335⟩,⟨⟨Z554,Z4120,Z554,Z554⟩,(R u82 Z1325 82),(R u112 Z2262 112),Z3594⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3961,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R u98 Z1841 98),Z3007⟩,⟨⟨(R Z405 u80 80),Z4046,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1201,(R Z2115 u97 97),Z3451⟩,⟨⟨Z600,(R Z4151 u126 126),Z600,Z600⟩,Z1370,(R Z2324 u111 111),Z3654⟩,⟨(R u18 (R u1 Z836 1) 18),Z1510,Z2680,Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3980 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),(R u34 Z1911 34),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4065,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1226,(R u98 Z2161 98),Z3493⟩,⟨Z628,Z1403,(R u63 Z2401 63),Z3722⟩,⟨Z917,Z1623,(R u125 Z2735 125),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3928 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u98 Z1739 98),Z2873⟩,⟨⟨Z318,(R Z4011 u57 57),Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2014,(R u63 Z3271 63)⟩,⟨⟨Z536,(R Z4104 u103 103),Z536,Z536⟩,(R u18 Z1290 18),Z2226,Z3560⟩,⟨Z695,Z1439,Z2594,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3946 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R u34 Z1802 34),Z2948⟩,⟨⟨Z361,(R Z4031 u57 57),Z361,Z361⟩,Z1186,Z2065,Z3343⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,(R u82 Z1332 82),(R u112 Z2268 112),Z3614⟩,⟨Z778,(R u125 Z1491 125),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3965,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z1866,Z3086⟩,⟨⟨(R u1 Z420 1),Z4050,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1211,(R u34 Z2126 34),Z3460⟩,⟨⟨(R Z612 u80 80),Z4156,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3682⟩,⟨(R u82 (R u65 Z862 65) 82),Z1516,Z2691,Z3883⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3984,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1100,(R u34 Z1924 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z472,Z4073,Z472,Z472⟩,Z1235,Z2172,Z3500⟩,⟨Z633,Z1411,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3737⟩,⟨Z935,(R Z1630 u31 31),Z2755,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z1752,(R Z2883 u55 55)⟩,⟨⟨Z328,(R Z4015 u126 126),Z328,Z328⟩,Z1156,Z2021,Z3319⟩,⟨⟨Z543,(R Z4110 u103 103),Z543,Z543⟩,(R u18 Z1299 18),Z2239,Z3574⟩,⟨Z735,Z1446,(R (R Z2615 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨Z150,(R Z3951 u78 78),Z150,Z150⟩,Z1025,(R u98 Z1827 98),Z2965⟩,⟨⟨Z385,Z4035,Z385,Z385⟩,Z1190,Z2091,Z3397⟩,⟨⟨Z565,(R Z4130 u57 57),Z565,Z565⟩,Z1344,Z2285,Z3618⟩,⟨Z783,Z1500,Z2656,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3970,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,Z1875,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,(R u98 Z2145 98),Z3465⟩,⟨⟨(R Z617 u80 80),Z4160,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1393 u95 95) u123 123),Z2349,Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),Z1528,(R Z2699 u114 114),Z3895⟩⟩,⟨⟨⟨Z300,Z3988,Z300,Z300⟩,(R u82 Z1113 82),(R u98 Z1943 98),Z3195⟩,⟨⟨Z513,Z4077,Z513,Z513⟩,(R Z1260 u57 57),(R Z2195 u59 59),Z3517⟩,⟨Z656,Z1421,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3756⟩,⟨Z941,(R (R Z1654 u95 95) u128 128),Z2767,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3919,(R u1 Z11 1),(R u1 Z11 1)⟩,Z960,(R u34 (R u1 Z1666 1) 34),Z2783⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,(R u82 Z1121 82),Z1965,(R Z3201 u61 61)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,Z1274,Z2211,Z3539⟩,⟨Z663,Z1427,(R (R Z2537 u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3939 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z1770,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z340,(R Z4022 u103 103),Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z3327⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,(R u82 Z1319 82),(R u112 Z2256 112),Z3589⟩,⟨(R Z750 u31 31),(R (R Z1469 u31 31) u61 61),Z2624,Z3829⟩⟩,⟨⟨⟨Z175,(R (R Z3958 u57 57) u78 78),Z175,Z175⟩,Z1038,(R u98 Z1838 98),Z2994⟩,⟨⟨(R Z401 u80 80),Z4042,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1198,(R Z2111 u97 97),Z3434⟩,⟨⟨Z590,Z4145,Z590,Z590⟩,(R (R Z1366 u31 31) u59 59),(R u125 Z2308 125),Z3639⟩,⟨Z794,Z1507,Z2671,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3977,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z1905,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4062 u57 57),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1223,(R u98 Z2157 98),Z3488⟩,⟨⟨Z624,(R Z4165 u57 57),Z624,Z624⟩,Z1400,(R u63 Z2396 63),Z3706⟩,⟨(R u82 Z907 82),Z1617,(R (R Z2722 u55 55) u61 61),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z315,Z4008,Z315,Z315⟩,Z1132,(R Z1983 u55 55),(R u63 Z3266 63)⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,Z1285,(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨(R Z669 u78 78),Z1433,(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3943 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R (R Z1794 u97 97) u103 103),(R Z2911 u128 128)⟩,⟨⟨(R Z352 u103 103),Z4028,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1182,(R u112 Z2057 112),Z3337⟩,⟨⟨Z555,(R Z4121 u57 57),Z555,Z555⟩,(R u82 Z1328 82),Z2265,Z3595⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u125 Z1480 125),(R (R Z2642 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3962,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z1852,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z406,(R Z4047 u57 57),Z406,Z406⟩,Z1202,Z2117,Z3452⟩,⟨⟨Z601,Z4153,Z601,Z601⟩,Z1375,Z2329,Z3666⟩,⟨(R u18 (R u1 Z838 1) 18),Z1512,Z2681,Z3880⟩⟩,⟨⟨⟨Z244,Z3981,Z244,Z244⟩,(R u18 Z1083 18),(R u34 Z1916 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z455,(R Z4067 u103 103),Z455,Z455⟩,Z1228,(R u98 Z2163 98),Z3495⟩,⟨Z630,Z1404,(R u63 Z2402 63),Z3724⟩,⟨Z922,(R Z1627 u31 31),(R u125 Z2744 125),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3929,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2874⟩,⟨⟨Z319,(R Z4012 u57 57),Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z2015,(R u63 Z3273 63)⟩,⟨⟨Z539,(R Z4106 u103 103),Z539,Z539⟩,(R u18 Z1293 18),Z2227,Z3561⟩,⟨Z724,Z1443,Z2597,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3947 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u34 Z1811 34),(R u125 Z2956 125)⟩,⟨⟨Z362,Z4032,Z362,Z362⟩,Z1187,Z2077,Z3372⟩,⟨⟨Z559,Z4127,Z559,Z559⟩,Z1337,Z2269,Z3615⟩,⟨Z779,(R u125 Z1492 125),Z2647,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3966,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,Z1867,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,(R u34 Z2128 34),Z3462⟩,⟨⟨(R Z613 u80 80),(R Z4157 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1390 u95 95) u123 123),Z2338,Z3683⟩,⟨(R u82 (R u65 Z864 65) 82),Z1519,Z2692,Z3884⟩⟩,⟨⟨⟨Z276,Z3985,Z276,Z276⟩,(R u82 Z1103 82),(R u98 Z1932 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,Z1236,Z2174,Z3505⟩,⟨Z634,Z1412,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3738⟩,⟨Z937,(R Z1631 u31 31),Z2756,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),Z1753,(R Z2884 u55 55)⟩,⟨⟨Z329,(R Z4016 u126 126),Z329,Z329⟩,Z1158,Z2027,Z3321⟩,⟨⟨Z544,(R (R Z4111 u57 57) u103 103),Z544,Z544⟩,(R u18 Z1303 18),Z2243,Z3575⟩,⟨Z746,Z1447,(R (R Z2616 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨Z158,(R Z3953 u78 78),Z158,Z158⟩,Z1026,(R u98 Z1828 98),Z2977⟩,⟨⟨Z386,Z4036,Z386,Z386⟩,Z1191,Z2093,Z3399⟩,⟨⟨Z572,Z4131,Z572,Z572⟩,Z1355,(R Z2297 u61 61),Z3619⟩,⟨Z785,Z1501,Z2664,Z3862⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3971,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,Z1887,Z3111⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u98 Z2148 98),Z3467⟩,⟨⟨Z618,(R Z4161 u126 126),Z618,Z618⟩,Z1394,(R u112 Z2356 112),Z3697⟩,⟨(R u82 Z901 82),(R (R Z1549 u78 78) u126 126),Z2700,(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z303,(R Z3994 u103 103),Z303,Z303⟩,(R u82 Z1114 82),(R u98 Z1944 98),Z3197⟩,⟨⟨Z517,(R Z4078 u126 126),Z517,Z517⟩,Z1262,(R Z2196 u59 59),Z3521⟩,⟨Z657,Z1423,Z2488,Z3763⟩,⟨Z948,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2768,(R Z3915 u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
