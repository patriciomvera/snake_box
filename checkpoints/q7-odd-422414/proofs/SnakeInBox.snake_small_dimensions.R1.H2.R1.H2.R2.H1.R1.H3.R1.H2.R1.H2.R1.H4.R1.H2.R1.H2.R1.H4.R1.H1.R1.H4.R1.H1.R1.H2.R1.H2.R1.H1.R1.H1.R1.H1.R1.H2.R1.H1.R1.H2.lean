import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133053792796736) (lf 141838208024582) (lf 141838208024582)) (lf 126455515512999) (lf 129206509478091) (lf 66528306159669)) (node (lf 43433863667727) (lf 11142112669538808283150) (lf 63228026216531) (lf 3408159)) (node (lf 2080563207) (lf 7852204085) (lf 119311441666201) (lf 3539287)) (node (lf 8117288054694580748428) (lf 516143) (lf 132506789404841) (lf 3473791))) (node (node (node (lf 11208351879) (lf 1785946) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 6241787981) (lf 136355684073686)) (node (lf 113811198697607) (lf 62125695688745) (lf 1089990970819895442) (lf 3408175)) (node (lf 48932092911641) (lf 4362543157) (lf 121510733373595) (lf 3342691)) (node (lf 720663361889681550) (lf 178126521466952) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218878664843) (lf 12322848423588720590862) (lf 1121530463204868280)) (node (lf 7674638256168252850316) (lf 106114751783057) (lf 14832803989) (lf 3391803)) (node (lf 32437673615379) (lf 136901614182553) (lf 6376087583) (lf 3506539)) (node (lf 88521357631641) (lf 127007083520135) (lf 1080994218401956012) (lf 131951865233436))) (node (node (lf 24740957921293) (lf 11879686315) (lf 62127843385361) (lf 3219847)) (node (lf 7748434236364146507923) (lf 63225878454323) (lf 12617996332616565440534) (lf 3293509)) (node (lf 102815008776339) (lf 12550774941) (lf 15638257891) (lf 3178869)) (node (lf 1482921) (lf 14564335817) (lf 1990771) (lf 105565599039546)))) (node (node (node (node (lf 9799024774) (lf 1687630) (lf 9799024774) (lf 9799024774)) (lf 3288670247) (lf 129207314800843) (lf 16443662549)) (node (lf 113809185431691) (lf 792729753094504590) (lf 12470512453668838203410) (lf 3522847)) (node (lf 118207768879251) (lf 1515701) (lf 1117012018962530504) (lf 3391835)) (node (lf 18144022421519) (lf 35737953509409) (lf 136904835670185) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 136354072559706) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 15906480331) (lf 70926621024313)) (node (lf 7600842263877932630150) (lf 35737416605713) (lf 6241820755) (lf 3522863)) (node (lf 7969714099905612644488) (lf 4362543129) (lf 120960977551514) (lf 3457383)) (node (lf 87421510402190) (lf 14228750536) (lf 1941613) (lf 119856968712216))) (node (node (lf 5033287691) (lf 129205167055019) (lf 114912858267791) (lf 1941725)) (node (lf 5570224147) (lf 132504104607917) (lf 48934106587207) (lf 3522875)) (node (lf 50031738740763) (lf 1531963) (lf 1859683) (lf 3342701)) (node (lf 106113677910169) (lf 963883583378350214) (lf 13577380161132188991536) (lf 113260301500446))) (node (node (lf 918828892453707914) (lf 1450157) (lf 114912858284177) (lf 3350935)) (node (lf 117108525703317) (lf 7717937171) (lf 14430134423) (lf 3244363)) (node (lf 120409073901723) (lf 1581237) (lf 15503777959) (lf 3342709)) (node (lf 3154452519) (lf 14564270217) (lf 1666395641519816754) (lf 126456320278586)))) (node (node (node (node (lf 4764852231) (lf 133054732320846) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 981897982156300426) (lf 16443416757)) (node (lf 96217938927759) (lf 96768768655502) (lf 133605361361107) (lf 3260709)) (node (lf 118208171532435) (lf 3825623079) (lf 51133398278171) (lf 3539291)) (node (lf 86441664369572614550798358) (lf 11806492703664705503264) (lf 59930565173291) (lf 119856431841296))) (node (node (node (lf 92918464454791) (lf 1982578) (lf 92918464454791) (lf 92918464454791)) (lf 58827831877675) (lf 14027432077) (lf 13872528070710125068344)) (node (lf 82209907356971112272592904) (lf 91882494649641645491191848) (lf 14564368595) (lf 3359031)) (node (lf 7969822190145161560200) (lf 8120639513) (lf 1567303803253391388) (lf 3211625)) (node (lf 35736342749213) (lf 56630687948871) (lf 1639371844329504812) (lf 136349643374616))) (node (node (lf 10403045515) (lf 1053944579064430763) (lf 114363102445710) (lf 778303)) (node (lf 12013707411) (lf 132503030800529) (lf 52232641470535) (lf 3440961)) (node (lf 87421711769739) (lf 1414164371814563866) (lf 15705358563) (lf 3457393)) (node (lf 106113677861009) (lf 1646665) (lf 132507057856689) (lf 126454441230366))) (node (node (lf 43432789811215) (lf 1433647) (lf 1080978823360118984) (lf 3514795)) (node (lf 1677910035) (lf 133603213615283) (lf 66526426882133) (lf 3457359)) (node (lf 8043618172539944263826) (lf 1482909) (lf 62129454243913) (lf 3449251)) (node (lf 6912598055) (lf 50033081294923) (lf 16443662547) (lf 136351925076026)))) (node (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 11342766217) (lf 1679437) (lf 2040023)) (node (lf 113810124955787) (lf 26941189365777) (lf 133605092909203) (lf 3309863)) (node (lf 963857191877664902) (lf 1396149973103820822) (lf 12765570287955624935450) (lf 3514795)) (node (lf 88521357615255) (lf 12953526433) (lf 1630361895557480490) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 1695823) (lf 16712114361)) (node (lf 114910844690577) (lf 132503030849709) (lf 14832836821) (lf 3506487)) (node (lf 50029859676187) (lf 136901614280857) (lf 14832803997) (lf 3359083)) (node (lf 18143888220177) (lf 118211393167559) (lf 15906726061) (lf 119857237147676))) (node (node (lf 13624369291) (lf 1417261) (lf 62127843434569) (lf 8657969217)) (node (lf 14161207443) (lf 8855301943827363070096) (lf 12617996333166656897094) (lf 3178821)) (node (lf 120407060603027) (lf 102816283967642) (lf 1612345848116297798) (lf 3391859)) (node (lf 864779649745617040) (lf 14027399367) (lf 132506990739632) (lf 136350046027806))) (node (node (lf 43433863536651) (lf 25841409253391) (lf 50033618231379) (lf 3490065)) (node (lf 1677910023) (lf 133052988022930) (lf 12691900403601361141784) (lf 3408215)) (node (lf 10537361557) (lf 4362592303) (lf 13282160193960348811304) (lf 3359103)) (node (lf 96218610196615) (lf 58829174300683) (lf 16309182643) (lf 1572928))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 126455112851590) (lf 129207314784459) (lf 1675403390463148084)) (node (lf 81605370723237347941498886) (lf 97318524510375) (lf 50033618214931) (lf 3440927)) (node (lf 5838725143) (lf 7852171285) (lf 136903762043033) (lf 3178841)) (node (lf 1302559) (lf 516127) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 7315628109) (lf 2039929)) (node (lf 113811198828687) (lf 35737416622097) (lf 1089990970954113170) (lf 3440943)) (node (lf 84628054252200188107210772) (lf 3825639449) (lf 120410684874907) (lf 3359079)) (node (lf 87971601793174) (lf 1679561) (lf 129758144512170) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 129204361732267) (lf 12322848423038629232654) (lf 16443613405)) (node (lf 7674638256168252850312) (lf 132504104607919) (lf 9003002018649834406036) (lf 3440955)) (node (lf 50029859659795) (lf 1116998273120764072) (lf 6376054863) (lf 3539307)) (node (lf 88521357631633) (lf 127008023109831) (lf 1974385) (lf 136349911810076))) (node (node (lf 86321394720907) (lf 1417387) (lf 132505178595533) (lf 3227907)) (node (lf 86321931657363) (lf 63225475784723) (lf 14564384979) (lf 3342661)) (node (lf 120407194820755) (lf 1532077) (lf 15638257831) (lf 3228021)) (node (lf 1482925) (lf 15638077641) (lf 64329148555347) (lf 113262180548666)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 120410416439435) (lf 16443662517)) (node (lf 87420906365063) (lf 96768768688294) (lf 120410953392339) (lf 3178789)) (node (lf 87421443301511) (lf 12416622741) (lf 977398781112287384) (lf 3440987)) (node (lf 17044242358287) (lf 11806208975238511067168) (lf 1117020816129196200) (lf 102264245534736))) (node (node (node (lf 7305658333200028598407) (lf 1884262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 13758980237) (lf 66527500640313)) (node (lf 1187857) (lf 62126769446957) (lf 7852433491) (lf 3211569)) (node (lf 7969822190145161576596) (lf 8120705081) (lf 990912328639266970) (lf 3506535)) (node (lf 1318945) (lf 1630279) (lf 62129722712141) (lf 1245208))) (node (node (lf 2885902347) (lf 129204361715851) (lf 113813078204559) (lf 16376496348)) (node (lf 3422773267) (lf 132503030833297) (lf 48934106587159) (lf 3350935)) (node (lf 50031738707987) (lf 32439015923739) (lf 63229100089443) (lf 3285391)) (node (lf 106113677910161) (lf 1035941177416278150) (lf 13577380161132188794928) (lf 117658348077086))) (node (node (lf 1171471) (lf 15906250925) (lf 132505178595473) (lf 3416479)) (node (lf 810733705035423890) (lf 63225878437907) (lf 14430036119) (lf 3359055)) (node (lf 120409073868947) (lf 12953428125) (lf 1044962122311188646) (lf 3252619)) (node (lf 56628003282983) (lf 15638012041) (lf 1666395641519685682) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 136353267253326) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 1053955576194228362) (lf 1117027414004367540)) (node (lf 113810124972175) (lf 96218677297294) (lf 120410819158163) (lf 3309861)) (node (lf 118208171532423) (lf 3825524759) (lf 50033349713947) (lf 3244381)) (node (lf 86441664369572614550798350) (lf 96718788228421268019740704) (lf 1630362445917470794) (lf 1179664))) (node (node (node (lf 92919001325703) (lf 2031736) (lf 92919001325703) (lf 92919001325703)) (lf 32438747488267) (lf 15906611405) (lf 13872528070709319761976)) (node (lf 82209907429036952849072136) (lf 91882494649641645356941328) (lf 14832804051) (lf 3408183)) (node (lf 1269787) (lf 94300641436780481642561560) (lf 14832853205) (lf 3260777)) (node (lf 18144022437905) (lf 56630151012359) (lf 16175177963) (lf 86871887822876))) (node (node (lf 11476787339) (lf 1053937981860438154) (lf 113813011087502) (lf 210015311609918)) (node (lf 14161191059) (lf 132504104607889) (lf 52232641470487) (lf 3473729)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 16242229475) (lf 3482023)) (node (lf 725166411895472272) (lf 5973286983) (lf 132507057660081) (lf 128653464518686))) (node (node (lf 43433863553039) (lf 26941189349415) (lf 941365585509941392) (lf 3547567)) (node (lf 47830433718291) (lf 133603213598867) (lf 66526426882121) (lf 3490127)) (node (lf 8043618172539944263818) (lf 1417373) (lf 62129454243881) (lf 3187075)) (node (lf 56628003266567) (lf 58829979623499) (lf 16443662515) (lf 113262583201856)))) (node (node (node (node (lf 11208302727) (lf 128657222615126) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 5436448843) (lf 1990887)) (node (lf 113811198697611) (lf 62125695688749) (lf 133605361344659) (lf 3244331)) (node (lf 963857191810515078) (lf 1396149973103722518) (lf 12765570287405265141786) (lf 3162467)) (node (lf 88521357615247) (lf 12953460897) (lf 130307900334283) (lf 136349106503696))) (node (node (node (lf 756688309946753158) (lf 131957099724906) (lf 756688309946753158) (lf 756688309946753158)) (lf 10994736874783114616842) (lf 12322848423588720623686) (lf 16712016089)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 16443449557) (lf 3522871)) (node (lf 32437539397651) (lf 106115288604825) (lf 14832738461) (lf 3391851)) (node (lf 35736342732825) (lf 127007486189767) (lf 16175177933) (lf 1277980))) (node (node (lf 13624500363) (lf 3288703019) (lf 44535523123217) (lf 3162371)) (node (lf 12013756563) (lf 1466419) (lf 12617996333166656897046) (lf 3195205)) (node (lf 102814874558603) (lf 1581243) (lf 1612345848116297766) (lf 3424627)) (node (lf 864779649611399312) (lf 14564270279) (lf 132506990543024) (lf 105564793733166))) (node (node (lf 25840603750407) (lf 11142112670088899674150) (lf 63227757764691) (lf 3522833)) (node (lf 5838675991) (lf 1482805) (lf 136903762043093) (lf 3424599)) (node (lf 121506572230805) (lf 4362592287) (lf 13282196226605859799080) (lf 3383707)) (node (lf 127005338443943) (lf 58829979607051) (lf 1099011914909499570) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 117661569302606) (lf 1204359) (lf 1204359)) (lf 126455515504774) (lf 120410282221707) (lf 1675405039931916340)) (node (lf 87420906365067) (lf 97318524510351) (lf 63227757748243) (lf 3473695)) (node (lf 5838659591) (lf 12416622771) (lf 136903762026649) (lf 3211609)) (node (lf 18144022454295) (lf 4228243487) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 14027432139) (lf 70926621122617)) (node (lf 6420178585566483398790) (lf 62126769446959) (lf 1744981) (lf 3457327)) (node (lf 119307817394327) (lf 8120639541) (lf 120960977617098) (lf 3408231)) (node (lf 87971601793166) (lf 1745097) (lf 129758144315562) (lf 113259898847256))) (node (node (lf 1812062219) (lf 129205167038635) (lf 114912858300615) (lf 2007277)) (node (lf 7674638256168252833928) (lf 132503030849681) (lf 1761367) (lf 3473723)) (node (lf 32437673615371) (lf 1116998273120764056) (lf 6376054815) (lf 3178861)) (node (lf 106113677910173) (lf 118211393151111) (lf 62129722695729) (lf 102265185058846))) (node (node (lf 95118293082253) (lf 11611234445) (lf 114912858316945) (lf 3293443)) (node (lf 117108257235091) (lf 3959840787) (lf 14430134471) (lf 3211591)) (node (lf 102815008776331) (lf 1532061) (lf 128108608413863) (lf 3277173)) (node (lf 12081004712) (lf 14027399305) (lf 63228563054643) (lf 119859250413626)))) (node (node (node (node (lf 1543626759) (lf 128656685744206) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 129206509461643) (lf 16712114389)) (node (lf 96216999387271) (lf 792729753094504590) (lf 133605092925651) (lf 3195173)) (node (lf 118208171548823) (lf 1482901) (lf 1794139) (lf 3473755)) (node (lf 52228882915351) (lf 11806492703664705568816) (lf 1117024664621220008) (lf 105562780467216))) (node (node (node (lf 13745036271623) (lf 1917034) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 14832771277) (lf 13872528070710125199448)) (node (lf 44532435656719) (lf 62126769446953) (lf 7852466261) (lf 3244337)) (node (lf 7969822186296669536392) (lf 3825541145) (lf 120410617757850) (lf 3539303)) (node (lf 18144022470681) (lf 56630151028807) (lf 62129722712109) (lf 126454038577176))) (node (node (lf 5033385995) (lf 129205167022219) (lf 114363102478534) (lf 1056863)) (node (lf 5570453523) (lf 106114751733905) (lf 52232775720983) (lf 3375425)) (node (lf 50031738707979) (lf 1414164371814629418) (lf 194620672491619) (lf 3375473)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 13577380161131920359472) (lf 119857371365406))) (node (node (lf 43431850270727) (lf 1941677) (lf 132505178579089) (lf 3449251)) (node (lf 954862087519248530) (lf 11289920815357093109778) (lf 972895731106496662) (lf 3408207)) (node (lf 120409073868939) (lf 1581229) (lf 1908841) (lf 3375481)) (node (lf 6912548903) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 131953878499386)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 1053962173263995018) (lf 2040051)) (node (lf 113811198713999) (lf 1450033) (lf 133605361377491) (lf 3326245)) (node (lf 963857191877664914) (lf 3422871575) (lf 12765570287955625001034) (lf 3277149)) (node (lf 86441664369572614550765582) (lf 11806492703664302850080) (lf 1630362445917470762) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 15906480269) (lf 16712114409)) (node (lf 97317584773263) (lf 106114751783085) (lf 16443416787) (lf 3424567)) (node (lf 17044376608787) (lf 106115288703129) (lf 14832853197) (lf 3309929)) (node (lf 35736342749209) (lf 56630687883271) (lf 132507057873101) (lf 105563585773596))) (node (node (lf 13624270987) (lf 1053944578930204810) (lf 1712209) (lf 8658034801)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 47834326425623) (lf 3522881)) (node (lf 120407194837147) (lf 12550824107) (lf 16242262243) (lf 3506545)) (node (lf 864779649745649816) (lf 7047028807) (lf 132506789224625) (lf 131951999451166))) (node (node (lf 25840603750411) (lf 26941189349391) (lf 1080978823225868432) (lf 3383707)) (node (lf 2080579607) (lf 102266662445202) (lf 66526426882073) (lf 3342675)) (node (lf 8043618171440365453450) (lf 864793395117523100) (lf 66527500754985) (lf 3219847)) (node (lf 6912532487) (lf 58829979639883) (lf 134706483716307) (lf 117660629778496)))) (node (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 6241755211) (lf 1990871)) (node (lf 96217938911367) (lf 35737416622121) (lf 981902380739747986) (lf 3309867)) (node (lf 1253401) (lf 1396149972701069334) (lf 121510733439179) (lf 3260771)) (node (lf 88521357582479) (lf 106115221553312) (lf 130307900137643) (lf 85772107743256))) (node (node (node (lf 900803498022609030) (lf 133056611369066) (lf 900803498022609030) (lf 900803498022609030)) (lf 10994736881380184383498) (lf 12322785372643846045710) (lf 16712016057)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 14564368533) (lf 3211577)) (node (lf 32437539397643) (lf 136902151184553) (lf 6376087639) (lf 3441003)) (node (lf 35736342732817) (lf 113812943986823) (lf 16175177901) (lf 126454307012636))) (node (node (lf 7453250302387237781643) (lf 7315234859) (lf 62127843434513) (lf 3187075)) (node (lf 14161240211) (lf 3959857203) (lf 12617969311018801217558) (lf 3227973)) (node (lf 120407060603019) (lf 12550840477) (lf 1612345848116068390) (lf 3473779)) (node (lf 160532187676712) (lf 15638012103) (lf 132506722107568) (lf 1425454))) (node (node (lf 43432789794823) (lf 11142112670088899674126) (lf 63228026200147) (lf 3490073)) (node (lf 2080563219) (lf 3825639475) (lf 119311441764505) (lf 3473751)) (node (lf 10537361549) (lf 516155) (lf 136905372803303) (lf 3408255)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 2007157) (lf 128655746220096))))) (node (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 129206375243915) (lf 16712114419)) (node (lf 96216999387275) (lf 96218744414351) (lf 63228026183699) (lf 3490079)) (node (lf 87421443301523) (lf 1482931) (lf 136903761928345) (lf 3342681)) (node (lf 18144022454287) (lf 1581121) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 14832738507) (lf 66528305946681)) (node (lf 7600770206283894702214) (lf 62125695688721) (lf 5973385299) (lf 3506479)) (node (lf 6789122479188201341064) (lf 4362543145) (lf 120960977617050) (lf 3424615)) (node (lf 87971601760398) (lf 1745101) (lf 129207784521898) (lf 117657945423896))) (node (node (lf 2885804043) (lf 102816082649227) (lf 114912858300559) (lf 2007261)) (node (lf 1204243) (lf 106114751766673) (lf 52232775721043) (lf 3506491)) (node (lf 50029859659787) (lf 1116998273120665752) (lf 6375989279) (lf 3244397)) (node (lf 88521357598865) (lf 127007486173319) (lf 13577380161132188991568) (lf 105563719991326))) (node (node (lf 112710479126669) (lf 15906218155) (lf 132505178595529) (lf 3326211)) (node (lf 99516339658901) (lf 7718002739) (lf 118211661586583) (lf 3342663)) (node (lf 120407194820747) (lf 12953493661) (lf 15504007367) (lf 3309941)) (node (lf 1368103) (lf 15638143177) (lf 1666395641519816786) (lf 1523770)))) (node (node (node (node (lf 2617368583) (lf 131955220676686) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 129207314768011) (lf 16712114357)) (node (lf 113809185431687) (lf 96768768688270) (lf 118211795902611) (lf 3227941)) (node (lf 118207768879239) (lf 2007221) (lf 51133398278219) (lf 3490139)) (node (lf 86440483642843358226989070) (lf 11806492703664705568800) (lf 1925227) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 1966192) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 15906513101) (lf 13872528070710125199416)) (node (lf 44533509398543) (lf 62126769446929) (lf 7852499029) (lf 3309875)) (node (lf 7969822190145161576584) (lf 8120639529) (lf 1810525) (lf 3178857)) (node (lf 18144022470673) (lf 56630687899719) (lf 1639370194860736556) (lf 128653061865496))) (node (node (lf 13624254603) (lf 837765199746654346) (lf 114363102478478) (lf 1056831)) (node (lf 10403094675) (lf 132504104607913) (lf 48934106488855) (lf 3408193)) (node (lf 87421711769747) (lf 1414164371814629402) (lf 194621209395299) (lf 3441009)) (node (lf 106113677893777) (lf 1035945575865442438) (lf 132507057856721) (lf 1294366))) (node (node (lf 25840603766799) (lf 15906218125) (lf 132505178546321) (lf 3482023)) (node (lf 1237015) (lf 102816485367955) (lf 1777753) (lf 3440975)) (node (lf 8043492070650799079562) (lf 1581213) (lf 66528037642343) (lf 3424633)) (node (lf 3154436103) (lf 1663051) (lf 16443662563) (lf 133053390143546)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 12416524455) (lf 1053962173398212746) (lf 2040039)) (node (lf 96217938911371) (lf 35737416622125) (lf 120410953375891) (lf 3211559)) (node (lf 963853893275631750) (lf 1396149973103820838) (lf 12765570287955625000986) (lf 3318163)) (node (lf 86441664369572064459407374) (lf 12953526449) (lf 1630362445917274154) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 8707854109071898132620) (lf 16712114393)) (node (lf 114909770817679) (lf 97318524526737) (lf 14295916693) (lf 3473719)) (node (lf 32437673631771) (lf 136902151184565) (lf 14832853149) (lf 3342697)) (node (lf 35736342749201) (lf 12027664488512367419398) (lf 15906726093) (lf 113260167282716))) (node (node (lf 11476885643) (lf 1053944579064422538) (lf 62127843434573) (lf 8658034753)) (node (lf 12013723795) (lf 8855301943827497320616) (lf 52232641372183) (lf 3547567)) (node (lf 102814874558611) (lf 12550758555) (lf 1892455) (lf 3359091)) (node (lf 864779649745649808) (lf 5973352521) (lf 132506990739664) (lf 133051511095326))) (node (node (lf 43432789794827) (lf 26941189316623) (lf 1728595) (lf 3244303)) (node (lf 47830836387863) (lf 133053390684339) (lf 12691760790363645214744) (lf 3359063)) (node (lf 1286173) (lf 532543) (lf 66528037642313) (lf 3416479)) (node (lf 10847144907794660253702) (lf 50033081278475) (lf 16309313747) (lf 119859653066816)))) (node (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 7315497035) (lf 1892567)) (node (lf 113810124955783) (lf 26941189333009) (lf 1089988771796639890) (lf 3359023)) (node (lf 48929945346057) (lf 1515577) (lf 121510733439131) (lf 3309923)) (node (lf 87421577519247) (lf 630857) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 900812294115631238) (lf 136355146301546) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 12322848423588720623630) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 132503030849705) (lf 16443482325) (lf 3359035)) (node (lf 50031738724379) (lf 136902151184537) (lf 6376087631) (lf 3457387)) (node (lf 35736342700049) (lf 118210990497927) (lf 132507057627309) (lf 128653330300956))) (node (node (lf 15944059559947) (lf 7315267629) (lf 62127843418129) (lf 3195139)) (node (lf 14161436819) (lf 7717953587) (lf 12617996333166656798742) (lf 3260741)) (node (lf 120409073885339) (lf 1532085) (lf 1612345298024710182) (lf 3539315)) (node (lf 1417385) (lf 13490512009) (lf 1085497268139327664) (lf 136351119769646))) (node (node (lf 43433863536647) (lf 11142112670088899641358) (lf 63227623530515) (lf 3359007)) (node (lf 5838659603) (lf 7852171315) (lf 136903762043081) (lf 3490135)) (node (lf 121506572181645) (lf 4228341791) (lf 132506789404873) (lf 3441023)) (node (lf 127005338427527) (lf 120410416455883) (lf 66528306159701) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21163c982a70fb9 0x113a423c3e10751 0x9f2424c45307b2 0x1dec33f484b80de) (w 0x21363b886a28cff 0x213e415856f1065 0x113a428c77b0d99 0x215604a885388ca)) (q (w 0x1f9a36ac6730da9 0x14041d448578292 0x216e3bd869e90b3 0x194a42ec56f0c59) (w 0x1db242fc6750ef2 0x1dec3bc48618ef6 0x21963bd86be90c7 0x77437087170d25))) (q (q (w 0x1dc436848678742 0x21a633787288da3 0x218c3b6486b8abe 0x1a7a436c65310c7) (w 0xa041c9886f90a2 0x21843584871854a 0x21ce204852490c3 0x211a43ac4950a49)) (q (w 0x21e62288877884a 0xea243dc77b0e99 0xaa232c46508d2 0x1a2243ec44707ca) (w 0x1dac3a3487f8ce6 0x16be1d085af0dba 0xa4a440c7190cf1 0x7c413d48838492)))) (q (q (q (w 0x14942fa85a0910b 0x216e42d874c8beb 0x221e3ee82a50725 0x1e12444c7830ca5) (w 0x1a24445c6530ce6 0x1a943a986848d13 0x223e08581a6911b 0x2082448c3830f8d)) (q (w 0x64a449c8170a7a 0x21e422948958292 0x20842a087ce90f3 0x226611a827c912f) (w 0x173244dc1b70f25 0xbcc004462b8c56 0x227e1958316913b 0x175a450c8650d99))) (q (q (w 0x16cc2d048a38b66 0x229e19a81e4914b 0x692454c10d034d 0x1d4c37848ab8146) (w 0x22b6167839c8de3 0x1a9c379c7190de5 0x22c633686b4915f 0x22ce0ac815d0011)) (q (w 0x1b0245ac6710d8d 0x22e634088b78eee 0x1f9a45ac8b50e1d 0x125c00448bb86ca) (w 0x1dfe3bf8652917b 0x229a445c88b0d75 0xffc29448a78676 0x13f442c48bf8a6a))))) (q (q (q (q (w 0x230633786a490b3 0x2022461c6d304fe 0x205a462c0090132 0x232646288c78a86) (w 0x6940d18107021a 0x28c3ee48cb8392 0x14b2467c809119b 0x102c02e48bd917a)) (q (w 0x5c202ec8090012 0x220b8c173000e 0x23460b1817382ce 0xc6a469c77b0d61) (w 0x2356419863110c2 0xc6c46bc8d30d99 0x236e33886b891b3 0x1a0c37dc7710df5))) (q (q (w 0x1bda46fc4df11bb 0x1a0a470c76d0ef6 0x1d4c3c048e39162 0x9fc352c6530d4a) (w 0x1aa633986a891cb 0xa3a473c6fb0ddd 0x14d41d442418482 0x1a1e338868691d3)) (q (w 0x20ca37bc8510ded 0x23b63fc88eb8656 0x77435e87750d19 0x23be15d81e48d7b) (w 0x594478c0990349 0x23d615a81e491e7 0xe8247bc0a3051d 0xdb40f248f98db2)))) (q (q (q (w 0x774334869491f7 0x1a5606c85268cd3 0x68a47ec0970349 0x24060b088ff820e) (w 0x23d2481c5450f9d 0x58400448f58576 0x924145490582ca 0x59404b81a8920f)) (q (w 0x1f6e1c087da9213 0xe563fc88d90729 0x6a2485c3770ff1 0x22dc359490d8146) (w 0xc74488c34f121f 0x24560b181a29227 0x1c2248bc77b0dd5 0x1be637c89198eee))) (q (q (w 0x15720c7c8e3031d 0x1bc4342491b8e4e 0x246e336891a923b 0x20ca48fc6551065) (w 0x1ad2490c7f90cae 0x248e13f884d909a 0x1de2492c40b0a49 0x1de6329839110a2)) (q (w 0x20063fb84811001 0x3b2493c56f0ab9 0x5ee06784c102f6 0x1f4a494c903102d) (w 0x152c416492b8a96 0x2082497c831125b 0xa3a498c7bb0272 0x652499c09b048e)))))) (q (q (q (q (q (w 0x24d61c2827f111a 0x176c2ec83e30b15 0x1f4409b87bc926f 0x1c643c149398fd2) (w 0x24ee34481948f07 0x177249ec91f105d 0x1d4249fc3e107ce 0xe9c23a49418cde)) (q (w 0x213c2e34943874a 0x42c0838172928b 0x11424a3c1a7034a 0x7841a24949878e) (w 0x17f446a4345868e 0x20ac2a881f10bf6 0xd1e328864d0c36 0xe4a4a5c2a30725))) (q (q (w 0x194432682a31186 0x216e42d85c89187 0x1b0c4a6c7710eb5 0x1dee3bd8756929f) (w 0x254608681c10345 0x1ce61c788510e71 0x149c29684270825 0x254e10e82d490a3)) (q (w 0x230a4aac3c50055 0x2164276495783e2 0x42429683ff0896 0x1dec3a64959892e) (w 0x1d643bb86b292b7 0x257e11283ec92bb 0x224b0c1c9128d 0x102c4b1c1130222)))) (q (q (q (w 0x5ca4b2c52d0352 0x69c0d280d50226 0x6a4274896482e7 0x259e366838e92cb) (w 0x22861c788a1069d 0xa044b4c84d062d 0x2136426828092d7 0x1944173823512d5)) (q (w 0x17b4268855e92d7 0x19ac33787590e52 0x94a268c6b30d6e 0x25be1ac896d84c6) (w 0x224c40481690132 0x25c626285431206 0x26404f890512dd 0xd64029896c92e7))) (q (q (w 0x202429f882092eb 0x25d44b9816912ef 0x25e63b9865a92e7 0x25ee0ee80010d16) (w 0x23124bec22f046e 0x25cc179897f813e 0x25ce30e88c71012 0x21424c0c7770eb1)) (q (w 0x20840048163092e 0x14fc4638097013a 0x260e46787dd0872 0x1acc31884cd0631) (w 0x1d6433a866b0eda 0x1d5e328864d0eae 0x131c18c88610c61 0x19343ab85eb09a6))))) (q (q (q (q (w 0x25c43f344c78ca2 0x218616d875785ce 0x1eaa4c2c2350501 0xc724c3c8cb0662) (w 0x257632885e912ba 0x233c1388861102d 0x18544188929118e 0x1d643bb872490c3)) (q (w 0x135c2f6855f1313 0x134418e44d389a6 0x23b24c5c4d309a3 0x3b24c3c833130e) (w 0xfa401f498d897a 0x20e430f881e807f 0x185c30c8818931f 0xcac3fe4819931e))) (q (q (w 0x186440e498f907e 0x187440f481d8c2a 0xe4240ec81d1086 0x240fc27d10de) (w 0xf3232dc65d0cb6 0x1c08b465d87b2 0x7140d248438006 0x22dc392486f82aa)) (q (w 0xcc4173881c9323 0x6a240ec31b063a 0x9c22849939086 0x58c34a81a8932b) (w 0x265e0b389928d2b 0xb9c1a6890f0639 0x114c32e844e9333 0x42c004840b0cbb)))) (q (q (q (w 0x98412a499b820e 0x267e3bb86a0933b 0x267414849a18d82 0xcac3d849a38526) (w 0x8d43ef47b18652 0x5a429347df8fe2 0x269e23383a8934b 0x26a632882e706a5)) (q (w 0x1b224d5c1f10501 0x27c45e46738ce6 0x3bc0d446c98812 0x26b60f8855e917b) (w 0x1ada4d7c09f034d 0xd643f349b18cde 0x114a4d9c2db05ce 0x4444b188c5081a))) (q (q (w 0x26d621c84eb0226 0x26de02b80590b4d 0x23b419881c90f55 0x102422949b99066) (w 0x18744d988309377 0x176c1f18472937b 0x1542d349bf8bb2 0x102440449c180a6)) (q (w 0xe4a4e1c8c71126 0xd6c3f349c58656 0x16cc2d149c785ce 0x2114115882f1393) (w 0x19b4351827f0502 0x1f740f883170d6a 0x11744a249cb8ca2 0x19342d485b3105e))))))) (q (q (q (q (q (q (w 0x9241a687e6928b 0x1b044a285a30456 0x1acc33a866b0e9a 0x186432883170d62) (w 0x270c30f861d0aa6 0xe6411481e4939b 0x13b41ee83df06d2 0xd324e7c63309de)) (q (w 0x273c3b686750d7e 0x1f9c4df882f109e 0x167412482850486 0x20cc328864d0456) (w 0x272c4e681e70c32 0x18742a9882b00d6 0x270c40487930c3e 0x18cc08f80b2939f))) (q (q (w 0x1ac43b786790632 0x213c33a866d0ce2 0x1d343a7875508ba 0x16cc4a28295105e) (w 0x79c4e785a30516 0x149c29983a9139a 0x272c04e8009092e 0x19340e487ab138e)) (q (w 0x20cc20185530ca2 0x20ac404861d1062 0x6ac0d4806b0c3e 0x103c4b181a31372) (w 0x1e4c4e184090c32 0x19d4375843c8cf3 0x2514417874d08ba 0x21ec375474f8b66)))) (q (q (q (w 0x213c157843d0b9a 0x1d3c2eb882f08ba 0x13b41d583dd07b2 0x14dc1d481db0a02) (w 0x2424b85270a66 0x1fe44ab87dd013a 0xfbc32687930cf2 0x187c41588090806)) (q (w 0x26e40d581a900d6 0x186420789630346 0x1b4a21ec9c30812 0x21c441746798cde) (w 0x19342d185db0456 0xa9449146d38ca2 0x16cc4de882f062e 0x1f740f886d30b3a))) (q (q (w 0x24405a80b70ff2 0x6ac4dc843d0396 0x258c0d481a300d6 0x1864328840f1056) (w 0x270c30f861d0aa6 0x1b4e4e387f8887b 0x7c44e587931186 0x28c04981ab1372)) (q (w 0x6a40d1806b119e 0x18644158831136a 0x270c30f861d0aa6 0x10f621e89770872) (w 0x1bae40485470f9d 0x1eaa3a7c8970812 0x272c276833110b2 0x1ac045809d0046))))) (q (q (q (q (w 0x20ac30c88330aa6 0x148c20189630c3e 0xb9c02c81630012 0x1d3c21e81690fce) (w 0x1dbe4e1861d1062 0x18c4438c5fd0c95 0x19343a6876d128a 0x230e30c88330c3e)) (q (w 0x248e0f3822b0525 0x1ac435f831706a6 0xa414849cd8ca2 0x13bc276839b139f) (w 0x230e4e686751186 0x154c3c981db1396 0x258c30f882b0266 0x20240aa85210a46))) (q (q (w 0x1640b180090812 0x10f40b487e705ce 0x5cc4dc861d1062 0x1d3c4e186190ede) (w 0x194432688a093a3 0x1cc46187dc9143 0x7240e589d10f26 0x6ac4dc88a10ff2)) (q (w 0x24173876f02e6 0x5a40b188090fce 0x186420485230a42 0x258c30e88310266) (w 0x1d3c4e1843d00b2 0x230e1cd82908edf 0x19ac11586c11351 0xc5c15d86b3051e)))) (q (q (q (w 0x194446181e70406 0x187441881330c3e 0x5d4002819b1386 0xd243b78059038a) (w 0xc5a461c74f087a 0x1f740f889119222 0x10f409986511186 0x270c30f882b0e9e)) (q (w 0x27461c787f89187 0x6ac328864d1186 0x92414748c38d9a 0xa8c4eac7dd13a7) (w 0x19443268393052a 0x85410f895493af 0x275c1ad87f892ab 0x1b340cd81ab0f26))) (q (q (w 0x221a4ebc74f087a 0x2e43fc882f13a6 0x11444eb81cb08d6 0x19443268905078a) (w 0x6ac3b789771386 0x1b343a7843d0336 0x1f9c17388c2910f 0x270c30e8831110e)) (q (w 0x230e0f887dc910f 0x194417389cd062e 0x220c3ee49cd8d62 0x27661af81e493af) (w 0x274c2d189550b72 0x19e43a849558492 0x1fe415285cb0726 0x16a42d9835b105e)))))) (q (q (q (q (q (w 0xd5c328864d0b46 0x114422a89550fba 0x27343f38905078a 0x6ac0cd88870cea) (w 0x187c41581330aa6 0x1644b1861d1062 0x25dc3a789c3087a 0xb9c3f346798ede)) (q (w 0x27c4e589050ea3 0x69c03580a30126 0x187c41585530cf2 0x1644b1861d1062) (w 0x25dc3a789c3087a 0x87c09746798ede 0x1eac1b681e510b2 0xcc44dc839d06d2))) (q (q (w 0x100433c831f11da 0x20cc4b1876f12ee 0x10f402c89c30c32 0x16cc325443d8e9e) (w 0x1d3e17388a08cf3 0x1b264b280990d91 0x11d23b7c6191371 0x16841de842f0b66)) (q (w 0x242a98453089e 0x66c30a86171012 0x231c21e816702c6 0x228632485a0910f) (w 0x185444385290aa6 0x26e40e5843d0c2e 0x2114425476f8ede 0x26a43f382490fba)))) (q (q (q (w 0x1e4c328869f0d7e 0x192429249558456 0x115422684e512cb 0x270e2d4864d0b8e) (w 0x1f9c18e82491185 0x25540c68137138e 0x270c3a686750d62 0x20242d9882f109e)) (q (w 0x154c2a385a70b42 0x194441887cf0f76 0x20ac30e8619087a 0x7340e889290c3e) (w 0x20cc3b783310f56 0x6363b789290c32 0x23b23b7c32b0f8d 0x26e2461c9290c32))) (q (q (w 0x25560c688c30c46 0x141c09683eb0c81 0x127c1d480d901a6 0x14a445f85330c86) (w 0x221c2d088090a5a 0x18640e38553118e 0x20cc3d586170c2a 0x230c4aa87f90652)) (q (w 0x63618f843d031a 0x93c1f5c09d0011 0x258c0d1816902c6 0x16842dc817300a6) (w 0x187430f85530b4e 0x2556480824e910f 0x93c32480570a51 0x6924e1c5a70b42))))) (q (q (q (q (w 0x270a4e9c05700a6 0xe741ad836911ea 0x23124e1c5a10b72 0x26404f80a312aa) (w 0x16e419487ab128e 0x63421e85a70b42 0x251e46388091252 0x255630b86150aa5)) (q (w 0x251e3fc894711da 0x27c4628163130d 0x20cc19887ab12c2 0x20244a389c312aa) (w 0xc7c21e88c71252 0x154c4e148c5831a 0x186430f861d11da 0xc7c21e818d118a))) (q (q (w 0x15c051824e831b 0x26e40d181a706b6 0x16842dc8619136a 0x25dc44b843d0b4e) (w 0x154c476818d1126 0x224c30c861f0c3a 0x1d3c3f3418d831a 0x66c22983c5120a)) (q (w 0x25dc44b818d0266 0x224c30e8831087a 0x1e4a462c1ab0ff2 0x1ac467809312ae) (w 0x6340d588c50352 0x25dc44b89b50872 0x1fe4449861f1056 0x28c482824e918b)))) (q (q (q (w 0x68c0d38057013e 0x225c4da88c5128f 0x16842dc85a712ee 0x224c30f861d0aa6) (w 0xee423a48c5887a 0x272a4e1c453089e 0x270c03580a3138e 0x20ac41889470396)) (q (w 0x25dc44b818d136a 0x16dc2d985b90b4e 0x187c30e85530b42 0x2316462843d1126) (w 0xb9c2e5895b0bd9 0x1154418882f108a 0x16cc3f38567089a 0xd642a485530b52))) (q (q (w 0x11dc32685a70b4a 0x251e462843d0a5a 0x1d641c986d30bd9 0x1a8433a866b0d9a) (w 0x20bc422827d0d3e 0x119c328864d1062 0x154c1d48567089a 0x11dc45f818d0a92)) (q (w 0x10f429485330a5a 0x251c11588a1118a 0x233c464849b01be 0x24c29685290d92) (w 0x1ac0cd809f0146 0x10e40d588c5087a 0x244e7824e8d93 0x14a434a899702d2)))))))) (q (q (q (q (q (q (q (w 0x11d429981c70172 0x16e42d985b70752 0x113c1ec85a70b42 0x14cc47446d388a6) (w 0x17dc474c5251143 0x1b4c4aa85670c42 0x1b4e229844f07b2 0xf6436984e511d1)) (q (w 0x10f43648453089e 0x234429646c9918a 0x2732369c4e5077e 0x1e4c3f3894510f6) (w 0xa0c05f88091056 0x13b41f083e90056 0x664034824f0012 0x4cc0b3816902c6))) (q (q (w 0x20c430c818d0a5a 0x1b4c2dc85370d92 0x14d429985a10752 0x187430f85530b4e) (w 0x6a2015c43d118a 0x2314015851f09d2 0x1d344a287928057 0x27343fc86750396)) (q (w 0x63441587e70e9e 0x168441886190356 0x4cc30e861f0aa6 0x10f4015852902d2) (w 0xae3648809118a 0x14a20c6c8c71011 0x66c2d081998c92 0x187c30e802b0aa6)))) (q (q (q (w 0x231421e86c9031a 0x211442d827c8057 0xa0e328864d0fba 0x284004849712c9) (w 0x16a411588c50506 0x169c029806b0dd6 0x16842d9882f109e 0x186421e861d0aa6)) (q (w 0x1b2601589290c3e 0x240b584970a59 0x1b2404a808f049e 0x1bac2d085b9118a) (w 0x18742a985a700a6 0x10f401589290c3e 0x216e32889aa8d93 0x21ee29285330751))) (q (q (w 0x1b2422984e50772 0x154c2d085b70dd6 0xac494861f0c3a 0x21ea015c8c5087a) (w 0x168427283b90b6e 0x187c30e855308a6 0x231421e89290dd6 0x21ee01380088d93)) (q (w 0x114c4a2c8870319 0x69c0b3816310f6 0x231421e86c9034a 0x10f44a246c98056) (w 0x68a4a2c02b118a 0x58c296894781b2 0x251404f88871192 0x1b2401588c5087a))))) (q (q (q (q (w 0x16840cc88c48057 0x24a430f861d0aa6 0xa0a0ccc43d0056 0x23c050882f109e) (w 0x8ac30c86eb00d6 0x16cc2d486c90b4e 0x187c30e85530b42 0xa0e21e802b1252)) (q (w 0x1134443c3e109d9 0x14cc464c3a90772 0x2424b80d50a4a 0x14c2db81990506) (w 0x18742a985a70b42 0xac49486eb0c3e 0xae21e88c50d92 0x14b40b5826304a9))) (q (q (w 0x166444d87388333 0x20b447687cf0ff2 0x1864328864d06b6 0xac30f882b125e) (w 0x254141c9290c3a 0xfbc131825504a6 0x1bac015822b0332 0x6664948897092e)) (q (w 0x3d40d681f10729 0x23b43e787bb0fba 0xa541cac6510c9a 0x186405280c5087b) (w 0xfa4223861f1056 0x112c1ac80d709da 0xd8c03485330752 0x14dc1ad81d507fe)))) (q (q (q (w 0x66437589590f56 0x2424b816b0a4e 0xc62052c8971252 0x226c07a838f11ae) (w 0x25447687cf0ff2 0x1eac16d835b014a 0x19340b5895906b2 0x66449486190ca2)) (q (w 0x29637588970012 0x66629b88b30a4d 0xcc407a818f0631 0x216408484ec831f) (w 0xb9c09b818e83ab 0x1f3c3f387bb035a 0x25aa364c8331062 0x1b243d5473983e2))) (q (q (w 0xffc22580a503aa 0x187430c86eb0ca2 0x24a424b819900d6 0x2322052c8970012) (w 0x149406a85330a6a 0x2424b80a50a5a 0x29637588971252 0x11342998535108d)) (q (w 0xcc439c41998a4a 0x1b2632886c89167 0x25bc462c30705f1 0x148429b86c91193) (w 0x187430c88970056 0xa8c3fc46c99252 0xd6c3ee8793072a 0x57c37580a1011e)))))) (q (q (q (q (q (w 0x149c30f882b0c32 0xffc42c87ab0d92 0x1bac05083c50332 0x138c03580a5000a) (w 0x63a1cac8971252 0x20cc41887e705ce 0x6cc3c9418f8ca2 0xe543e7818f11af)) (q (w 0x1eac36485270266 0x138c0cc83ff10b2 0x1ac30e8619112e 0x23c49483c5000a) (w 0x63e37580a50142 0x20c43f388b30fb9 0x1d620ccc82d1066 0x8d42f6885b133e))) (q (q (w 0x20c43f387dd05ce 0x25f21cac92f105a 0xc5c14f80fd064a 0x1acc42d827f063a) (w 0x17b43ac866b0d42 0x79214fc1f10ca2 0x81c271c35f06c6 0x16a443846c992fa)) (q (w 0x1d642ca88718bce 0x216c350866b0e76 0xba44ba851f0d92 0x1e4c14f82db05be) (w 0x20b441988310fba 0x2c4978619112e 0x13b423b8395011e 0x28400f83c5031e)))) (q (q (q (w 0x20ac03586eb014a 0xac494861d0c3e 0xd7c17c400b8f9e 0xe540c7c975014b) (w 0x26c02a852d08ee 0x1ac005800700a2 0x187437588970056 0x2e494861f1056)) (q (w 0x114c20585231191 0xa7e30e84e5092e 0xea41dc888708a1 0x149c17c853301ae) (w 0xe5630e88bf06b2 0xea432584670b81 0x43c075451f8c26 0x255a364c4ed0986))) (q (q (w 0x1f3c3c987f90366 0x24a430f882b1186 0x22ce0378792910f 0x1eac44388c98f9e) (w 0x170423586c910b2 0x114c1ff851f0c96 0x2c1e28451112e 0xac37586190c3a)) (q (w 0x10f411446c99252 0x19bc394855b0ada 0xc6c3d583450d6e 0x3bc08780250032) (w 0x230c36484bb09da 0x11441ff85210a3e 0x5ac00483c508a6 0xd8c0f28253072a))))) (q (q (q (q (w 0x19441b2835b06be 0x7c430e892f0c32 0xa7c30f882b0fba 0x24a444b86eb0016) (w 0x5ac29340198056 0xea40048533068b 0x11441ff83b9078a 0x1bac44b8929089e)) (q (w 0x43c00443958016 0x21640ea84ed087b 0x225c49483ff088a 0x102c29641d58dd6) (w 0xac14f801902da 0x2c37588971252 0xee445089248033 0xa7e205845309ca))) (q (q (w 0x114c29283b91141 0x2074487834c8d93 0x1f5c3e282e7046a 0x66407788b30ca2) (w 0x21dc23487ab09da 0xea41dc845103aa 0x187430c89030a66 0x7c4015882d053e)) (q (w 0x6430f882b0fba 0x24a400586c907fe 0x1cfa0ccc6eb112e 0x1f5e36281d58ea6) (w 0x8d44d4881d8b32 0x4cc443c8310fce 0x1b241f781990a4e 0x20ac49786eb112e)))) (q (q (q (w 0x24a4005861d0c3e 0x643ee802b105a 0x77c0f0851e8033 0x14741d4887d0402) (w 0x114c228800907fe 0x13a427284970916 0x187c30c802b0032 0x1bac005829f0c3a)) (q (w 0x192a00cc929112e 0x147c2e08199861e 0x192a100c3a908ce 0x98c309828f04d6) (w 0x806228820103c6 0x1864272848b0a3a 0x80228fc3ff0c3a 0x187430c83a90772))) (q (q (w 0x98c134828e8403 0x268c1ab82929167 0x13b406a8009004a 0xa7c015864b0976) (w 0x6449486eb0016 0x952461c8970a4e 0x17042e9828f06ae 0x149c14f84451186)) (q (w 0x225c1ff82010a3e 0x22cc01589290dd6 0xa3a100c00b0032 0x95410188c3842a) (w 0x11441ca83c51346 0xa7c30f88b30402 0x1bac00580190a3e 0x8060158929112e))))))) (q (q (q (q (q (q (w 0xa4c10a80250405 0xa0c12a4395851e 0x13b41ca822b04c6 0xee4228887708d2) (w 0x147c10085330752 0x187c01583ef07fe 0x225c375800b053e 0x1b2200cc0191252)) (q (w 0x64100c45309ca 0x24a444b86eb0016 0x6602b82928017 0x26c439442839346) (w 0x147e328855f062e 0x7c4364c2830fb9 0xb9c28f86eb83ce 0x20c43f3854b1372))) (q (q (w 0xf14482882d1056 0x187430f86190056 0x13ac0d381a90756 0x1b4c1d4451f8016) (w 0x25dc29285330a6a 0x1396272800b0a3e 0x147e325830f0c25 0x10541d384270852)) (q (w 0x1b4e30e86190056 0x152c01488870d91 0x20b441588310012 0x164369816302d2) (w 0x6a409984e507de 0x187c005802b09d6 0xda40f244e58c3a 0xa0c45981f90e53)))) (q (q (q (w 0x221c3a787dd0ff2 0x5cc2a581ab1372 0x20ac41887e70012 0x187c30c802b105a) (w 0x58c0b481330c3a 0xb9c1a7474f8016 0x240e11a8596912f 0x8d42cb87d706a1)) (q (w 0x1643a786d2921f 0x2941ac46d387de 0x166411a87e70e9f 0xc64359866b0e76) (w 0x26f44c387dd0a96 0xe54416882b1062 0xac328800900b6 0xfbc30e861f0c32))) (q (q (w 0x6a4089811101de 0x1cea369c6d30016 0x24be35989298eee 0x25160d484e90a59) (w 0x1f9c17386eb1221 0x5a40b9882b1372 0x25dc41889450266 0xac32886d308a6)) (q (w 0x187430f86190016 0x1244292417389ca 0x17c432544e58a66 0xea429a842f0a4a) (w 0x1f5c2ca44e589ca 0x1f742a5823506a2 0xf1c2d482831056 0x243f3864b0052))))) (q (q (q (q (w 0x4cc0b38169096a 0x149434a8529093e 0x20b427288a11062 0x1944229844f07b2) (w 0x634449800b0056 0x152c44344e582e6 0x20ac27283ef0bc2 0x20b414187dd0266)) (q (w 0x2c0d481690056 0xbd2369c1731126 0x1f5e2fd82f5860e 0x1b4c41888878c12) (w 0x15441d481690a46 0xa41e383bd0352 0x241ff802b10f6 0x634205800b0d2a))) (q (q (w 0x1b4e27281731126 0x21f429188870751 0x1a5400483ff0352 0x165a43ec4510816) (w 0x192c33585a90e76 0x235418d85fd0d66 0x266c3d584f50662 0x8d40f8887d01de)) (q (w 0x194432689a30fba 0x63420583ef0016 0x20cc369882d1126 0x139401585510c2a) (w 0x5cc3f3861b1056 0xc6c26b855c90fb 0x1db433a86b10e46 0x119c417884f0c5e)))) (q (q (q (w 0x1f5c2fe86090752 0x6a40d385231372 0x193443e81e7004a 0x1a5400483ff0ca2) (w 0x1144449840b0016 0x20cc0b9818d0da6 0x139401585510c2a 0x170226bc61b1056)) (q (w 0x25bc32584671166 0x12442fc85f10752 0xac26b81690a4e 0x139420583ff0016) (w 0x63436984511126 0x11ac0ed44d782e6 0x22ec1b1835b0b82 0x42c24f84b50c96))) (q (q (w 0x5a40d281a90a4e 0xd322f8c6950692 0x19bc36285f985ce 0x1f7411a85970e7e) (w 0x9542e085d3051e 0x194432585a904da 0x139420583ff07de 0x1144015882d1126)) (q (w 0x5cc3f3818d0da6 0x1f5e25a849e8e47 0x1cfc33786c51351 0xa3c3ee82350b2e) (w 0x16a42de85d304aa 0x634272840b07de 0x1f9c015882d1126 0x1604310466f82e6)))))) (q (q (q (q (q (w 0x7941ba82cf0bb2 0x221e17384c690fb 0x19bc43e836d11da 0x55409985fd0fce) (w 0x20cc30887d70a4e 0x11442f887230c1a 0x102c34a80090da6 0x224c0c684e507fe)) (q (w 0x20c4015800b02e6 0x23b41c6466f89ae 0xd4435f86750d9a 0x1f743fc8235054a) (w 0x194432688b306da 0x2ea35fc02b105a 0xdd401881cb059a 0xffc35f806903ca))) (q (q (w 0x102c00586950012 0x1f9c2728893031a 0x19bc23a882f02e6 0x4cc1d286110c1a) (w 0x1c8c3eb852702aa 0x2436984510be2 0xac0c683ff0816 0x139434a84d71062)) (q (w 0xc600581731126 0x1bac2a584d312b9 0x184c30b882b05ce 0x1f5c2938031061e) (w 0x17c43f387230bfa 0x1b4c22884d71062 0xffc00586950012 0x224c0c684e50816)))) (q (q (q (w 0xc6015882d02e6 0x79c269c9a30fb9 0x1eac27a88d5068e 0x1934310899b0be6) (w 0x1474205802b0ca2 0x26e441985fd01de 0x14840d2818d0352 0x5cc44984e50062)) (q (w 0x221c41843478016 0x20cc4dc83470c36 0x13940188521034a 0x5cc3f388930016) (w 0x7c426943478bfa 0x152c4ae84d383ce 0x1854415883105ce 0x102c2fe83470c2e))) (q (q (w 0x6a4077802b105a 0x2c27280310a42 0x5cc3f3818d1126 0x152c26984d0868f) (w 0x1854415883105ce 0x20b420586510c2e 0x14840d480ef0056 0x224c00584e50062)) (q (w 0x13460b987e7031a 0x14840d480d705e9 0x224c00584e50062 0x15442fd44d382e6) (w 0xa3c3ee44d78c36 0xd3412a82350be3 0x1b04416839b06da 0xb9c18c86b30cd6))))) (q (q (q (q (w 0x26e432887e71062 0x2408381db01de 0x15541f1856b004a 0x114423481a50816) (w 0x134c26b86210776 0x1344015851d068e 0x63400585210352 0xc429b84e51142)) (q (w 0x11421a3c1731126 0x11a40ed44d188ce 0x17443d810b08a2 0x2284463835501ae) (w 0x2c29081a9034a 0xd1c1b1806906b6 0x634272840b07fe 0x5cc44980310a6e))) (q (q (w 0x266c0fd856a80bb 0x11141f1846903b6 0x76c15e80be89a7 0x114443d83df020e) (w 0x25bc26b855509a6 0xd6c03481e500ba 0xffc015836306be 0x14dc28e818d0816)) (q (w 0x14840d481a51142 0x5cc44984e50062 0xc432383470016 0x1762e985c08063) (w 0xc60b98031102d 0x164c3ad87710e79 0x19cc1a641738bce 0x134e2bf85d6868f)))) (q (q (q (w 0x25f2272c1e70ad5 0x267c39d452183de 0x17ce30f882a8aff 0x1fe435a86d1071d) (w 0x261c1ad81ab062e 0x1f9c48289bd0346 0x1864328864d03e2 0x17cc0058111000a)) (q (w 0x18740c74611902e 0x19be0b48358831f 0x25dc35fc43912fd 0x1f9c0b4818e8da3) (w 0xc4005802b0da2 0x205c1388611031f 0x20b411582350c23 0x261c39c46d38056))) (q (q (w 0xc4035800b1062 0x20ac416861d0c32 0x205c002861f0056 0x1b044d488308dd7) (w 0x20ac42d86a10cd6 0x1ac37581330e47 0x205c30e861f0062 0x1c4b686110da6)) (q (w 0x20aa308c2710056 0x4cc0d189b90e72 0x2408988310e46 0x187c30c806b105a) (w 0x2c018818f0c3a 0x25a2375c2710056 0x26e4415885b03e2 0x14b417384e90346))))))))) (q (q (q (q (q (q (q (q (w 0x194402880551062 0x1864018806b0016 0x63c375861d0c3e 0x9c436986110da2) (w 0x260c40b80310016 0x63e018800b0056 0x133426b85fd0c61 0x1ad418b831b05b6)) (q (w 0x1a8c33a866d0eda 0x1f9c11a885b0d3e 0x20cc4c389730936 0x1ac328864d0c42) (w 0x58c138802b105a 0x63404c809f0012 0x233c0f885571126 0x63c2a18031098a))) (q (q (w 0x152c4c544cd8016 0x133430a88611062 0x1314467865103e2 0x20b400585430062) (w 0x1562266c02b031e 0x1d5c2f644d78ada 0xfbc296847701be 0x9c4015882d0b32)) (q (w 0x240b18543119e 0xc40c68099013e 0x20c400584c51126 0x63c266882b0c36) (w 0x2742308c7590e76 0x35c0d181ab06b6 0xac328864d12e2 0x261c2a188cf04e2)))) (q (q (q (w 0x27c00481630c2e 0x224c018818d0132 0x2c266882b098a 0x17e43f3466d831e) (w 0x1a7c33a86cd0cda 0x20ac30d88310ca2 0xf542bc45f9899a 0x1db437f863309ba)) (q (w 0x198433a86710e62 0xc6434686b10d72 0x178c27a80fb03ba 0x232c26387ab0c02) (w 0xa9c15187f9138e 0xa0413e81e90532 0x194432686110bf2 0x1e4c2a188cf00d6))) (q (q (w 0x20cc30d88310126 0x240b18617130e 0xc40c68099013e 0x133441584c51126) (w 0x1376360818f0016 0x1ac444f82070a41 0x19d43fc81e50c02 0x1b341ad8363098e)) (q (w 0x25c433682db05de 0x20b432882350fce 0x150c46782710056 0x20cc30d8831018e) (w 0x240b18617130e 0xc40c68099013e 0x133441584c51126 0x1eaa015c18f0016))))) (q (q (q (q (w 0x232c18c80c781f6 0xa8c3f387f905ce 0x1acc367827d0cda 0xac26e866b0d42) (w 0x186c30b8831130e 0x1e4c0b184cd1056 0x26404f80930012 0x150c44988cf031a)) (q (w 0xc4035818f098a 0x22005c6510016 0xa54148402b813e 0x636204852c8063) (w 0xc6a0c7c09f111d 0xcc440142ef83ce 0x133629181a8898f 0x1c9a24ac4950a59))) (q (q (w 0xf0c22944dd8ee2 0x148625c83a88787 0x162a2bcc0a3089d 0x162e2eb85db0442) (w 0x17e63fd854b0ff9 0x184636087770dd9 0xa4a326c8710b25 0x7542cb46518496)) (q (w 0x19ae05184528cc3 0x1b62336c3090739 0x19c61d0800112f2 0x19d616e82e512f5) (w 0x192a34fc0850349 0x102422644bb8976 0x151407b81908d63 0x1b063bb86808d6b)))) (q (q (q (w 0x18c632988630c61 0x1454367c9190ef9 0x187c2a946d18ca6 0xfdc33846d38c3a) (w 0x22e41a843f787e2 0x104a35ac1370d6a 0x1b66293852500b2 0x1bae18c88e30329)) (q (w 0x1772391c2cf0bb1 0xdfc0c847278afa 0x1b0438447398292 0x52428c87390d83) (w 0x120c23c86708e13 0x1cfc3a9870c8907 0x1cee1fa85990a2a 0x1cfe1bf81370321))) (q (q (w 0x113a3a9c8c30525 0x16823abc05900a2 0x69a3acc4010b6e 0x5540d2475b838e) (w 0x1dde44583188ee3 0xc6442dc8db0dfd 0x1a26344819090c3 0x652431c8e30631)) (q (w 0x642438c4db11ba 0xb341ce487b91be 0x194c3c186fe90fb 0x1df63be86528f07) (w 0x68a371c6e30741 0x1c6437f48878356 0x222e33987848dff 0x1aea447c65306a6)))))) (q (q (q (q (q (w 0xcc43bb46bb8dae 0x8c226489381f6 0xc7c1ce48bb889e 0x231e112839c9187) (w 0xf32465c6bb0639 0x64246ac44d1176 0x15bc2ac48db8206 0x1b7636e83a091bf)) (q (w 0x1692471c6070c95 0xe824a2c22b07de 0x97c2d746e18dc2 0x157c106857a8b5f) (w 0x1c6438749578ab2 0x25660b6852c8e1f 0xc62445c88b0ca5 0x3a4261495b8206))) (q (q (w 0x168402d841092bb 0x222c1a749658b46 0x194c36785169117 0x25a61d8843a8d9f) (w 0x21724b5c57d0bad 0x150439c485d8caa 0x194604b86508e73 0x265a44fc377113d)) (q (w 0xe0c46d496d8132 0x244e1be891291b7 0x1ad2375c3830dd5 0x199400046b586fe) (w 0x199e33380008ccb 0x232fc65f0001 0x1a2c0ee40018cc6 0x1a2e34681dc8cc7)))) (q (q (q (w 0x772346c68f03b9 0x1a4c0ee468f8d22 0x1a4636d83a083bb 0x194a1d0c6df0741) (w 0x1e0432946938f0a 0x19f638c867c8ca7 0x1c6a33dc6d70cf5 0x1dd432f46d78ee6)) (q (w 0x1a2e3ba868a8cbf 0x1d8a348c7750d21 0x1dac00046db8ed6 0x1a363b5868c8003) (w 0x1c7236ec76b0db9 0x1d2c39946df8e96 0x1a3e3a5868e8e33 0x19921d0c74b0741))) (q (q (w 0x1c5c37046658e2e 0x199e36586668dc3 0x236a02ec42f00b9 0x150438446cb8a8a) (w 0x1ad60d686b48e13 0x1c5e27984f10dc1 0x2238dc3ab0899 0xfd44b4471d8052)) (q (w 0x1d2e48c86ec8e67 0x25ba3b1c4330bb5 0x1b323b5c00701ba 0x1994357477390be) (w 0x1dd61ff88d48d5f 0x162a3c0c1390d95 0x15420a47858b76 0x170246dc451089a))))) (q (q (q (q (w 0x9c0d345c184da 0x25c6029825292d3 0x5d24b9c7730725 0x25343774975800a) (w 0xecc22049778bce 0x1c3c395497980da 0xec42ac851512ff 0xcf40f2498387ea)) (q (w 0x1dcc1c74987866e 0x230e14a88c29317 0x15400183cd08a1 0x23544cdc415132f) (w 0x26a62d485a0933f 0x1cd24d5c0210011 0x6cc43849b18dc2 0x1cda438c4f501ee))) (q (q (w 0x16cc4b249b58cce 0x164c0ea86fc937b 0xfd41d8854b09b2 0x22c0d349c38902) (w 0x272e0b48528938f 0x18342e0c5c10c95 0x276e306864a939b 0x277623b83ef0a49)) (q (w 0x175a4efc94d0e15 0x109c2d049e18ada 0x1b461fa86d093c7 0x279629c853b0751) (w 0x1236304848d12b9 0x12ea3a4c6690e91 0xf642eb44bb8972 0xf8c2ec49e787ba)))) (q (q (q (w 0xc0430149e98bb6 0x1b62301c62d0c66 0x10ea316c5b30b76 0x104a20ec421083a) (w 0x100c2d049eb8852 0xd9c0f249ed8b6a 0x10ae21580bc93df 0x171c2e684230b5d)) (q (w 0x19a439b44238ade 0x27c62d4864a8b5f 0x175a4f0c9e10ab1 0xf9c45149f388aa) (w 0x37424f49f587c2 0xec426c49f78a52 0x1dae06f876a93f3 0x104c29449fb893e))) (q (q (w 0x127c00380dd13fb 0x1a6c11d49ff8db2 0x1ac0d2423b8d1a 0x28062dd864a8d37) (w 0x14a423b83ef0c99 0x16d42d0464d8a4e 0x28162c183a89407 0x281e27f84fb0751)) (q (w 0x282628385050751 0x211e25c842d108d 0x149a4fbc9f70a49 0x25342f34a0b82b2) (w 0x12044fc4a0d8efe 0x6423c1c78313f3 0x10a42924a0f81ea 0x10b41d44a118866))))))) (q (q (q (q (q (q (w 0xea42dd88e29427 0x285e24888a1142b 0x69238dc3ef0e35 0xf6c46a4a198126) (w 0xffc4fb4a1b889a 0x287e133824e943b 0x179c2f682ff0c09 0x12fc25a88729443)) (q (w 0x27364e683a890e7 0xea250ec3a71439 0x4b24edc8a113b6 0x288e1e68027003a) (w 0x1422512c053089d 0x14262d989f50976 0x21ce43988a10cf1 0x19a2501c4011405))) (q (q (w 0x156a155c2ab055a 0x652156c57503da 0x109c29045758206 0x28a6206844e944f) (w 0x28ae24d816b0a59 0x1132429c40110a5 0x118c4d34a2d8802 0xe8c20088d4934f)) (q (w 0x27d425d83a8945f 0x1640d24a318b66 0x40c39c4a3388a6 0x28de2c08722946b) (w 0x149a436c86d0c65 0x126c5054a398926 0xe9c2dd851e9417 0x28f621783a89477)))) (q (q (q (w 0x136251fc48109b5 0x1be42704a418902 0x22d41a846f98a2a 0xf6c4fa88da9487) (w 0x1bcc3a048db8746 0x291e3398350948b 0x175a524c6bb0635 0x1b62219c3a90866)) (q (w 0x1d9a525c3a90962 0x18fc2eb4a4d8cca 0x69a527c5bb0c96 0x8ac2ca4a518126) (w 0x295609f851694a7 0x2252bc24906b1 0xb041484a5980ae 0x2976126835894b7))) (q (q (w 0x297e0a081450ccd 0x298614b829d0cc5 0x50e0a181470cc9 0x51e14b829d03b9) (w 0x14b242ac40110a9 0xc1c1ac4a6382d2 0x158e2b1828a94cb 0x114a533c08d0521)) (q (w 0x12c424e4a698136 0x1d4c101829294d7 0x29be014829294db 0x29c629480dd0a49) (w 0xa42539c2550515 0x12c42934a75858a 0x28c2284a778972 0x15442fd862094f3))))) (q (q (q (q (w 0x29f6212841494f7 0x104253fca7908a6 0x2a062d385a30852 0xe72541c2c5127d) (w 0x2a1e1668a858676 0x45a544c5690405 0x80a545c02709d6 0x72c1ce4a8d8436)) (q (w 0x2a460fd828a951f 0xea2549c2690bb5 0x2a5645f83bb8776 0x149a4f0c86913c1) (w 0x26242f34a979142 0x2a6e11786689533 0x2a762c985a90975 0x24da54fc01f0011))) (q (q (w 0x9f2550c1df0572 0x10942394aa38d52 0x2a9e06b8008954b 0x14b429484b31425) (w 0x952554c3d91427 0x268c536820303be 0x29f653e84509557 0x1d3a48ac1111229)) (q (w 0xb0c0ed4aad848e 0x28ce04c8a32955f 0x1e4a558c2351059 0xa8c4178ab388d6) (w 0x2ac43f34ab5854a 0x2ade29b87ba9563 0x16824d0c9a10699 0x165a50fc5a7143e)))) (q (q (q (w 0x4440d14ab98afe 0x2aee1d5855e8223 0x2aa62298aa9089d 0x17b255ec1670349) (w 0x7ac4bd4abf88ee 0xa9c3c541eb83e6 0x2b0617385ea83e7 0x9ea561c9810bd5)) (q (w 0xb9c18b4ac58d52 0x2b264948724958f 0x4b24d0c9a10501 0x18fc325412d843e) (w 0x58c06c81a89597 0x2b3e29b8528959b 0x12cc2944ad182aa 0x127a569c959093e))) (q (q (w 0x7c44154ad58966 0x2b66085800895af 0x2a5a268c3bd09a1 0xf3256dc3a90922) (w 0x27c4a44add88ce 0x2b862a5859495bf 0xf32571c54b1049 0xf6c1e64ae587ba)) (q (w 0x17c030897a95cf 0x1862c185d680bf 0x2ba62d184290b4d 0x2bae03980810f11) (w 0x2bac3e4806f0f1d 0x2bb61d8844095d7 0x24ea3edc3770fb5 0x40c26d4aef8102)))))) (q (q (q (q (q (w 0x1f2409b87b695e3 0x4dc3e047b78fc6 0x1fe2579c7ed0faa 0x2bd60d580c51136) (w 0x1bba375c1030dd5 0xd1c3494af79236 0x1fcc04087c6868f 0x2bee04e81a695f3)) (q (w 0x58c47f4afd8216 0xa2c02889aa95ff 0xddc44849ab851e 0x41c0b081a89123) (w 0x2c0e04b83ea9603 0xa2a582c37d0fc1 0x794583c21d042e 0x2c2e0e389c69613))) (q (q (w 0x192a586c4b30939 0x16f45504b0f84da 0x90c2dc85a29623 0x2c5604e81a89627) (w 0x2c1258bc9050fcd 0x16cc2ec4b0586ee 0x2c6e1fa843a9633 0x1f9a58ec14f0221)) (q (w 0x5840884b1f86fa 0x2c860e587928223 0x1f72591c54b1061 0xbe41ac4b258702) (w 0x2ca613081e4964f 0x2ec061843100d1 0x4bc4c681269657 0x49a019c10b0066)))) (q (q (q (w 0x85c148498d843e 0x2cbe1248a80965b 0x169a598c025034d 0x186c53d4b338492) (w 0x1c4a38850966b 0x2cde1ad890a928f 0xe7259cc3830f9d 0x7e45334b3b867a)) (q (w 0x7e40468288967b 0x941484b3f857a 0xae40f24b41803e 0x5742944b43857e) (w 0xe9c2394b45881e 0x2d2610e85d8968f 0x2c1c148805304a9 0x2d2e10e821703be))) (q (q (w 0x10ea5a6c56f0b91 0x19e25a7c4d911ce 0x15f42ec4b51861e 0x2224379843e96a7) (w 0x1dca5aac53f07ea 0x173c3254b578016 0x2d6e307864a96b3 0x14625aec46b03a5)) (q (w 0x11bc1d44b5f87ea 0x2a6654c855896c3 0x9fa5b1c2350b29 0x10242274b65915e) (w 0x152c435865296cf 0x2da624086f890d7 0x1eaa2c6c3e30b19 0x2db64198b6b89ea))))) (q (q (q (q (w 0x26262ac89890bd9 0xa2a5b7cb6d102d 0x7925b8c29100a6 0xa425b9c2cf0592) (w 0x21225bac2210436 0x283a5bbc3a3082a 0x7ec0f24a0f835a 0x226c3e74b798aa2)) (q (w 0x2dee077812e9137 0x142a5bec0e70261 0x210c20a83a3074e 0x176135805c96ff) (w 0x2a1a135c89b0ff1 0xa4544489b83a2 0x2a265b58816950f 0x2bc25b5c46700c1))) (q (q (w 0x14f451f4af18a8a 0x2c2e0858b0a947f 0x1cca246c4fd0919 0x150444a47338a7e) (w 0x225629f89f88a83 0x15d246dc3e111b5 0x14fc3c145758a8a 0xce0f080328f07)) (q (w 0x1cea4a3c163128d 0xe8c3ba473b8a7e 0x15162a288708eeb 0x207a37cc53d0df1) (w 0x150c5a7481f86f2 0x260e2a1898290e3 0x45608a80050231 0x150208cc5390919)))) (q (q (q (w 0x14f4520437f86fe 0x15061c18574891b 0xca2bac0071559 0x14fc3684033800a) (w 0x27e60518a7e8da3 0x270a520c53d16d1 0x195421149c38a86 0x72c0e881148847)) (q (w 0x433b808294ff 0x19de15d87288107 0x11ca556c06b1179 0x2d3e2ee85d9085e) (w 0x25d25b4c54b0ab5 0x102455449758006 0x25b614f896c9703 0x159601485651519))) (q (q (w 0x16c133c26704a9 0x2dc41334b838b3a 0xec42ae42678516 0x1ac0f38290970b) (w 0x2e262d985da970f 0x19ae2bc8add0cd5 0x197256ecb770799 0x15c4d54b7780b6)) (q (w 0x168402d824e9717 0x1b40594b8d8b46 0x2ce04f84d080db 0x2e3e3c9845d1011) (w 0x21225c8c0a11329 0x2e5623a8b938812 0x19725cbc9471605 0x2aa25ccc003081a)))))))) (q (q (q (q (q (q (q (w 0x28fc40b4b9b8816 0x146a5cec8311042 0xfd42cc4b9f87ea 0x5be06a816e9743) (w 0x2fa21ac43500d1 0x111c2d04ba3812a 0x273c2294ba58bb6 0x15bc31749cf8142)) (q (w 0x2ea60af8528974f 0x25625d5c2cd03c9 0xb141474959881e 0x2ebe1538788975b) (w 0x14b24c1c4811305 0x2d742ee4bb187de 0x2ece0b589aa96bb 0xc625dac3b10f91))) (q (q (w 0xc245844bb785ce 0x222437984429613 0x2eee0f8880a9773 0xdfc5dec1370f71) (w 0x152c4c1437f8326 0x8d455c88989307 0x164c2bf827e9573 0x1fa42a5838103e2)) (q (w 0xdf455c4bbf8fde 0xda447d4ab9977e 0x8140518aaa977f 0x2d3c0e9803d0452) (w 0x81600380051632 0x29fc36c817101c1 0x12c4102846b0396 0x24fc50483a9097a)))) (q (q (q (w 0x19142dd86490c82 0x185c2ec85dd05ee 0xdbc1ad86150c32 0x161459d8b1906d2) (w 0x2d3a0b8cbbf059e 0x1c8a102c6410a0e 0x74c10284bd8c8a 0x2efc16785851676)) (q (w 0x2824320420586de 0x177423185d90c8a 0x2cec1b781d3040a 0x8165df8585059e) (w 0x27c0d48a8b08a5 0x1972555c00902ea 0x2aae55580030132 0x1642238b7f0351))) (q (q (w 0x243a555caab082a 0x3ec489490f86fa 0x206c3d782e703e2 0x1f9c487883d106a) (w 0x95409989ab0fba 0x1494492852707de 0x186428584b11556 0x191432486170c82)) (q (w 0x118c23385d90b52 0xdbc1b6835b0bba 0x72430a81711632 0xb3c2c28b3b040a) (w 0x24fc5a74171977e 0xfd441042058c82 0x812555c809107b 0x16141678171097a))))) (q (q (q (q (w 0x161425e4171977e 0x2c644164205977e 0x12f65df82cf0b0a 0x20c440b89c31041) (w 0x2d3e41588090c32 0x2d3a5bfc1491779 0x192428584b10db2 0x24fc5ae85a90b76)) (q (w 0x190430c84ef0bb2 0x185458c836f0c2e 0x2cec0b881cb03a2 0x12f45df82cf0b0a) (w 0x16f40f24171840a 0x5c419e8337040b 0x12f41cb85d8897b 0xc5a0b8c1710c7a))) (q (q (w 0x152c0f88b63125e 0x26c21cbc2e70702 0x8442bd841f0956 0x16642f685e907aa) (w 0xe5c13d855b0abe 0x21a4460854b046a 0x1acc4c086b703aa 0xe040f882e7062e)) (q (w 0x142e00586ea897b 0x1bae08180f50f4d 0xa3a3d3c37d158d 0x24be001802104aa) (w 0x10fa4d8c8b10ddd 0x1a4a457c27d115e 0x7c441c4ac5958a 0x2d3e23585dc958f)))) (q (q (q (w 0x283a5aec1030635 0xdf44454a0f826e 0x2ef615283909117 0x7725e0c2e50639) (w 0x10f25e1c20b0602 0x183c490443d8212 0x22260058888978b 0x2b025e3c0811011)) (q (w 0xfd441a4ac18902 0x2f26220843f0762 0x9fc44c81f11069 0x2f410f82d69797) (w 0xcac4b942d78182 0x2f360488bac92e7 0x217a521ca430a31 0x103c2d3485f8016))) (q (q (w 0xcbc1928668979f 0x2f460ab8008864b 0x69247fc14f11fd 0x7542ca4bd38122) (w 0x2f5e2048a7097ab 0x1a7a5ecc0a11345 0x102445d4bdb82a2 0x2f7e205844e97bb)) (q (w 0x51432d4be18112 0x291e523869297c7 0xe741b5833b03c9 0xa2a5f2c1cd06ce) (w 0xd9c47a4be783ce 0x40432d4be597ca 0x2fae2c08b1897d3 0xfa5f6c0e30235)))))) (q (q (q (q (q (w 0xc3409581270036 0x27a4450403f8612 0x2fc60108a8c97df 0x18125f3c22b17cd) (w 0x2c3be4bf38956 0x2fde1be885e97eb 0xe3a349c00b0d25 0x53c0044bf996ae)) (q (w 0x2d5e5ab839297f7 0x225a5fec37d0ef1 0x2c445489786fa 0x222e173888a97ff) (w 0x30061128b191695 0x2e9a542c1c91509 0x16243204ba78caa 0x157c1ea857a8b13))) (q (q (w 0xb4c5a74c038ab6 0xcbc0f48316980b 0xa040c5831c980f 0x2f8e0a08be29813) (w 0x19d25f4c0fd17d1 0x8b411981ef03d2 0xdf411a83469817 0x24461be8910868f)) (q (w 0x17b2606c60d134d 0x15345f9c5e917e6 0x198c33486d70ed2 0x153430085e8981f) (w 0x1992608c71f03ba 0x9ea609c07b00ea 0x1bac3e54c15845a 0x270402b8aa88f97)))) (q (q (q (w 0x16fc5024c178b4e 0x2d822dfc5db0bba 0x16fe2df8a0588da 0x30025b0c2350699) (w 0x152c2f64c01857e 0x29ce5b88a729833 0x16c2269c46f09a5 0x1da45f947498e92)) (q (w 0x1df449485989837 0xfd4481477d8a96 0x266e46d899a9207 0x2d3a176c6af05d9) (w 0x223414046af8b02 0x284148488d832a 0x307e14887dc983b 0xa5403581e704ee))) (q (q (w 0xbb606582ec9843 0x218e08188630d95 0x2d4a611c3b11359 0xa4a612c26d04d2) (w 0x1ec0a14c278142 0x161416885dc9853 0xadc1474c2b88d6 0x1ec426387a2985b)) (q (w 0x1bac07d879e898f 0xa943bc46eb898a 0x23960f888e4985f 0x30c60f883b110d5) (w 0xe3c151832b0f35 0xcac4c54c338722 0x30d62c385dc9317 0x27ae02d859d13d5))))) (q (q (q (q (w 0x1f6261bc65b0e89 0x2d94576498b9316 0x253c5604b6583e2 0x16ec565494f912e) (w 0x30e64f48aa49597 0x2f4261dc22b0501 0x1f7c41f4bd182b6 0x1a9635282808fbf)) (q (w 0x30f632b82a512e5 0x2d3a357c2d10d5d 0xc725a7c2d10b0e 0x18c05e484d909a) (w 0x30be32c8c2e987f 0x2e12620c037024d 0xcac3e14b8583e2 0x311619588129887))) (q (q (w 0x17b2623c37103c9 0x302624c2e70902 0xcca625c29500d6 0x11dc29543338d7a) (w 0x313623d86708d7b 0x120451f81850a2d 0x31461108b28989f 0x2e12629c1f116d1)) (q (w 0xb3c5df4c558ade 0x2ebe5d787d498af 0x31663f682351075 0x1fb24d0c2351341) (w 0x6bc3dd41f383e6 0x3176207800898b7 0x2cea62fc5b3146d 0x287a0e7c2cd039e)))) (q (q (q (w 0x16cc5c64c618812 0x318e4e08b98971b 0x21b2126c24d0b4d 0x1ce43dc4c658ade) (w 0xda45d547398e7e 0x74443e4c6786da 0x23c60a888f090fb 0x2af24e9c9d3049d)) (q (w 0xf940204c69810a 0x10d21f2c0bb0182 0xdf41a7426f84de 0xd461be8350869f) (w 0xd321a9c37d06a5 0xdf444c434d86fa 0x22662a18aec886b 0x2f6a576c53f1635))) (q (q (w 0xe0c50741c38386 0x2c6e32a8b4c941f 0x252a01fc1e1007d 0x2644b6494b86f2) (w 0xdfe1be837e92db 0x218a521c37d1485 0xe0447248638706 0x2d361c08c3c91cb)) (q (w 0x2f2a447c37d111d 0x14f45e44bcb86fa 0x25ce1bb89729793 0x291a2a3c54715dd) (w 0x150c6184a4786fa 0x21361c0884c8a87 0x313a577c53f1771 0xe14604453d8a7a))))))) (q (q (q (q (q (q (w 0x262e59c898a9773 0x2eda5aec38316b9 0xe046034bb786fa 0xe0e1c1895a97b7) (w 0x2d8229fc53f16bd 0x195c4b9495b86fa 0x16fe16585be92e7 0x150a2a3c3850a8d)) (q (w 0xe045b245438702 0x2d8602a8ad296bf 0x27f25a3c3a5168d 0x214424f84b3074e) (w 0x4cc34d843493fb 0x2d9609f87be8d37 0x177a5b0c00716c1 0x2ed43e845df8ada))) (q (q (w 0x31641538796976b 0x70c0044c07846a 0x30261d888228387 0x208a618c45d1131) (w 0x1f3a411c7bd027e 0x1b8261ec79318b6 0x2114417446188c2 0x313e0d687ba8dc3)) (q (w 0x1182373c6e7076d 0xa14227445f88be 0x3166354843488c3 0xe7262dc22b0699) (w 0x79c4d14c6b8576 0x99613283e49347 0x1d6a1f2c1c71201 0x2245cc475b8122)))) (q (q (q (w 0xee445f83a898db 0x28a60448a288773 0xdc637c373188d 0x2f3e1258bce98e3) (w 0x1fca639c5370a4d 0x2e7e3fe87f7173e 0x1dce1bc87731295 0x30624a5c05b1449)) (q (w 0x1e141d44a258902 0x31d613189c89833 0x19245f74b8d971a 0x31de4d3844c97df) (w 0x31e602c80510cb9 0x104263dc30906e9 0x152c5d04c7d888e 0x31362428c4c98ff))) (q (q (w 0x7aa5f0c46b17c1 0x9040f241eb85c2 0x5b4569424191ea 0xec1f64ad3800e) (w 0x320e11a83509903 0xb5251cc1631471 0x1d5c2944c858492 0x103c29247578816)) (q (w 0x102c569440f8db2 0x1bae37587ca95a7 0x271a3e5c1f1113d 0x13d43d249c78226) (w 0xfb410f803a990f 0x85c1ce403b8bba 0x8841308c849913 0x32162ed85a30bae))))) (q (q (q (q (w 0x1902645c24714d9 0x27040d24c8d863e 0x324604f81a8991f 0x4a4097830b01d9) (w 0x2c0a4851681db 0x1eac46b87ce8a2f 0x1fe40da87aa9927 0x1e8c0d687c6992b)) (q (w 0x6d43ce4c978f6a 0x1eac0df87929933 0x32761678b3a9937 0x1a9600581f10d49) (w 0xd423b1c42d0ec5 0x231c2ec48b5916a 0x32741b589ee918f 0x327e13189d2993b))) (q (q (w 0x2cea64cc1b11931 0xdac0f24ca18576 0x31aa0e7c367039e 0x4fc5214c6b8676) (w 0x20b43dd8aab046a 0x6c43e74ca38016 0x4a2652c7f90f76 0x27a2653c0e30212)) (q (w 0xa941c64ca98b66 0x32b664d87f89957 0x32be3ec86550fa9 0x32c61b6889b03c9) (w 0x1ec41c94cb386d2 0x1e7c0dd87b2996b 0x2ef23d9cc971932 0x7c43ca4bbd86f2)))) (q (q (q (w 0x2be435287fa992f 0x7fc5334c998702 0x25460a9895094cf 0x287a65bc2470011) (w 0x7c441b4cb98a92 0x1dfe005877e9977 0x175a367c00b0d9d 0x2c0c84cbd8b0a)) (q (w 0x65600581948323 0x64a26cc00b09b1 0x2c0cb41938016 0x14660058518832f) (w 0x137a28ac00b0a29 0x2c27044df8016 0x136e00584da89c3 0x10fa28dc00b0a35))) (q (q (w 0x2c220443f8016 0x10ee005843a8883 0x24ea221c00b0885 0x2c49a493b8016) (w 0x1cfe005873e926b 0x224a3bbc00b0eed 0x2c31848938016 0x194e00586528c63)) (q (w 0x1a22447c00b111d 0x2c4bc46898016 0x1076005841c92f3 0x21aa52ac00b14a9) (w 0x2c506486b8016 0x2ff60058bfc941b 0xdfa457c00b115d 0x2c521437f8016)))))) (q (q (q (q (q (w 0x283e0058a0e9487 0xd1a4b9c00b12e5 0x2c3bc43478016 0x1df6005877c8ef3) (w 0x262a562c00b1589 0x2c472498b8016 0x2d7e0058b5e91cb 0x2d32523c00b148d)) (q (w 0x2c6174b4d8016 0x222e005888a985f 0x2232632c00b18c9 0x2c39c488d8016) (w 0x21b6005886c8e73 0x2e7a3b9c00b0ee5 0x2c43d4b9f8016 0x21ee38788888017))) (q (q (w 0x2a65fc96b11a9 0x137a005c64f01ee 0x218426d40f78dfe 0x4fc52148618c9e) (w 0x330e46e84e09983 0xfb21e7c3cf1901 0x1c02640c023002e 0x841014a499492)) (q (w 0x2fc41474cc5851e 0x2f2440d4bf18516 0x1c40ca481b87ea 0x247648e84409793) (w 0xe42663c5bd1525 0xc841c64cc98daa 0x8b4119866503ba 0x9fc13e81e903de)))) (q (q (q (w 0xdde1bb86d50d52 0x65c665c87f0d25 0x29760b28a5c999b 0x2e2a61fc089187d) (w 0xde46174b8b800e 0x1061f48040985f 0xf2a667c235111d 0x334627683cb8c3e)) (q (w 0x31f2669c1c90345 0xa9c4254c7d884a 0x29f4229484b8702 0x17b44ef851a94fb) (w 0x335645981e493bf 0x239e44c88e71129 0x335e237846d13b5 0x146a431c2e710c5))) (q (q (w 0xafc3ee4cd98902 0x1b06360851a99b7 0x16c266ec9fb1349 0x2b3424f4c37986e) (w 0x10462138410959b 0x80c00d8a8707d9 0x10ec4ee84e0950f 0x1adc35c86f10dfe)) (q (w 0x1c448e8bc899bf 0x13c137491d8c9e 0x2e8a5e4c44f017e 0x9a40f24ba3858a) (w 0x20bc32c87f899c3 0x20b425e883099c7 0x2482672c7dd1056 0x11841294ce78c32))))) (q (q (q (q (w 0x1186130894b082a 0x874674c30903c9 0x17544d3860d0c82 0x109c65f426184c2) (w 0x98423083a30b76 0x18d45004cbf99c6 0x338c2dd85d719d7 0x984671446188c2)) (q (w 0x24846738cbf08c2 0x4fc45a8a5488c3 0x22d641887bb0902 0x954001809b16ed) (w 0x1614271425184a2 0xc5bb4a558bb2 0x20b24b8c25312e2 0x18544184ae195c2))) (q (q (w 0x1a044948ae116ef 0x1f3c375806b032a 0x19ac1a0865d04d6 0x173c20a8641139e) (w 0x295449981e50b52 0x98c128897106be 0x269c30686171056 0x339c3278ce308c6)) (q (w 0x24ce230822b1242 0x16ec2c1841511a9 0x1c9c2ed85dd1296 0x339c230893319c6) (w 0x25ac51744619242 0x24ce5b589a70752 0x1f9c642826114a9 0x25542d083ef1982)))) (q (q (q (w 0x14bc4f287bb1042 0x8ac499860d0cf2 0x16cc673892116d6 0x3382130c46119c6) (w 0x1754320821d0612 0x1f7411a88b488c3 0x20b4410861517e2 0x20c245ac9e50a5e)) (q (w 0x22d4325486390c6 0x1f9c2ec8ce7102e 0x185c130860d14aa 0x118c1d4860d08c2) (w 0x2362230c92108ce 0x1eac1c581f101f6 0x1f743fc8c9b156a 0xc240f28b070682))) (q (w 0x16f42e78641063e 0x205c130864f08c2 0x185c415860d19ce 0x248423384630752) (w 0x8c3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(5,319415129713708371159462133785),(12,788221204657979531),(21,932332543839166602),(24,96218408665137),(25,55616823422433217888854151),(29,4888635183947949998675866315522182),(31,6678473543791827665040),(32,977373488317800582),(46,130307833077937),(47,15717511525130361974661126),(48,1121528814205796553),(54,673463562802440916150167601159),(65,23575750664013640577925126),(82,133053457784978),(89,1085481323139948679),(99,10201260055),(118,534854175943384603354314457224),(123,1932092624492609558),(136,968376734960574611),(138,117658348617879),(140,1094492921246490777),(150,65288783458239153595138196),(161,1824007878944710662),(163,1819489987075645487),(183,8043492070650799120522),(184,16712081601),(185,35063092006408789468790858),(189,121508115734677),(198,1058466323049865370),(199,932333094467477639),(200,10551816850933027127318),(201,10551816850933027127310),(202,10551816850933027094542),(203,10551816850382935736334),(204,15839494325),(225,716158662213771398),(231,136902150955153),(234,3481963),(238,222104838832168),(245,2332732137901572505995236178280458),(249,8855274904080005603375),(256,986406529787314318),(258,132507057422504),(285,32038452888361113923944458),(288,7121253956603356496011),(294,1058470170803527819),(296,70730646913613845308473515),(304,65894427094787820006539393),(306,3570132469184064351383507946291334),(307,8744810635517526139046),(309,105563720646689),(311,130302598029450),(321,8633913992245169840270),(335,986406529786822795),(341,1842034374364004401),(342,1612355193965133865),(363,4868293345967603203088656224075916),(374,34456525915544701768908806),(375,1396207697866981398),(378,12483715218),(402,224858248519724),(409,36270136028414079079350296),(418,990912328639144083),(419,576519580135342127),(422,172627285393450),(423,172627285393434),(424,172627285327898),(425,1414162721943142426),(443,1072094762045709454547922075662),(447,86446239585456102966550542),(449,1396163716999168031),(458,1035924132972388494),(459,34760602292582298973306927),(464,220457719136328),(476,8080642294766793973914),(477,1040448076048335047),(481,1040449725315760270),(485,968387183005720710),(487,315820256189040086022676158314906763001990),(498,842260551761551505),(501,788217355763310730),(507,27506161805062804009533446),(519,8117553796213143863435),(520,995415378242396298),(526,1504253408134668358),(529,7464226349789387355817909219360840),(533,62871706699349633019265160),(537,8892375600151817486536),(538,11142315338119512449038),(541,1504246261309063238),(542,118207768879242),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(559,1824019977129828369),(560,4888640136312865233943207357841537),(562,116562259992721),(577,27506272503542194532073478),(582,12618090910408166268998),(586,1094495120404332698),(605,15839469781),(606,297140370178357800864439533615),(611,136352327991353),(614,8080624275417260540046),(616,1085481323139809415),(617,1085497268072161425),(619,1612416766616289350),(620,1540279456911474758),(621,1540279456911474710),(622,3449191),(623,1540279456911376406),(624,1540278906820018198),(625,1532072),(626,1044962122311188519),(644,1117025214511390934),(645,3209985697894533160974),(650,1558296054712647754),(651,12765561280206010277919),(652,1558296054712582170),(653,1558295504352788506),(655,1117025764334338260),(656,121510599164104),(670,7018560508610361091499881717309471),(671,12765628834750780792858),(672,1288077324331507726),(673,38689869460746877604061231),(674,299607786669183913019509448718),(675,4722722293080878473238),(689,1049465718582927530),(690,15637995687),(698,1089973925906169995),(700,936862535503962271),(703,2973999),(708,9187577545777181294761),(709,9150670557827942711496),(710,1117024664621293736),(727,198465338834984),(735,1121528812594897041),(736,1099010266179010764),(751,1085497266528452713),(760,96768432914478),(761,1761382),(762,74055672631994579234283722),(764,8634112159971199967296),(769,931043344366741608341088960596),(776,2744635),(789,911162559004888571988586995760),(790,8892398117600668303566),(792,4722911482202137542712),(806,916185044975410292786373419106),(808,1058442130840871051),(809,28455206974),(813,213856219643910),(814,8486466158039661658246),(815,216055242899462),(816,1914089222441615402),(817,213308745809960),(818,222652312666118),(819,224851335921670),(820,224853617901608),(821,596756620066319953411897024646),(822,106115020226720),(823,986391134678106271),(824,3099395317538511470598),(825,3547451),(826,2176945508470663233542),(827,106114751783084),(828,134156593750236),(829,3547409),(830,3514649),(831,3383583),(835,3514655),(836,4722645723640808816662),(837,216057524879400),(838,218256548134952),(839,220455571390504),(840,216059672625224),(841,28992077886),(842,990912325216264334),(845,747764146627700804244639965211),(847,720663361889640587),(850,4722830387719279296526),(852,3547439),(855,1085494517682217105),(856,1058466322915647686),(858,3209999204295301636121),(861,3547447),(862,990912328102002771),(863,113810124980367),(864,1292583126337929242),(868,8633913987296629211182),(869,1288077324331507738),(871,4722780864068645797914),(872,38689574245281106435366974),(873,1859799),(874,3547457),(875,3187043),(876,8634067138824709456076),(877,3252597),(878,218258695880776),(879,3285347),(880,131953073455153),(881,224306009833544),(883,15052930516600733884422),(885,117658348617751),(888,3481935),(889,3514703),(891,2810177),(892,27808651550416138681237526),(893,3449175),(895,3514711),(900,27808651491856696322809878),(903,3514715),(907,1824024375511933004),(908,3285353),(909,114363101438023),(910,109412615340170),(913,1085497268139204777),(915,1121528813870252208),(916,12953419944),(921,100949254004974105169363023),(924,86446239585456102966550550),(925,32342381650910976496230442),(927,10551803340134145040406),(932,4132561606655254822952),(933,2842959),(935,1089973925570625682),(936,12483190835),(937,96218677321870),(939,990912328505090187),(940,129207784562893),(941,788217356233130129),(945,132505983885488),(949,1053958323832209555),(951,864777997994369054),(952,986376289995956366),(953,4722659247634904252433),(954,8486488679886492393677),(955,576494840922390550),(956,576496490592469024),(957,3383667),(958,38689869460746876731506730),(959,28186771518),(960,10551947485558857785373),(961,316947410474810426097557692478),(962,9150670554527931408584),(979,1396179110363332646),(984,136349642924089),(985,864778000343957537),(987,7600896314770914394139),(997,11437526317884045148207),(1003,1103514963975757970),(1005,12886327359),(1007,9150639005139001606187),(1024,8929206021953145167936),(1036,8053899350),(1037,6774904233079173723743311811403790),(1038,1418692713071067178),(1039,38688024520596339288178702),(1041,8486484144393913065499),(1054,119853948723275),(1057,117657945956491),(1058,95667176218673),(1059,14832836817),(1060,113813011112078),(1061,11142342353119804121105),(1062,1844886099645736075278),(1063,136354877808745),(1064,8634062630277010899082),(1065,1058459725644046478),(1066,1058459725644292241),(1067,102260688543771),(1068,119311441690777),(1069,2810167),(1070,13872496542763753201752),(1071,27717009470),(1072,38991104701387015081836566),(1073,73143222085897057019879450),(1074,3383611),(1075,3099395317540793450536),(1076,3481959),(1077,38689869460746876463071270),(1078,4722911475605067776056),(1079,986394431937814670),(1080,26599578134329822517215302),(1081,8892389109851255070920),(1082,1094495670428688586),(1083,119311240405195),(1084,977397681265098894),(1085,23287824446),(1086,869295894494912657),(1087,3547423),(1088,3514641),(1089,1058448728514674830),(1090,11142297325370270408746),(1091,87421510402081),(1092,28723642430),(1093,70376462180378),(1094,153518771299465282552003215374),(1095,576493191252230170),(1096,12886196287),(1097,4722911466257474011161),(1098,103367400792108542938767439),(1099,172631043563546),(1100,12322888959833724805134),(1101,106114214731921),(1102,1094477525801844870),(1103,1396182409300820006),(1104,14832853192),(1105,132506923630800),(1106,132506923581642),(1107,106115288629401),(1108,968361891486441614),(1109,932341340871843994),(1110,1085473625417785504),(1111,198094285300995605387404460046),(1112,3449143),(1113,11745468558),(1115,3416379),(1116,2580767),(1117,114363102478471),(1118,87421510336535),(1119,120410416455834),(1120,3481903),(1121,106113609965617),(1122,16241811602),(1123,8892393599154747941024),(1124,86871082655759),(1125,1950092726867640342),(1126,113810124955694),(1127,87420771614766),(1128,120407194820742),(1129,3383607),(1130,8486466158589753508040),(1131,79167052046361),(1133,1085487371528036553),(1134,2810143),(1135,13208413754460270772294),(1136,3088727),(1137,136905507045596),(1138,576517380373864462),(1139,284757342233196325944519417870),(1140,120410617757896),(1141,16643530809),(1142,16644571193),(1143,869293696008708268),(1144,932333094467510411),(1145,932347937941610635),(1146,106114953126063),(1147,932341891634380959),(1148,213310893555784),(1149,12953485480),(1150,788217906391629963),(1151,720663362091032723),(1152,842261101920067731),(1153,109411771653779054783848495),(1154,102815008776326),(1155,1058448728581857446),(1156,842269348257251467),(1157,1572927),(1158,932341340804694166),(1159,3984978645767281827866),(1160,265743167696191514),(1161,265739868355903510),(1162,986406526632845459),(1163,3383631),(1164,3416411),(1165,1896072624640409638),(1166,319412711566921236721759862801),(1167,16644055153),(1168,16644571265),(1169,96216797241383),(1170,990912328639307915),(1171,13208413754460270542886),(1172,3416427),(1173,8633787858466026315806),(1174,128650578813027),(1175,70729023428980979902242951),(1176,119857236664347),(1177,75264524664632913168072911),(1178,14508844000472858901004302),(1179,9150670557827942449320),(1180,8486340030308973068315),(1181,4722645723640808783886),(1182,16644964481),(1183,132505715417264),(1184,3481969),(1185,131955691233424),(1186,129758143275051),(1187,8634062628074900676755),(1188,1040445877024571527),(1189,114363102224523),(1190,3449203),(1191,4280162589091381600282),(1192,968376734893449369),(1193,7084382987553988771984),(1194,2040035),(1195,891425031574052344718489616454),(1196,1058466323049701515),(1197,1414189110826254383),(1198,73752592536779443454320793),(1199,65289669010057027776749704),(1200,986394431937781902),(1201,118208171532426),(1202,8707921672962785788108),(1203,15200693613227263066144),(1204,896304297448423559),(1205,1121528814205984976),(1206,986402128519168139),(1207,8633918497494601515146),(1209,66524815949856),(1210,981886983818403975),(1211,1508769654561849426),(1212,12322888955985366491143),(1213,1918659564040838266886),(1214,32340684347767820887670790),(1215,2941275),(1216,3416435),(1217,284758551638698843234070356047),(1218,91277847263391892178780174),(1219,136902151184556),(1220,34760454700612563551961138),(1221,9150296699674168655902),(1222,55617118610871343442477204),(1223,1117021363334103097),(1224,2941243),(1225,7895922620561037049995),(1226,936862532081139847),(1227,69521130771167260804972683),(1228,4243030392568505745430),(1229,40047740026386157697401127764670120139),(1230,1053944579265749130),(1231,579425459663930110651060027592),(1232,32341053336696339367772174),(1233,8633913992243559088167),(1234,990912328639144095),(1235,132505379938511),(1236,129207784521837),(1237,792729753094414482),(1238,1612345298024710191),(1239,932333094467453063),(1240,2744631),(1241,93468824068147),(1242,198463056855046),(1243,129207784136843),(1244,136350247673913),(1245,1058466322848465038),(1246,8892389113699881304268),(1247,8892393606303452627088),(1248,129207784038539),(1249,284758853980834210783664201807),(1250,96718788480624496822583328),(1251,968361891486376071),(1252,132506923581610),(1253,990912328102273183),(1254,9187559541275551695048),(1255,932356185352691847),(1256,11806780968675473555488),(1257,6862972516324592582815),(1258,1058448728581586990),(1259,1058448727910498350),(1260,12550766760),(1261,1121526064285843656),(1262,120960976576587),(1263,34760233285631686878838810),(1264,128457260727661745998151750),(1265,1062978719844114637),(1266,14832697501),(1267,132506990485703),(1268,132506990485680),(1269,130305953980587),(1270,1085496717980950733),(1271,106114416181405),(1272,16376365165),(1273,132506990739537),(1274,132506923507913),(1275,8929215044004330766538),(1276,70730204160225930347012234),(1277,73148646126798443791212718),(1278,599233709255209296722970951818),(1279,599233709292125307270466224332),(1280,134156593627341),(1281,1085496717980852429),(1282,132505379938449),(1283,136903762043084),(1284,136903761952921),(1285,1094495670428213395),(1286,4722888963654916128830),(1287,1288061931101593625),(1288,130306826453197),(1289,986403230916870298),(1290,9187573055922724569288),(1291,9187573055922657452232),(1292,932333094467485841),(1293,8486479672687237652682),(1294,8929215044004330725581),(1295,8670987639222433071242),(1296,112443752355270242096283730),(1297,569517707961641409315949715604),(1298,111829881547431942942285874),(1299,121510599155912),(1300,1058460275534078091),(1301,1094495119531794579),(1302,1058460275534569670),(1304,132506923507916),(1305,932353985255563403),(1306,10551947485560669732895),(1307,1085497268072095913),(1308,990912328840241299),(1309,1117025764669882573),(1310,130306356682952),(1311,12618090910408166268950),(1312,34760011924705551143452694),(1313,3394610777814538207258),(1314,2974031),(1315,70372703944730),(1316,1544768760806948886),(1317,70730278001255868154872008),(1318,205060126621702),(1319,9187564037178396377293),(1320,932333094467453073),(1321,1630397080600928354),(1323,1058448728716075162),(1324,94018647244934),(1325,869290946491195534),(1326,1058448728715944075),(1327,1842004685268148230),(1328,1747432393037717551),(1329,986403780672577695),(1330,102816485294234),(1331,1040428282691068039),(1332,932356186829086859),(1333,981904030141407378),(1334,1035924132972314758),(1335,896312544523829383),(1336,120960977551507),(1337,8633913992795529773222),(1338,1085463728604979342),(1339,120411087610010),(1340,936862535235526815),(1341,74962403881183750097879218),(1342,8634058125027579117706),(1343,963876433935130769),(1344,8670987648019868237962),(1345,1085486820698218641),(1346,869291496448450713),(1347,70126184012814280738275495),(1348,117657945710681),(1349,109411608748178),(1350,128108541042822),(1351,869295894964723857),(1352,1040428282691272873),(1353,132506990543021),(1354,8523382166934332694682),(1355,120410617741466),(1356,35063091988392191936053318),(1357,15089918566044998656040),(1358,13356420107590024577098),(1359,83022926962826),(1360,9150670557827942441133),(1361,15975159617400802197518),(1362,941365585442832528),(1363,98416425255046),(1364,986402131404865678),(1365,119860592730187),(1366,87421509361679),(1367,72844311567401956903420048),(1368,128655343083563),(1369,132505178595344),(1370,941366125936386095),(1371,14832853020),(1372,4908912632720811108247711575826446),(1373,1612398074918617126),(1374,986376289995833483),(1375,1666447868322136114),(1376,13651113095329869389883),(1377,1878064824006098994),(1378,4722645732437975711782),(1379,1117019159478525991),(1380,2974055),(1381,9187564044325423358157),(1382,73148092724476232504434830),(1383,120410080518298),(1384,120410080534685),(1385,8929210537655454359691),(1386,1089992620221554834),(1387,15435423783),(1388,716156463526068362),(1389,1094495119666118810),(1390,4746653365566915461945481910894726),(1391,1040445877024710791),(1393,8634058074443668545626),(1394,1049465171377447046),(1395,1035947225669755014),(1396,129207784546474),(1397,927828394320977935),(1398,12322906976431257542726),(1399,38688983890914605919617038),(1400,1540279456911474719),(1401,8855274911783164182555),(1402,62871226962395530910769183),(1403,1508763056686546982),(1404,7600923336362504347663),(1405,788217906391597191),(1406,788217906391621767),(1407,986376289995923603),(1408,842260551761551502),(1409,96217938935951),(1410,12886425663),(1411,101716571013289),(1412,101716571029674),(1413,87421443252359),(1414,995415378779332754),(1415,16376365229),(1416,1117025214175502509),(1417,129207784300717),(1418,788217356300238983),(1419,87421577379898),(1420,132506923630768),(1421,13577348635934797389872),(1422,968361891486474387),(1423,1523775),(1424,106113677910032),(1425,133048088453219),(1426,1425471),(1427,8929066403773197533330),(1428,98967926169768),(1429,435806883542358030672054009992),(1430,833262699832221838),(1431,71032730812578761746538634),(1432,752189109372567687),(1433,1058470170803527855),(1434,74962403921718345767469234),(1435,1531967),(1436,1294399),(1437,1121502421899878560),(1438,792729753027223687),(1439,788223404620783751),(1440,96768768532615),(1441,132503232192687),(1442,1058466873409249419),(1443,117112015798416),(1444,1085497268139139241),(1445,1053944579802652841),(1446,544997681681260576),(1447,1085481323140030609),(1448,132506923532469),(1449,1121528814205984944),(1450,38689574240771459292577806),(1451,4722659250934043246624),(1452,1099010815867715793),(1453,136905037152437),(1454,1396163716999069727),(1455,31133049948876930831212558),(1456,73148092724462484783751307),(1457,13355929156955920621615),(1458,8633778846318163615771),(1459,1058466322915647630),(1460,13208386729564038815782),(1461,1121528814205788361),(1462,136349643120727),(1463,136353804386393),(1464,96768768655499),(1465,132504104632497),(1466,128104850071694),(1467,2039922),(1468,8634098642579275219111),(1469,7969822190145161461783),(1470,65288783476248604570755208),(1471,981870484633411611),(1472,1058466322848104590),(1473,130305752514731),(1474,13208337187767973437487),(1475,96768767614991),(1476,132506923434160),(1477,96768768565387),(1478,1085496717980680366),(1479,113259362263121),(1480,936862533691826311),(1481,1058466322848489614),(1482,594282251329500161835642519694),(1483,70730241049197832748392591),(1484,8671005660219421343883),(1485,986402128183541899),(1486,12618662937388286410774),(1487,856725237389638869256136818714),(1488,13355924648408021327914),(1489,72845455409657410814574728),(1490,72846488553454369823391887),(1491,13872496542763753201720),(1492,990912328102273181),(1493,869293696008683665),(1494,1085463728873414798),(1495,8855148803289835233310),(1496,120410617364555),(1497,8080516174183870578843),(1498,8486430102296889712670),(1499,1396179110363332630),(1500,767614100101202774585883484187),(1501,1035941169227751463),(1502,11806492730053185888288),(1503,1581224),(1504,11437260581314962309139),(1505,1819518574713471015),(1506,134703060787329),(1507,113252852031503),(1508,586846450401634976841080094856),(1509,91282533492991351870316558),(1510,1085463728873529489),(1511,1058470171944280203),(1512,102814874558598),(1513,788217906391629969),(1514,1914089222441812010),(1515,1058466873409659027),(1516,70729798237268071574225031),(1517,1396182408294162473),(1518,1058466322915647623),(1519,986402681496125579),(1520,1085487920612253835),(1521,1751932692720738310),(1522,106114617417881),(1523,96768767647783),(1524,213857092165642),(1525,1085496718316142761),(1526,64683361227659217336443014),(1527,132505984000176),(1528,1049465168827113642),(1529,112443752355270242096021554),(1530,27918336062),(1531,27717009467),(1532,576496490592534560),(1533,716158662817693830),(1534,576496490391142432),(1535,70372704010266),(1536,1085469777194246313),(1537,891425031574052344718489354278),(1538,1085495067438227601),(1539,594281947880267333963476230187),(1540,8486484108109022879815),(1541,265740418715836455),(1542,1121531013564604623),(1543,7504788693721075031186426613301288),(1544,8195009592078595304595239553302568),(1545,1823983689688825871),(1546,91276187042908412123127846),(1547,8670987648569691422859),(1548,9150670554528199868616),(1549,123324084731801904668377138),(1550,932341891634348167),(1551,96768164479022),(1552,3288653839),(1553,13208332681419566997551),(1554,136905372786861),(1555,932341341542989959),(1556,14942272553111431372815),(1557,1121528812259319953),(1558,788225053955334286),(1559,62126769430560),(1560,100949475365900790123339790),(1561,792356583856698272663214612512),(1562,1085481872895901865),(1563,33853944681715447718035462),(1564,72846488436349784127045776),(1565,11142603570144864419854),(1566,86871888756769),(1567,62871780292669494613074056),(1568,55616823422429918951276689),(1569,1116978473857392668),(1570,1117005962520567865),(1571,11544101021),(1572,13651108582384393183291),(1573,7674566190327541407759),(1574,34759827421229969580310534),(1575,85764121813017),(1576,128105185681579),(1577,13208386729564038815791),(1578,108203325476538537428508719),(1579,16174817457),(1580,15975362285431414972430),(1581,172634801659954),(1582,1058466322579603590),(1583,1085496718316282025),(1584,71032730817082911062605962),(1585,8671005666816961405067),(1586,38690090848697359949873208),(1587,12953460881),(1588,986376289995858059),(1589,869290946692645017),(1590,8671005660219421368459),(1591,1376413),(1592,86321931624585),(1593,120410617389210),(1594,132506923581613),(1595,1085484072322023622),(1596,8486466158036507517062),(1597,864793395453067420),(1598,981899631356141706),(1599,109412029908202684592807978),(1600,8560262142083443318919),(1601,1414189110826229786),(1603,7600743172038122463310),(1604,869291496448516256),(1605,8486344543253510054022),(1606,1121530463204868153),(1607,8670987616130876784779),(1608,932332544376094855),(1609,86871620321313),(1610,105563317084191),(1611,1035907082286850064),(1612,569514684835246443274726400042),(1613,83572547919905),(1614,1121528811319722141),(1615,837765199679455391),(1616,1121502421832769696),(1617,579421832443488136436658954287),(1618,105563720744993),(1619,65289927079803932852248712),(1620,132506923376816),(1621,96718788444595699803684911),(1622,105563317993505),(1623,1117024659587473438),(1624,106114952929425),(1625,12953264273),(1626,792356584151846177842567446560),(1627,842269349062525062),(1628,8670879544034477555811),(1629,1080990361922691111),(1630,1121528814205796521),(1632,3394610777814538207261),(1633,1292580927314640918),(1634,8486295003659488264359),(1635,16174940333),(1636,15975456864323064168480),(1637,19261292606),(1638,4722645723090717425678),(1639,4722848400468722704410),(1640,65289927305010855409795206),(1641,869282149592932502),(1642,98967791927438),(1643,9187564045974623625361),(1644,12765664862997775466522),(1645,132503030800430),(1646,4908922546521090517159658034413727),(1647,770065203435651097029996232726),(1648,12081045672),(1649,16107700353),(1650,599233709660857475077666988088),(1651,14429978753),(1652,12416549032),(1653,1121528814004568269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272245accc50515 0x984490846112aa 0x161410e85dc88c3 0x16ec2c1899e91b3) (w 0x2e242ed87270bba 0x28be6638ce892e3 0x24842308a5591b2 0x20ac591859495c3)) (q (w 0x32163f3882d046a 0x174465fc6450c81 0x66466381e4998b 0x272420a842719d3) (w 0x23542a98585132e 0x33145b5896b0bae 0x11844b88ae10c2a 0x986130892119ce))) (q (q (w 0x3362230c2e70fd9 0x1b043c0496b87de 0x98467146c18272 0xbfc54d876884c3) (w 0x179c51085ed0b2a 0x24a44c088310a96 0x1bac3ee81910d02 0x272c5d9826b0f9e)) (q (w 0x1e06099864f06ae 0xc7c3f38b4b19c9 0x284c23b87809537 0x3ac261478191d2) (w 0x2312075c16b0a46 0x3ac54b896f0926 0x2b4c3c084470522 0xd0410b8a9b06ca)))) (q (q (q (w 0x190418481e5040e 0x185431185cf0ba6 0x339c30b882b0b86 0x276c2d48b0f094a) (w 0x19e441683a7074a 0x98467189210c1a 0x161446c864081d7 0x2b4e37584e08f03)) (q (w 0x2b8622881a50756 0x9ac3e786eb0329 0x2b84035809f19cb 0x339c40b864f03b6) (w 0x7c0eb812a99db 0x33b45118451013e 0x1d0c39e887f0df6 0x148c3ee8009190a))) (q (q (w 0x130c5f884770926 0xc341b885d104a2 0x28bc0f2864106be 0x3ac3ab88d50f02) (w 0x276c58786790b52 0x185c1d283a70c1a 0x338c4908ce70c2a 0xce432040eb84c2)) (q (w 0x23640964339978a 0x4b62ee833903ca 0x1bf40ea8b230b25 0x112c56681d915c2) (w 0x1406c812d0076 0x149c23b849f01a6 0x269c30b882b102e 0x160c204882d07de))))) (q (q (q (q (w 0xea45b585bd0b52 0x339c30a89f707fe 0x338c490826101d6 0x331418f88628077) (w 0x58c3f3826b0f9e 0x1342069c133068a 0x148c06980091902 0x2dac2c185dd0076)) (q (w 0x269c1ff840b0752 0x248430a80eb13ee 0x339c1308ce3102e 0x24843248b6a8077) (w 0x98401d80d39142 0x193c672403b99c6 0x4b652a892081d7 0x28c3ee8cdd1571))) (q (q (w 0x164c3a1887f01d6 0x185c418882b0a96 0x20b428386490c2a 0xa5467383ef1242) (w 0xf9c2eb85a9127e 0xe94671887900d6 0xec1ed83e10d62 0xf6c6718c7711b6)) (q (w 0xaa0ecc03b074a 0x114403580eb1472 0xea4450840b19ce 0xec1ff8a0903b2) (w 0x9864d587dc8057 0x26943f38251121e 0x20b409983ef1472 0x1bac0c843db8812)))) (q (q (q (w 0x174c1ed826b0f9e 0x16a4673864f0056 0x2a5c09984bb0b7a 0x228425886171412) (w 0xec0ec83ff0752 0x9ac0c987ce8057 0x164c2a58b7687b7 0x20ac01586811252)) (q (w 0x10241f78617105a 0xffc1d484bb0b52 0xae490803b03b2 0x243c1f3c2930fb9) (w 0x20b44d287e704aa 0x1f3c00587aa8eaf 0x2b9c014875704d6 0x248450488170c2e))) (q (q (w 0x4cc01583ab0896 0x12c42d485bd152e 0x339c45083a90976 0xfbc0ec803b09de) (w 0x338c204840b07fe 0x12c450b849e8017 0x339c45088e914e2 0x338c00581d90076)) (q (w 0x185c46a400b9242 0xae67381d91242 0xe2a225c0131499 0x3ec19484db0dee) (w 0x1fe464d8ab50f56 0x120401d84ef0c9e 0x208467388171062 0x237426d438b8016)))))) (q (q (q (q (q (w 0x1ac37580eb0def 0x1f744e7865d0cd6 0x13bc25d85d30716 0x185c4d384631412) (w 0x205c41884810056 0x339c01d89211042 0xae49086150016 0xe2e07d8a4909b5)) (q (w 0x338a015c02b19c5 0xac01d84011462 0x265c52784148cd7 0x2884079844a8eaf) (w 0x1bec4a68a3f091a 0x1cf454e40f38902 0x1854418854b01e6 0x141420a87ab0086))) (q (q (w 0x13bc43b8463094a 0x338c490865707de 0x2c4108ce7102e 0x20b401d802b1056) (w 0x19ac3ab87f90cd6 0x339c4908ce3144e 0xac00581d90076 0xae30b89208017)) (q (w 0x256c5b2400b8016 0x2e8c3ee403b904a 0x149413783ef121e 0xa32079c5a917c2) (w 0x10400d8095058a 0x4cc48780f30fba 0x1baa020c5a90a4e 0x136c1d588790126)))) (q (q (q (w 0x13bc23b84b109b2 0x3cc020899a81e7 0xfbc2c9873d0df6 0x281c40b8a1b04a2) (w 0x1f9c2dd85a91412 0x20c42a5837106be 0x20ac2d9882d0c2a 0x33a42de81e50c2e)) (q (w 0x24840058ce31856 0x2f2400e84508083 0x265c2498009011e 0xea446a89710986) (w 0x19042c185d10c32 0xdc418686170082 0x16ec0f28bc5025a 0x338c6158ce90b7a))) (q (q (w 0x338a00ec00b1242 0x338a020c00b08d6 0x93c4e4408f81a6 0x265c2138553082a) (w 0x2dac1af88d50c2a 0xb140f286170c92 0x7404789710596 0x2c6718c2b0082)) (q (w 0x2e49086191242 0x278437e401d9012 0xec44e188950b52 0x116c3c940418a96) (w 0x14fc28d84a90dba 0x79417d8bf30696 0x1d1c16282b90db6 0x8c411a85b10fba))))) (q (q (q (q (w 0x24a44c08aed1742 0x1cac39286f30e1e 0x170c49086230ab2 0x152c00e83f519c6) (w 0x121c17589de811f 0x8e41188c3681a7 0x1d0c339835081e7 0xfd406980f31742)) (q (w 0x253425785e6825b 0x2e8423e873d0e76 0x52c32d80f311f2 0xeb41d9812d029a) (w 0x7467185c3011e 0x12bc0b9408f8a96 0x1cf44a685111442 0x8e41a840f38b26))) (q (q (w 0x52c069412d829a 0x146c079851481a7 0x199c3b486e308fa 0x541d6812d01a6) (w 0x1374387855b0ab2 0x1d0c39e87410ce6 0x15b42c2808f0b26 0x10642dd85db0bae)) (q (w 0x152c0208817140e 0x24843118ce309de 0x20845bb801d07ea 0x293c52540159242) (w 0x137461140419142 0xafc3ee8c850e7a 0x152c1a4801d19c6 0x23e416882b1062)))) (q (q (q (w 0x1e400784851369 0x10d413d84d912ae 0x1cf435486fb09ba 0x193c11a8c850e86) (w 0x338c2e189210c46 0x20b4418854b0692 0x34e00e882b0762 0x3bc3758b97034d)) (q (w 0x1cc4118868a825b 0x157c4ab8595041a 0x1bf443481d50ab2 0x2a0c0ed812d09be) (w 0x188c04781e505f6 0x20c42a58ce30b86 0x20ac1d88507105a 0x2c4ff8537003a))) (q (q (w 0x34c3ee83a50746 0xa5449084ff102e 0x16a42de84ef07a2 0x1854020893f00c2) (w 0x2484005882d002a 0x228a00ac82b19c6 0x338c49080150c76 0x23e65e84e2802b)) (q (w 0x34e67189210b66 0x23e671808f1241 0x13bc41089c316ed 0x4b640b801d1242) (w 0x18540a5c64913fd 0x338c2dd8a070016 0x27fa0b9c3a51242 0x1020ecc6070c86))))))) (q (q (q (q (q (q (w 0x16ec503812d02e6 0x34c416808f0b52 0x2c41580150fce 0x248430b8ce31242) (w 0x10630a8920802b 0x23e00e80730f25 0x211c2e986370c95 0x34e00a892119c6)) (q (w 0x20ac41888e71041 0x24845a988e319ae 0x5ce22a801d19c6 0x4b4106c6171055) (w 0x16a42368a31105a 0x281427d881702e6 0x13bc42380d31242 0x28c436c801519c6))) (q (q (w 0x2c502846d0962 0x4b600a884719c6 0x1f9a0b9c64f07b5 0x19cc0b989cb1906) (w 0x152c2f3875f10fe 0x20b423b81330bfa 0x27b42928a130c96 0x20c4239842f154a)) (q (w 0x338c0058b47142a 0x29142cc41739242 0x152c1fa8235087e 0x338c3f38b8d105a) (w 0x1d22127c271003a 0x164c2f4822f05be 0x1bb449489810b32 0x20b42a583f5087e)))) (q (q (q (w 0x17f431f82071632 0xd7c1b1864b03ca 0x154c0b98821049e 0x10bc4188b531056) (w 0x2d1c2398a150832 0x248400580d3025a 0x115400e8ce30b86 0x34e00a83e1108e)) (q (w 0x13bc2d489c30419 0x20b427d8817003a 0x11b451886d91042 0x1854418800b108e) (w 0x338c00a8a050962 0x5450284bb1242 0x34c047812d99c6 0xafc5ad81e481a7))) (q (q (w 0x5ce67189210572 0x10bc0b98acb0bb1 0x34c3ee812d08e6 0x338c00a884707c2) (w 0x218200ac00b1242 0x152c4bb40d385ce 0x1452096c4810e66 0xec4240843b0e96)) (q (w 0xa36081891c849f 0x2484175c619102d 0x24821d9c48105f7 0x30e21d9c3b316ee) (w 0xdd466382690b7e 0x2c32581990c1a 0x149c4d281550c5a 0x2d7a0aac00b0a4a))))) (q (q (q (q (w 0xc2432043d1811e 0x106600a8bc507b7 0x185c40b83d11055 0xafc1e8c7dd0c32) (w 0x11bc670829519c6 0x106403089e908aa 0x5544508583086b 0x11dc1d989211042)) (q (w 0x16c593444b99c6 0x1924225445b800e 0xecc490882102aa 0x10d21d9cce308ee) (w 0x55445085830c92 0x16820aac92119c6 0x2d0c3ee443592aa 0xe9430c849e8897))) (q (q (w 0x104c00389210c2a 0x11f600585b30b76 0xc240f2845b1535 0xea430686170c82) (w 0x2c291841308fa 0x16ec2de86230b86 0x248400a86150b66 0x272c63d864088b7)) (q (w 0x541d488a10c1a 0x52a23ecad11242 0x18542d9800b0c32 0x16ec23e83a51242) (w 0x26220a5c45b0b7a 0x205c3f383b105ce 0x122c418835f0a96 0xea450b81e51056)))) (q (q (q (w 0x15b42c185850afa 0x16ec2d9882d0296 0x24841d98ce30b7a 0x1340f5414b82aa) (w 0x228467541eb8196 0x116e490858313b6 0xdd223ec2690bb1 0x248420c847d0a6e)) (q (w 0x10fc04787dc890f 0x176422a8a0502e6 0x1d741f786f10bae 0x18341ba85eb15a2) (w 0xb9c243864b0bfa 0x20c420c87e708fa 0xecc0a5845b0c2a 0xf42047c92119c6))) (q (q (w 0x1154502829502e6 0x183467185d70bb2 0x338c22d89210c96 0xa141ac41738296) (w 0x127c56689fb01be 0x17644aa86190b42 0x5a40b9851d0a66 0x52c22d8615011e)) (q (w 0x23e4908ce302aa 0x1ccc38c83d712ad 0x205c3b289c30762 0x146c28a861901e6) (w 0x1d0426e86f30e1e 0x170c2a585930e7a 0x20c41fa862319c6 0x33a2079c9210c2a)))))) (q (q (q (q (q (w 0x26f42128427197a 0x52e490800b0b42 0xec413485df1531 0x66440b85fd03ca) (w 0x152c1d986190c96 0x17842a9814b105a 0x24845bb802b1056 0x4b20aacce3011e)) (q (w 0x186432588170bfa 0x20840aa8455025b 0x154c0a5882d1056 0x24845bb85e10056) (w 0x20820aacce3011e 0x52c416882b025a 0x2ddc2f0802b0aa6 0x27cc671808f1242))) (q (q (w 0x338c49081550b0a 0x157c18a85ec825b 0xec437c8869129a 0x145440b870d0e16) (w 0x152c096852f0c32 0xecc0a5882d07ea 0xac2a9882b1042 0x23c4908b770bc2)) (q (w 0x3cc416412d99c6 0x20ac09685a90b66 0x338c04788210056 0x11432d402b8766) (w 0x15644bf851a811f 0x4b61d584e481e7 0x138209cc1390f85 0x246437d851b0316)))) (q (q (q (w 0xec439986ed0dde 0x25544de414b87ea 0x1854127883082ab 0x20ac0aa882d07ea) (w 0x2c22a842d0c2e 0x14bc67188211242 0x18544c1883082ab 0x2e24415856d105a)) (q (w 0x14bc0aa87270bba 0x338c16288211242 0x12042a580f282ab 0x1f9c02081491062) (w 0xec40f283f506be 0x15b42c285bd105a 0x17742ed8b891056 0x1f3c4908ce30e4e))) (q (q (w 0x12045bb40418056 0x19e4415882d0296 0x1154502860d0c2e 0x1e4c16281550082) (w 0x208404080710fba 0x24840158ce30f9e 0x2cb40f2404185f6 0x18346468b5c81e7)) (q (w 0x335c5028cdf0b9e 0x24ba0a5c10308aa 0x161454681e506be 0xec40a585dd1712) (w 0xa44415881703ce 0x1ac30b86191166 0x1f740388793058a 0x248402087cf0102))))) (q (q (q (q (w 0x52e671802b002a 0x28140aac5830bb9 0xb140a585331142 0x20403887dd0f26) (w 0xac67180410f9e 0x10640f240419242 0x160c2ee82cb05a2 0x248429a85330752)) (q (w 0x7644f3414b99c6 0x87c32083ed0c32 0x228c00582d512a6 0x14cc1d485830bba) (w 0x5467189210a6a 0x16f403041738296 0x14d429983a902e6 0x294a0b9cce31242))) (q (q (w 0x320434082931252 0x18642a583cf01d6 0xce430b8a871056 0xae403081e50b52) (w 0x17740a58173057e 0xac00588a3105a 0x160c30a88310082 0x338c29a85330752)) (q (w 0xa32005c921002a 0x186441588170762 0xac3e789210c2e 0x2c22a846f0f26) (w 0x14dc2998ca50752 0x2e0158ce30a6a 0x1bc427089dd0885 0x40c34186850df6)))) (q (q (q (w 0x185c41583b10a82 0x1f3c00580411242 0x2e49082eb0056 0x2fb2030cc950f9d) (w 0x8a4098812f004a 0xb441a080370c32 0x18462380eb8b0a 0x6ac1358ca506e6)) (q (w 0xac67180150016 0x1042a0400b9242 0x20b20a5c02b0f9e 0x1154451882107ea) (w 0x1a1437888990886 0x2c02083b10296 0x20ac4908ce30b0a 0x18644908617102e))) (q (q (w 0x3ac030414b9242 0x338c00a826b194a 0x52c0d589210056 0xac6378ca4802b) (w 0xec46614015802a 0x205c2a081030902 0x10430a88310c32 0x208401587cf002a)) (q (w 0x248430b882b0016 0x565ac86408017 0x1fa2005c00b0039 0x1f9200ecbcb11ca) (w 0xd42015c7ef1482 0x2dfc39c80419172 0x1f3c37587b30056 0x9c5118975121a)))))))) (q (q (q (q (q (q (q (w 0xa1422883ab15ca 0x7941af8817171a 0xea44e484c10456 0x14bc4f28cc7082a) (w 0x192c1f78997084e 0x18d431e85d111aa 0x255430a85830b0a 0xf6a015c61912e2)) (q (w 0x52e01580eb8c1e 0x28c0498953197d 0x76624084e082e7 0x16f40f286450f01) (w 0xac2eb814b049f 0x190c3c0402b8c2e 0x1e020a5c1e50d2a 0x13440f283a90c1a))) (q (q (w 0x113c205814b0012 0x17720a5c6190eea 0x52c0f2858502e6 0x28e20a5c02b0c2e) (w 0xf6a0b9c3a91142 0x1dd400481730b06 0x183c30b86190056 0x2645ef428d8296)) (q (w 0x9c26684c285f7 0xea44508451061a 0xa3405988bb013e 0x18643ba814b0c1e) (w 0x2ce30b802b05f6 0x2b4a0a5cb6b13b5 0x1502146c3ab1446 0xa3422882fb80d6)))) (q (q (q (w 0x1dfc44486fb0d0e 0xc3465284c308ee 0x2c0f2830906e2 0x1e0440b87cf1122) (w 0xea445085bd0c1a 0xa3630c87750296 0xa342c180eb049d 0x1dd40a585bd0166)) (q (w 0xae30b86190056 0x2ce3668bf70fcd 0xdcc4ed8b7f1115 0x138c3e787e71062) (w 0x2c102861503ca 0x3ae015846308ce 0x1fe20a5c00b13a1 0x816005885f12ce))) (q (q (w 0x269c3068641063e 0x11ac13580eb0b0a 0x1f72075c8910056 0x9441c88bf1156a) (w 0x2082059c5d50166 0xfc37587e70e12 0xfbc1488a8d004a 0x2cc2d08ba5171a)) (q (w 0x17542e789db0ff2 0x19040eb85530c32 0xc241b8835f0c2a 0x9ac23184670016) (w 0x1f3c307889108d6 0xac30b80eb03c6 0x11ac1358204807f 0x303400a831f1122))))) (q (q (q (q (w 0xfe015803f0a5e 0x3ae2c28b490c81 0x4fc11583ef1485 0x2cc41089c90b42) (w 0x1eec3f388a1037a 0x154c30c87f90f26 0xd7c30a8641160a 0x2c0f2830906e2)) (q (w 0x191c075846b08ce 0x222c41840b38c92 0x2284410813f0c2a 0xd8c00587bb0fce) (w 0x2ce23380b306e6 0x8140f283411959 0xc2418f82710fb6 0x303432585bd002a))) (q (q (w 0x3ca075c0b308d6 0x18e432585bd0ba6 0x28c60680150612 0x3cc07587dc81e7) (w 0x326c1c740b38166 0xd0442f86cd0ff2 0xc7c18485bd03ca 0x1f6c60680150c96)) (q (w 0x2c059852f01e6 0x185c015803f08d6 0x16842128964802b 0x5600a88088057) (w 0x1fca059c9410ca5 0x250431540eb988a 0x30b2079c65316ae 0x1bfc270424f8486)))) (q (q (q (w 0xa36081868884a3 0x2fd2186c81b087d 0x11ac2ed43399586 0xdd633086528683) (w 0x6021d9c5810bb9 0x8c1e443cf81c6 0xf260ea86528047 0x113c22883ff0775)) (q (w 0x37c17c43bb88ca 0xf6e0ff8c2687a3 0x15aa20cc54b17e5 0x112614885dd0892) (w 0x8a22dc2491391 0xecc148856b07b2 0x300a011c58103f6 0x1bcc444447d8622))) (q (q (w 0x12360498450890f 0x2e7a1bac3f506e9 0xfd428d44bb9002 0x189c56044c18902) (w 0x1aec0818af1176e 0x1c2c4a686fb0e22 0x301c0f944cd8902 0x23520f9c27f0502)) (q (w 0x25542a8858b0b36 0x121c39944e58da6 0x6ac020819289f7 0xe5227fc37d073a) (w 0x141612385750c36 0x144630d85550ad5 0x3de1d880f71111 0x2fd22acc41f0e91)))))) (q (q (q (q (q (w 0x16622bec00b1122 0xcac3f043c98792 0x2d5c3e3459b8fe2 0x1fb22ddc8910016) (w 0x29722e8c8270292 0x232c34940a5814a 0x16f416489368ba7 0x18540ef800b127a)) (q (w 0x11433a42c98c36 0x2b1452383b50542 0x7c43528347124e 0x24dc3ee882f046a) (w 0x1374134826d116a 0x1f9c1be82630efe 0x1854419825903be 0x186c415861d102e))) (q (q (w 0x177e1b182c9105a 0x1f7411a881d12b5 0x20ac2a588b505ce 0x40c66987ce8bcf) (w 0x227c18e87f901de 0x1f743d5828b03ce 0xd1c44986bb0266 0xb9c1be86931116)) (q (w 0x183e1b6800a8c0f 0x187c41988170c0e 0xd8c3f385e70c2e 0x20b40ef826904c6) (w 0x177e2ef883107de 0x20b430f8607102d 0xd1c0f583508c0f 0x79c14587dd046a)))) (q (q (q (w 0x213c45b88690ab6 0x152c4178bf50ca6 0x181c41589370bce 0x9640ef88330c1e) (w 0x9b41be8269105a 0x183c1a341eb84c6 0x185c45a82e70fba 0x20b40ef826303d6)) (q (w 0xd8c3f341eb84d2 0x164414041eb83d6 0x114c22a806b0b8e 0x249c40483ab089a) (w 0x23044348b850ab6 0x2c940f886531282 0x98c45a426d8fba 0x177c0ef884f04da))) (q (q (w 0x185441982c904d2 0x186c415861d102e 0x9b641681eb1062 0x20bc164c5bd126d) (w 0x20c430a861b04da 0x7ae13481df03d6 0x223a136c1df0591 0xa9413d42c985ce)) (q (w 0xf061e0856a8b23 0x2eda2efc2bf1521 0x522f3c4df10b6 0xf8423a46079462) (w 0x1384253848887c3 0x16d4499448989be 0xe1c0058778894f 0x119c43989a68c4f))))) (q (q (q (q (w 0x18b62048c168c57 0x2142215c4250855 0x18d6003816b0ed6 0x228a31cc5371751) (w 0x220a31ecb890442 0x856124828f042a 0x148231fc9550b45 0xfa6093812b07d2)) (q (w 0x2faa290c05518f9 0xd044b24643852a 0x191e2d98b8908da 0x201232bc1d10189) (w 0x2044406880b144a 0x24b44154661900e 0x7661d881d88cd7 0x2224342c3790ff1))) (q (q (w 0x2e3c41746e38016 0x1be612485a28ddb 0x110237ec1c90739 0xb041ce470988ba) (w 0x1a2c35582b08e17 0x60c59c8ccc8563 0x1aae59b8b1e8d17 0x69a26fc0fb09bd)) (q (w 0x1c3605188ab01aa 0x118c63b856709c9 0xe8c1d38a030802 0x13960018c788803) (w 0x159e229842508a1 0x1f3a388ca8f1089 0x1c664178845126a 0x2872393c1cb14a1)))) (q (q (q (w 0xd5c5d947318a6a 0x1ce629a8a3a8e67 0x5239dcc731949 0x19645de401582e2) (w 0x1cf61c088848cb3 0x103a3a0c37d1341 0xdf41c7440f924a 0x16461bc85908e97)) (q (w 0x181a1c2c3851119 0x434668460782e2 0x1dae1bc8c328eaf 0x11c2011c2bf0045) (w 0x1c0524471874a 0x1c4614a8710814b 0x33223c0cca31041 0x2c1c8437b86f6))) (q (q (w 0x19546324391870e 0x1a961c086a48f67 0x11c23edc16d16c1 0x2c64c4471874e) (w 0x20060858b148fdf 0x201656880550341 0x20464248a3d089d 0x15fe2cb857f0501)) (q (w 0xd3240dc13f0f75 0x1ab4159481d8c22 0x19543cc42b38d1a 0x302440a468d8f36) (w 0x1f02186c30d0882 0x1fc2356c7c30caa 0x2e3a32ac7ed0caa 0x121c61847c18872))))))) (q (q (q (q (q (q (w 0xec457b88988f87 0x216e62787aa902b 0x218659789c10429 0x175a431cb751631) (w 0x16d401585db18a2 0x16d64de802b95d2 0x1065bf804106fd 0x105a121c2431169)) (q (w 0x1c053437f80aa 0xbf417640a7800a 0x3ce15780f285db 0x210217ec76f0fb1) (w 0x64a20bc7ff0656 0x2e3c21f45d79996 0x1f54157878890e7 0x21e642c8ca690ef))) (q (q (w 0x203a442cbc70f9d 0x382446c7d50102 0xec426c488f8212 0x14a456a852c912b) (w 0x22ee1b38c3c9173 0x232e05c8c7303b5 0x1c7644181610e39 0x1f4246acb6f09b5)) (q (w 0x7c41f348d98206 0x211c21948dd83ce 0x6f43c944338972 0x69a25cc7bb0ff2) (w 0x238e0d5810b002e 0x239e0d58c6b04d5 0xd34025825b0475 0x239c649423b869e)))) (q (q (q (w 0xadc15e81e491cf 0x243e1b28ca491f3 0x3bc3bb491d86b6 0x1de643b87789243) (w 0x249603982a716bd 0x20fa496c00314f9 0x14fa497c7fd138a 0xfd421f493390f6)) (q (w 0x4bc1858128926b 0x104602a84109283 0x12ee005887b0975 0xeca43dc235148d) (w 0x22dc44b4953859e 0x1fda4b3c68112af 0x1f1a3d4c7a90652 0x1de6448800b0ef2))) (q (q (w 0x157a448c2a50b95 0x198a4b8c3b503ea 0xc841938a61182a 0x8cc03c86a492ef) (w 0x260e07f8bc092ff 0x2626109820b0ab5 0x552253c3a7094d 0xaa0aac3a9134e)) (q (w 0x6ec3dd402b93da 0x1fa20ddc7ab0ff2 0x24b24cbc7eb0a96 0x28c1498a6d0052) (w 0x266e11a873c925b 0x2f3457e810714b1 0x110a4d0c75b17a6 0x18f416a49a58de6))))) (q (q (q (q (w 0x1a7411e49ab9712 0x1a7644e8a56847b 0x22762d989e31379 0xc9443684cf0635) (w 0x21a42ad854f0e42 0xc9634986bb0ca6 0x6ac25c877104d5 0x26d65fd81a2899f)) (q (w 0x27065ff8c0b148d 0x133624084cd0a2d 0x181228bc6730699 0x17323b4c6690ed2) (w 0xa8c1bd40b38166 0x270e258812886f7 0x1f443e68a250fa5 0xa9442780b28f9b))) (q (q (w 0x26524e2c82f0016 0x1dcc3c94995803e 0x270e25b89c28ee7 0xd61de803507d9) (w 0xef606c80d50319 0xfb6001809b1915 0x34a4e5c46b1329 0x2140d040d38902)) (q (w 0x43466949cf82a2 0xa44644820293a3 0x1416080910396 0xb6016806c8407) (w 0x1b641689331011 0x9fa499c74d0845 0x277634986a91382 0xe7418f89c10635)))) (q (q (q (w 0x1a4c35d89dd052a 0x27763168c609383 0x23f24d5ccc71355 0x29d455749df82a2) (w 0xafc22449e18522 0x220a224c58103f6 0xc6a4f1c025003e 0x13d426f49f38662)) (q (w 0x13d65f7867889bf 0x27ee0ef821b14e5 0x114237ec2c30df9 0x15962ee82910aca) (w 0x281e1c3800b17f1 0x1e12509c6f50911 0x11fc2f647858746 0x1d1c32d86dd05c6))) (q (q (w 0x17142d887490e8a 0x124008825f0422 0x2da41408ac507aa 0x194c43486930d52) (w 0xf2420f8bf51302 0x121c57640498a96 0x18bc1c485cc84bf 0x107e5f3834c85c7)) (q (w 0xb9c35d86730f4e 0x121e30d883088ff 0xb9c3d382730699 0x1d1630e88308b63) (w 0x2c9441988930f55 0x20bc49288088e8f 0x1bb43ee882b0f26 0x1eac07d8b9c8e93)))))) (q (q (q (q (q (w 0x40c0378718924b 0x2a38ccad70f26 0xd6c0054a1582e2 0xc7250dcab1142f) (w 0x135440b4a1d955a 0x152c2f6855f0c32 0xc7426e86a11302 0x193c39e86a31162)) (q (w 0x11445754a2183e2 0x2b242cb4a2380d6 0x6bc02045978aba 0x32bc34686ad0caa) (w 0x19565b9800a835f 0x130c30e8ae71445 0x19141378c19017e 0x176c2c382270c92))) (q (q (w 0x34432a83b30bba 0x794002800701be 0xdb40b882f505ee 0xc1c005835b06de) (w 0x2acc40440bf80d6 0x2fc3e7808100de 0x18742a08816817f 0x286c1a686c70d0e)) (q (w 0xcec62044c385b6 0x130c0d5885b187a 0x1f3c06b80d10fce 0xdb417a82f703ca) (w 0xc1c005835b06de 0x185417b40bf817e 0xc1c005893d06b6 0x7c450e87408987)))) (q (q (q (w 0x1b0c458861b1056 0xbdc3f380db069a 0xb6c327835b05ea 0x130c05f800b060e) (w 0x1e9a05fca1b105a 0x2304458873d1186 0xb9c1a686c50d86 0x1ca206dc1f10016)) (q (w 0x33a417ac00b0b7a 0x2a17bc00b12a6 0x1c6c2bf44c398ae 0x176c2b685a90aba) (w 0x1a8c26e84c30bba 0xbdc41581f10502 0x20244168a1b0c9e 0xdbc61e854085ef))) (q (q (w 0x130e005861d102e 0x1c8c0ccc19903c9 0x16542b685a906da 0x130c418854b18a6) (w 0x1a9c49484dd0d0e 0x7c414086a10d46 0x20b450d864f1056 0x2c3e7879300de)) (q (w 0x2c51b81988987 0x15761b78c3c8333 0x14a43dc457f8016 0x52409b839d039a) (w 0x11141e3803d0266 0xc7c2b5822909fe 0x15fc426850b03ce 0xd6c08187e705ce))))) (q (q (q (q (w 0x173c17a861f102e 0x15541b6819900ba 0x130c2338a1b1062 0x1f3c3c9806f05ee) (w 0x130c30d88090016 0x6661b4800a807b 0x3d41c2806b1791 0xe741b787ab0356)) (q (w 0x20ac0f8800b10fa 0x7943578225044e 0xd0423585bd0332 0x1f3c01e82d3180a) (w 0xf6404800b1436 0x11441f783ab0b2d 0x7c417b806b089e 0x254c2b685a91056))) (q (q (w 0x20b450d85dd0bb6 0x66600582cf1012 0xb9c5b489910699 0x20c4304864a839b) (w 0x20ac56b87e7039a 0x15b42c085cf06b6 0x11dc1c542278016 0x187459a881716de)) (q (w 0x19143f383971062 0x20b405f864f06b6 0x16a43d5800b02e2 0x1eac198882b15ae) (w 0xea411385d9150a 0xf40cc846708c6 0xb3c4048a1b105a 0x7f400442298016)))) (q (q (q (w 0xeac0b9896d0a22 0x1f9c06985e71042 0x205c1ad8b6f01f6 0x8a430d861f1062) (w 0x20b450d8331044e 0xb3c01e8a850f56 0x118c00581710752 0xf6404819908ce)) (q (w 0xf400581711065 0x34e3058830807b 0xf40b9cbbf0015 0x6662f08620807b) (w 0x29ea113c61f102d 0x176c4d384bf0966 0x5c430e861b0c92 0x1f9a114c00b059e))) (q (q (w 0x20ac1ad81f1039a 0x2c3918a370ada 0x8a4418882d0c92 0x2fc404803d02e6) (w 0x1254410403d9436 0x24d4099881707de 0x1bcc1a88899087e 0xa0435086a7116e)) (q (w 0x1154502879300e6 0x1f3a0e6c1f10c9e 0x1d0404080731642 0x2c0f880db05ce) (w 0x72c04087ce8453 0x205c1ce8b47102a 0x15b41128455039a 0x20c439185db0c3a))))))))) (q (q (q (q (q (q (q (q (w 0x7c416784390452 0xd6c3f38a371056 0x2c50d803d105a 0x240c24888208453) (w 0x1c9430489290bf6 0x15b42c38b851832 0x2c16781710bba 0x20f443842f58aae)) (q (w 0x17ec5b784770922 0x7345a386091136 0x205c1d882f508aa 0x5c405f8a1b0c3a) (w 0x20b401e84390016 0x155c2a882290b52 0x2fe005835b0fce 0x2fe05f861b1055))) (q (q (w 0x4b63a0812d0881 0x72c1118c691655 0x1cc3e78793151e 0x1154096806b0102) (w 0x208441585810766 0x7542ca89030a96 0xb9c1a686c50de2 0x77c1ad836f0fce)) (q (w 0x20c42aa800b059e 0x286c11485a9017e 0xf60b9882d007a 0x2dda05fc6750699) (w 0xa9c65d412d8bca 0x193c140827d192e 0x2eaa0e6c03d1436 0x23ea111c00b058e)))) (q (q (q (w 0x2882114c00b1676 0xbd610682c785ce 0x165414c83230ab1 0x152c16384bd0b32) (w 0x286c3cc86171056 0x81c4168623007a 0xa6442282f48533 0xa664168a1b04e2)) (q (w 0xb1c46482951509 0x286c005882b039a 0xa643d58617105a 0xd3436288c103aa) (w 0x20c43f381e505ce 0xda41b68a1b0c2a 0x1eaa0e6c00b06b6 0x1b1c3438a0f1136))) (q (q (w 0x20c43e782e7069a 0x88c19e8615151e 0x286c3f381e50f76 0xdbc1ad836906da) (w 0xf449e81cd0016 0x736170834e807b 0x2a14cc13712cd 0x185c56b42c7930e)) (q (w 0xb9c4ab86b3063a 0x4fc07d86151062 0xdbc0e487bb0f56 0xd6c3f388170c9e) (w 0x244a170c00b0c32 0xbd617381030292 0xc0411682070665 0x253c06d81e501f6))))) (q (q (q (q (w 0x4fc1b489131222 0x1f3c1b782e10f76 0x188c1c381f105ea 0x185441882e7102e) (w 0x18641ad87e70c1e 0x36e410820d0016 0x1cfc170c36f0f75 0x1f3c081835b0fce)) (q (w 0xbd60058619102e 0xdbc1b482231879 0x1a1c17a81ab073a 0x1f3c081831d0d72) (w 0x183c16388170c9e 0x1f9c30a883105ce 0xbd6005861906b6 0x88c17bc9dd0e91))) (q (q (w 0xf4138839d06d2 0x2c30c835b102e 0x36c50a860f058e 0xbda111c6150aa6) (w 0x7c417a82230396 0xf4138882b0aa6 0x285430c835b102e 0x185c30a80db0016)) (q (w 0x2c62f817281b7 0x88e06d893d007a 0x9c4005835b1719 0xbd606d893d007a) (w 0x4fc1a889450a31 0x1f9c2978bef1042 0x1cb433982cf142e 0x15b42ad872b0e1e)))) (q (q (q (w 0xf42d98bbf0e46 0xbd42a481f1127a 0xdbc3dd82231056 0x169217bc00b01b6) (w 0x202455280731876 0x182450289a70f26 0x1cb435482f70cf2 0x1c8c654856d0ab6)) (q (w 0x193c5df82cf0c7a 0x7c449e803d0b66 0x152400580db1056 0xf611182f50aa6) (w 0x1d8c21384351279 0x28c3e740db8c92 0x1f9c49e8041137e 0xd6c1b7803d0fba))) (q (q (w 0x25540d5806b0016 0x88e32480db0b42 0x88c17acbef1279 0x88e32485a112aa) (w 0x10445c480a3035d 0xdbc01e87dd0a42 0x6be035800b06b6 0x6bc20489bf1279)) (q (w 0x207444c41af8c92 0x2024415881705ce 0x185c30c87e70dda 0x2c0b8835b0812) (w 0x1f3c24086c085ef 0x186440b88210f76 0x20c417b84110146 0x88c1f781af0c2a)))))) (q (q (q (q (q (w 0x1f74005836f00d6 0x8ac06d81ab007a 0x1f9c66087ba81b7 0xd6c1b783ef1042) (w 0x6be005822b0a5e 0x10ea111c6490869 0xb9c1d8834d0c22 0x1bb4404882b102e)) (q (w 0x20c430b86190fce 0xfbc0d786150812 0x2c1ad81710446 0x218c49e41af8456) (w 0x2c1b4836d03ca 0x6bc111c03d0fba 0x176449e40db81b6 0x168c0f289550436))) (q (q (w 0x19241b4836d0516 0x6be005803d0fba 0x1f9c3e7806b0081 0xd6c1b782f50446) (w 0x36c547822b0356 0x1060058399035e 0x1eec3e786b505d5 0x7443d580410fce)) (q (w 0x6bc11580db151e 0x2c1ad836f0732 0xe741b682c68083 0x24f206dc00b0082) (w 0xe7406d81e51802 0xdb401e87dd0082 0x106005835b06d2 0x253c2d085ef1061)))) (q (q (q (w 0x1f9c4108521027e 0x24f42d9800b06b6 0x17d439c40db8bfa 0x36c3158473154a) (w 0x2dc49e85b30cf2 0x154c5d2847281b7 0x32a42d98b891476 0x205c06d87ba835f)) (q (w 0xe7405b81af0c3a 0x2e246008ca918be 0xd6c1b78223127a 0x1f741b6804103ca) (w 0x1060058369007a 0x28c37688991011 0x1a1c2a0882b0f9e 0xd3436286c70de2))) (q (q (w 0x6ac0b8828b0456 0x1f741b681e51676 0x205c30b8369007a 0xb9c035800b0c32) (w 0x2de02086151062 0x202418e89b1087d 0x74c53c80fb0dda 0x282457383e10f56)) (q (w 0x169c32283ef0c82 0xa1c10d863f15d2 0xb9c05b81e70042 0x79459d817106de) (w 0x1f741b6898706d2 0x255430b864f007a 0x20c40058619102e 0x1f9c03580410c2a))))) (q (q (q (q (w 0x283a010c00b06b6 0x1eec3e787ab0532 0xdbc54781d10fce 0x1eaa05bc00b06b6) (w 0x36e00587cf150a 0x186440b810301f6 0x7463278998835f 0x1f9a0e9c0711861)) (q (w 0x79c1ad81af03a2 0x84147822b0522 0x261c30a8831016e 0xda41b681e51676) (w 0xf43ee800b0082 0xdb401e87dd11de 0x1f72010c00b06d2 0xda41b6803d11de))) (q (q (w 0xc044bd40418016 0x4c11c82310192 0x157c2ca85ed0bd2 0x1b0c43481d5129a) (w 0x225c48889130d8a 0xb9c0f385a9040e 0x7ec415882d0a96 0x24f44fd85d904ce)) (q (w 0x104010800b06b6 0x2de0b9803d0fba 0x21a45b486291065 0x189418087688193) (w 0x17b42f482310956 0x324362875d069a 0x14ac41040c98a96 0x17b41f7851308ee)))) (q (q (q (w 0x11fc3a1875f0b26 0x152c05b81330192 0x16a4103882d05ce 0x7ec41581e70c92) (w 0x24f44fd85d904ce 0x104010800b06b6 0x2de0b9803d0fba 0x27ac2098097051d)) (q (w 0x1f3c56d852908ce 0x4cc09f81371042 0x20c42ee842f0c92 0x5cc4fd85d9016e) (w 0xf43ee8041127a 0xdbc3dd835b0042 0xb440440c98016 0x8c447b82b10cea))) (q (q (w 0x19cc1a8822b0472 0x11dc26d87010cf6 0x244c16d82dd0bf6 0x1eac5b7879301f6) (w 0x20b41c386fd0396 0xe740d58207123e 0x19142ee84551802 0x17641338b7903ce)) (q (w 0xda41ad817313f6 0x205c010836d0082 0x24f405b88310c3a 0x324005803d0fba) (w 0x13841da8674805b 0xd4423b82390462 0xb6c45b86fb0bf6 0x1b2c48986810d06))))))) (q (q (q (q (q (q (w 0x32401687cf0206 0x2dc418861d102e 0x79c5bc81fb1056 0x17640d5864504ce) (w 0x300410389fb073a 0xf43ee893d02e6 0x2c1ad836906da 0xb6010882d0082)) (q (w 0xb205bc6cb05d5 0xfe440440c98c32 0x8e412a859911ee 0x2fcc3b0865b0086) (w 0x121407d8bb70646 0x36c064881712e2 0x25342f680b70f9e 0x21a40ea86871162))) (q (q (w 0x225c36286c70d86 0x8a40d5862306b6 0x20ac2a582e70082 0x20b401e87dd0c2e) (w 0xdb40f286151062 0x2c0108369005a 0x8c428b875e807b 0x196c3b0866317e6)) (q (w 0xb9c103862303ea 0x20b430b882b0a96 0xdb40f286151062 0x4ec09e802106d2) (w 0xdbc01687bb007a 0x25c432d40c98016 0x1aec118872d0cc6 0x81c064831d03a2)))) (q (q (q (w 0x185c415854b05ce 0x1854418882d0c9e 0x3ec09d813d0042 0x1eec01e813701b6) (w 0xdb401681e506de 0x326020800b06d2 0x48c45084ef0b11 0x75433e89810c9a)) (q (w 0x2edc35b86b90d66 0xb1c06483010606 0x20ac2a582290356 0x1854418882d0c2e) (w 0x4fc41081330042 0xf409b80db01f6 0xb40f2836f0f76 0x104005836906da))) (q (q (w 0x2edc19180c88247 0x1854418875f0d76 0xf409b80db01f6 0xb40f2836f0f76) (w 0x104005836906da 0x17a42fe8122807b 0x20ac2a582e7007a 0x1854418882d0c2e)) (q (w 0xb41758021005a 0x2e005835b0fce 0x1a4a010c16711f9 0xf635d802d8016) (w 0xb043cd4041863a 0x299410a8cd48193 0x1f6c4fe40db8492 0x1f1c43b85ba8247))))) (q (q (q (q (w 0xe24436413d85fa 0x1d342bb84590b9a 0x175a0b9c00b10be 0x216a0d7c00b0102) (w 0x32aa0e8c7f906d6 0x2c05941d58016 0x1e240da87868167 0x6fc0db879e836b)) (q (w 0xc8411d41b5836a 0x248210dc20f05ce 0x9e42e942238016 0x2c1c082c905ce) (w 0x325c0398bba8453 0x8ee08182ea8473 0x184a133c2f11061 0x17842aa42798bc2))) (q (q (w 0xa662fb8830850f 0xe32158c00b0725 0x178417c42c78016 0xbc62f084a085bb) (w 0x18ca17ac6091061 0x2c31742f78016 0xbf6248883085f3 0x128a181c5e1093d)) (q (w 0x126c41843338bc2 0xe0624c883086d7 0x171a1c2c00b0b95 0x2c2e4438b8016) (w 0xbce1798830871b 0x17321c7c00b071d 0x2c49d43938016 0xe6624a8830872f)))) (q (q (q (w 0x154a1d9c5e10fad 0x2c3bb43e18bc2 0x1046005889287f3 0x217a209c5e10a3d) (w 0x2c31844278016 0x46608c8830886b 0x2fd2220c00b0efd 0x2c44444458016)) (q (w 0x1246005865288cf 0x180a24ac00b0da1 0x2c34444998016 0x127e2f089fe8937) (w 0x20c2250c5e113ed 0x2c3c144a39456 0x12f60058bf68957 0x20c2261c5e11475))) (q (q (w 0x2c40f44ff9416 0x144e2f085748a17 0x21aa28bc00b16a9 0x2c506451f8016) (w 0x14ae0058bfc8a43 0x2bba2a8c00b17fd 0x2c1a345538016 0x1556005877c868f)) (q (w 0x262a2acc00b1589 0x2c47245758016 0x151e00585468aef 0x150a2bfc00b148d) (w 0x2c44545438016 0x161e005886c8b03 0x1a922c4c5e10e71 0x2c65a45958016)))))) (q (q (q (q (q (w 0x166643a88308b2f 0x1b3a2ddc5e11189 0x17844fe45c78016 0x172e0058b568b93) (w 0x721bbc00b06ed 0x2cd4418401d8016 0xb2600582c88b9b 0x1daa2e7c00b0e95)) (q (w 0x2c07b45d38016 0xf2600583c881ef 0x2921bac00b06e9 0x2c27d40a58bc2) (w 0x175e005868a89f7 0x1cc22f2c5e10cc1 0x17843a745e78bc2 0xce600583388bdf))) (q (q (w 0x22e22fac00b0f85 0x2c14645f78bc2 0x12ee2f084ba851b 0x333a079c00b01e5) (w 0x2c49745fb8016 0x1826005897e8c07 0x1dca305c00b10f5 0x2c036460f8016)) (q (w 0x184634e883080db 0x22421bdc00b06f5 0x2c4e046138016 0xf462f083d08c2b) (w 0x122192c00b0649 0x2c12f40498016 0xb8e00582e284bf 0x1d1a30dc5e11249)))) (q (q (q (w 0x1784091400b8016 0x53e0a784b88247 0x6ac0d381a30126 0x81647682048bc3) (w 0x2740d381ab0c32 0x18761ad890b0226 0x2412310c0a308e5 0x187400446258c3a)) (q (w 0xcac30c88328c3b 0x1fe41ad890b140e 0x187408881ab06b6 0x18a61948a068c3b) (w 0x187448480970a09 0x92c53645058c4a 0x172a125c003012e 0x152c5ea461d8f62))) (q (q (w 0x147c3f446258922 0xaac60d462f8fd6 0x1fac62987e88c63 0x18fe4e380088c67) (w 0x2fca0e1c9c70385 0x314c3fe46458eca 0xb9c1fc464d8ff6 0x17ee17385fa8c9f)) (q (w 0x1282329c07d032d 0x14d61d384030a6a 0x28fc32ac6fb0881 0x19ee4b987f88cc3) (w 0x27a233ec8690921 0x1a0645085bd04d2 0x9a4341c48704d9 0x17a2345cb770d13))))) (q (q (q (q (w 0x265c5b48a070622 0x13743f487e10fd6 0x1a364858441129a 0x16042f581330d79) (w 0x12e434645eb85ce 0x331c2df84250bd6 0x11044a685fd06e6 0x276c2b6836d1216)) (q (w 0x98c1f089c90b06 0x1a2c1b185bd184a 0x17643408b0f0c1a 0x20d2212c5bd04d2) (w 0xd1c3ef87fd0f96 0x19cc3f382e7069a 0x2e343ee802d0d76 0xdb448583e11622))) (q (q (w 0x160e345842506c6 0x1f7c19585b1058d 0x1aec36a890b0fba 0x16c61738673069a) (w 0x242c016826908fd 0x16c4475868b06da 0xd8c1b6890b005a 0x1f72212c68b084a)) (q (w 0x10943fe83470ac6 0x1764131836d05ce 0x1a2c13485bd0b06 0x168a212c3630fce) (w 0x176421285618ac2 0x16f413482630b06 0x158e3a883f8884b 0x1f9c26582e70671)))) (q (q (q (w 0x205c41984350ac6 0x1f9a19cc36d1216 0x24413244358f02 0x2a844d08bcd14ce) (w 0x2c3c29784350fba 0x12e465282cb0682 0x10942de81df06e6 0xce42fe81ab06da)) (q (w 0x2c642b0826c84cb 0xd8c132826904c6 0x1ac2bb42658b7a 0x996132868884db) (w 0x4bc25b88e30ead 0x4340d588590256 0x11b423781bb140a 0x12e465283411526))) (q (q (w 0xd0c13483730b7a 0x9940ef81e306da 0x5460a881a284cb 0x996132836d11d9) (w 0x16045c683470075 0x1f9c5bb83e105ce 0x2f343ee802d0ce6 0x5c448584250972)) (q (w 0xd8c1318373184a 0x5c41b98ca504ca 0x2c2c004403b84ca 0x10d64cd882a8673) (w 0x19ea236c745102d 0x19f42ad446f852a 0x1cdc23e8bf28ac3 0xc9c34786690eca)))))))) (q (q (q (q (q (q (w 0x170c503847d8642 0x253426e803b04b2 0x158e1b6890b0882 0x160e0ef823f1169) (w 0x188c2b18363132d 0x1f822b1c3e118ea 0x158e1b6856306c6 0xd8c2cd8a070fc1)) (q (w 0x158c1b187e88b37 0xdb4485803b0b36 0x166e41185808ac7 0x8ac4e48ae308f9) (w 0x225c1a6832b027e 0xec12c85c30b9e 0x19cc36a82e707c2 0x11044a684dd005a))) (q (q (w 0xdb42b1859b1216 0xdb43fc842506e6 0x11f42a587be827f 0x98c50389c90656) (w 0x25342cd813f0f6a 0xf842b1844109ba 0xdcc01d82590b86 0x4fe212836d1216)) (q (w 0x3094102c90b0409 0xee1b6813f0076 0x1a0a09fc81b1041 0x9a401d8b770076) (w 0x96645d826a8077 0x98e16580650189 0x98c0f282d11869 0x2794502803906e2)))) (q (q (q (w 0x14e40d5826b00c2 0xb2e45383e884d3 0x195a134c36f04d1 0xb4c50283a90072) (w 0x121c2d9893687d3 0x109626685cd1136 0x1f9a266c2d30ec5 0x42440b835b084a)) (q (w 0x208441982cb154e 0x39425984bf0a66 0x14297885b07d2 0x30f4266806905a6) (w 0x5c413280070356 0x1a63e78269194a 0x396453802f0261 0x1f3c42d88a70739))) (q (q (w 0x30f40b882d304ca 0xdbc132c1ab194a 0x7941848b7c84d3 0x99401c826305a2) (w 0x2a7c09442cb8356 0x2bd4061817f00c6 0x18401c81ab0596 0x1a41d4826b140a)) (q (w 0x9a413285390a76 0x1f9c13385cc82ff 0x1b429e814901a6 0x1b8c46d86ff0e1e) (w 0xb1416887dd03ca 0x14045358817127e 0x5fc27789f50a0e 0xea4502803904c6))))) (q (q (q (q (w 0x9a413580611042 0x1a459c852f0356 0x99429d85370a72 0x8a42eb40698f9e) (w 0x216c1b7806081a7 0x484330417f8306 0xf41be8bb70f52 0x1f9c1be8817018e)) (q (w 0xd941b785370f56 0x88e11189ce8243 0xb9c1118b1d0c7d 0x1f9c1be81ab0652) (w 0x1eac3fc8c9b06ca 0x486090836f00c2 0xc7c1fc42238376 0xb9c39482cd151e))) (q (q (w 0xd6c07d87e706fa 0x5fc3e7836d102e 0x245400442638446 0x2a02132c9c718d2) (w 0x274c036861f07c2 0x4cc58b809106fa 0x1c9c0d181a70222 0x271c1b689630012)) (q (w 0x1852036c2651042 0xdf40d587dd0452 0x8a4160828e8453 0x4cc02b8b1701de) (w 0x1b404281a5034e 0x14bc0d58263138e 0x1eac111817f0f9e 0x1eac0dc87ba80db)))) (q (q (q (w 0x1b6090806d0f26 0x334c0d2805515b1 0x4cc09f8aff0bee 0x1f9a090c35b0fce) (w 0x4841ad817f8b02 0x23ea090c06d0356 0x2632111c33b066a 0xdb41b481e502f6)) (q (w 0x4346698223073a 0x30f403681ab0242 0xa8413f41218972 0x6245f4866303d2) (w 0x15345e185e882f7 0x1b46598ca483d3 0x19241a2406d8242 0x88e37b81948243))) (q (q (w 0x8a623d84af0a41 0x2eda131cb7503c9 0x144a134c7e701f6 0x7fc14942cb82ca) (w 0xca43fc41ff813a 0xb4e0fd89d8859b 0xcd643081210df1 0x201c41387090f21)) (q (w 0xc642f6848109aa 0x1b3446989170ef6 0x298c3fc832b058e 0x20221a2c06b1216) (w 0xfa63668917087e 0x1bb41f483910ff1 0xcd42a4834507de 0x68c0d584e3057e)))))) (q (q (q (q (w 0x295c16d8aa701be 0xa5448582cb02c2 0x20cc04880a300d6 0x92444181ff0012) (w 0xb4c30b82cb120e 0x68c0d5867a83ff 0xfac0b08359154e 0x2741658295050a)) (q (w 0x11742ed87fe866b 0xdd428b85a908aa 0x1fdc3f9878d0ffa 0xfa604e8cb6868b) (w 0x16a422a85db0dd9 0x1ee21bac3750a2e 0x1e4450381bd06ca 0x24043ce43eb8122))) (q (q (w 0x6ac0de81bf06ca 0x2443cb81bd940e 0xdd40de878e837f 0xcac1f483eb037e) (w 0xcd4145822b068a 0x28c419809100d6 0xe3a0dec35b1216 0x1b543fc81bf8656)) (q (w 0x251c0d5890b005a 0x20cc48281bd0246 0x48e1ad809d0146 0xb4c0dec46f0521) (w 0xb4c30b81ff0246 0x6ea19ac35b102e 0x69c0a989050216 0x20a21a2c1ab034a)))) (q (w 0x200409981690982 0x187448c8b010012 0x204c401883f088a 0x242c1658345066a) (w 0x7fc0918291052a 0xd6c40b82d30c2e 0x66b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(5,1116988375300759602),(10,136905372663886),(12,788221204657979531),(14,91282533493061170858680334),(16,986384536400289931),(17,72846304045474638944657577),(21,8892389113699075989684),(22,3539006),(24,96218408665137),(25,55616823422433217888854151),(26,70125667467950870095929479),(29,1974445),(30,2547774),(31,9187564034978701901982),(32,34088216215574),(36,2332747007691072335414038056222758),(46,130307833077937),(47,15717511525130361974661126),(48,105563720712225),(52,132505983500321),(54,995382389537398817),(65,23575750664013640577925126),(71,1751915099662180358),(82,1058448727440711795),(83,927828394523099279),(89,508963937866727472),(91,1288166384773357594),(95,94902853753730563974447110),(99,10201260055),(100,9150454352606544199696),(105,4243016875171815571478),(109,1058448728514576526),(114,534848433988481306033139097735),(117,1117005970171084857),(118,534854175943384603354314457224),(121,299615644945346908628552253457),(123,3800425643785434152982),(136,968376734960574611),(138,117658348617879),(140,968391028410359922),(144,1067473522304442515),(145,5030617002328431042995004254576755),(150,136895842115635),(156,9150287688078612226075),(158,74962256118040388954226718),(159,119857236893723),(161,1824007878944710662),(163,1819489987075645487),(165,1441257438036033568),(167,7084265881867237064737),(168,720663362091008139),(170,9187564032779678744752),(183,8043492070650799120522),(184,16712081601),(185,299615644908448921279753863201),(189,50180648906686069482110886288065486858),(191,12483190810),(198,1058466323049865370),(199,932333094467477639),(200,10551816850933027127318),(201,10551816850933027127310),(202,10551816850933027094542),(203,10551816850382935736334),(204,136354878636147),(215,2914864812663677116442),(218,711652313672458273),(221,105563586494497),(222,7084337945508253212704),(223,1441218405574623264),(225,7932820615057198170257),(230,1414193508872790042),(231,136902150955153),(232,779206302714044447),(233,100949475365900790123454481),(234,11806425149670295011375),(236,103367400792108542871592982),(238,222104838832168),(244,67133519155187911042231414372339908647),(245,1917101),(249,6125881982250684735367682497757198),(255,4766938243191631607324878666883159),(256,986406529787314318),(257,8486371564852415193233),(258,16644571168),(262,2039910),(266,1058448728514699406),(269,777461105199535243267045466158),(273,217903744076348815426325757966),(275,1892438),(276,4243192540849809039422),(284,8486430094597623701519),(285,16710361111),(286,14905446625006609326090),(288,7121253956603356496011),(289,8671005639326553186472),(293,1058472368014614667),(294,1058470170803527819),(295,1058442131310518414),(296,1932092074401251350),(300,99516406693921),(303,3948013103325702045758),(304,792727003308638254),(305,1049437680969285774),(306,986406526632845457),(307,102816485367922),(308,11437819058458370441241),(309,105563720646689),(310,78621993992239),(311,130302598029450),(316,1117027411990839411),(321,8633913992245169840270),(323,15705333875),(326,391847254589431834),(332,15235440754),(335,986406529786822795),(341,1842034374364004401),(342,1612355193965133865),(344,11806208975238511067168),(345,33852284366665173325643792),(355,1441187619047669808),(356,63225878364186),(357,842269348257161331),(358,12885368857),(361,1040434330005242023),(363,4868293345967603203088656224075916),(366,98968060182643),(368,1581084),(369,7627097171416228316218063256559649),(373,2039894),(374,34456525938062699905761286),(375,1396207697866981398),(376,981901281160478835),(377,102816350888050),(378,16443416690),(379,1693419987324829752),(380,1693419988130267192),(381,1288108114348081183),(382,120410819158130),(385,963886882650996851),(390,827014676889565655717609332750),(402,20106885893416393068330141799116275750),(409,981902380672106611),(410,571992983282095897381707178099),(412,716156463190515850),(416,1085497266461343889),(419,58827831918639),(422,172627285393450),(423,172627285393434),(424,172627285327898),(425,1414162721943142426),(437,120410684416114),(443,130868618315751959851843598),(445,15975173127648921772049),(447,1053962173398212751),(448,118211661160562),(449,1396163716999168031),(450,1657386792527724592),(453,1657386792527921232),(454,1657386792527921200),(456,1441187619047604256),(457,1657386792259289136),(458,1035924132972388494),(459,279240771163570190),(460,986406529451376754),(464,220457719136328),(473,1103499570611110003),(476,8080642294766793973914),(477,8523382166934332252302),(478,1058466322848080019),(480,8560329705973458714759),(481,1040449725315760270),(484,481939041164967978),(485,968387183005720710),(487,66496823744058005826723980),(488,116010557792371),(493,1040445325121503367),(496,15436898419),(498,842260551761551505),(499,93469629595694),(502,1035941726299480203),(507,27506161805062804009533446),(508,34088618967062),(512,132506923425997),(519,990912328639283339),(520,544983387828797465),(521,1117022464725647475),(523,1117024661869035577),(524,921139219294373828201833463858),(526,1504253408134668358),(527,11585348008035242885159),(529,7464226349789387355817909219360840),(531,3383358),(533,7564079388915934544008),(537,1085495068377948360),(538,11142869307262696292399),(541,1504246261309063238),(542,118207768879242),(544,3440702),(545,1504245711217672206),(546,3407934),(548,8892371099300633370793),(549,132503232192558),(557,1085496717980688559),(559,1824019977129828369),(560,1080966172868739123),(562,116562259992721),(563,3506238),(566,933974),(568,131955691233486),(574,61484056204830836598152633371479973932),(575,15975673097581874339896),(577,27506272503542194532073478),(579,1892466),(580,846853145309220564801958363154),(582,936862535235395729),(584,3473470),(586,3948017612972844769342),(588,113652751966364216383438932),(589,279240771163602966),(591,579422437386274564424498511987),(592,8117553798412569755763),(593,986399381619105906),(595,9187564045424532250829),(597,34760417753075723381891134),(604,105563586428961),(605,4746623651378383082843009983168538),(606,3383355),(609,1117025213504659571),(611,136352327991353),(615,986393881175244833),(616,1085481323139809415),(617,1085497268072161425),(619,1612416766616289350),(620,1540279456911474758),(621,1540279456911474710),(622,3449191),(623,1540297598853234713),(624,1540278906820018198),(625,1532072),(626,1035945575932190859),(634,1099010816001925296),(637,32342566113845914806902846),(639,990912325082046578),(642,118210050777247),(644,1117025214511390934),(645,2398292928205697581070),(648,1053969871657287846),(649,842269347921617011),(650,1558296054712647754),(652,1558296054712582170),(653,1558295504352788506),(655,4243233078742872473638),(656,522480785270915134),(661,35738087718944),(666,1058466323318284403),(671,12765628834750780792858),(672,1288077324331507726),(673,4243233078744013463599),(674,299607786669183913019509448718),(675,355810211233259542),(680,3959832602),(681,3357663246472329019406),(682,4243233078743140909098),(684,279249568330498086),(686,106113476460577),(688,468430992672538662),(690,8892267506061763010702),(691,113813212414094),(698,1116979573368815646),(699,56628070440974),(700,936862535503962271),(702,27918860446),(703,3959767066),(704,7718002714),(705,1035930730445004973),(707,544992735422562360),(708,1117025213437550707),(709,9150670557827942711496),(710,1117024664621293736),(712,11142342363015744405542),(714,56628003291150),(715,96723215838813775563456544),(716,990912328974811250),(727,198465338834984),(730,8892389113699881304244),(733,12013682803),(736,1099010266179010764),(739,414381199000584218),(740,579422134970316159343226077299),(741,292768064398032928),(744,8855419042361449373723),(745,11807033179050900578336),(747,17044175241230),(751,1085494515534741673),(752,7637816825065451446305),(754,7505070978810781986970028349177906),(755,986405980031524979),(759,842266599142604915),(760,96768432914478),(761,1761382),(762,34155954825249060804501518),(763,8080637785666051260531),(764,8634112159971199967296),(765,517972784979501082),(769,792356587177400458847073992736),(771,1121528814138654798),(772,463914196288266251),(773,58827831894042),(775,648554084227735584),(776,71031291772857637833588850),(777,13577312604387119996975),(781,103371201321320822661120087),(784,63173901247262591288475791),(786,4243237584543737692202),(787,35738289045536),(788,35738288914457),(789,1085496717511106767),(790,1058470171944542347),(791,579425458482892557694504747046),(792,7504788693721333267596206997389361),(793,886435798775119739300476305455),(794,8634062628076712738963),(796,120410080764061),(798,132506923434153),(801,1085496718316085297),(802,120906233092572646318964786),(803,8892389113699881058449),(806,886435798775146760898240577583),(807,517948045967949846),(808,1058442130840871051),(809,86441110967249853172858887),(810,2809918),(812,1441214007527989280),(813,213856219643910),(814,8486466158039661658246),(815,216055242899462),(817,213308745809960),(818,222652312666118),(819,224851335921670),(821,128658296430691),(822,106115020226720),(823,986391134678106271),(824,3099395317538511470598),(825,3547451),(826,2176945508470663233542),(827,106114751783084),(828,134156593750236),(831,3383583),(834,12885418031),(835,3514655),(839,220455571390504),(840,216059672625224),(842,990912325216264334),(845,747764146627700804244639965211),(847,720663361889640587),(852,3547439),(853,63),(856,1058466322915647686),(861,3547447),(863,113810124980367),(868,8633913987296629211182),(869,1288077324331507738),(873,1859799),(874,3547457),(875,3187043),(876,8634067138824709456076),(877,3252597),(878,218258695880776),(879,3285347),(880,131953073455153),(881,28724166703),(883,15052930516600733884422),(885,117658348617751),(886,131955220938833),(888,3481935),(889,3514703),(892,1062978719843836079),(893,3449175),(894,8892199939422901493913),(895,3514711),(901,869295894897623185),(902,932341340871843987),(903,3514715),(904,7121271970451505946673),(907,1824024375511933004),(908,4868347809888575149603633475354655),(910,581891969423525057927769604234),(915,932351236409311377),(916,12953419944),(921,986391134543929499),(925,8080619765770252140577),(926,1360143715536330794),(927,10551803340134145040406),(930,1761394),(932,8855473096556255772759),(937,96218677321870),(940,129207784562893),(941,788217356233130129),(951,864777997994369054),(952,986376289995956366),(954,8486488679886492393677),(956,8855301933380122443806),(962,1117025214175772877),(979,1396179110363332646),(985,4464621029226359275576),(987,7600896314770914394139),(992,79172421165135),(998,7505070978810781734718419558088734),(1015,69520835551177540049952810),(1024,788217356300263559),(1026,66194592298163197122363531),(1032,1067469673812541582),(1036,8053899350),(1041,8486484144393913065499),(1057,117657945956491),(1059,14832836817),(1060,113813011112078),(1061,11142342353119804121105),(1063,136354877808745),(1064,8634062630277010899082),(1065,1058459725644046478),(1066,1058459725644292241),(1067,102260688543771),(1068,119311441690777),(1069,85772107784223),(1070,13872496542763753201752),(1074,3383611),(1075,3099395317540793450536),(1076,3481959),(1079,986394431937814670),(1081,100952906644960378473758734),(1084,64987289796530653948436616),(1087,3547423),(1088,3514641),(1090,113260301246479),(1091,87421510402081),(1094,8855364983772758269967),(1095,64987511238522682488291475),(1098,12618036865563303231567),(1099,172631043563546),(1100,12322888959833724805134),(1101,106114214731921),(1102,8892389113700082729166),(1103,1396182409300820006),(1104,14832853192),(1105,132506923630800),(1106,132506923581642),(1107,106115288629401),(1108,968361891486441614),(1109,932341340871843994),(1110,1085473625417785504),(1111,198094285300995605387404460046),(1112,3449143),(1113,11745468558),(1115,3416379),(1118,87421510336535),(1119,120410416455834),(1120,3481903),(1123,8892393599154747941024),(1125,542281213524130139694121042072),(1126,113810124955694),(1127,87420771614766),(1128,120407194820742),(1129,3383607),(1130,103372308125965243355119638),(1131,79167052046361),(1132,1035914782559625239),(1134,93468018663463),(1135,13208413754460270772294),(1136,3088727),(1139,788222854126764065),(1140,120410617757896),(1142,16644571193),(1144,932333094467510411),(1145,932347937941610635),(1146,106114953126063),(1147,932341891634380959),(1148,98967926202513),(1149,12953485480),(1151,720663362091032723),(1154,102815008776326),(1157,1572927),(1158,932341340804694166),(1159,105565666918433),(1162,986406526632845459),(1163,3383631),(1165,1896072624640409638),(1166,12550651937),(1169,96216797241383),(1171,13208413754460270542886),(1172,3416427),(1173,8633787858466026315806),(1174,70730646931628243079741599),(1176,119857236664347),(1177,8356652372350060854471588275945544),(1180,8486340030308973068315),(1184,7969808679346279465096),(1185,131955691233424),(1187,8634062628074900676755),(1188,1040445877024571527),(1189,114363102224523),(1190,3449203),(1192,968376734893449369),(1194,2040035),(1195,229255892394010),(1196,1058466323049701515),(1197,1414189110826254383),(1198,73752592536779443454320793),(1199,65289669010057027776749704),(1200,986394431937781902),(1201,118208171532426),(1202,8707921672962785788108),(1204,896304297448423559),(1205,12766061192959392145434),(1207,8633918497494601515146),(1209,66524815949856),(1210,981886983818403975),(1211,960732746783191983022968004646),(1212,12322888955985366491143),(1214,32340684347767820887670790),(1216,3416435),(1217,11437373172956323430419),(1218,91277847263391892178780174),(1219,136902151184556),(1220,1612345298024603689),(1222,55617118610871343442477204),(1223,1117021363334103097),(1225,7895922620561037049995),(1226,114363102060679),(1227,8634112156672665083962),(1229,11142315362309506465839),(1230,1053944579265749130),(1231,579425459663930110651060027592),(1232,8892118861434395500689),(1233,8633913992243559088167),(1234,1932087675817869326),(1235,132505379938511),(1236,129207784521837),(1237,8892389103802531561616),(1238,1612345298024710191),(1239,932333094467453063),(1241,93468824068147),(1242,5903674262249538666630),(1243,129207784136843),(1244,136350247673913),(1245,1058466322848465038),(1246,8892389113699881304268),(1247,8892393606303452627088),(1249,7859263322892843270280),(1250,614090803521092503120124559407),(1251,968361891486376071),(1252,132506923581610),(1253,1085481319784390791),(1254,9187559541275551695048),(1256,968380033428308121),(1257,6862972516324592582815),(1258,1058448728581586990),(1259,1058448727910498350),(1261,1121526064285843656),(1262,8670987648569691291822),(1263,788217906391654539),(1264,72844237739893265418879118),(1265,1058448728514551943),(1266,14832697501),(1267,132506990485703),(1270,1085496717980950733),(1271,106114416181405),(1272,16376365165),(1273,11437526295342244634646),(1276,70730204160225930347012234),(1280,134156593627341),(1281,1085496717980852429),(1282,132505379938449),(1283,35738289111072),(1284,136903761952921),(1288,130306826453197),(1289,1010262439420710375717817466898),(1292,932333094467485841),(1295,8670987639222433071242),(1298,111829881547431942942285874),(1300,1058460275534078091),(1302,1058460275534569670),(1305,932353985255563403),(1306,10551947485560669732895),(1323,1058448728716075162),(1325,869290946491195534),(1327,1842004685268148230),(1328,1747432393037717551),(1330,102816485294234),(1332,932356186829086859),(1333,981904030141407378),(1334,1035924132972314758),(1335,896312544523829383),(1336,120960977551507),(1337,8633913992795529773222),(1338,1085463728604979342),(1339,120411087610010),(1340,936862535235526815),(1342,8634058125027579117706),(1343,963876433935130769),(1344,8670987648019868237962),(1346,869291496448450713),(1348,117657945710681),(1349,109411608748178),(1351,869295894964723857),(1352,1040428282691272873),(1354,8523382166934332694682),(1355,120410617741466),(1361,15975159617400802197518),(1363,98416425255046),(1364,986402131404865678),(1365,119860592730187),(1370,941366125936386095),(1371,14832853020),(1373,1612398074918617126),(1374,986376289995833483),(1375,1666447868322136114),(1376,13651113095329869389883),(1379,1117019159478525991),(1383,120410080518298),(1387,15435423783),(1390,4746653365566915461945481910894726),(1391,1040445877024710791),(1394,1049465171377447046),(1395,1035947225669755014),(1396,129207784546474),(1400,1540279456911474719),(1401,8855274911783164182555),(1404,7600923336362504347663),(1405,788217906391597191),(1406,788217906391621767),(1407,986376289995923603),(1408,842260551761551502),(1409,96217938935951),(1411,101716571013289),(1412,101716571029674),(1413,87421443252359),(1414,995415378779332754),(1417,129207784300717),(1419,87421577379898),(1420,132506923630768),(1421,13577348635934797389872),(1422,968361891486474387),(1428,98967926169768),(1431,71032730812578761746538634),(1432,752189109372567687),(1433,1058470170803527855),(1436,1294399),(1438,792729753027223687),(1439,788223404620783751),(1440,96768768532615),(1442,1058466873409249419),(1445,1053944579802652841),(1446,544997681681260576),(1447,1085481323140030609),(1448,132506923532469),(1452,1099010815867715793),(1454,1396163716999069727),(1457,13355929156955920621615),(1459,1058466322915647630),(1462,136349643120727),(1463,136353804386393),(1464,96768768655499),(1467,2039922),(1469,7969822190145161461783),(1472,1058466322848104590),(1473,130305752514731),(1474,13208337187767973437487),(1475,96768767614991),(1476,132506923434160),(1477,96768768565387),(1478,1085496717980680366),(1480,936862533691826311),(1481,1058466322848489614),(1482,594282251329500161835642519694),(1484,8671005660219421343883),(1485,986402128183541899),(1491,13872496542763753201720),(1494,1085463728873414798),(1495,8855148803289835233310),(1496,120410617364555),(1497,8080516174183870578843),(1498,8486430102296889712670),(1499,1396179110363332630),(1500,767614100101202774585883484187),(1503,1581224),(1511,1058470171944280203),(1512,102814874558598),(1513,788217906391629969),(1515,1058466873409659027),(1516,70729798237268071574225031),(1517,1396182408294162473),(1518,1058466322915647623),(1521,1751932692720738310),(1522,106114617417881),(1524,213857092165642),(1527,132505984000176),(1528,1049465168827113642),(1537,891425031574052344718489354278),(1543,7504788693721075031186426613301288),(1544,8195009592078595304595239553302568),(1545,1823983689688825871),(1550,932341891634348167),(1551,96768164479022),(1552,3288653839),(1553,13208332681419566997551),(1556,14942272553111431372815),(1557,1121528812259319953),(1559,62126769430560),(1567,62871780292669494613074056),(1569,1116978473857392668),(1571,11544101021),(1572,13651108582384393183291),(1573,7674566190327541407759),(1574,34759827421229969580310534),(1577,13208386729564038815791),(1578,108203325476538537428508719),(1580,15975362285431414972430),(1581,172634801659954),(1582,1058466322579603590),(1583,1085496718316282025),(1585,8671005666816961405067),(1587,12953460881),(1588,986376289995858059),(1589,869290946692645017),(1590,8671005660219421368459),(1592,86321931624585),(1593,120410617389210),(1594,132506923581613),(1595,1085484072322023622),(1599,109412029908202684592807978),(1603,7600743172038122463310),(1607,8670987616130876784779),(1608,932332544376094855),(1611,1035907082286850064),(1613,83572547919905),(1614,1121528811319722141),(1615,837765199679455391),(1616,1121502421832769696),(1618,105563720744993),(1619,65289927079803932852248712),(1620,132506923376816),(1622,105563317993505),(1624,106114952929425),(1625,12953264273),(1627,842269349062525062),(1628,8670879544034477555811),(1629,1080990361922691111),(1630,1121528814205796521),(1643,9187564045974623625361),(1644,12765664862997775466522),(1645,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a448283c713f1 0x1c0436a8596868b 0x120465b84e11602 0x27e441483ab078e) (w 0xdd61a281a901de 0x1a5429983bb03b5 0x16321c7c1a51602 0xf1c2b585d50442)) (q (w 0xd941c7422195be 0xd140d281ab06ea 0x242c30b82cb1006 0x6ac0de4345996e) (w 0x88465b83450e1a 0xa4c1488295066a 0xb4c0ff82870246 0xd6c3ee88170c2e))) (q (q (w 0xb436a82c68247 0x7fe0358594837b 0x22110c0d90d7d 0x136a163c26b0112) (w 0x238417b42d38caa 0x23521a2c4db066b 0xdd635584410df6 0x13e02780590301)) (q (w 0x119a0c0c15d159d 0x5423a425184a2 0x45450489950872 0x46c013801f0ace) (w 0xe3e06c8303074a 0x25bc12981e305b9 0x11ac4e643bb8bde 0x26ec18183a5071e)))) (q (q (q (w 0x159c229851d132a 0x36408d8027003e 0x3cc3c9438f96ee 0x136c41787f91066) (w 0x9ac40b84670dfe 0x3bc35582fd134e 0x46c4ca845508ee 0x174a079c38f01b2)) (q (w 0x1f7421387f90d9a 0x1aac325805d183a 0x26ec01280f30766 0x9c229851d132a) (w 0xe3c06c811b003e 0x2f643ee405d84d6 0x1e4c1ad839700de 0xc07786ab0f9e))) (q (q (w 0x7c01389bb004a 0x157402e80d90236 0x17bc3f3405d80ba 0x152c11585ed05ce) (w 0x2534416882b0aaa 0x17423282fd0882 0x26544dd84770d56 0x9c229852307de)) (q (w 0x17606c811b003e 0x11d2079c46b0b81 0xecc1f180f316b2 0x147402e8511090e) (w 0x944ca84530ace 0x46c00f80271376 0x11d44ca405d81b2 0x12741d383a50236))))) (q (q (q (q (w 0x114a079c0d900ba 0x9c001838f882a 0x46c0798679003e 0x127425a83a7161a) (w 0x392079c0d900ba 0xe2a072ca7f06da 0x14521f1c75513e2 0xf8c38784271266)) (q (w 0x20bc427834509e6 0x208447688331056 0x12940778b7701ca 0x121c2c784b5096e) (w 0xc24e83a7082a 0x7c013845307de 0x3cc4e5899508aa 0x29ac5868333022a))) (q (q (w 0x36408d881700ba 0x17627486ab08ee 0x13e0d5804f1949 0x136c38086d5037d) (w 0x11dc0778b6d1066 0x542e040e58ff2 0x179c28e84090962 0x3ce21c83330606)) (q (w 0x3ca08ac51d1619 0x39406c8b770766 0x205a072c6ab098a 0x1272072c0e509d2) (w 0xd12079c3a707fe 0x20bc419884f0662 0x3bc5bb8b6f0f56 0x12d433c881708ee)))) (q (q (q (w 0x1024199849d090e 0x2a08ac0d9022a 0xeec12b88171366 0x278400a884301b2) (w 0x27c0d280250872 0x9602e80d9022e 0xbf4012894308a1 0x9c02e809f0962)) (q (w 0xdd2012c0d9022e 0x2ddc40b847701de 0x6940e580250606 0x45420a852310de) (w 0x45c42180f3013e 0x13a402e80e501b2 0x3642068008804b 0x39602e80250216))) (q (q (w 0x1f743fc88ed0c1d 0xccc2438b77072a 0x3cc20a805b0132 0x72407280d9021a) (w 0x69402e8025038e 0x3cc20a80590132 0x36402e8025021a 0x102c004405981ca)) (q (w 0x364012810b00b2 0xa9c4cd402580ba 0x1e4c41587e7105e 0x16601686a9105a) (w 0x17411080251551 0x67c012845281cb 0x205a072c0e500ba 0x3941d584e704a2)))))) (q (q (q (q (q (w 0x39623b80ef0d56 0x121a079c1c113bd 0x12741d283cd0666 0x9c27380d901ca) (w 0x45606c800881cb 0x94072809908a5 0x27c229411780ba 0x9402e8117022a)) (q (w 0x2ddc5b7402581ca 0xb4c02e810b0226 0x205c23b80ef0d56 0x36402e81130666) (w 0x39429181a481cb 0x45404f802708a6 0x39601281ab00ba 0x6ac42184e71465))) (q (q (w 0x45602e80e5004a 0xf3208bc1ab1465 0x12741d28117090e 0x39400180d90666) (w 0x9402e8115021a 0x940d58abc81b3 0x39406c805d0132 0x1762ba87c6804b)) (q (w 0x3660f288a71159 0x39665d82731095 0xaa08ac03d0635 0x8e4551402b9406) (w 0x2a08bc559005a 0x4cc40b81a50392 0x121c2fd82e70c3e 0x2b5c13e806b02e2)))) (q (q (q (w 0x8d401685590d52 0x20b414a82c30fba 0xd1a005c7e706fa 0x2b5c243819f85ce) (w 0x4fc1a842218fba 0x27ca11cc177046a 0x25843d5425781f6 0x205c5bb883304ae)) (q (w 0xdf441682390e8a 0x9ce099860a8473 0x2614035819f0471 0x22c43ee882d0442) (w 0xb433986a90882 0x23ea110c2e106fa 0x22f417742398cda 0x9545c58b7100a6))) (q (q (w 0x3841c08816854f 0x6740cd87a704ae 0xa2c14781e71606 0x20cc22088b1054e) (w 0x7944c383070616 0x8e40e487ab06da 0x8841be831f1696 0x11b2070c00b0fce)) (q (w 0xdf423f831b01f6 0x6740b889b8833b 0x79c220802d1162 0x1eac1ce837d0516) (w 0x2c11080e10dfa 0x26e408a419d8fce 0x14c45e81e702e2 0x67412a8b8b16e2))))) (q (q (q (q (w 0x1f9c110839d06fa 0x2e1b6800b01c2 0xfbc5558399102d 0xc6c3d3887301f6) (w 0x79c404806b0336 0xa9c14588f7051e 0x110437988b103d6 0x7240e587ab08ce)) (q (w 0x2c41787e706fa 0x251c55540e1905a 0x27404888730012 0x119c379806b012e) (w 0x20243f3837d105a 0xa3c4598254812f 0x1ca20cdcb8b022b 0x66c0cec2bb056a))) (q (q (w 0x20bc05180968337 0x66e1ad800b0336 0x22ac0058097105d 0x66c0d2835b0336) (w 0xd6c0ce80e0812f 0x25e43324097812e 0x8c430b81dd1056 0x16041a6804b0276)) (q (w 0x1eac3c9832d0646 0x7240e589b90f82 0x1bcc04b836f0f76 0x20bc016867308ce) (w 0xb9c1be882d0016 0xe72070c35b0fce 0x1d4a0cdc36d0cee 0x384467872918b6)))) (q (q (q (w 0x66c4dc8b7705ce 0x1f9c1be802d0ce6 0xc7c138835b06da 0xd6c5a54097812e) (w 0x11b2070c19b177e 0x1a1c365819d8b02 0x1f9c3dd8467026e 0x1f3c59c835b06de)) (q (w 0x25e07081ab012e 0x23a2070c3130b95 0x12ec3fa41eb9726 0x8e604581a88443) (w 0x102410042558226 0xa9e24588e88403 0xbb20efc1df0485 0x150418e8b5d008a))) (q (q (w 0x90e43f86bb0d96 0x1e8c3c681b30f8d 0x105c50341b3836a 0x1a1421386cd0cb2) (w 0x204070827e836b 0x38624888c10a8e 0x1e603f80790cb5 0x90a03fc3870369)) (q (w 0xb42e5807b04ee 0x90e0818379072e 0xb4e0ca8c290321 0xbda177c89d16a1) (w 0x2bc15842f78ade 0xfd412f8443015a 0xb436a84910de2 0x107433840af8d56))))))) (q (q (q (q (q (q (w 0x154c28a851b008a 0x120427984f107ee 0x23c38142b18d56 0xfdc27c84430a36) (w 0xf6355803c811f 0x119a17ec6ab0ac1 0x1aac01643038d56 0xc1e3558426805b)) (q (w 0x1772177c2ef0b69 0x4cc06d42bf857e 0xc2e2a086cb00d6 0xc4e3558a070ffd) (w 0xfe2191c2950a15 0xc54270432d8d56 0x18a218ac6ab0a3e 0x152c41d43338d56))) (q (q (w 0xd460d58b1c868b 0x95e35581f104ad 0x9f213fc6ab04fd 0x1aac13d427d8d56) (w 0xa06355828084f7 0x6421bac6ab0721 0x1aac0ca41918d56 0x64e3558192832b)) (q (w 0xc620cbc6ab032d 0x1aac18d43198d56 0xc5e35583168637 0xe5a18ec6ab0639) (w 0x1aac20843798d56 0xe06355844086fb 0x12421c8c6ab0889 0x1aac24a43958d56)))) (q (q (q (w 0xece355849a872f 0x12aa1ddc6ab0a89 0x1aac28f43cd8d56 0xfa6355852087c7) (w 0x189a1f5c6ab115d 0x1aac2aa43f78d56 0x1036355855887f3 0x161a208c6ab0f65)) (q (w 0x1aac2e344178d56 0x109e35585ca884b 0x7ca0a5c6ab0295 0x1aac50341f38d56) (w 0x3de35580f6887f 0x13ea1e4c6ab0791 0x1aac2fa44418d56 0xa36355828c888b))) (q (q (w 0x180a22ec6ab1305 0x1aac4bb44678d56 0x11d635589c488df 0xc92059c6ab0165) (w 0x1aac02443258d56 0x6be35581ae8093 0x75212fc6ab04bd 0x1aac0b941d58d56)) (q (w 0x45e355811682e7 0x9420dfc6ab037d 0x1aac32742518d56 0x166355805888f7) (w 0x189223fc6ab0ca5 0x1aac4c244918d56 0x126e355862e892b 0x5ea020c6ab0081))))) (q (q (q (q (w 0x1aac0de417b8d56 0x88e3558222837b 0x882114c6ab0451 0x1aac07042218d56) (w 0xb4e35582d281c3 0x36a24ec85b0f9d 0x186c40b44ab8e3a 0x1ac04481f28963)) (q (w 0xf0c02b8a6c83e7 0x12de04d80030816 0x2aa225dc5810fc1 0x12de04d840b096e) (w 0x29a42b480191551 0xc04d84b70cba 0x1c643e740198816 0x1574163409b8fba))) (q (q (w 0x26404480070006 0x17bc02c44b79736 0x14c044800718ee 0x187c1f0862d0916) (w 0x1f745cd840b0732 0x14e24583b90032 0x7cc5d780e5192d 0x14b202cc0990112)) (q (w 0x1772029c40b00a6 0x1644d38c7715ca 0xb4354801d052a 0x1ac00c87dd0006) (w 0x14a425980531736 0x17dc243840b0a5a 0x1662058053000e 0x1bac5b682230f9d)))) (q (q (q (w 0x2b9c1ef8b7701da 0x205c25b806b152a 0x2e6c04c80030236 0x11dc02980070bee) (w 0x14dc450852d0966 0xde2072c40b0a52 0x121c04d40ed8206 0xd6c0eb80e518ee)) (q (w 0x26404480190a6e 0x17dc40b84b71736 0x14a42598053000e 0x16602c840b0a5a) (w 0x14b402c82990c59 0x102c02980070bee 0x2044299859880a7 0x18b42d28b9907c2))) (q (q (w 0x14c02880570816 0x197415389a680b3 0x102c0018849089e 0x1392044c05300a2) (w 0x396029809b8e8a 0x46e0298051053d 0x199c2b886e707c5 0x1fb43f4863303e2)) (q (w 0x46c40b41d78bf6 0x14c09983b30206 0x1f4c30587c48237 0x88e06987e683e7) (w 0x4cc0f988170206 0x3940b380190fba 0xa7e029816d00b2 0x7c40eb82e90639)))))) (q (q (q (q (q (w 0x175c3f487eb00f6 0x137401686bb01a6 0x7340bd40d38702 0x75c00e87eb0536) (w 0x34c07e81010312 0x19cc26e829f098a 0x39401683810d52 0x2240f9811b105e)) (q (w 0x1f74021843900b2 0x59c0b681330032 0x4cc111401d80a6 0x40c00c87dd02da) (w 0x102c00e83c3102e 0x72021c05300a2 0x2afc474401d890e 0x1f4c4a6862d0a92))) (q (q (w 0x1f142fd82e70702 0x643ee801d0086 0x21240b3816d0266 0x6602980510816) (w 0x7600c8bd70011 0x10e151807304f9 0x14e1a6804b069d 0x1662e885810fd9)) (q (w 0x22640983310f49 0x2200ecbdd0039 0x41c2f040d39662 0x6ac478818f0012) (w 0x26d2072c4b904d6 0x124248411b95fa 0xec44d2830282cf 0x227c491835282db)))) (q (q (q (w 0x1fdc0a487e082f7 0xadc15a826a839b 0x43c017894083af 0x88e38587dc83e7) (w 0x17ca0e1cb1d0385 0x1a7c004429f8aee 0xd240888b17054f 0x16043a24111938e)) (q (w 0x4443f3813f056f 0x1eec0dc879304ca 0x6e63d581ab06de 0x15fc11682330ce9) (w 0x8ce0168673069e 0x1272020cad70081 0x1b920dcc1b906de 0x32c40dc42658cbe))) (q (q (w 0x2b5c206434f86d2 0xd3e1a7855c86a7 0x20b43f38c590059 0x2a1419d898c8733) (w 0x22067c0cf03ca 0x27444548051031e 0x7941b780328773 0x33c1dc80a9114e)) (q (w 0x27444548051021a 0x6e41a7836906da 0x31ac0f243b98356 0x33c00443c386da) (w 0xee41b68afd019f 0x27444548051021a 0x6ac0dc834f06d2 0x271c1b680ce8773))))) (q (q (q (q (w 0x14408683690772 0xd3c4e881ab1152 0xa8c14f40518372 0x1f7403587930ff2) (w 0x6ac0458afd00a2 0x22e08981ab034e 0x1440d589c71959 0xefc4af408b8116)) (q (w 0x19c03283a903ca 0x186410e834280cb 0xbc0f9812f018a 0x9ac08780510356) (w 0x144030808b00a2 0x14403040cf8116 0x1921a7c08b0373 0x7cc097812901d2))) (q (q (w 0xd3c087826b005e 0x22c02881ab019e 0x1960458051194a 0x23414a829f0fb9) (w 0x19c05e80c500d6 0x2164652826b005e 0x19404580510356 0x196045805100c2)) (q (w 0x22c046c05104d5 0x3140178060818b 0x1fe2062c08b00a2 0x87459e87dd08ea) (w 0x7cc22a86190686 0x3a4502861f025e 0x3140d5810f0252 0x22c1358ca500c2)))) (q (q (q (w 0x192a062c06500a2 0x31442c842f108e 0x144045806500c2 0xc3c13c874480cb) (w 0x31427e850300ca 0x196028808b00c2 0x329424b81590e75 0x604004408b80a2)) (q (w 0x14465280650116 0x874274812e818b 0xea40f280390176 0x39c074837310b2) (w 0x13c02a8405081e 0x22c004853700c6 0x329403080650356 0x13e062805104d6))) (q (q (w 0x6ac48a80650011 0x434402408b809e 0x31a465640c58356 0x14404580c50356) (w 0x214004408b809e 0x6ec25c810d0342 0x245403280510116 0x13c468804f0356)) (q (w 0x4cc15b404f80ca 0x4340d581a30fce 0x70a045c0510376 0x22062c08b0356) (w 0x6ac0a8806506a2 0x3140288cad021a 0xf3c178408b8116 0x3161d3842d0862)))))))) (q (q (q (q (q (q (q (w 0xbc2067cc71194d 0xf2a062c0c501ba 0x1d1206ec3d900ca 0x13f442385030826) (w 0x1440308859085e 0x21c53a40e98116 0x227c0f381f10fba 0x187c30c882b1066)) (q (w 0x1d14173802d0d76 0x11ea043c05104d6 0xbc419584ed01de 0x1d1430c84711066) (w 0x1940048087009e 0x22c3f380dd01d2 0x123c06283a8810f 0x329c27680390e8a))) (q (q (w 0x37407480870212 0x3294030804f0356 0x1fe4028808b04d6 0x464652408780a2) (w 0x22c135806108ca 0x73425d8051010e 0x144045804f0f8e 0x13dc1e98926818b)) (q (w 0xaac144870703ce 0x15fc20b82ff0456 0x25414a83890aa2 0x213c3ee839305c6) (w 0x137430c883308ea 0xc1c1c0874d0eda 0x3143e7882f0292 0x1194252861f1056)))) (q (q (q (w 0x1f9c410811d08d6 0x144262806104d6 0x21c22a808b009e 0x31604a87dc810f) (w 0x2542c58b831759 0x3a609982c881bb 0x4ac2478305111e 0x215407383a90e8a)) (q (w 0x10f44ce8b290012 0xa4c15e822b1296 0x329403281ab0522 0x23404a80510fce) (w 0x249c0f380870116 0x11441d580dd105e 0xe0426e8095089e 0x20ac4198087011a))) (q (q (w 0x1e9c3a240dd8116 0x38c095831f03e2 0x6ac16380e78212 0xb435d8ca500ca) (w 0x4263ee80511056 0x39e3ee81ab01cd 0x30441682951335 0x39c00480631452)) (q (w 0x1aec06e87dd0212 0x1940d5802d0d52 0x1f9c6528087011a 0x18e028808b1056) (w 0xe461f88790011 0x6ac65280630746 0x21c046806500a2 0x152457440638116))))) (q (q (q (q (w 0xeac2ca855f0456 0x13744298a2d00d6 0x125206ec1f10702 0x374416899b1896) (w 0x1f7401686a903e2 0x19c41587e70356 0x23428084fd0752 0x18c0288ca5010e)) (q (w 0x75c62340dd8116 0x25405e80c1006e 0xea403381ab01ba 0x21c046850109fa) (w 0x22c0288063194a 0x18e045805100c2 0x219a046c08b0371 0xab42f486010bfe))) (q (q (w 0x16b446f83ad05ce 0xe0426e854b0b56 0x101c0678008817b 0x1940d585a112ca) (w 0x196028826b194a 0x152c1fa80bd0b25 0x13dc3488704817b 0x116420882f9095a)) (q (w 0xe2c3fc838908ae 0x20b403285a91636 0x474262856f017a 0x1d34419882107c2) (w 0x260449483070eda 0x1f9c404882b0afa 0x22c031808d00a2 0x162a032c82f009e)))) (q (q (q (w 0x164c2d48413074a 0x26f4416854b07ea 0x20841f080690986 0x2024415857d1252) (w 0xdfc47c80c0817b 0x16a43ee843706e2 0xfd463f8593046a 0x1f9c0d5882d0a96)) (q (w 0x9ac03388091042 0x16dc2094067994a 0x140442c89e500ce 0x24a405e806509fa) (w 0x144652882b0afa 0x18c043808b009e 0x187c30c8745011a 0x18e0998580809f))) (q (q (w 0x243a032c2c50fb9 0x12e2033c04f00a2 0x19c02881ab0222 0x70c6564087809e) (w 0x13c033808712a2 0xe02027c1ab00a2 0xd32028c3251236 0x198c237822d0622)) (q (w 0xc9c190837700f2 0xff2033c6a90712 0xc72000c0010dd2 0xde435d806b1346) (w 0x441f14079805a 0xb9c18e4011801e 0x22e11f87dc810f 0x135a046c8b30fb9)))))) (q (q (q (q (q (w 0x8543ee40bd8a92 0x308c096831c8183 0xc2c3ee40cf83e2 0x36e06d87dc81bb) (w 0x2022073ca030c0d 0xad40ef410981ee 0x43e59987dc821b 0x4460fb86650d31)) (q (w 0x46617384810fc9 0x2eda08ec8571041 0x5142eb412b8436 0x7dc34b865f00ee) (w 0xb9c5db831d065e 0x6fa096c02d0d76 0x40c04341498d9a 0x40c09583f6810f))) (q (q (w 0xe4445b87f90fce 0x160a095c02d0d76 0xc1c36641518572 0x153c333872082b3) (w 0xdd432181e48303 0x89a0dcc37106e6 0xc0c343811d0d96 0x75e081846c8387)) (q (w 0x89a0efc11d0b01 0x12d454b41f38206 0x162465483a909ea 0x8564508b5083ef) (w 0x1f9c41984bd0291 0x18ac450801c8293 0x5260a487f8803b 0x205c476810308f5)))) (q (q (q (w 0x5260a4804f0fce 0x121a113c02f1385 0x8c41a6423f8292 0x9e61a5831c8463) (w 0x20b44108aab19b1 0x5660ac81be8513 0x6fc41942938fe2 0x10fa14fc3070d9a)) (q (w 0x21940bd42ab88fa 0x62c0b6417b91a6 0x14a423b83ef04a2 0x4dc3dd853718e6) (w 0x162a156c3b10266 0xade2d988a307ba 0x2f617780bd1145 0x205a15cc4ef0821))) (q (q (w 0xc0c34387450d96 0x106c0268000858f 0xd02000c8990886 0x1ac5c0404d858a) (w 0x1ac1fa816c858b 0x137405e80c3105a 0x30e40483b10702 0x110417a86791059)) (q (w 0xdc0618455140a 0xdcc1b881e505a2 0x13c40b81ab00d2 0x9ac0308821194a) (w 0x13cc24140699012 0x62403e807701ee 0x13c40b851b02da 0x1a60c180688187))))) (q (q (q (q (w 0x11e41f887170931 0xc1c3b684250a32 0x1d9438f83030e1e 0x143c44a42f18dbe) (w 0xbc420e80c30e2e 0x1c3c37f86f30e3e 0x13c40b83b10606 0xfd420e80c285e3)) (q (w 0x13c40b83b10a7e 0x30c178854e8187 0x1a4417856f11be 0x13c40b88090762) (w 0xc0c38786f31042 0x267a034c38109ba 0xdc40f28b4f0c7a 0x11ac02783730f0a))) (q (q (w 0x114403581968187 0x3292178c3ab09aa 0x20cc034826b0186 0x108a061c1831056) (w 0x126217cc39f0842 0x1c4c36d86dd09e6 0x12a417c83058a62 0xbe62b7851b0a32)) (q (w 0xc2e46f80951971 0x2572178c2f1089e 0x279417a83890572 0x115423484650726) (w 0x13c40b847705e2 0xeac18542b98ade 0x1042178c44d089e 0x12941c4842309e6)))) (q (q (q (w 0xbc422a84650726 0xbe41f782b9084a 0x13c40b858f18da 0xc1c3b6874d0362) (w 0x1374181870f0d0e 0x1c5215cc56f0702 0xe2a178c5310742 0x12a418285ab0842)) (q (w 0x1db43a6851b0a32 0xbd6181870f060e 0x65c241800f124d 0xbe626584f30992) (w 0xbe617c88ed0821 0xc1627984f105e1 0x136425783af05e1 0xbe4212830510ba))) (q (q (w 0x20b417a83f307f6 0x32940d888170572 0xc1c3b6826b00c2 0x137418186ff0d0e) (w 0x20cc2b7804f0702 0x60c102823f1056 0x52403480c3105e 0x20cc11f882b1042)) (q (w 0x5ca034c205023a 0x30e027881709e6 0x11941d480350011 0x4bc4e180e3044a) (w 0x6401284ef0252 0x20241ff84db006e 0xab4294847703ca 0x2adc39d837106e6))))))) (q (q (q (q (q (q (w 0x1bfc02788170356 0x9ac65280610606 0x4a60c281330306 0x1cea097c82b0362) (w 0x1ac23b80bb02fa 0x205c0c1819709c2 0x6ac37f8687009e 0x79401b82d10206)) (q (w 0x184181837306e2 0x1f9c097826b194a 0x20ac40483b100d2 0x13c40b8183047e) (w 0x115c1714037840a 0x138403b8c4d0bc6 0x13c40b819708fe 0x1a1c183876d0e9a))) (q (q (w 0x2ee06183030dfe 0x29c429282270011 0x6240b683ef0942 0x19ac5a280bb01de) (w 0x9ac65280610356 0x237c2b781b1156e 0x20ac1d8838109ba 0x2ee02788170306)) (q (w 0x1b6438f858f0a9d 0xbc22b842b0e2e 0x5741f780090876 0x1ac23b873b0a4a) (w 0x6ac0cb80f709c2 0xc0c37f86f30d0e 0x137446f826b00c2 0x13c40b83b10702)))) (q (q (q (w 0x40c0c18ca509fe 0x202401b882f0176 0x20cc415804f102e 0x2adc11f87e7025e) (w 0xbe03482050362 0xb9404180470afd 0xc640cb8ad703ea 0x10e4476810316ba)) (q (w 0x1a1c0db8817005e 0x13c1c088b10606 0x1a43f3812f1056 0x284a017c23f040a) (w 0x138403b80cd0cce 0x1bfc343819708fe 0x1bbc37d8488806f 0x50452f80010dea))) (q (q (w 0x205c1d88185030e 0xbc3fc4001809e 0x1864aa82ee805f 0x1a62d98cd71711) (w 0x11dc2e08a110c95 0x1de2f485ed0bfa 0x1f72041c20b0221 0x4b406440bb812e)) (q (w 0x1f7418e81e70522 0x1ac038807d0282 0xde41d985471162 0x1f62ab82e70702) (w 0xc6c1988cb30f41 0x1e2c160829103ce 0x22c403580710fba 0x1fc41c083790a8e))))) (q (q (q (q (w 0x1eda038c1f300fa 0x1c40f983b306de 0xc72038c4870306 0xb9c5db81410106) (w 0x1c630b807080fb 0x1ac0998b81012d 0x70c03883790766 0x67c416408383e6)) (q (w 0x2e04064c7e70187 0xde41d9806b0266 0x1f740f981c300e2 0x1eea038c4870106) (w 0x204a041cb6d17ca 0x9640f240cd990e 0xe7415d82c1056a 0x14dc03641118356))) (q (q (w 0x199439081e880db 0xd340a08a5f045a 0xb9c2c0895b00a6 0xb43398381129a) (w 0x4443ee812d83de 0xcb4458831f010e 0x205c08181830702 0x155c03882e7009e)) (q (w 0x4b419640718fce 0x22c404382e70206 0x4b602788170702 0x82414d81ef017d) (w 0x61c0a2827d092a 0x8d401686730d52 0x1c60388486817f 0xc7205fc0bf105d)))) (q (q (q (w 0x19cc1c088b1083e 0x2b5c5dc412f805a 0x22c411a82e70bf6 0x20b401686a90702) (w 0x7c4043414180e2 0x4b60278817025a 0x526150829b0ce9 0x266c0f8831d15e6)) (q (w 0x51403d836f0f7a 0x40c36585410e7e 0x1d1440b882d0306 0xc0c34387dd0282) (w 0xb435483811162 0x2fc305414180e2 0x2fe3ee882d0282 0x5062298a6f14d9))) (q (q (w 0xcf419b81d103c9 0x60c0888387067e 0x2fe04b80be82bb 0x6720b6c13705c1) (w 0x5ce0b683b30206 0x634050836b0011 0x16520bec0191702 0x66a0c2c1f104f2)) (q (w 0x4b45db87dd063e 0x22c440b81030356 0x249a096c04f0702 0x205c00083b103ea) (w 0x5f44044001809e 0x14342c781330002 0x1e4c160812e8003 0x40c1d881d3006e)))))) (q (q (q (q (q (w 0xe4a01bc3030de6 0x197422a80290062 0x20242048b671376 0x42eb806b006e) (w 0x40c5bb8833109e 0x1d34415850d102e 0x13c1c084dd060e 0x40c0c381848003)) (q (w 0x26ea014c04f102e 0x1d444281811576 0xa42eb806b00f6 0x1f740208ad705ca) (w 0x22c426e812d0002 0x60c415882f0702 0x40c03880bf0b1e 0x60b9804f102e))) (q (q (w 0x8ac2bf403183be 0x2b41c94037851e 0xa54160884f0f26 0xc1c3a6803716ee) (w 0x262433a403780d6 0xc6c2068181045a 0x1ec03a814905ca 0xdc3ee804115ae)) (q (w 0xc42eb88b109ba 0x20ac417811d0702 0x1c405f858f0002 0x5cc02788170206) (w 0x11ac04a85648003 0x7c41b789388063 0x60c2fd82e71772 0x1aa41c088b1046a)))) (q (q (q (w 0xc7201bc071005a 0xe044588379170e 0x2fe1f08b8c815b 0x20b404b80370fb9) (w 0x1eac07a80ac806f 0x1eec5c682c317ca 0xb9c03883e1026e 0xde2c08001006e)) (q (w 0x1e4c03584770775 0x20240188b81031a 0x20cc5b7881701ee 0x2f945bb87450f56) (w 0x75c038882b0586 0x5b401b82c6815b 0x2dbc07b87a4806f 0x20ac473833b0062))) (q (q (w 0x574086866d03ca 0x6ac0c182c30222 0x3d602788170206 0xc6c0c089890465) (w 0x1d441581f108ba 0x175c45884dd00f6 0x13c40b81030702 0x8d4014857e825b)) (q (w 0x25c1c087dd1162 0x662097c82b105a 0x2b603880ad193a 0x2b43ee803d0051) (w 0x4cc09b811d0f76 0x20ac02781ab0002 0xa60388037025e 0x6b404180310211))))) (q (q (q (q (w 0x3d4086898711ae 0x40c0c182c30222 0xf6415804f102e 0x1f7402082e70259) (w 0x4bc2c78029007a 0xdc02788170206 0xeda000c00100e2 0x40c08080fd04ca)) (q (w 0xba416f897c8053 0x22c41bc831d00f6 0xed44be40378702 0x15cc17482df02ce) (w 0x7c4319831d0936 0x137445887eb0fd2 0xbb418d403d8702 0x1140f8807b063a))) (q (q (w 0x96c332823c808b 0x62c2ca85770096 0x1f9a025c0fd0202 0x1140ca40018002) (w 0x11643f86bb0322 0xbda038c33509bd 0x202c4098089019a 0xb0408a4083901e)) (q (w 0x28643e74089812a 0x1f3a056c0010266 0x940f540cd8002 0x102406687270126) (w 0x19b410b81e481eb 0xb04148824f0446 0x2a3a084c271012a 0x7c418d831f18ce)))) (q (q (q (w 0x1f7439380ef0fd2 0xdbc0ba41098212 0x121c3a28c6d0223 0x3d405687e70b02) (w 0x33450c872701aa 0x2d2c184824081eb 0x1f7411180950112 0x22430587e68113)) (q (w 0x22607a882d015a 0x2560b183bd0345 0x26bc04f8a8b1375 0x6404a8009031e) (w 0x1c340698282812b 0x17ea056c8ab0146 0x1f9c00586e10d36 0x20b4044802d0d52))) (q (q (w 0x33404a80ad0fba 0x1b8421a40d38032 0x121c07ac7e70016 0x22401686a901a6) (w 0x25405687dd105a 0x256a069c019019a 0x1244d6411585ce 0x22ac099817e8093)) (q (w 0x1b8413681a6825b 0x20ac0208b8d01de 0x1f9c17387dd07c2 0x1b8422f8384825f) (w 0x2e3438f85a9105e 0x17fc2a4854d0b46 0x20cc6248ac113a6 0x187c30b881706da))))))))) (q (q (q (q (q (q (q (q (w 0x20843c9812f0aae 0x2534183874d0fce 0x4de2c7812d0702 0xc7407780630345) (w 0x22409b414985ce 0x1f9a09bc0d3019a 0x4b43ee882d022a 0x33409b802d0ce6)) (q (w 0x1c341258110825b 0x14209bc4871156 0x213c58d873d04ba 0xb4354882f0dc2) (w 0x20ac3ee83070e9a 0xec06c415d9066 0x95c3d5836902ba 0x1f744158ad71066))) (q (q (w 0x22401686bb026e 0x2ddc243858f01a6 0x4b40668745102e 0x22ac04d80ac81a7) (w 0x26c07a87dc8137 0x22401686a9090e 0x34c416812d019a 0x24b402b80ac8113)) (q (w 0x9cc0d240579156 0xb4354849500d6 0x1c3412580088137 0x16cc4f386b081a7) (w 0x234200ec62b003a 0xcb407781a315f6 0x2b5c3ee819b063e 0xb9c01686bb0292)))) (q (q (q (w 0x323a06cc0cd0fce 0x24452d40f5936e 0xda465081e4825b 0x2a0209bc36d0332) (w 0x8ac074416d993e 0x92c4b18a810346 0xf840a48ad70fba 0x2262074c02d0d76)) (q (w 0xac4035808f07ae 0x41407d80ff034e 0xec41e684ad01de 0x205c2408ac103b2) (w 0x2084415880901d2 0x1c3c4a680cd0fce 0xc0c1c086f30dfe 0x169206cc0d90112))) (q (q (w 0xe1401985a918ba 0x327c38886ed06de 0x794635889b0676 0xdf43d58aff06d2) (w 0x1f3c30f836d102e 0x185c419882f0002 0x1f9c25e874d05ce 0x3a606c80890067)) (q (w 0x3a40b9cc5f177d 0x3d40b640e981b2 0x31240f2854918d6 0xe043d5894d06d2) (w 0x1f3c410883306fa 0xdb440b87e705ce 0x224000861f0c2e 0x2d8a06cc0e901b2))))) (q (q (q (q (w 0x4543ee40498092 0xb433987e7012e 0x36606c80e9905a 0xf0a07acaff0011) (w 0x4563ee87ab06d2 0x205c1d88b8509be 0x213c404882b0e8a 0x1bfc26e882f1066)) (q (w 0x36404483030702 0xf0c65887488113 0x33c128416d86d2 0x182422e8181020a) (w 0x163c0f883b11846 0xe0426e802d0d76 0x3645bb8088819f 0x231a044c0d9090e))) (q (q (w 0x3662d98bbf059e 0x1cc1cc41758112 0x1ce3ee86e10f26 0x2e000800b0f9d) (w 0x802044c1750112 0xf840cc89dd0146 0x28c5ca857882eb 0x18644aa853513ba)) (q (w 0xdf440b40a38812 0x28c0ba88330c3e 0x1eac0e587e705ce 0x233c46e40a38392) (w 0x205c30f882b15ae 0x20cc4dc837d0f4e 0xb435d87e705ce 0x205c4b585a682eb)))) (q (q (q (w 0x8ac0ba861912aa 0x1f9c18182c90e1e 0x208421c81c90f56 0x1f9c0e280a3027e) (w 0x28e0748089019a 0x180402f8c210161 0x2e9c0f680b3023e 0x187c415884f0822)) (q (w 0x1e9c40b80f101f2 0x20cc4dc837d065a 0xc0c44087e705ce 0xc1c3b6802d0d76) (w 0xfbc4d4838480bf 0xec418e843b1842 0x186440b844501f6 0x17c30b83e11056))) (q (q (w 0x72c3c981c90f56 0xb9c04481c50f76 0x1aec18186f30fce 0x2024183874d005a) (w 0x3340e586ed105e 0x202202fc0a30112 0x72c02f809700e6 0x17e04480a3019a)) (q (w 0x7243a28b6f0821 0x43e789b91066 0x2ddc243882f1056 0x188202fc05f0112) (w 0x32a458c82630056 0x2e3416183691712 0x11dc5d883c880e7 0x25e1c0894d0bda)))))) (q (q (q (q (q (w 0xe6c58c856d082d 0x20cc4dc86d31512 0x72401d817100e6 0x2c00087cf0396) (w 0x22aa000c08900be 0x1f8a005c0d312ea 0x1fb43f487f118aa 0x3dc082818080bf)) (q (w 0x1f72039c6091846 0x2843ee40898492 0x28e0fc87dc8143 0x2a204ec09d0fb9) (w 0xa2c3ee40a984e2 0x2ce16187dc8163 0xb52074c27104a5 0x91c3ee40f184e2))) (q (q (w 0x24604887dc81f3 0x1f7208fc2850fb9 0xaf43ee417583f6 0x5fe32887dc82fb) (w 0x287a0c0c7530fb9 0x27e43ee418384e2 0x61e28987dc830b 0x1f720c4c27112dd)) (q (w 0x2bf43ee418d9522 0x65e59f87dc832b 0x1f720cecb070fb9 0x2c0c3ee41ad965e) (w 0x6de47a87dc8363 0x1f720e1c90d0fb9 0x29e43ee41c59682 0x72e5c887dc8393)))) (q (q (q (w 0x1f720e8c27105ad 0x2ecc3ee41d39612 0x77e1388b8c83af 0x1f720f4c27113b9) (w 0x2fc43ee41eb979e 0x7d65e987dc83db 0x1f720fcca570fb9 0x22ac3ee41fb9626)) (q (w 0x82637c87dc8403 0x1f72105c45b0fb9 0x9c431a40238046 0x88e2ef87dc842f) (w 0x1f72112c3db0fb9 0x1d6c3ee42278e66 0x90640087dc847b 0x1f72123c4ab0fb9))) (q (q (w 0x9c44d542498892 0x80e10187dc849f 0x1f72129c92d0fb9 0x18443ee42579342) (w 0x9761f687dc84b3 0x1d22131c9e30fb9 0x3cc3ee426584e2 0x5460a887dc81e7)) (q (w 0x1f72125c24b0fb9 0xb2c3ee426d8a0a 0x66e0cd87dc84e7 0x1f7213cca730fb9) (w 0x46c3ee4283857e 0x1e603c87dc8237 0x1f72142cafb0fb9 0x9c4097410d821a))))) (q (q (q (q (w 0x2fe13880be825f 0x1f720aec27102b9 0x4b43ee40318062 0x2b605687dc825b) (w 0x1f72069c0d30fb9 0x4dc3ee41418282 0x15e02b87dc826f 0x1f72010c0210fb9)) (q (w 0x5ec3ee404d809a 0x2e00587dc82f7 0x205a138cca10fb9 0x13c0cc428b809e) (w 0x26ec1b3800a851f 0x69c0e28027036e 0x40d588cd01a6 0x35408841b7819a))) (q (q (w 0x25450c872718da 0x5242c7804f02ba 0xb435d87e703e2 0x6ac066828b036e) (w 0x2645cc415d8002 0x5760ae882a8133 0x4b446880a30e51 0x42c5b6412d83ea)) (q (w 0x3bc0dbc00901ee 0x1ac0d281a702c6 0x6ac09686ed1132 0x4420b1c82b0516) (w 0x6da088c1f50406 0x6940d380ef01aa 0xa2c0d5889900d6 0x444376882b01ab)))) (q (q (q (w 0x6ac18186f302c6 0x43440480cd0002 0x4460ae80cd0496 0x32cc5b780730105) (w 0x137402f814908ba 0xb41c0876d0d76 0xa2c02781ab060e 0x9940f880cd0002)) (q (w 0x5742c780010516 0x36202fc82b0222 0x17e02f80010356 0x2864084813312ad) (w 0x2ddc01686bb0722 0x402f81ab019a 0x9c44f7800a80e7 0x1cc0978095021a))) (q (q (w 0x33400081ab16ee 0xdb4096400b80be 0x20240a480ce80e7 0x3340d581f10fce) (w 0x17c005802d0d76 0x20ac041c0010516 0x33400081ab00e6 0x1eac18f826880e7)) (q (w 0xa2c0d5819b02da 0x1cc132817116ee 0x5c4005802d0d76 0x1ce02f80010516) (w 0x13c0d5813716ed 0x208c4ab8b76819f 0xe4404187e9039e 0x402f8073019e))))))) (q (q (q (q (q (q (w 0x5c400580cf04ca 0x2e02f80010516 0x15e02b80190159 0x26a02fc00b0175) (w 0x6ac02f882d15ae 0x1f9c000800b019a 0x20cc1be81148017 0x6ac3f382e70516)) (q (w 0x185c00584870002 0x5cc019405f8016 0x2c24381ab012a 0x1602000c001019a) (w 0x121c3f3836f027e 0x17c06480010016 0x1f3a000c00b090e 0x1fe2005c001005e))) (q (q (w 0x4cc44b40338002 0xcb433980ef110e 0x17e173832b005a 0x79c039c295183d) (w 0xb435d87a7084e 0x20bc15787928107 0x1fc4b980830122 0xa1407a40838656)) (q (w 0x17c04140958356 0x20cc00580330fce 0x3bc09981c280bf 0x1f9c1738bb702f6) (w 0xcac0df86cd11a6 0x66401988cd009e 0x2c02f83e103be 0x47c0d440839066)))) (q (q (q (w 0x258c164813303ee 0x92c00087e10137 0x77c0cc89c90456 0xa4a056c3e105de) (w 0x20c0568199009e 0xbbc04d800b00be 0x92c11581990106 0xf8402f81df1392)) (q (w 0xa6c13d405f8016 0xb402886a9045a 0xca028c1f10ade 0x1044417408382b2) (w 0x34c0ca8b6f1056 0x2c04181ab009e 0xc4a04dc0330656 0xcc1958001169a))) (q (q (w 0x20ba064c09b015b 0xa2c028c82b00a2 0x17c2c7809b0192 0x1c204dc8330fce) (w 0x1c640b87ab16de 0x32618186f301a9 0x41c0d1823d029d 0x1c4066c1950012)) (q (w 0x20bc404884f0762 0xa2c019832b1056 0x404181ab009e 0x20cc005824b0136) (w 0x1c403f803280e3 0xa2c02887e680ff 0x1c402f858f00fe 0x63c64d40519066))))) (q (q (q (q (w 0x6ac02687f901a6 0x115404a80bc809b 0x32426e80ef018e 0x3d2038c38101ee) (w 0x11545b680bd032a 0xe04064807109ba 0x20ac40483b10356 0x16cc0008083009a)) (q (w 0x1443a288170496 0x136419805f0016 0x17e4158c231011 0x15b458c829507ed) (w 0x20e41c084dd0ab6 0x15240198083158e 0x1c6028804d03be 0x11ac04982b708a1))) (q (q (w 0x87c5bd831a80ff 0x15b435d8b19043a 0xdc40f282fd005a 0x20ac64d84b903e2) (w 0xec005800100fe 0x6ac02681df0a92 0x144038804f0a12 0x137402f407f8066)) (q (w 0x1524195807f0702 0xa2c028804d03be 0x136419803300e2 0x682028c45d00cd) (w 0x8cc099834b03fe 0x227c18d80ef020a 0xa7401686bb03e2 0x12e202fc32b037a)))) (q (q (q (w 0x41c004406791fe 0x732038c1950236 0x1b2c2a08133058a 0x1864026407f8002) (w 0x1f3c000812a8107 0x2ddc2c78083102e 0x4a408e4083809a 0x1f9c3e780010b02)) (q (w 0x20c4158ca502ee 0x20e0268b770002 0x52a038c1c100e1 0x86c1fb40958002) (w 0x19cc01987e7012a 0x163c183802d0d9a 0x33204ac04d16ee 0xb345db409b8356))) (q (q (w 0x26c3d580c70fce 0x92c000802d0d76 0x20c30c881716ee 0x1f1a041c095009a) (w 0x1f5203fc00100fe 0x205c03f8c2f00b2 0x25545bb861903d2 0x134041802d10fe)) (q (w 0x196c3b0860480b3 0x14542578301020a 0xc5c18e845d029a 0x7c44ab84811582) (w 0x1f843fd87f705ce 0xb435d83910002 0xe044a683030e1e 0x256617882e80ff)))))) (q (q (q (q (q (w 0x2640c183ef00fe 0xf840f48619102e 0x1645bb804d0c46 0xca02cc04d0106) (w 0x41432d4099985e 0x186440b845d0137 0x1e9c18e846f0c12 0x1fb465d880f08c2)) (q (w 0x1aa40198099106e 0x1645bb802d0d76 0x2202cc04d0106 0xd4137813101c6) (w 0x3941d481d10072 0x11542b686410c1a 0x16a42dc8613071a 0x1cf4035822b0b46))) (q (q (w 0x282415281ab0aee 0x8b460740358eb2 0x1fa41738039869a 0xc9c19087ab006a) (w 0x40ea831f0652 0xc1c3a686cd0b1e 0x253401686730d52 0x60c1f7807f0702)) (q (w 0x164145804f18c6 0x188c04183e103d2 0x1345bb882f009a 0xc7404d8662806b) (w 0x1f9c173845d045a 0x11c0ea83270642 0xa940f885770e7a 0xc9c1908038808f)))) (q (q (q (w 0x11c3f482e703aa 0xa2c02686230b1e 0x203c02887a68073 0xcc01c87ed1976) (w 0x1aec35483070d9a 0xe044a6802d0ce6 0xd402c828b0106 0xe65bb804c806b)) (q (w 0xd6026803516ed 0x117418e800d0cb5 0x303c33181f10aee 0xc84029834d045a) (w 0xa2c15281d5064e 0x3bc443400d85ce 0x13621c80e6808f 0x95a018c0650061))) (q (q (w 0x2fc01a4051838e 0x1c201ac0390106 0x4102403981e6 0x19611f87ce80b3) (w 0x22038c001006a 0x6540bf823d029e 0x1eac0f380ef008e 0xcac1be889f065a)) (q (w 0xb435d828b0356 0x1f9c3fc883305ce 0x1c602c80710002 0x1f543e382a50379) (w 0x1fe00087d90ede 0x2102041c0ad00e1 0x1c40198083185e 0x221c09985508107))))) (q (q (q (q (w 0x266173832d01de 0x1c403f809b8fce 0x20c0008035047e 0x17b2056c0330656) (w 0x7bc2a68665090a 0x774331831d0dae 0x14c099822d008e 0x19cc4a68551069a)) (q (w 0xe0419383210d76 0x1fc41738099005a 0x20c1458033015a 0x8fc2ab858f00fe) (w 0x11e0388001006a 0xc7203fc46b0919 0x3042041c10503de 0x20c332883317b6))) (q (q (w 0x12141a68053045a 0x1aec339894d0bda 0x155c2c7802d0702 0x77c2a482e70516) (w 0x11c02c87e700e2 0x71c4214047806a 0x11c243803480e3 0x17a408c83e8808f)) (q (w 0x11a041c381129a 0x1e201ac0350c2e 0xf9a023c0350206 0x79c00385f700b6) (w 0x21c023806b0266 0x1f3c08183790d96 0x186440b87e705ce 0x2c01686bb10fe)))) (q (q (q (w 0xc843b08418808f 0xe0c5f1814500fa 0x1aec43f81030d96 0xe044a682e7005a) (w 0x50c3b3860480b7 0xb7c57884ad0022 0x120404185410d96 0x21fc30c8817144a)) (q (w 0x253418186ff005a 0x265c3f486230702 0x1f143f280350fd6 0x209203cc0470016) (w 0x21c51a800f00b6 0xcc30c88170a82 0xd401686bb10fe 0x1f34175400f8c46))) (q (q (w 0xb9c023800b001e 0xd41c0894d00f2 0x20840368076801f 0x1f9c2a582e71892) (w 0x3c145882d1056 0x11e01a8381129a 0x52c29583210c61 0x164311882f0cd6)) (q (w 0xc1c36680010ff2 0xd41c0894d05ce 0xce40dd405b8fce 0x251c0d884cf0ee2) (w 0x692010c1ab0042 0xc32031c1ab00c6 0x18c03580910dda 0x253418186f30bca)))))))) (q (q (q (q (q (q (w 0x84173804f0702 0x16c0d587e700ae 0x8601a8001008e 0x1912023c345106d) (w 0x15e4be868f05d2 0x19344cd85c516c5 0x1fec3ff87fd0bf2 0xb435480010fc2)) (q (w 0xe44494838109ba 0xfa2036c021006a 0x13544be85ed05fe 0x15cc08280ff0b22) (w 0x1fb401e81f1135a 0x1fa44cb86330fd6 0x253426e802d0d52 0x1b401080350702))) (q (q (w 0x3419581d4807b 0x1aec18386cd1076 0xe044a6802d0ce6 0xf40368021006a) (w 0xf40cf805b0516 0x36010805b0516 0x862f388a11399 0x340198617053d)) (q (w 0x340008064807b 0x32b2006c00d0c2e 0x2440d581b100ce 0x1f9c006806300b7) (w 0x30a006c03d0002 0x3600687e7006a 0x79c364403d96ee 0xb435d832b0636)))) (q (q (q (w 0x69c07780350066 0x1f3c0d5805b034a 0x1644198001005e 0x1fe4152835280c7) (w 0x1f9c03182350002 0x2102032c035105a 0x19441b87ff00be 0x6ac14580630f9e)) (q (w 0x401787e700b2 0x3601e800d090e 0xbe0f3829504f1 0xa2c0d5805f1055) (w 0x164019800b0fce 0x264243403d80c6 0xcc195803d0fce 0x2e41980590016))) (q (q (w 0x1cf201ec5af0af5 0x20b202cc22f052e 0x8c423e405f806a 0x1e9c017842680c7) (w 0xb435d803b006a 0x152c031402f801a 0xb9c26e802d0ce6 0xc72031c381129a)) (q (w 0x79c32d8819020a 0xaa409d82790cc6 0x14ac44b8053052a 0x1443ca80390f7a) (w 0x170c01a80630f5a 0x19cc35d86230076 0x3400582e7005a 0xbc19383290642))))) (q (q (q (q (w 0x1f9c019800f00be 0x2c30b800b16ee 0x8d40f88048801f 0x13743fe87fb0bf2) (w 0xbe1c083911252 0xd43f3800f087e 0xd1c41a40338002 0x1174029865a8073)) (q (w 0x11bc30c8817020a 0x1aec35481f1063a 0xe4173802d0ce6 0x4173802f0066) (w 0x3c00587e7006a 0x2c30b800b16ee 0xbe30b800a801f 0x1f3a019c05908f9))) (q (q (w 0xb435d83830136 0x1f9c173800f0516 0x1fe4031882a801f 0x170c00087e7001e) (w 0x20b40058623001a 0x60058b77006a 0x2e1d184331401 0x29f2000c02f0001)) (q (w 0x129c303400d95ba 0xd24000400f8872 0xd61ad8000805f 0x329414f40398ff2) (w 0x401c838706ca 0x128c05080088093 0x22412e84090282 0x102408783e10002)))) (q (q (q (w 0x3743e440518002 0x37c09040538002 0x79202fc0010b76 0x10ec3768009032e) (w 0x642031c0010112 0x18c1d88bb511b2 0x1b3433f891700a6 0x4cc0b5829506ea)) (q (w 0x17c1ac835f044e 0x329430c88170ff2 0x7ec1b283ef006a 0xf8410481eb0b4e) (w 0x402880490112 0x14c5bb804880a7 0x17e1b2800080a7 0x14c031c0bb0409))) (q (q (w 0x19e02f8ca480cb 0x1b602980bb00ca 0x41b28ca50409 0xf4442840778176) (w 0x45328359030e 0xfbc17d884880f3 0x1f3c415882d07f2 0x205c1b28021194a)) (q (w 0x14c016887f0c32 0x4115803500da 0x1f613380008043 0x2041c35f0001) (w 0x914000408786ba 0x22604480008123 0x204cc15f0001 0x594000409b82d2)))))) (q (q (q (q (w 0x2f60ad8000815b 0x205fc1530001 0x55c00040c382c2 0x3261ac8000818f) (w 0x2045c08b0001 0xbcc00040cd81f2 0x3561aa8000819f 0x206cc3630001)) (q (w 0xd5c00040dd86c2 0x396482800081c7 0x2073c1870001 0x2c0400040f38312) (w 0x3de0d6800081eb 0x207cc9d70001 0x75c000410992b2 0x43e2718000821b))) (q (q (w 0x2088cbd10001 0x934000411587ca 0x46e0fc80008233 0x208ec2090001) (w 0x30400041218416 0x4a610b80008183 0x2052c0a50001 0x2754000412b844e)) (q (w 0x4be2f78000825b 0x2098c91d0001 0x9640004137848e 0x4fe12e80008277) (w 0x20a0c2630001 0x19bc000414394ca 0x5260a88000828b 0x20a5c26d0001)))) (q (q (q (w 0x23cc000414d84e6 0x48e0918000829f 0x20a8c6390001 0xbc121400181b6) (w 0x12e017804a81b7 0x2142017c02f0089 0xec409984e108ee 0x186440b86cb0206)) (q (w 0x21fc3e7882b1012 0x14c18186ff005a 0x8601080cd00da 0x20ac1fc83ef02a1) (w 0x8ac010882d194a 0x792010c03500a6 0x15043bc40458302 0x20c022806b018a))) (w 0xb443f8619102e 0xcd81b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129202952192046),(5,1099010815800582349),(6,579425459663930110096941596806),(7,1121528814138736847),(8,517972787932028935),(10,136905372663886),(12,14698537099),(14,132506923524303),(16,72544035665533994118570030),(17,72846304045474638944608302),(18,14161666199),(20,2878016373706604077066),(21,1085496717980836020),(22,432),(23,130870426294829016229863446),(24,132505043869742),(25,4126125196258387079856862742101208626008367151),(26,193),(27,2332742037794814150759872098197526),(28,64),(29,1974445),(30,36271907132028932963270696),(31,9187564034978701901982),(32,126447193022486),(33,11142189240628413808657),(34,810742502336348206),(35,8855491124144945102947),(36,2031774),(37,3911173640228647952407),(38,1121528814138835151),(39,1761313),(40,1058472370967797806),(41,8855495627751552172078),(43,503637843795667752872838399873138670501894),(44,11142315362309909110829),(45,864778549226487841),(46,1116998271307612190),(47,157),(48,1121528814138769614),(49,136355145695264),(50,74962256289210710838591520),(51,12886196257),(52,9187564045424867541137),(54,9150666050929041850414),(56,7895931630509003776139),(57,91268994965550),(59,136355146612782),(60,70730241049195083566309422),(62,12148170866),(63,1085481322938622097),(65,181),(67,1482909),(68,15771983918),(69,11611234350),(70,11610996782),(71,31608697295079588116064290290408068527680766754822),(72,15772000427),(74,131945757794336),(75,66194370739048437453832234),(76,14698127515),(77,14698143899),(78,87420772081710),(80,113809051148334),(81,92919940833326),(82,129203287711859),(83,927828394523099279),(84,7600707155339020124207),(86,10671579275),(87,32342123337935603393560593),(88,96768433111086),(89,132504104607790),(91,1288166384773357594),(93,15705055278),(94,10537361547),(95,10671595675),(96,129203958825006),(97,10671579283),(98,113809185431598),(99,10537361555),(100,11946770586),(102,616566682751113085763547676704),(103,12013690994),(105,71032878336966464875053102),(106,1466539),(108,173),(109,34457595885250522200145951),(110,1417373),(112,2914878324013321682975),(113,1400987),(114,10671579270),(115,84671724412974),(116,1053936882281431087),(117,1117005970171084857),(118,47830903545870),(120,7084346956007787855919),(121,1053940179675463727),(122,87421443268750),(123,8670987648019867975726),(124,129203757498414),(132,129207314825355),(134,986385086827159598),(135,168),(136,10537361542),(138,87421443268753),(139,8486430094597690875946),(140,129207784521867),(141,129204562903086),(142,129758144512046),(143,97318255845422),(144,132506923581486),(145,8523359626942741372974),(148,1053962723153567791),(149,120408335671342),(150,129204428587054),(151,93468824322163),(152,1294369),(155,8670866018390040985646),(156,9150287688078612226075),(157,8670663344861400154158),(158,74962256118040388954226718),(159,126457729867822),(160,129202750808110),(161,12148097178),(162,120408470012063),(163,1819489987075645487),(164,132506587602990),(165,14429708334),(166,87420503482414),(167,113810192195723),(170,9187564032779678744752),(179,34760565381062160053256230),(183,8043492070650799120522),(184,16712081601),(186,127004935774254),(190,97318121644078),(194,70730204160225929273098286),(198,1040428282355720238),(201,1288047087694594062),(202,720663361822449710),(204,136354878636147),(206,101716235460654),(215,355810211233259546),(216,87420973473838),(217,864778000075456545),(218,9150666030027985248288),(220,96722957958286778542071840),(221,105563586494497),(223,175929981149216),(225,932332544376094766),(226,96767157788718),(228,936862535235395630),(229,936862532081082414),(233,101716369686574),(236,103367400792108542871592982),(246,1049465168827072558),(249,15502401559),(251,74962293205216857603391603),(253,129207784284206),(256,932333094467485742),(258,16644571168),(262,2039910),(266,1085496717511033013),(272,579421832738861276574572347418),(273,1085494515199189038),(274,1040445324785672238),(276,517967839459205205),(284,716157013214765191),(285,16710361111),(288,716157013416009774),(292,8892371099300633321518),(293,1058472366940708910),(295,8892389103802531315759),(296,47834259308566),(297,70730646931628242744107054),(298,968361341395017863),(303,481935193277063238),(304,792727003308638254),(309,105563720646689),(317,1360113478899417126),(318,1360113478899417102),(319,1360113478899384334),(320,1360112928808026126),(321,1085495067505139758),(323,15705333875),(324,104580717454789895864901658),(325,704545),(326,47830903545882),(327,136354877825057),(332,15235440754),(339,5903674260600002846854),(341,61484056204830836598152633371479867424),(345,33852284366665173325643792),(354,1058466322848104463),(361,122414291183444772564230166),(366,98968060182643),(375,1085496717980942542),(385,428),(387,413),(394,846785747436581178989496287283),(395,170428060811302),(397,170428060712982),(398,170427658059798),(401,6530440161910302441486),(406,3758506006),(409,4362338329),(442,175926222913568),(444,17594266599438),(445,15975173127648921772049),(448,420),(455,70730204160229230425260170),(458,424),(459,481935743771099215),(473,17594266632214),(480,8560329705973458714759),(486,4243215057748501389391),(488,116010557792371),(496,15436898419),(497,517972787932479526),(499,93469629595694),(501,24181431311148993462222862),(507,4362469408),(512,132506923425997),(531,35737886392352),(543,4362534944),(549,132503232192558),(563,96723216208178766948991008),(579,1892466),(591,579422437386274564424498511987),(600,12618554848794045735000),(604,105563586428961),(611,136352327991353),(616,1085481323139809415),(617,1085497268072161425),(622,3449191),(623,1540297598853234713),(672,1288077324331507726),(673,4243233078744013463599),(675,355810211233259542),(691,113813212414094),(699,56628070440974),(702,27918860446),(714,56628003291150),(740,579422134970316159343226077299),(745,11807033179050900578336),(754,7505070978810781986970028349177906),(760,96768432914478),(763,8080637785666051260531),(764,8634112159971199967296),(771,1121528814138654798),(798,132506923434153),(803,8892389113699881058449),(818,222652312666118),(821,128658296430691),(835,3514655),(852,3547439),(861,3547447),(869,1288077324331507738),(874,3547457),(881,28724166703),(889,3514703),(895,3514711),(903,3514715),(926,1360143715536330794),(930,1761394),(954,8486488679886492393677),(1015,69520835551177540049952810),(1057,117657945956491),(1064,8634062630277010899082),(1076,3481959),(1087,3547423),(1094,8855364983772758269967),(1103,1396182409300820006),(1106,132506923581642),(1112,3449143),(1119,120410416455834),(1120,3481903),(1125,542281213524130139694121042072),(1126,113810124955694),(1142,16644571193),(1173,8633787858466026315806),(1176,119857236664347),(1187,8634062628074900676755),(1188,1040445877024571527),(1189,114363102224523),(1190,3449203),(1194,2040035),(1204,896304297448423559),(1209,66524815949856),(1214,32340684347767820887670790),(1216,3416435),(1220,1612345298024603689),(1223,1117021363334103097),(1225,7895922620561037049995),(1235,132505379938511),(1238,1612345298024710191),(1243,129207784136843),(1247,8892393606303452627088),(1252,132506923581610),(1261,1121526064285843656),(1270,1085496717980950733),(1284,136903761952921),(1328,1747432393037717551),(1336,120960977551507),(1339,120411087610010),(1363,98416425255046),(1370,941366125936386095),(1387,15435423783),(1395,1035947225669755014),(1404,7600923336362504347663),(1413,87421443252359),(1428,98967926169768),(1454,1396163716999069727),(1463,136353804386393),(1467,2039922),(1472,1058466322848104590),(1524,213857092165642),(1527,132505984000176),(1537,891425031574052344718489354278),(1545,1823983689688825871),(1557,1121528812259319953),(1559,62126769430560),(1569,1116978473857392668),(1577,13208386729564038815791),(1582,1058466322579603590),(1594,132506923581613),(1608,932332544376094855),(1611,1035907082286850064),(1618,105563720744993),(1620,132506923376816),(1629,1080990361922691111),(1630,1121528814205796521),(1643,9187564045974623625361),(1645,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4cc016887f016d 0x17c65280cd00f2 0x23402240b78f9e 0x8405b408d8286) (w 0x86029806d006a 0x4c40108b7700c9 0x14e04181e48043 0x14a2032c43f0ff1)) (q (w 0x224031406d97de 0x13443ba83a8816f 0x1f3a050c0a1134e 0x4cc016887f0d96) (w 0x841f08120819b 0xdd436587c682a3 0x43a0a9c6d510fe 0x55e064812b19b6))) (q (q (w 0x317408482990231 0x2c413080a30276 0x1f4067844b03ca 0x840a4815102ae) (w 0x111c1414109816e 0x794022852d03da 0x50c06480df0896 0x1160a4812f00f2)) (q (w 0x43466d814900a5 0x8405b8109008a 0x2cc0a9802c81bf 0x4ac0998817052a) (w 0x1b2059c0c90e8a 0x17c4051800900aa 0x112c0f280b104c2 0x37c059807d019e)))) (q (q (q (w 0x4c40108149016e 0x844aa812080ab 0x2b9c228406d80aa 0x55405089a7023e) (w 0x5c445f803f14ee 0x2ddc03680450c32 0x205c066802100aa 0x9aa01fc0550c32)) (q (w 0x84018803f0176 0x10a424f403180da 0x16145f785d914e2 0x186404181e519b6) (w 0x1724428849316ee 0x5245bb861901ce 0xc402a8021007f 0x186440b80cd00da))) (q (q (w 0x26401f404580aa 0xc402280bb194a 0x86010805500da 0x3da018c08900ed) (w 0x304087403f936e 0xfc07380f6808b 0x5bc0a08110807f 0x1b2c02f893080ab)) (q (w 0x1f3c0248619102e 0x86010802d10fe 0x8201fc3e1007d 0x25a400640218262) (w 0x52c466813f030a 0x840a581988093 0x4ec04e800080db 0x1b403180778496))))) (q (q (q (q (w 0x8404d80638042 0x6944a381b080fb 0x1dc03e81ab0402 0x1f603680210136) (w 0x30c004809d0089 0x1b4010824b00ee 0x9c07181c2808b 0x6140a588cd001a)) (q (w 0x1f4022813f04a6 0x2c2c3d5406d8042 0x1bfc072879309be 0xec41818063015e) (w 0x20b440487f911da 0xd441588211066 0x1f4010814b102e 0x392022c04500da))) (q (q (w 0x16c0dd81a5032a 0x16e0d5803500be 0x69c024814101a5 0x16c0224049919a) (w 0x192429340458042 0x50c1f083d1023a 0x26c04480770236 0xccc3d540638042)) (q (w 0x72a036c009020e 0x1b412081c51196 0x70c05d80250ff2 0x26c00c80510402) (w 0x11dc18a40198042 0x534115809710a2 0x20b404d80790cd6 0x20ac40b88090762)))) (q (q (q (w 0x2ddc0a583030dfe 0x8400c8063008a 0x614013800c8033 0x233409f81c30002) (w 0x38c12940018296 0x72405c82d8801b 0x304096804d03f6 0x3401a88cd026e)) (q (w 0x4024813f008a 0x2ddc00c83e10042 0x8a40474001808a 0x41407d80ff07ae) (w 0x97c1cb86f30e1e 0x20b4181866b04a2 0x208401f8481079a 0x2ddc41588090762))) (q (q (w 0x52c40b80190002 0x16c02286230042 0x3b409e40018042 0x2c2006c06b018a) (w 0x3e200cc21f0432 0x6ca00bc0170036 0x74c0f2812702fa 0x6ac043817901ba)) (q (w 0xfdc03580728037 0x1a1c3e787f90a82 0x5d430f88170606 0x22c000808303ca) (w 0x32401a8067006a 0x6ca012c0d50043 0x34046403f824e 0x94000861f102e)))))) (q (q (q (q (q (w 0x50c0f2400d806a 0x126012804581b2 0xb741f3817d014d 0x1240f08175031a) (w 0x940108001001a 0x34406b803e801b 0x67400c82dd02fa 0x6ac02481e1031a)) (q (w 0x840008035001a 0x360008487004a 0xa1c045824900a5 0x66000800d0112) (w 0x20c30f802303c9 0xa1c00680010116 0x11200cc0190112 0x3400080190446))) (q (q (w 0x205a006c001090e 0x1f3c00cc61f051a 0x86000800d0266 0x3292011c0351949) (w 0x4cc01a82890132 0x96181870f0516 0x411281110045 0x8e00680210062)) (q (w 0x98402a80170035 0x26406380bd0222 0x3401a8ca5006a 0x9200bc0210062) (w 0x3400b80210046 0x430b8001090e 0x52c06c8122801b 0x4243800d0002)))) (q (q (q (w 0x1fbc16285948003 0x1fe2006c0010ff6 0x17c6528017836a 0x64a00dc0350002) (w 0xe2010c3790096 0xfda011c001185e 0x2d741698321028e 0x209c30c88170206)) (q (w 0x84035888d1702 0x1b8c1c086871162 0x32ec41b87d50036 0xd401187ff0002) (w 0x16415540258b1e 0xe544c088c110d2 0x94023883b0afa 0x401188370ffe))) (q (q (w 0x6e00d8623006a 0x8e16f8321062d 0x6e01a80670035 0xa542e981f70c8d) (w 0x418383f70d9a 0x6c01a87f907c2 0xc656b8000804b 0x51c44f82e91825)) (q (w 0x59c1f1403f907e 0x165439e803f008b 0x22c401183951182 0xa744be403f8702) (w 0x15dc01080fd0202 0x8c181868706f2 0xfda010c3811162 0xfe01f802104ea))))) (q (q (q (q (w 0x4044be8c130501 0x81c18d82e9028e 0x794195889f12e6 0x8c01f8839106a) (w 0xe54460803b0062 0x17400083811162 0x6c01a80250ff2 0x38414a8ca8804b)) (q (w 0x8ac30389db001a 0xac2d982ef0f9e 0x36000804d1392 0x8dc6018be90e5d) (w 0x7940b38207006e 0x17e40f8803b135a 0x170c3e387fb0ffa 0x2032018c39510d2))) (q (q (w 0xde3cb81e51856 0x1654040806f008a 0x152c019404983e2 0x1bc13a8037084e) (w 0x7c402480210102 0x21a446086230b86 0x861c0894d072a 0x30ac405823b0a8d)) (q (w 0x840f2837b0f2a 0x1f3c010c02d0076 0x94311800d0062 0x6c1f08001006a) (w 0x29845f4831a801b 0x2be4075802312e6 0x1d404083811162 0xc619587f8804b)))) (q (q (q (w 0x1654108822f0079 0x96c15940338aee 0x15dc2ca8389041e 0x165411580c8806f) (w 0xf40408606807b 0xc7416d828f0056 0x40f883811162 0xf84006828b0206)) (q (w 0xda015c82b0036 0xa541ce826b0156 0xc7c0d585c30aee 0xc44c48c02806f) (w 0xc62e1898f0a96 0xdb41ce82cf03c9 0x30ac01d81e4807b 0xf413588090062))) (q (q (w 0xdc0408c130e6a 0xc7418f82e905be 0x40c0d581f10636 0x22c41ca88690516) (w 0xac41580010702 0x363e7800d0036 0x7dc11583230ff1 0x6e1f080011392)) (q (w 0x32a422a829507d5 0x8ac0f28cbd07de 0x16cc30388a513b6 0xae63a80011392) (w 0xa2006c0830019 0x230413e403187aa 0x38c4e44037872a 0x186400b403b87c2))))))) (q (q (q (q (q (q (w 0xecc0818817006a 0x3409980010076 0x15c401440178f9e 0x156a014cc5307c6) (w 0x21a402389ad0062 0xf8a01ec1f1072a 0x82018cc530062 0x7c43fe803f0106)) (q (w 0x7c41ca88690062 0xa60f880288043 0xf40148c2f0ff9 0x1d441580350042) (w 0x4cc1d981af0326 0xe0426e802d10fe 0x84c02b40218002 0x4413a8973084e))) (q (q (w 0xe0426e8c53129a 0x7c40118045045e 0x1992008c02d0d76 0x227c18d82e90026) (w 0xa940a380330656 0x1aa4011801104fe 0x11411b802d0d76 0xe0426e8c5307aa)) (q (w 0x1f1a008c1f107c6 0x1f4c4958011006a 0x400680210fa2 0x51c13d400d802e) (w 0xc6c011832712fa 0x4c13b83f68027 0x1aec354807b1826 0x1fe40c58001005a)))) (q (q (q (w 0xcb402f8c428027 0x1fe400980cb026a 0x4e00c86170316 0x204c012827712e5) (w 0xc6a00bc0810fe6 0x62c233898f04ee 0x1aec30b80190026 0x4183802d0d9a)) (q (w 0xde2009c035001a 0x34009801983e6 0x6400640138f9e 0x187c00640198f9e) (w 0xd400b80188043 0x3200bc0010f9e 0x5e00b80198c2e 0x8e01c80950001))) (q (q (w 0x6fc41481b90271 0x7401683b30daa 0x205c08180390046 0x1f3c00b80190042) (w 0xd4033800d0026 0x68c00f80a8801b 0x2144c94013834a 0x5e1538009038e)) (q (w 0x44178c2f0ff1 0x17c07a81da8033 0x3400980a90012 0x1c40d2401d8002) (w 0x3a2010c0850352 0x3cc09782dd03c6 0x8408a80088047 0x13c02f84b90376))))) (q (q (q (q (w 0x6ac0d181a5003e 0x9600c801f801a 0x12e40dd8b0b01c9 0x340128029817e) (w 0x2a407a40198032 0x7a012c007022a 0x8ac097401f8052 0x1e542a187968053)) (q (w 0xa408b82a30f1e 0x29401086170ff2 0x430c88170012 0xb445944029801a) (w 0x2a9c0a280690106 0x1a2018c007001a 0xc40d481a3016a 0x7400680010252))) (q (q (w 0x2ca200ec019000e 0x272466b80830c7a 0xa2018c0690b66 0x150c3d7401d803a) (w 0x3ec02040338f5a 0xe044a685e50066 0xb6c0794033902e 0x7403086170066)) (q (w 0xa400380250c32 0x7600c800d0002 0xa600680a50011 0x20ac33580111059) (w 0x430f80338ff2 0x10c3c940398052 0x8ac01088090ff2 0x34000812f0012)))) (q (q (q (w 0x2601c802d0d52 0x2401284c700c9 0x260068001003a 0x17c01881db0025) (w 0x6400189550002 0xaa009c00d0012 0x6a4078806b03c2 0x4c585810b137e)) (q (w 0x42fb89ed0b3a 0x24002812f0122 0x3400c89550c32 0x4e00c895505de) (w 0x6a4035861f0035 0x6e0068113001a 0xb44269821503c9 0x11cc0fe83c0803b))) (q (q (w 0x7412780f10baa 0x6400081f70332 0x16742cf84030122 0x6c002812f0bee) (w 0x4e00980190012 0xdc14082a3192d 0x6a4035861f0ff2 0x4bc115811304aa)) (q (w 0x6e01686a9000a 0x12c40ec820d16dd 0x1e4c11c8b0b01de 0x205c37f86a90086) (w 0x208400d8303005a 0x4097822b0026 0x20240048005001a 0xc00280230ff2)))))) (q (q (q (q (q (w 0x10fa004c0010012 0x6e0838013898e 0x6c0d480930ba5 0xb430386d50ff2) (w 0xa421c80010802 0x6e00680190012 0x9c03f805f03b5 0x27c64881a50216)) (q (w 0x64004800d0036 0x1fc27581a88037 0x18643fc85d30126 0x34000802d0daa) (w 0x3ca00ec0190012 0x840d48025954e 0x2010c0010126 0x2ad44b94025804a))) (q (q (w 0x252c00a87f91066 0x53c421812f024a 0x340008025000e 0x6c00c80090872) (w 0x28240ed4007803a 0x18ec31b800b00be 0x1fe2012c439002a 0x1c0d180250ba6)) (q (w 0x2400680010042 0x7401686d50032 0x1401140078036 0x400d80070006) (w 0xec30b82048007 0x12c2002c0030032 0x1e18186ff16de 0x1b540038b0b0ba5)))) (q (q (q (w 0x185c30f8221005a 0x39404d81330002 0x1e002800d0006 0x1ebc3d6854b0021) (w 0x1400380328013 0x39400140058002 0xec20a4007801a 0x187c1e2856708a6)) (q (w 0x26c0568007013e 0x64002800d0006 0x252423585d2800f 0x27c000803b001e) (w 0x118c1c7400f801a 0x22008c949078e 0x18dc0058a090666 0x440cc80150c76))) (q (q (w 0x10e40568001001e 0x27c04d802d0daa 0x643fc80e5001a 0x1c002800d0006) (w 0xc00f800c8007 0x163a28003806a 0xb2003c003090d 0xc5bb4009805e)) (q (w 0x3602f81ba8017 0x343fc800b0025 0x24000400d806a 0x1440b81030006) (w 0x20e2004c0070ff6 0x40c06d802f0656 0x240168005102e 0x2c00380010006))))) (q (q (w 0x121c56b40078f9e 0xc3fc832b16ba 0xe04458800b1066 0x1f3c003828b0002) (w 0x1407280168003 0x40068b0b022a 0xe00582048003 0x4001805f0971)) (w 0x6a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h91 h94 h95 h97 h112 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4076,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z965 u81 81) u91 91),Z1881,Z2969⟩,⟨Z320,(R Z1155 u55 55),Z2076,Z3462⟩,⟨(R u27 Z529 27),(R u18 Z1303 18),Z2258,Z3724⟩,⟨Z719,(R u63 (R u27 Z1571 27) 63),Z2680,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4124 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u34 Z1916 34),(R u123 (R Z3068 u91 91) 123)⟩,⟨Z345,Z1189,(R Z2115 u97 97),Z3538⟩,⟨Z584,(R u27 Z1395 27),Z2311,Z3774⟩,⟨(R Z772 u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1052,(R Z1983 u55 55),(R Z3123 u128 128)⟩,⟨Z403,Z1216,(R u98 Z2161 98),Z3591⟩,⟨Z630,Z1440,(R u63 Z2398 63),Z3808⟩,⟨Z804,Z1782,(R Z2802 u114 114),Z3957⟩⟩,⟨⟨Z261,(R u82 Z1103 82),Z2030,Z3320⟩,⟨Z455,Z1242,(R Z2196 u59 59),Z3639⟩,⟨Z656,(R u94 Z1534 94),(R u123 Z2622 123),Z3842⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2912,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4105 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z971 18),Z1892,(R u126 Z2997 126)⟩,⟨Z330,(R Z1176 u95 95),(R Z2089 u33 33),Z3467⟩,⟨Z542,(R u94 (R u82 Z1325 82) 94),(R Z2270 u112 112),Z3735⟩,⟨Z729,Z1623,Z2693,Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R u98 Z1937 98),Z3089⟩,⟨Z349,Z1196,(R u34 Z2122 34),Z3543⟩,⟨Z613,(R u27 Z1400 27),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3930⟩⟩,⟨⟨(R u1 Z207 1),Z1064,Z1991,(R u126 (R u94 Z3223 94) 126)⟩,⟨(R u1 Z421 1),Z1223,Z2172,Z3596⟩,⟨Z634,Z1447,Z2488,Z3817⟩,⟨Z809,(R Z1794 u97 97),(R Z2881 u55 55),Z3969⟩⟩,⟨⟨(R Z298 u66 66),(R u94 (R u82 Z1113 82) 94),Z2044,Z3328⟩,⟨Z498,(R u27 Z1251 27),(R u123 Z2212 123),Z3665⟩,⟨Z660,(R u126 (R u94 Z1539 94) 126),(R u123 Z2640 123),Z3849⟩,⟨(R u27 Z922 27),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4111,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R Z1900 u97 97),(R u126 Z3010 126)⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),Z2096,Z3493⟩,⟨Z551,(R u27 Z1343 27),Z2283,Z3741⟩,⟨Z747,(R Z1630 u30 30),Z2707,Z3908⟩⟩,⟨⟨⟨Z173,(R (R Z4138 u48 48) u112 112),Z173,Z173⟩,Z1032,(R u98 Z1944 98),(R Z3094 u59 59)⟩,⟨Z375,Z1204,(R u98 Z2145 98),Z3572⟩,⟨Z617,(R u27 Z1404 27),(R (R Z2355 u48 48) u62 62),Z3794⟩,⟨Z780,Z1763,(R (R Z2779 u50 50) u62 62),Z3938⟩⟩,⟨⟨(R u65 Z231 65),(R Z1071 u81 81),(R (R Z2009 u111 111) u119 119),(R u63 Z3246 63)⟩,⟨(R u65 Z440 65),Z1227,Z2181,Z3616⟩,⟨Z646,(R (R Z1471 u30 30) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3829⟩,⟨Z820,Z1799,Z2898,Z3975⟩⟩,⟨⟨Z309,Z1129,(R Z2058 u112 112),Z3337⟩,⟨(R u27 Z515 27),Z1268,Z2226,Z3684⟩,⟨Z667,(R u126 (R u94 Z1545 94) 126),Z2653,Z3861⟩,⟨(R u27 Z935 27),Z1854,(R u123 Z2941 123),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z999 82),Z1905,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z341,Z1185,Z2106,Z3505⟩,⟨(R Z563 u91 91),(R (R u27 Z1364 27) u59 59),(R Z2300 u61 61),Z3763⟩,⟨Z751,(R u94 Z1644 94),(R (R Z2726 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z1043,Z1958,(R u123 Z3101 123)⟩,⟨Z399,Z1212,(R u98 Z2154 98),Z3578⟩,⟨Z622,Z1436,(R u126 Z2374 126),Z3801⟩,⟨Z788,Z1777,(R u126 Z2788 126),Z3951⟩⟩,⟨⟨(R u65 Z238 65),Z1076,Z2017,(R u63 Z3273 63)⟩,⟨(R u65 Z447 65),Z1234,(R Z2191 u59 59),Z3632⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R Z828 u112 112),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨Z316,Z1141,Z2065,Z3397⟩,⟨(R u27 Z520 27),(R (R Z1285 u81 81) u91 91),(R Z2249 u48 48),Z3718⟩,⟨(R u94 Z703 94),(R u63 Z1562 63),(R Z2670 u50 50),Z3880⟩,⟨Z949,Z1868,(R u123 Z2954 123),(R (R Z4070 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z967 u81 81) u91 91),Z1886,(R (R Z2990 u50 50) u62 62)⟩,⟨Z323,Z1156,Z2077,Z3463⟩,⟨(R u27 Z531 27),(R u18 Z1308 18),Z2259,Z3725⟩,⟨Z724,(R u63 (R u27 Z1572 27) 63),Z2690,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u34 Z1922 34),Z3071⟩,⟨Z346,Z1190,(R Z2116 u97 97),Z3539⟩,⟨Z588,(R u27 Z1397 27),Z2320,Z3784⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1053,(R Z1984 u55 55),(R u126 Z3220 126)⟩,⟨Z404,Z1217,Z2166,Z3593⟩,⟨Z631,(R Z1442 u91 91),(R u63 Z2399 63),Z3809⟩,⟨Z805,Z1789,Z2859,Z3959⟩⟩,⟨⟨Z275,(R u94 (R u82 Z1107 82) 94),Z2040,Z3321⟩,⟨Z486,Z1245,(R u123 Z2199 123),Z3641⟩,⟨Z657,(R u126 (R u94 Z1535 94) 126),(R u123 Z2629 123),Z3845⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2920,Z4053⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u18 Z972 18),Z1893,(R u126 Z2998 126)⟩,⟨Z331,(R (R Z1177 u95 95) u119 119),Z2091,Z3488⟩,⟨Z543,(R u82 Z1328 82),(R Z2271 u112 112),Z3737⟩,⟨Z735,(R Z1627 u30 30),(R Z2697 u114 114),Z3902⟩⟩,⟨⟨⟨Z139,(R (R Z4135 u48 48) u112 112),Z139,Z139⟩,Z1023,(R u98 Z1938 98),Z3091⟩,⟨Z353,Z1197,(R u34 Z2125 34),Z3546⟩,⟨Z614,(R u27 Z1401 27),(R Z2327 u125 125),Z3791⟩,⟨Z777,Z1746,Z2756,(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1065,Z1997,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u1 Z423 1),Z1224,Z2174,Z3613⟩,⟨Z637,Z1464,Z2499,Z3823⟩,⟨Z811,(R Z1795 u97 97),(R Z2883 u55 55),Z3970⟩⟩,⟨⟨Z300,(R u82 Z1115 82),Z2047,Z3331⟩,⟨(R Z506 u66 66),Z1254,(R u123 Z2216 123),Z3680⟩,⟨Z663,(R u94 Z1540 94),(R Z2643 u119 119),Z3854⟩,⟨Z924,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R Z1901 u97 97),(R Z3015 u114 114)⟩,⟨Z335,(R (R Z1181 u95 95) u119 119),Z2097,Z3495⟩,⟨Z556,(R u27 Z1349 27),Z2294,Z3745⟩,⟨Z748,Z1631,(R (R Z2721 u55 55) u61 61),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z4139 u48 48) u112 112),Z175,Z175⟩,Z1037,(R u98 Z1948 98),(R Z3096 u59 59)⟩,⟨Z378,Z1208,(R u98 Z2148 98),Z3574⟩,⟨Z618,Z1420,(R u126 Z2361 126),Z3797⟩,⟨Z782,Z1765,(R u126 Z2781 126),Z3940⟩⟩,⟨⟨(R u65 Z232 65),(R Z1072 u81 81),(R (R Z2010 u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z441 65),Z1228,Z2183,Z3617⟩,⟨Z647,(R Z1473 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3830⟩,⟨(R Z825 u112 112),(R u34 Z1801 34),Z2901,Z3976⟩⟩,⟨⟨Z310,Z1130,(R Z2059 u112 112),Z3339⟩,⟨Z516,Z1280,Z2231,Z3686⟩,⟨Z668,(R u126 (R u94 Z1546 94) 126),Z2654,Z3866⟩,⟨Z936,Z1860,(R u123 Z2942 123),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u34 Z1906 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z342,Z1186,Z2109,Z3521⟩,⟨(R Z564 u91 91),(R (R u27 Z1366 27) u59 59),(R Z2302 u61 61),Z3765⟩,⟨Z752,(R u94 Z1646 94),Z2732,Z3916⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4158,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1046 u17 17),(R Z1979 u55 55),(R u123 Z3105 123)⟩,⟨Z400,Z1213,(R u98 Z2157 98),Z3579⟩,⟨Z624,Z1437,(R u126 Z2375 126),Z3803⟩,⟨Z789,Z1778,(R u126 Z2793 126),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1077 18),Z2018,Z3317⟩,⟨(R u65 Z449 65),Z1235,(R Z2193 u59 59),Z3633⟩,⟨Z652,(R u126 (R u94 Z1530 94) 126),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R Z829 u112 112),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z4019⟩⟩,⟨⟨Z317,(R Z1151 u55 55),Z2067,Z3399⟩,⟨(R u27 Z522 27),Z1288,Z2252,Z3719⟩,⟨Z704,(R u63 Z1563 63),(R Z2673 u50 50),Z3881⟩,⟨Z950,Z1872,(R Z2963 u125 125),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z969 u81 81) u91 91),Z1887,(R (R Z2991 u50 50) u62 62)⟩,⟨Z328,Z1158,Z2080,Z3464⟩,⟨(R u27 Z532 27),(R u82 Z1316 82),Z2265,Z3726⟩,⟨Z725,(R u63 Z1573 63),Z2691,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u98 Z1932 98),Z3084⟩,⟨Z347,Z1191,Z2117,Z3540⟩,⟨Z598,(R u27 Z1398 27),(R (R Z2323 u111 111) u125 125),Z3786⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩,⟨⟨(R u1 Z205 1),Z1058,Z1985,(R u126 (R u94 Z3221 94) 126)⟩,⟨Z405,Z1218,Z2170,Z3594⟩,⟨Z632,(R Z1443 u91 91),(R u63 Z2401 63),Z3810⟩,⟨Z806,Z1790,Z2872,Z3965⟩⟩,⟨⟨Z287,(R u82 Z1108 82),Z2041,Z3325⟩,⟨Z489,(R u27 Z1247 27),(R u123 Z2210 123),Z3644⟩,⟨Z658,(R u126 (R u94 Z1536 94) 126),Z2630,Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),Z2932,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4109,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z1894,(R u126 Z3003 126)⟩,⟨Z332,(R Z1178 u119 119),Z2093,Z3489⟩,⟨Z545,(R u94 (R u82 Z1331 82) 94),Z2276,Z3738⟩,⟨Z737,(R Z1628 u30 30),(R Z2699 u114 114),Z3903⟩⟩,⟨⟨⟨Z146,(R (R Z4136 u48 48) u112 112),Z146,Z146⟩,Z1025,(R u98 Z1942 98),(R Z3092 u59 59)⟩,⟨Z362,Z1200,(R u34 Z2131 34),Z3547⟩,⟨Z615,(R u27 Z1402 27),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨Z778,Z1752,Z2757,Z3934⟩⟩,⟨⟨(R u1 Z212 1),Z1069,(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨(R u1 Z426 1),Z1225,Z2177,Z3614⟩,⟨Z638,(R (R Z1469 u30 30) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨Z815,(R Z1796 u97 97),(R Z2884 u55 55),Z3971⟩⟩,⟨⟨Z307,(R u94 (R u82 Z1120 82) 94),Z2053,Z3333⟩,⟨(R Z510 u66 66),(R Z1260 u17 17),(R Z2218 u111 111),Z3682⟩,⟨Z664,(R u126 (R u94 Z1541 94) 126),Z2647,Z3858⟩,⟨(R u27 Z926 27),Z1850,(R (R Z2938 u59 59) u61 61),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),(R Z1903 u97 97),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z336,Z1182,Z2102,Z3496⟩,⟨(R Z561 u91 91),(R u27 Z1355 27),(R Z2297 u61 61),Z3746⟩,⟨Z749,(R Z1632 u30 30),(R (R Z2722 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,Z1038,(R u98 Z1950 98),(R u123 Z3099 123)⟩,⟨Z387,Z1210,(R u98 Z2151 98),Z3575⟩,⟨Z619,Z1432,(R u126 Z2363 126),Z3799⟩,⟨Z783,Z1766,Z2782,Z3946⟩⟩,⟨⟨(R u65 Z233 65),(R Z1074 u81 81),Z2011,(R u63 Z3269 63)⟩,⟨(R u65 Z443 65),Z1229,Z2185,Z3619⟩,⟨Z648,(R u94 Z1478 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3831⟩,⟨(R Z826 u112 112),(R u34 Z1802 34),Z2904,Z3977⟩⟩,⟨⟨Z314,Z1132,(R Z2063 u112 112),Z3341⟩,⟨(R u27 Z518 27),(R (R Z1282 u81 81) u91 91),Z2233,Z3706⟩,⟨Z669,(R u94 Z1547 94),Z2656,Z3868⟩,⟨(R u27 Z937 27),Z1866,Z2946,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R u34 Z1910 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z343,Z1187,(R Z2112 u97 97),Z3524⟩,⟨Z565,(R (R u27 Z1367 27) u59 59),Z2307,Z3771⟩,⟨Z755,(R (R Z1657 u95 95) u128 128),Z2736,Z3918⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4159,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1048 u17 17),(R Z1981 u55 55),(R u123 Z3106 123)⟩,⟨Z401,Z1214,(R u98 Z2158 98),Z3582⟩,⟨Z626,Z1438,(R u63 Z2394 63),Z3805⟩,⟨Z791,Z1779,(R u126 Z2794 126),Z3955⟩⟩,⟨⟨Z244,(R u18 Z1083 18),Z2021,Z3318⟩,⟨(R u65 Z450 65),(R u27 Z1236 27),(R Z2194 u59 59),Z3635⟩,⟨Z653,(R u94 Z1532 94),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z318,(R Z1153 u55 55),Z2070,Z3437⟩,⟨(R u27 Z524 27),(R u18 Z1290 18),Z2253,Z3721⟩,⟨(R u94 Z705 94),(R u63 (R u27 Z1566 27) 63),Z2678,Z3882⟩,⟨Z953,(R Z1877 u33 33),Z2965,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,Z1888,(R u126 Z2992 126)⟩,⟨Z329,Z1167,Z2083,Z3465⟩,⟨Z539,(R u94 (R u82 Z1319 82) 94),Z2269,Z3732⟩,⟨Z726,Z1606,Z2692,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z3087⟩,⟨Z348,Z1192,(R u34 Z2119 34),Z3542⟩,⟨Z612,(R u27 Z1399 27),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩,⟨⟨(R u1 Z206 1),Z1063,Z1988,(R u126 (R u94 Z3222 94) 126)⟩,⟨Z406,Z1222,Z2171,Z3595⟩,⟨Z633,(R Z1445 u91 91),(R u63 Z2402 63),Z3813⟩,⟨Z808,Z1791,(R Z2880 u55 55),Z3966⟩⟩,⟨⟨Z288,(R u82 Z1109 82),Z2043,Z3327⟩,⟨Z497,(R u27 Z1248 27),Z2211,Z3651⟩,⟨Z659,(R u94 Z1538 94),(R u123 Z2634 123),Z3848⟩,⟨Z917,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),(R (R Z4056 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4110,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),Z1898,(R u126 Z3004 126)⟩,⟨Z333,(R (R Z1179 u95 95) u119 119),Z2094,Z3491⟩,⟨Z547,(R u94 (R u82 Z1332 82) 94),Z2281,Z3739⟩,⟨Z745,(R Z1629 u30 30),Z2700,Z3906⟩⟩,⟨⟨⟨Z172,(R (R Z4137 u48 48) u112 112),Z172,Z172⟩,Z1027,(R u98 Z1943 98),(R Z3093 u59 59)⟩,⟨Z363,Z1202,(R u34 Z2134 34),Z3560⟩,⟨Z616,(R u27 Z1403 27),Z2329,Z3793⟩,⟨Z779,Z1754,(R (R Z2778 u50 50) u62 62),Z3935⟩⟩,⟨⟨(R u65 Z227 65),(R Z1070 u81 81),(R (R Z2008 u111 111) u119 119),(R u63 Z3236 63)⟩,⟨(R u65 Z437 65),Z1226,Z2179,Z3615⟩,⟨Z645,(R (R Z1470 u30 30) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3828⟩,⟨Z817,(R Z1798 u97 97),Z2897,(R (R Z3972 u48 48) u112 112)⟩⟩,⟨⟨Z308,(R u82 Z1121 82),Z2056,Z3335⟩,⟨Z512,Z1267,Z2223,Z3683⟩,⟨Z666,(R u126 (R u94 Z1542 94) 126),Z2652,Z3860⟩,⟨(R u27 Z934 27),Z1852,(R u123 Z2940 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4115 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z998 82),(R Z1904 u97 97),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z340,Z1184,Z2103,Z3500⟩,⟨(R Z562 u91 91),(R (R u27 Z1363 27) u59 59),(R Z2299 u61 61),Z3756⟩,⟨Z750,(R u94 Z1643 94),(R (R Z2724 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,Z1039,Z1955,(R u123 Z3100 123)⟩,⟨Z388,Z1211,(R u98 Z2152 98),Z3577⟩,⟨Z621,Z1433,(R u126 Z2365 126),Z3800⟩,⟨Z785,(R Z1768 u33 33),(R u126 Z2787 126),Z3949⟩⟩,⟨⟨(R u65 Z237 65),(R Z1075 u81 81),Z2014,(R u63 Z3271 63)⟩,⟨(R u65 Z446 65),Z1230,Z2188,Z3620⟩,⟨Z650,(R u94 Z1481 94),Z2594,Z3833⟩,⟨(R Z827 u112 112),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z3978⟩⟩,⟨⟨Z315,Z1135,Z2064,Z3385⟩,⟨Z519,(R (R Z1283 u81 81) u91 91),(R Z2245 u48 48),Z3716⟩,⟨Z671,(R u63 (R u27 Z1560 27) 63),Z2664,Z3875⟩,⟨(R Z940 u17 17),Z1867,(R u123 Z2952 123),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R u34 Z1911 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z344,Z1188,(R Z2114 u97 97),Z3536⟩,⟨Z574,Z1394,Z2309,Z3773⟩,⟨Z761,(R u34 Z1719 34),Z2745,Z3919⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4160,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,(R Z1982 u55 55),Z3111⟩,⟨Z402,Z1215,(R u98 Z2160 98),Z3589⟩,⟨Z628,Z1439,(R u63 Z2396 63),Z3806⟩,⟨Z794,Z1781,Z2795,Z3956⟩⟩,⟨⟨Z249,(R u18 Z1089 18),Z2027,Z3319⟩,⟨(R u65 Z452 65),(R u27 Z1239 27),(R Z2195 u59 59),Z3637⟩,⟨Z654,(R u126 (R u94 Z1533 94) 126),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R Z2911 u128 128),Z4032⟩⟩,⟨⟨Z319,(R Z1154 u55 55),Z2074,Z3460⟩,⟨(R u27 Z528 27),(R u18 Z1297 18),Z2257,Z3722⟩,⟨Z715,(R u63 Z1569 63),Z2679,Z3883⟩,⟨Z962,Z1880,Z2968,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
