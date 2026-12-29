import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2535828 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128653330300956) (lf 548871) (lf 548871)) (lf 58827026571307) (lf 8781650092566125297862) (lf 1085498367919587536)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 14832836821) (lf 1958111)) (node (node (lf 7969822190145161576584) (lf 131955220676686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643826842) (lf 139103322218715) (lf 3522881)) (node (lf 53330676293657) (lf 13893165191) (lf 66528037642281) (lf 3309941))) (node (node (node (lf 11208417415) (lf 15033171998) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 3825655831) (lf 66526963769431) (lf 3211543)) (node (node (lf 120409073868947) (lf 133055537627226) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 9298167940976811278492) (lf 3408207)) (node (lf 319523) (lf 14027399305) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 352267) (lf 1597603) (lf 352267) (lf 352267)) (lf 35737416622125) (lf 123709085524113) (lf 1684412238985347126)) (node (node (lf 47830433718291) (lf 119859653066816) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 1794139) (lf 3326245)) (node (node (lf 103914386186381) (lf 136355548954736) (lf 103914386186381) (lf 103914386186381)) (lf 106115490054320) (lf 123710025212065) (lf 3318163)) (node (lf 100617059377319) (lf 120410416439435) (lf 62129722712141) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 16912449571) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607919) (lf 133605361344659) (lf 136904768684216)) (node (node (lf 100065759912070) (lf 1597541) (lf 100065759912070) (lf 100065759912070)) (lf 136901614182553) (lf 999920078253801626) (lf 3408183)) (node (lf 18144022470673) (lf 630857) (lf 860261) (lf 3391851)) (node (lf 7046832169) (lf 14832738507) (lf 1958123) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 1071978771065200838) (lf 1990771)) (node (node (lf 936836693155217544) (lf 13087719478) (lf 936836693155217544) (lf 936836693155217544)) (lf 1089971177395601554) (lf 14832803989) (lf 3195139)) (node (node (lf 50029859676187) (lf 14630469718) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 139103053766861) (lf 3260741)) (node (lf 123705863938201) (lf 5973286983) (lf 16175145161) (lf 3277175))) (node (node (node (lf 40134926082057) (lf 16241279006) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 132505178595533) (lf 139104664576213)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 53332287332377) (lf 3391773)) (node (node (lf 981886983818403986) (lf 131956428636256) (lf 981886983818403986) (lf 981886983818403986)) (lf 138551351550138) (lf 14967070927) (lf 3293521)) (node (lf 1368227) (lf 1663051) (lf 131407546245291) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 14630469667) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 8855378520966094717072) (lf 8121131065)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023593) (lf 1558296054712582170) (lf 3326247)) (node (node (lf 121508719730837) (lf 138555109113976) (lf 121508719730837) (lf 121508719730837)) (lf 1597507) (lf 123709890961569) (lf 3490145)) (node (lf 11342766215) (lf 8634004080183119200394) (lf 110016824881924623227781164) (lf 95667712540696))) (node (node (node (lf 2080514059) (lf 105564793733166) (lf 2080514059) (lf 2080514059)) (lf 132503030800529) (lf 1744981) (lf 1711436585663037500)) (node (node (lf 84628054252200188107194376) (lf 16107724912) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 53332555817045) (lf 3391803)) (node (lf 35736342749209) (lf 1679555) (lf 15638225095) (lf 3539307)) (node (lf 12416524455) (lf 14027432077) (lf 1958063) (lf 10469228572)))) (node (node (node (node (lf 1597579) (lf 12214255646) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 62127843434573) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 5973401623) (lf 3350935)) (node (node (lf 32437673615371) (lf 16107044950) (lf 32437673615371) (lf 32437673615371)) (lf 68723570860085) (lf 123709890928797) (lf 3293511)) (node (lf 106113677861009) (lf 5436416009) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 11678277678) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 114912858284177) (lf 138554908754132)) (node (node (lf 14161436819) (lf 131953878499386) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 136904298930389) (lf 3440927)) (node (node (lf 51131384569883) (lf 16107044965) (lf 51131384569883) (lf 51131384569883)) (lf 35738222010417) (lf 53332555735073) (lf 3473751)) (node (lf 368681) (lf 99740291179273090748661770) (lf 129207851638955) (lf 13087408144))) (node (node (node (lf 11476885643) (lf 1335397) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 47834460741651) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 13825065027) (lf 30238650327047) (lf 30238650327047)) (lf 106115288719513) (lf 121510733439179) (lf 3408175)) (node (lf 8117414157133615939732) (lf 811075) (lf 1013431976714698912) (lf 3195235)) (node (lf 12282290311) (lf 6241755211) (lf 139104396091597) (lf 10201096216))) (node (node (node (lf 5301985297) (lf 11677646894) (lf 5301985297) (lf 5301985297)) (lf 1080969475564880016) (lf 7852466261) (lf 139104664527037)) (node (node (lf 119307817394325) (lf 16644595832) (lf 119307817394325) (lf 119307817394325)) (lf 1414163272302936090) (lf 68725718605909) (lf 3277117)) (node (lf 53330676293663) (lf 1745101) (lf 16040878247) (lf 3285391)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 102265050841116)))) (node (node (node (node (lf 188423) (lf 1597470) (lf 188423) (lf 188423)) (lf 837765199679471754) (lf 53331750412305) (lf 134156727894194)) (node (node (lf 3422773267) (lf 133053121708086) (lf 3422773267) (lf 3422773267)) (lf 7852171285) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 139103053717661) (lf 3244363)) (node (lf 864779649611399312) (lf 15638012103) (lf 1117024664621220008) (lf 3473789))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 130853696299178) (lf 132506252353741) (lf 991287)) (node (node (lf 116558434312338) (lf 12885450816) (lf 116558434312338) (lf 116558434312338)) (lf 35737953558581) (lf 123709622395033) (lf 3178789)) (node (node (lf 88521223397525) (lf 131957099724906) (lf 88521223397525) (lf 88521223397525)) (lf 1441187618644951072) (lf 1585320401054597152) (lf 3391835)) (node (lf 1376418) (lf 129207314784459) (lf 1062978719843958954) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 16241279011) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 63228026183699) (lf 136905574121688)) (node (node (lf 100615582834835) (lf 14630469699) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 120410684874907) (lf 3162419)) (node (lf 2080595991) (lf 1859779) (lf 13060808269526108487714) (lf 3211625)) (node (lf 3825541159) (lf 7315628109) (lf 16175194347) (lf 119856968712216))) (node (node (node (lf 3154370567) (lf 128654538260526) (lf 3154370567) (lf 3154370567)) (lf 32439284424723) (lf 14564368595) (lf 139104597409980)) (node (node (lf 6789122479188201341064) (lf 119860592590926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 68725987057741) (lf 3408193)) (node (lf 53328528777233) (lf 47834057990151) (lf 130857454583974) (lf 3482023)) (node (lf 15637749897) (lf 1504246261309063238) (lf 132507192107217) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 999913480378728646) (lf 1085498367919587504)) (node (node (lf 114908697043081) (lf 102266795671606) (lf 114908697043081) (lf 114908697043081)) (lf 133602945163411) (lf 16443449557) (lf 1949918)) (node (node (lf 7969822190145161560200) (lf 133054732320846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643761306) (lf 123709890977949) (lf 3178821)) (node (lf 53330676293649) (lf 927851487757353094) (lf 62129453998121) (lf 3342709))) (node (node (node (lf 13355901063) (lf 827422) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 101553310987325458780586000) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (lf 3691405351) (lf 53332287348761) (lf 3375385)) (node (node (lf 120409073868939) (lf 136354072559706) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3457359)) (node (lf 352291) (lf 15638143177) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 614411) (lf 13825761358) (lf 614411) (lf 614411)) (lf 62125695688749) (lf 132505178546321) (lf 2039929)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 35737953542169) (lf 50033349713947) (lf 3162407)) (node (node (lf 121506572230797) (lf 138554572243056) (lf 121506572230797) (lf 121506572230797)) (lf 106115490054304) (lf 123710025179345) (lf 3375457)) (node (lf 11745435815) (lf 129206509461643) (lf 62129722712109) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 981901281160872082) (lf 2072701)) (node (node (lf 100065692762246) (lf 15704342595) (lf 100065692762246) (lf 100065692762246)) (lf 864792845495894168) (lf 990912328639266970) (lf 3424567)) (node (lf 35736342749213) (lf 696393) (lf 893029) (lf 3441003)) (node (lf 7046897705) (lf 15906480331) (lf 16040943823) (lf 133051108442136)))) (node (node (node (node (lf 1597575) (lf 286750) (lf 1597575) (lf 1597575)) (lf 90067113590792198824411146) (lf 1071978770998051014) (lf 7852679267)) (node (node (lf 936845489248239752) (lf 113261912113206) (lf 936845489248239752) (lf 936845489248239752)) (lf 1089973376418857106) (lf 16443416725) (lf 3260675)) (node (node (lf 50031738724379) (lf 15033172054) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026797) (lf 121510733389981) (lf 3293509)) (node (lf 106113677893777) (lf 7047028807) (lf 16175145129) (lf 3342711))) (node (node (node (lf 84122371432583) (lf 16643981342) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 114912858316945) (lf 139104933028053)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 66526963769417) (lf 3490077)) (node (node (lf 981886983818403978) (lf 133055940280416) (lf 981886983818403978) (lf 981886983818403978)) (lf 138551150198940) (lf 123160269373646) (lf 3162451)) (node (lf 1400995) (lf 58829979639883) (lf 130307900334251) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (lf 62126769446959) (lf 8855446076609772716176) (lf 8121032793)) (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 1558295504352788506) (lf 3162411)) (node (lf 121508719730829) (lf 581699) (lf 123709622460577) (lf 3514795)) (node (lf 100617059360903) (lf 8634058123378647646346) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 2080514055) (lf 11677491246) (lf 2080514055) (lf 2080514055)) (lf 132504104607889) (lf 5973385299) (lf 1711436585662906428)) (node (node (lf 119307280507029) (lf 16241279043) (lf 119307280507029) (lf 119307280507029)) (lf 33539064422427) (lf 53332555817037) (lf 3473723)) (node (lf 53328528793625) (lf 1745091) (lf 15638225063) (lf 3244397)) (node (lf 11342766217) (lf 15906611405) (lf 16040714415) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 12482723870) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 1204243) (lf 12214640694) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 5839151175) (lf 3449251)) (node (node (lf 50029859659787) (lf 16241279062) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860077) (lf 139103322218701) (lf 3342663)) (node (lf 123705863905425) (lf 7047159881) (lf 136905372803241) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417126) (lf 132506252353743) (lf 138555110105300)) (node (node (lf 15944596496403) (lf 133053390143546) (lf 15944596496403) (lf 15944596496403)) (lf 101167352037526) (lf 123709622493337) (lf 3473695)) (node (node (lf 85835946946058649289785356) (lf 16241279077) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1441187618913452080) (lf 1585320401323098192) (lf 3539287)) (node (lf 434217) (lf 99740291233316286277107722) (lf 1071986469458690250) (lf 113259361976336))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 35737416572945) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 47830836371463) (lf 13826023502) (lf 47830836371463) (lf 47830836371463)) (lf 136902151184567) (lf 121510733439131) (lf 3457327)) (node (lf 8117414157133615939724) (lf 1630403) (lf 1013431976446263456) (lf 3309923)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 131957302051020) (lf 13087473688))) (node (node (node (lf 3154370571) (lf 119858445107246) (lf 3154370571) (lf 3154370571)) (lf 1080969475564830864) (lf 7852499029) (lf 139104664395965)) (node (node (lf 119309428007061) (lf 16912449603) (lf 119309428007061) (lf 119309428007061)) (lf 1414162721943142426) (lf 68725718605901) (lf 3309885)) (node (lf 35736342732825) (lf 116561924391106) (lf 130857454813382) (lf 3375473)) (node (lf 15637815465) (lf 1695823) (lf 1657386792527921200) (lf 105563585773596)))) (node (node (node (node (lf 319495) (lf 13825064990) (lf 319495) (lf 319495)) (lf 1053937981793255562) (lf 62127843434513) (lf 134156727763122)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 1777753) (lf 3383707)) (node (node (lf 102814874558603) (lf 14630559834) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311901) (lf 139103053652125) (lf 3293515)) (node (lf 1008894837687255184) (lf 13490512009) (lf 1925227) (lf 3506557))) (node (node (node (lf 900812294652559497) (lf 12885426211) (lf 900812294652559497) (lf 900812294652559497)) (lf 130853696299174) (lf 123709085556881) (lf 942167)) (node (node (lf 116558702747794) (lf 13087801408) (lf 116558702747794) (lf 116558702747794)) (lf 35737953558569) (lf 136904298930329) (lf 3195173)) (node (node (lf 103914654638235) (lf 133056611369066) (lf 103914654638235) (lf 103914654638235)) (lf 106115557171377) (lf 12986944727638820388896) (lf 3473755)) (node (lf 1368103) (lf 120410282221707) (lf 1071985919098699946) (lf 131951059927056))) (node (node (node (lf 9887797121270329483274) (lf 16241680498) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 100615582834823) (lf 14631329882) (lf 100615582834823) (lf 100615582834823)) (lf 106115288604825) (lf 999920078253867210) (lf 3309875)) (node (lf 1288047087694594070) (lf 598083) (lf 16309379299) (lf 3309929)) (node (lf 7046766631) (lf 6241755149) (lf 1974511) (lf 123155503644696))) (node (node (node (lf 5301854215) (lf 131953073193006) (lf 5301854215) (lf 5301854215)) (lf 63225878470707) (lf 14832804051) (lf 139104597278908)) (node (node (lf 7969714099905612644488) (lf 123159127523406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816351084699) (lf 68725987057693) (lf 3440961)) (node (lf 53330676293661) (lf 12027628456416746422278) (lf 130857051930790) (lf 3506545)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 132507057856721) (lf 10469687324))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 1071971074416656582) (lf 1085498367919390896)) (node (node (lf 114910844559501) (lf 105565330604086) (lf 114910844559501) (lf 114910844559501)) (lf 133603213598867) (lf 14564368533) (lf 3162371)) (node (node (lf 1269787) (lf 136353267253326) (lf 1269787) (lf 1269787)) (lf 102816283967642) (lf 139103053766869) (lf 3195205)) (node (lf 88521223381137) (lf 1646665) (lf 13282196222757233557544) (lf 3211639))) (node (node (node (lf 13356032135) (lf 15704342558) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 101553901283135817486237712) (lf 139104933028083)) (node (node (lf 14161191059) (lf 113262180548666) (lf 14161191059) (lf 14161191059)) (lf 3691405335) (lf 66526426882073) (lf 3424537)) (node (node (lf 837755303000948874) (lf 138553095848026) (lf 837755303000948874) (lf 837755303000948874)) (lf 139101174472861) (lf 15101321435) (lf 3490127)) (node (lf 417827) (lf 15638012041) (lf 1630361895557480490) (lf 9663922192))) (node (node (node (lf 2885902347) (lf 704547) (lf 2885902347) (lf 2885902347)) (lf 35737416622121) (lf 132506252353681) (lf 8121131113)) (node (node (lf 30238650343447) (lf 12885729344) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023605) (lf 1558296054712647754) (lf 3211559)) (node (node (lf 121508719763613) (lf 136355683172466) (lf 121508719763613) (lf 121508719763613)) (lf 106115489988768) (lf 123710025179297) (lf 3408225)) (node (lf 100616656707719) (lf 129207314768011) (lf 68727060930637) (lf 10200793112))) (node (node (node (lf 112159850864778) (lf 100067235512366) (lf 112159850864778) (lf 112159850864778)) (lf 106114751733905) (lf 1089987672217763986) (lf 68726792364093)) (node (node (lf 1253401) (lf 15705071722) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 999919527894007962) (lf 3211577)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 958565) (lf 3457387)) (node (lf 7046766601) (lf 14832771277) (lf 16040943791) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 1335326) (lf 1204363) (lf 1204363)) (lf 90068884478223274941366282) (lf 1712209) (lf 7852679219)) (node (node (lf 936845490254913676) (lf 12214517814) (lf 936845490254913676) (lf 936845490254913676)) (lf 3825639475) (lf 5973401683) (lf 3293443)) (node (node (lf 32437673615379) (lf 827478) (lf 32437673615379) (lf 32437673615379)) (lf 35738222026781) (lf 139103053766813) (lf 3342661)) (node (lf 123705863938193) (lf 5973352521) (lf 16712016073) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 16912449566) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 123709085573321) (lf 138555110105330)) (node (node (lf 12013756563) (lf 12483076154) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 66526963769369) (lf 3359007)) (node (node (lf 981886983751221386) (lf 136354475212896) (lf 981886983751221386) (lf 981886983751221386)) (lf 138551351550108) (lf 1843297) (lf 3359063)) (node (lf 1466531) (lf 58829979607051) (lf 130307900137643) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 15033172003) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 1728595) (lf 8121032761)) (node (node (lf 30238650327059) (lf 136352327729216) (lf 30238650327059) (lf 30238650327059)) (lf 94300641405253634983526424) (lf 122610379350227) (lf 3309867)) (node (lf 6936696433977169445004) (lf 614467) (lf 1013431976714764496) (lf 3539297)) (node (lf 12282355879) (lf 1679437) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 3154370577) (lf 13087653934) (lf 3154370577) (lf 3154370577)) (lf 1080969475564880040) (lf 6241820755) (lf 1711436585126035516)) (node (node (lf 88520954929289) (lf 16241942642) (lf 88520954929289) (lf 88520954929289)) (lf 1414163272303001642) (lf 68725987057755) (lf 3506491)) (node (lf 35736342749201) (lf 1679561) (lf 16040927399) (lf 3309933)) (node (lf 15637749927) (lf 14832738445) (lf 1974385) (lf 95667980976156)))) (node (node (node (node (lf 1597587) (lf 12885426206) (lf 1597587) (lf 1597587)) (lf 129204361715851) (lf 62127843434569) (lf 133605898215603)) (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (lf 7852204085) (lf 5839151127) (lf 3482023)) (node (node (lf 50031738740763) (lf 16643981398) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 123709890863261) (lf 3162443)) (node (lf 123708011454617) (lf 14027399367) (lf 132506789159081) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 97318524510375) (lf 123709085573265) (lf 991347)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 100617260679318) (lf 136903762026649) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 16643981413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1441187618913452064) (lf 1585320401323098144) (lf 3293529)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 1071986469458690218) (lf 9664380944))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 62126769446953) (lf 63228026216531) (lf 136905641107641)) (node (node (lf 47832447049751) (lf 704579) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 122610245066955) (lf 3506479)) (node (lf 8117414155484147122316) (lf 1663171) (lf 1013430876934635680) (lf 3342691)) (node (lf 1384489) (lf 7315529805) (lf 138554371817676) (lf 113259898847256))) (node (node (node (lf 5301854219) (lf 123156980039726) (lf 5301854219) (lf 5301854219)) (lf 1466419) (lf 6241820693) (lf 139104127525053)) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (lf 103916399648939) (lf 68725718605853) (lf 3350935)) (node (lf 53328528777241) (lf 1630279) (lf 130857454813350) (lf 3408241)) (node (lf 12416524425) (lf 44535523139655) (lf 1657386792527724592) (lf 10469531676)))) (node (node (node (node (lf 581639) (lf 704542) (lf 581639) (lf 581639)) (lf 1053944578863022218) (lf 62128917192781) (lf 133605831098546)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (lf 3825655859) (lf 53332287348821) (lf 3178765)) (node (node (lf 120407060603019) (lf 128657491050586) (lf 120407060603019) (lf 120407060603019)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3342667)) (node (lf 1008911880453062808) (lf 14564335817) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 106507) (lf 12886237248) (lf 106507) (lf 106507)) (lf 130853629149350) (lf 132505178579089) (lf 942135)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 136903761928345) (lf 3260709)) (node (node (lf 121506840682651) (lf 136355146301546) (lf 121506840682651) (lf 121506840682651)) (lf 106115557171361) (lf 123710025212121) (lf 3490139)) (node (lf 30239724216359) (lf 129206375243915) (lf 1941613) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 16643981347) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849705) (lf 133605361361107) (lf 136905573990584)) (node (node (lf 83573018345606) (lf 15033172035) (lf 83573018345606) (lf 83573018345606)) (lf 136902151184553) (lf 8191345281055680184474) (lf 3326259)) (node (lf 1318945) (lf 630851) (lf 1089999767919411362) (lf 3342697)) (node (lf 3825606697) (lf 7315496973) (lf 16175194319) (lf 10201374744))) (node (node (node (lf 5301985287) (lf 133052584837166) (lf 5301985287) (lf 5301985287)) (lf 92487031301390908245950482) (lf 16443416787) (lf 139104060407996)) (node (node (lf 7969822190145161576596) (lf 13825253454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846779546229620890) (lf 123709890978005) (lf 3473729)) (node (lf 35736342700049) (lf 13893181639) (lf 1908841) (lf 3539313)) (node (lf 1400875) (lf 122609573945547) (lf 132507057660081) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 1071978771065200842) (lf 1085498367650955440)) (node (node (lf 792721505079361672) (lf 12214362166) (lf 792721505079361672) (lf 792721505079361672)) (lf 837769598262853778) (lf 16443482325) (lf 3187075)) (node (node (lf 32437673631771) (lf 138552290541646) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 121510733455517) (lf 3227973)) (node (lf 106113677893785) (lf 5436416071) (lf 16712081641) (lf 3252619))) (node (node (node (lf 891803995751907463) (lf 16107044894) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288702989) (lf 123709085573325) (lf 136905641320661)) (node (node (lf 10403111059) (lf 12482953274) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3375389)) (node (node (lf 981870491076804746) (lf 128657893703776) (lf 981870491076804746) (lf 981870491076804746)) (lf 105565801365660) (lf 15101321423) (lf 3211601)) (node (lf 811043) (lf 8560262142083443769480) (lf 131407546245323) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 1335382) (lf 5033385995) (lf 5033385995)) (lf 62125695688745) (lf 8855446076609906966728) (lf 8121131097)) (node (node (lf 47830836387863) (lf 128655746220096) (lf 47830836387863) (lf 47830836387863)) (lf 35737953443865) (lf 1558296054712647706) (lf 3309863)) (node (node (lf 121506572181645) (lf 138554706460786) (lf 121506572181645) (lf 121506572181645)) (lf 106115221553312) (lf 123710025113761) (lf 3473761)) (node (lf 12282306727) (lf 8043708269824413548682) (lf 110016824868412175078228012) (lf 10939990040))) (node (node (node (lf 112160656171146) (lf 102266258800686) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607913) (lf 1089990970752647314) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210760) (lf 16107044931) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116998273120665752) (lf 1810525) (lf 3359035)) (node (lf 18144022437905) (lf 1646787) (lf 16040927459) (lf 3506539)) (node (lf 11879653543) (lf 15906513101) (lf 1958095) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 11677319198) (lf 1335435) (lf 1335435)) (lf 90068884532266470469812234) (lf 53331750412365) (lf 134706483716307)) (node (node (lf 936845490254913672) (lf 119858981978166) (lf 936845490254913672) (lf 936845490254913672)) (lf 7852171315) (lf 5973401671) (lf 3326211)) (node (node (lf 50029859659795) (lf 15704342614) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311931) (lf 139103322218709) (lf 3211591)) (node (lf 123708011454621) (lf 7047094345) (lf 16712016041) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 11677319203) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 132505178595529) (lf 136355885498580)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3408159)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 53332555800657) (lf 3424599)) (node (lf 1859747) (lf 99739700883462732043010058) (lf 131407411962027) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (lf 35737416605713) (lf 50033618231379) (lf 8120901689)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 106115288719529) (lf 122610379350171) (lf 3359023)) (node (lf 8117288054694580748428) (lf 680003) (lf 1013431976714764448) (lf 3162467)) (node (lf 11745419399) (lf 5436448843) (lf 139104127639757) (lf 105563317338136))) (node (node (node (lf 5301854225) (lf 113261375242286) (lf 5301854225) (lf 5301854225)) (lf 1080961229026295952) (lf 7852433491) (lf 139104664527069)) (node (node (lf 119307817394327) (lf 16643981379) (lf 119307817394327) (lf 119307817394327)) (lf 1414163272303001626) (lf 53332555816989) (lf 3522875)) (node (lf 53328528793617) (lf 1745097) (lf 15637995687) (lf 3342701)) (node (lf 12416589993) (lf 15906480269) (lf 62129722499121) (lf 100066027552796)))) (node (node (node (node (lf 873787397950750854) (lf 548894) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167022219) (lf 62128917192783) (lf 134156727894226)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 5839052823) (lf 3514795)) (node (node (lf 102814874558611) (lf 16912449622) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 139103322218653) (lf 3195211)) (node (lf 123708011454609) (lf 14564270279) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 12482723875) (lf 110512261243017) (lf 110512261243017)) (lf 1071953480082866342) (lf 132505178595473) (lf 991319)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 136904298930377) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 16912449637) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3359067)) (node (lf 1384611) (lf 129206509478091) (lf 1071986469458493610) (lf 119856431841296))) (node (node (node (lf 909820593553113227) (lf 16107462768) (lf 909820593553113227) (lf 909820593553113227)) (lf 62126769446929) (lf 50033618214931) (lf 136904835801273)) (node (node (lf 84023517546404981246148614) (lf 1597526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614297257) (lf 122610245066907) (lf 3522863)) (node (lf 8117414157133615890572) (lf 1728707) (lf 1859683) (lf 3178857)) (node (lf 3288670247) (lf 5436448781) (lf 138554573168844) (lf 10201251864))) (node (node (node (lf 5301985291) (lf 11677769774) (lf 5301985291) (lf 5301985291)) (lf 32439284441139) (lf 7852433429) (lf 139104597410012)) (node (node (lf 119309428072601) (lf 13825130574) (lf 119309428072601) (lf 119309428072601)) (lf 103916399648923) (lf 68725987057749) (lf 3375425)) (node (lf 35736342732817) (lf 47834058006599) (lf 127558517047462) (lf 3457393)) (node (lf 15637881001) (lf 5436465227) (lf 1657386792259289136) (lf 13087506460)))) (node (node (node (node (lf 11208302727) (lf 14630469662) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 62128917192777) (lf 2007157)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 3825655847) (lf 53332287348809) (lf 3293453)) (node (node (lf 120409073885339) (lf 131956025983066) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 9298167940976811344028) (lf 3359055)) (node (lf 1008911880453062800) (lf 15638077641) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 221195) (lf 1335363) (lf 221195) (lf 221195)) (lf 1450033) (lf 132506252353737) (lf 712759)) (node (node (lf 17044108140563) (lf 12885606464) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023607) (lf 1008925627771322520) (lf 3309861)) (node (node (lf 86322065875085) (lf 133057014022256) (lf 86322065875085) (lf 86322065875085)) (lf 869298094524989600) (lf 123710025212113) (lf 3539291)) (node (lf 10846928731713944436742) (lf 129207314800843) (lf 68727060930667) (lf 136349106503696))) (node (node (node (lf 112709673787531) (lf 16644333688) (lf 112709673787531) (lf 112709673787531)) (lf 106114751783057) (lf 133604958691475) (lf 1121530463204868280)) (node (node (lf 100065759912082) (lf 15033983072) (lf 100065759912082) (lf 100065759912082)) (lf 136902151184537) (lf 999920078253867162) (lf 3359031)) (node (lf 18144022470681) (lf 696387) (lf 827491) (lf 3359083)) (node (lf 3288670217) (lf 14027432139) (lf 16175194287) (lf 128653061865496))) (node (node (node (lf 5301985311) (lf 136351119769646) (lf 5301985311) (lf 5301985311)) (lf 102816619585683) (lf 14295916693) (lf 1139544861982818492)) (node (node (lf 7969822186296669536392) (lf 128656685744206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643826858) (lf 123709890977997) (lf 3506497)) (node (lf 53328528744465) (lf 113812943986823) (lf 66528037642313) (lf 3277173)) (node (lf 32438747504683) (lf 122609573945543) (lf 132506789224625) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a24a5c5630b8d 0x1eba4a6c24d04ae 0x253e4a687a90496 0xdca4a8c41707f1) (w 0xe542034953873a 0x1e7c35649558816 0x56c4abc6f70d5b 0x256e3cf86f692b3)) (q (w 0x5c44aec11502b5 0x257e491882b116a 0xc02380c6990e01 0x4544554961820a) (w 0x25962ad857292c7 0x14e24b3c79f0d9d 0x1ab43a1496982e2 0x1b9e3cf86e692d7))) (q (q (w 0x1d0435f496d8e86 0x25be1b281b50e16 0x25c615a81e90561 0x102a367c95b0d9d) (w 0xd642d945b18b62 0xadc158497386aa 0x25de0f6859892eb 0x10224bcc3df12a5)) (q (w 0x1e7c3b9497b87be 0x10ac218837292fb 0x1ade34c86b692ff 0x171c38387870ed5) (w 0x84c11e45c786ca 0x26060fe83028ed7 0x260e06d81cb0565 0xac24c2c24b0671)))) (q (q (q (w 0x2f4158498781b2 0x21fc31b88709313 0x18dc31f889a9317 0x245431c888c931b) (w 0x5b43dc498f931a 0xa1400b499182e2 0x1e3c36c4993835a 0x1b660da827d0d72)) (q (w 0x19a24cac30f0665 0x17ca310c6210622 0x25824cbc2470b02 0x1b9c37b4999860e) (w 0xc3c19a82ed1337 0x172c300499d82e2 0x154423c8978933f 0x149427084df0a9e))) (q (q (w 0x268e0e685749343 0x1d124d2c6250c35 0x154a4d3c7950f2e 0x211c00b49a98976) (w 0x1d2c3a449ab91ae 0x14dc4d7c6ff135b 0x1c8e3bc87229363 0x154a4d9c267068d)) (q (w 0x1d2c39249b5887e 0x1a4e34986e28e4b 0x1be2371c96b0a6d 0x5a4dbc7950f2e) (w 0x1cda4dcc119023a 0x26f63a189bb8f3e 0x1ba24dfc6970dd9 0x270635786e98f2e))))) (q (q (q (q (w 0x22a24dfc9bf0e79 0x26e645188391372 0x212e46d884b002d 0x26e408f81170236) (w 0x270e4dd87929373 0x271643188f5002d 0x20f645d883d002d 0x213e42788df002d)) (q (w 0x20e64518839002d 0xdca4e3c32b0685 0xcda4e4c5130a1e 0x1a5436949cb935e) (w 0x4ac00681288da7 0x4ae21383728253 0x273600880150249 0x273e1aa835709b5))) (q (q (w 0xbba36fc79f0dbd 0x1e3439749d184ea 0x1cb63cf872c8e5f 0x274e48b86371291) (w 0x22124eac0a701c5 0x276645f89d78c7e 0x276e408863f1039 0x20d64448835002d)) (q (w 0x245236bc6990dad 0x277645f888d057e 0xdca4efc63f1139 0x1cb43a149e18a12) (w 0x1e563cb879493c7 0x6e234bc6970d69 0x1e4435d46b583da 0x24b24f2c1b50dca)))) (q (q (q (w 0x6e24f3c90b0c6e 0x1c0c1b24847908e 0x218e43181b893d3 0x27ae45386371169) (w 0x27b640e86371055 0x20aa4f7c4bb131d 0x27ce40889f18c72 0x1a460da86910d81)) (q (w 0x1972360c2110479 0x27de25d89f58c4a 0x1ad60d486b50cc1 0x27e6180805105fd) (w 0x27ee43a8211109d 0x27f645f863b1195 0x1862370c6e90dc1 0x156c2da49ff8c4a))) (q (q (w 0x280e29386829403 0x1c7a502c1cd0475 0x1e5c39c4a078f3e 0x282e31286589413) (w 0x6e2506c5871221 0x1542507c66103e6 0xaba508c40707c2 0x12ec50781a9035a)) (q (w 0x283e1688195068e 0x27c24481490175 0x284e1e084da8293 0x28560e685e90af1) (w 0x15450bc1cd0479 0x202250cc5eb080e 0x22ca50dc30f061a 0x220250ec805061a)))))) (q (q (q (q (q (w 0x15ea50fc7ed0636 0xb32510c35306b2 0x288e49a89e593ca 0x2896418886d002d) (w 0x210e4698843002d 0x2462513c50b029d 0x8e2514c7ff0212 0x96411d4a2b8422)) (q (w 0x9fc1584a2d8382 0xe8c3034a2f81b2 0x1a543bb4a31873a 0x21c4250887e9467) (w 0x24bc27a8918946b 0x16241d34a378ffe 0xdc422543a7885e 0x1e7c3af4a3986de))) (q (q (w 0xc5410282f08f3f 0x28f611f823a9477 0x1d7a51fc04d010d 0x29062d085f312fa) (w 0x181c30183e70ba9 0x1d7a522c1f71487 0xcd23afc33512b6 0x1e7c3c94a47936e)) (q (w 0x292e37b83349493 0xcd4526c99b05dd 0x29463c78684949f 0x294e0da80030d72) (w 0xa100c201040e 0x1dd2103c6870d0a 0x8c20446858f2a 0x295630f86688d0f)))) (q (q (q (w 0x1f9200fc01f0475 0xbc252bc2bd057e 0xcac1a04a599336 0x22d4102887e94b7) (w 0x297e217837294bb 0x19b234cc6990ddd 0x1b9c3c946ef8b7a 0x14402985ba94c3)) (q (w 0x29961df840a94c7 0x1bf238fc97d0e3d 0x278234ac7770d2a 0x120c31745058a0a) (w 0x25f626983028eef 0x20844f0c06d0f71 0x29a63bc876494cf 0x79c11c4a6b8dd6))) (q (q (w 0x29be10285a294db 0x11923b0c7970ec1 0x17f42e94a7188fa 0x29d612d823a94e7) (w 0x19f253bc5bd0c01 0xd5c2724a79890e 0x1e3c3954a7b86aa 0x1e3c38a472b8e06)) (q (w 0x1c561b283af0e06 0x19ea53ec4330a99 0xe640fd4a7f8c56 0x9243dd439b8736) (w 0x8bc1258a8190f6 0x2a064a78a809507 0x1962542c5bf0cd9 0xb044664a878afa))))) (q (q (q (q (w 0x2a261be84088583 0xdca545c5bf0be9 0xc543f94a8d89fe 0x2a462408372951f) (w 0xdca549c48306e5 0x81444f4a95896e 0x2a3627e8a8c952f 0x196254cc053080d)) (q (w 0x198254dc57d0c3e 0x2a7e0f78a9d83e6 0x4aa550c2150479 0x1f1c00b412b885a) (w 0x1e4c33647c78fa6 0x2944381469b8d36 0x294a528c3650006 0x148a551c27704f2))) (q (q (w 0x5a552c321063e 0x7bc17241b7836e 0xdca172c3450686 0x155c30c443f887e) (w 0x2aa614082b4954f 0x2aae2a983e50a9d 0xc12556c57d0cb5 0x17844874aaf8502)) (q (w 0x15441ce854e9563 0x2ad624186769567 0xd1c32d81f304dd 0x242408587fa956f) (w 0xd601a83729573 0x14d255dc3970705 0xdc42904abd9396 0x108429c451f8a3e)))) (q (q (q (w 0x2afe3a5877a8a43 0x137c560c4870c2d 0x7dc32e4ac388ba 0x1b43d54ac58cb2) (w 0x17845004ac790ca 0x56c4b585349403 0x13941f084de9593 0x2b36063815a9597)) (q (w 0x1aba567c2810c39 0x10ec2a84ad18f2e 0xe542bc4ad3832e 0x27041784ad5873e) (w 0x2b660838acd15af 0x137c26d80530791 0x2b7618d833495b7 0x15342a7818d0891))) (q (q (w 0x175256fc37106de 0x1a6c39b4ae187d6 0x99c301469b898a 0x2b962df859e95c7) (w 0x1a04573c5870c0d 0x2bae248853495d3 0x1ce2576c1870685 0x13244ae873995a2)) (q (w 0x113c5284ad1822a 0x12cc1b9445788ae 0x12c454a4aef8972 0x10fe21c843e952b) (w 0x2bc61d581090991 0x1cea570cae10c01 0x6e23b2c7650ef2 0x25ac29c47798386))))))) (q (q (q (q (q (q (w 0x2bd6083815a95e7 0x8f257bc4ed0991 0xea42034a6d94da 0x131c4de853495f3) (w 0x1a3c37a871c95f7 0x1d2257ec0030762 0xa0430c4749957e 0x2bfe03787a8957f)) (q (w 0x17c2579caf302b5 0x162c2ba4b01882e 0x14e2582c1c71607 0xc8c3f644138826) (w 0x71416a82b2960f 0x2c2e18f8aec9613 0x2bb2386c70d06c9 0x7245814b0d864a))) (q (q (w 0x15d2581c1b90bae 0x18441574b0f804a 0x2c4e2f186829623 0xcd44dbc9b70cd9) (w 0x199a58ac30f0302 0x85c4c94b17934e 0x2c6e0c985529633 0x2c763d4806f101d)) (q (w 0x2b724b5c96b02b5 0x197258fc74d0e02 0x1d242994b2185b2 0xbfc4334b238be2) (w 0x1542592c307062a 0x99c1a04b2782ba 0x2cae24d86609653 0x8c1594b2d8afa)))) (q (q (q (w 0x1982598c025165f 0x105c2fa4b3385ae 0x2cde24d8534966b 0x1a0a59cc2d90f91) (w 0x3540ad4b3b8bb2 0x1d3c3c78702967b 0xd14434470386ca 0xaba59fc15d02e2)) (q (w 0x2ac1584b41859e 0x2d162f086829687 0x163c2ba81e90cc1 0x2d260e38574968f) (w 0x21940dc8b4b8b1e 0x156c41888710c7e 0x2ce44324b4d8bc2 0xd9259cc63f0946))) (q (q (w 0x1a1433347078e0e 0x941c14b4f8be2 0x15ea5a8c5730aea 0x25dc2bd4b538702) (w 0x2d344c549778ae6 0x2d562c38658969b 0x19da5abc3c3080d 0x1d0c29b4b598c4a)) (q (w 0x7f41d485b696b7 0x2d7e08a82f296bb 0x2d861dc84ff09b5 0x1ea25b1c61f0cd5) (w 0x10ec58e4b65831a 0x196c16c84be963b 0x2da608a84c896cf 0x103420d8b650aa9))))) (q (q (q (q (w 0x1c2e385836496cb 0x185a5b5c5570c2d 0x10a42034b6d8c66 0x2dbe1b985d9076e) (w 0x4540848b0710cd 0x1cae3958364960f 0x1cf25b8c4b50cb9 0x48c272473d8e96)) (q (w 0xcd44ad873696e7 0x256e58f85348e6f 0x16d42d98055078d 0x2dd62878676963f) (w 0x272433b4b778c52 0x29f62938a7c96f3 0x14e25bdc58f0371 0x189c4c54b7d881a))) (q (q (w 0x2dea5c0c61716ff 0x161c30048319062 0x21a40cb87a896f7 0xac401082ae9707) (w 0x2e1e169865c970b 0xa2a051c0a30175 0x6a40e9428b835a 0x118e1ab846283a7)) (q (w 0xe0a2aec1af0ab9 0x6b4144438386a6 0x8660d582188513 0x86a10ec1ab0439) (w 0xd541e3421b8356 0x11961ab8464878f 0xa1a233c35708cd 0xd541e54287835a)))) (q (q (q (w 0xf261aa83c88797 0x2a024bcc35512f1 0xd5c5384a81865e 0x2aee1a98aba94e3) (w 0xeca106c1a30419 0xd341d843b3869a 0xebe1a683ae8763 0x1612107c1a3041d)) (q (w 0x159431145858ac2 0x9f60d2827c8c47 0x116a2e4c5630b91 0x68c105445b869e) (w 0x6fe0d081be8417 0x15621bdc34b06f5 0xdf41d341a7834e 0x15662f58a2a874f))) (q (q (w 0x2c22509c5291425 0x69436c4a2b81b6 0x1b6642e8a22834b 0x1de2511c51115bd) (w 0xd3457e47798356 0x8060d1820095bf 0x2c0a22bc34f08ad 0x1a340014afd8012)) (q (w 0x1a3e34780028d1b 0xa344c6890005 0x1ae40da40038d16 0x1ae635d81b48d17) (w 0x6d235dc6bd0369 0x1c141b241b58d7e 0xd9638483648d7b 0x190235fc7890c81)))))) (q (q (q (q (q (w 0x1e2c32047058f0a 0x1aa63cb86a88c83 0x1aaa352c78d0d49 0x1e3c3a746ab8e96) (w 0x1b0e3c786c28e13 0x1d42365c78f0d95 0x1e4438b474b8f22 0x1a263c886888e2f)) (q (w 0x1af235cc7910d71 0x1e1c38346bd8f22 0xe3b880028e0f 0xd9235dc7710d75) (w 0x1d0434f43658ee2 0x1c463a087108d3f 0x1ca238dc7410e35 0x1d0439a47298e82))) (q (q (w 0x1a363a0868c8e6b 0x1b22385c7410e15 0x1bd436e46c98dea 0x1a3e37a868e8dbb) (w 0x5a0d4c1a9002d 0x6ac00b41af835e 0x6b60d680168357 0x5a37ac83f002d)) (q (w 0x203400b474190a2 0x1d4642d80168e9f 0x5a3b8c857002d 0x217c00b47858fd6) (w 0x1e2642980168f0f 0x6e200bc7a7002d 0x3c0dc40098012 0x4e00981b8801f)))) (q (q (q (w 0x69a0dcc8410371 0x6ba0d3c55f06a2 0xd2437a41af86b2 0x1bd647087408abf) (w 0x1d3a3a0c3e714e5 0x23b43a8474f9032 0x1dc647487708ea3 0x1e1a3c2c7f70f09)) (q (w 0x23943c4478791e2 0x5e3d880168f13 0x118a3c5c15f15b1 0x1ba4177478d8162) (w 0x1e4615582868f1f 0x6b23cbca610cd1 0x15423d3c00f0012 0xc3419a47b189ce))) (q (q (w 0x203637c83368fd7 0x1ea441fc06f10dd 0x2146028821a9083 0x2bc429c21b0609) (w 0x1a542fa4857801a 0x1ce4566485b866e 0x217e3e4810915e2 0x238613e868d0db5)) (q (w 0x2102539c1bb0565 0x1fb4270818d076a 0x31c5668af5020a 0x101a420c15d09fe) (w 0x1e3c3574ad9876a 0x2b0623d8ac08f1f 0x2c0e30c847d0c39 0x139c28a8af10fd9))))) (q (q (q (q (w 0x21cc407852710de 0x9ac57f4b098a4a 0x19642b386829713 0x179c3414b8b9316) (w 0x1a0a5c7c86f171b 0x2e4e43d8b918bb6 0x2e2c5caca951315 0x21b41b98b7f10da)) (q (w 0x2e2e2ea860096ff 0x21b41b98b7f1701 0x2dd62e98b749703 0x286c2df84f50d35) (w 0x219c3f6888110d2 0x21ec5118b7505a6 0x21945aa865d0502 0x21bc1d5863f1316))) (q (q (w 0x2c0c5c6887110f2 0x11e423e887316fe 0xdcc5c0844d08ba 0x2b92511cb4d10da) (w 0x287c19b4a499492 0x19b44e184c896ff 0x2e0618a84f50216 0x29425cbc62716a9)) (q (w 0x262a1bcc37906ee 0x1a5419b4b99972e 0x1d945724b9b861e 0x2b043f6855715e2) (w 0x2e761d584e70a22 0x219458182a90af5 0x2b9431f83750aae 0x1dcc503879f07f2)))) (q (q (q (w 0x197432c857d0be2 0x16fc438898b0c4e 0x217a5cfc87910f6 0x1fb40ae819309ea) (w 0x106c5b285550f52 0x21ec5ce8b9f081a 0x21c4340886d06e6 0x149c43783ab101e)) (q (w 0x21e4511852510e6 0x13d4578485f969a 0xdcc5cc885e9447 0x11345b5485f90da) (w 0x2dd25b2c4cb0b3e 0x217c44086291732 0x2e545a6886d06e6 0xf84203485f90da))) (q (q (w 0x1bc18d8b8296d7 0x2bc44dd87930cda 0x139c55585bf101e 0x2e0e5c985150fda) (w 0x217c5c18b1d0a99 0x153258ecb4d10f2 0x2dae21385e716d6 0x21ba4dbc9b7066d)) (q (w 0x2c7642f8b1d16d6 0x7f443282811649 0x219c2d1863f0cda 0x26ec5c08a690f26) (w 0x2c243f68b258e76 0xeac43884e70a2a 0x2bc2584c52710de 0x2c961d584f5164a)))))))) (q (q (q (q (q (q (q (w 0x1ea421d818d0aa9 0x2c2459287ed00de 0x203c438885f0b7e 0x21e458e852710de) (w 0x161c4c54b09969a 0x10e43408ae116d7 0x16f45b586009707 0x2bfa5b5c871164a)) (q (w 0x15545b587ed031a 0x2c2443d84391706 0x1a04293886f101e 0x2d3443c885f163a) (w 0x7441594b098cc6 0x69c3478754963b 0x1ec03a80bf1707 0x1adc534815b15ca))) (q (q (w 0x2bc40af873f0e76 0x2fe1d584f50212 0x10ec5c9c18d0aa1 0x1fb457f8b958a2a) (w 0x262c25d87c9017e 0x21ec304882f10d6 0x18fc43240bf90f2 0x2e66342866895ff)) (q (w 0x2c2442f80bf101d 0x132a05fcb8f169a 0x4140a947658eca 0xb4c57f4b9d860e) (w 0x105422b4aff90e2 0x132c2fa807500f6 0x1d9c3b0873d0eea 0x4c2318616882b)))) (q (q (q (w 0x2d445a586510eeb 0x219420a8ae50aae 0xc7c43381150c7e 0x2bfc1a38343047e) (w 0xf34417887710da 0x1fb41d585450982 0x21e443d85bf164a 0x1a04293886f1316)) (q (w 0x2c245a6885f06e2 0x105605f880f10e2 0x2bfe046823f066d 0xc043d4830700c6) (w 0x1adc566810500de 0x18625cfc1690e02 0x2b942ab8b510ca2 0x21b41408b9f0ed2))) (q (q (w 0x6925cfc86f10e2 0x274147820303ba 0x132c3348337066a 0x1e5437b82ef05e2) (w 0x1abc35686e91412 0x219c08a830f12ba 0x5a431f8865173e 0x1f24063841510d2)) (q (w 0x2c943f6898b0976 0x21c4437880f0756 0x1a0429385430a8a 0x21dc43d85bf017e) (w 0x2d3443c885f0c12 0x2fe5c8809d9612 0x3c00980091449 0x2c96226861a882b))))) (q (q (q (q (w 0x2e245744b9f84ea 0x10e4293886f1316 0x27405f880f10be 0xcdc5ce8acc9713) (w 0x167c3b487010d6e 0x16f41f7855702d2 0x18045a8823f0f92 0x262c2c38ae90976)) (q (w 0x2dac3f68b8910d2 0x21c4437880f0756 0x2fc29385450a7a 0x2c2404e85db0872) (w 0x2d3443c885f10da 0x159c2c78774813b 0x189419e86830cb6 0x4cc05981a4817f))) (q (q (w 0xeb4105805b05de 0x1fb40d3859f0b42 0x63438486cb0d3e 0x944161868b036a) (w 0x18fc0ee894f129a 0x1d8437b8337066a 0x1abc35686a90dd2 0x21dc0638b0702b6)) (q (w 0x21a40ae8307105e 0x12ec3e480bf101e 0xf9c43d854d0aa2 0x2d6433d85bd0ba2) (w 0x1824438898b0c4a 0x21e426083cd06e2 0x2744408513169a 0x214417f40b390be)))) (q (q (q (w 0x1e7c5b240bf8602 0x19c419a86f71376 0x2fa105c5bd060e 0x42456643ad8502) (w 0x167c13a8aa68acf 0x1abc374876105de 0x219c3f6815f159a 0x1a7e1838321064a)) (q (w 0x1ab43d486f715fd 0x21a40b48acd00de 0x155425d87c90d3e 0x149c43783ab10e2) (w 0xfbc2de8b4d10f2 0x19ec583830707ce 0x2d64059880f0c4a 0x220442f85131316))) (q (q (w 0x82c434469f813a 0x151432e82b7067a 0x19ec583869f02ba 0xeac4c5862516b2) (w 0x2cc293886f101e 0x21e404e88810a26 0xaba04ec85f169a 0x161c57040b38ad6)) (q (w 0x1a7e13a89748417 0x181c2de823f136d 0x28923bac5870c02 0xa0409182af03a2) (w 0x20fc2f38ad890a3 0x25362ed8600907f 0x1fb4187811f10cd 0xaba4bacadd066a)))))) (q (q (q (q (q (w 0x2adc137861303ce 0xaba4dbc2d3068e 0x198432e856d0c26 0xb4c34189b70a96) (w 0x10e426d863f10ca 0x149427f8ad307be 0x152c41f880e8a97 0x13fc2928ad30f52)) (q (w 0x5f4566880e8a97 0x6245bf456d820a 0x1f2425d8aab02ba 0x1df438086b70ada) (w 0x21ec54085bf0bea 0xf7c21c87a909c2 0x149443c840d0876 0x25ba21cc88109fe))) (q (q (w 0x19b4334820308e6 0x219c1bb830f05e2 0x21dc2f3885110de 0x1a0c082882f10d6) (w 0x25d415b82c3058e 0x1e5439786f70932 0x1abc35886ad0dd2 0x118408280c7159a)) (q (w 0x15b626d84e1089a 0x19a441fc61f0c2d 0x6345728a1f0aae 0x1abc3d487610f2a) (w 0x2b2c0828acd00de 0x22042df815d0a4a 0x25d610d8aae90a3 0x19a4384847313d1)))) (q (q (q (w 0x69c1bb830f0cda 0x1e543978ae50932 0x210435786b10ec2 0x14941e6886b10ee) (w 0x219a1bbc0c70b7e 0x113426c837712ea 0xeec1da886f10a2 0x2194407856d0752)) (q (w 0x182443d85bf0c7e 0x57444083cd10f2 0x13fc2a6849b0aa2 0x12ec3e48b910a4a) (w 0x152c43484390a9a 0x3a1bbc4ff0a4a 0x196c09284398b1e 0x49609d8321067a))) (q (q (w 0xe1c2cf83f50845 0x1ca438485f1034e 0x196c0da868b0afa 0xadc16182c704a2) (w 0x1bdc24c8335066e 0x2043b0872f1466 0x1abc35886b30d5a 0x5740638acd0332)) (q (w 0x1f240928869101e 0x1184082849b0976 0x1534183813b089a 0x21ec26d84e10aa2) (w 0x17441f183e70cf6 0xddc5ac86250b7a 0x149427f898b10e2 0x20bc43b809d10e6))))) (q (q (q (q (w 0x2d3443c86090a5a 0x2e5a04ec85f079a 0x1e5433541258962 0xcf638083348333) (w 0xdde2df83ab0d35 0xe1e43e863b10e1 0xcd21e6c739098d 0xfe21fac15b12ae)) (q (w 0x2622211c5f10e3e 0x59c56644d984ea 0x152e11f85f689ff 0x19a22b6c26f068d) (w 0x16fc2f8469b8f2a 0x1ca656284148e3f 0x4140ad48418c56 0x217e2e9867690a3))) (q (q (w 0x41427049758c56 0x1a542fb49b78752 0x13d42634aa78672 0x28405c4ab78212) (w 0x222050c15702a6 0x5ec55e4acb83e2 0x116e395845a95a7 0x1cae28c851b06e5)) (q (w 0x2b663d482690829 0xcd255ac4811569 0x16fc3334ae18302 0x2c26135834495ff) (w 0x10525b2c32510d1 0x17844b24b6b838e 0x2dfe2ad8b6c92cb 0xfc00e809b1705)))) (q (q (q (w 0xfe426484c50b3e 0x1d0c50389bb0f3e 0x219a00ec3ab0a66 0x156c2d949819302) (w 0xf225c4c5e11707 0x99420a43c987c6 0x16ca5d0c347173b 0xd1a5d1c5cd0772)) (q (w 0x10c1d94ba584d6 0x17644cf43b387f2 0x1d76348875c933f 0x2e9e33589a70a69) (w 0x2ea619a89af0a69 0x138a5d5c33d0e99 0x15d25d6c123078a 0xc025d7c57b0732))) (q (q (w 0xc025d8c61b0ce6 0xc345694bb3823e 0x2e0c1f08b1e95a7 0x1b8c0ad4b1f8ab6) (w 0xe741d1899e8dc7 0x2ede08d8302976b 0x2bc2324bb9842e 0x10fc2a84bbb89c2)) (q (w 0x215e0588856977b 0x40a5dfc5d70b65 0x5261a181010292 0x2e2a2e2c5c50be1) (w 0x2f061b685db0b12 0x2ea5e1c281055d 0x2f160808103013e 0x1e0a1e6c3cd02b5))))))) (q (q (q (q (q (q (w 0xadc19a4bc78d22 0x142c28383729793 0x16cc1f585d69797 0x2f3e30f865a979b) (w 0x1e5419a866b056e 0x14dc3a687450e02 0x1dd62c38775081a 0x19b25e8c2d30681)) (q (w 0x13ec18a8537134e 0x15cc01281d2934f 0x176c1054bd38aea 0x2f5624d865c8417) (w 0x16ca5ebc2b70cb5 0x16342b94bd98b9a 0x15cc1cb8b5097b7 0x12f425a837297bb))) (q (q (w 0x2e8616f8ba097bf 0x254a5f0c2df068d 0x18024a9c48107ca 0x2eec26d4be38b9a) (w 0x2f9616f86609777 0x137a5f3c30f0669 0xc3c19b4be98232 0x2fb6418898a97d7)) (q (w 0x19845f7c2d70829 0x1b1a5f8c86517da 0x2a6c2f84bf38d1a 0x1e543a38a330cce) (w 0x163c5994a9b8e8a 0x2fde0f7866097eb 0x14da5cdcb9b0bed 0xc3c55e4a9b9536)))) (q (q (q (w 0x2fee0ae808897f3 0x2f8a5fec0231575 0x2d341c34be3887e 0x291e523866a97ff) (w 0x1872600cb4717a5 0xe8c4b24c0388c2 0x163432c4c05872e 0x105c2df8b22980f)) (q (w 0x30242c3887a9813 0xc3c39b4c0b8afa 0x105c2df801c8e6f 0xc3c3ba401d89da) (w 0x303e1ce8bc0981b 0x21ec260852b1721 0x182443c849b003a 0x22041c3886b105e))) (q (q (w 0x761f9887517fe 0x26be19a89af0a71 0x26ec4a884930989 0x105c2998743140e) (w 0x304e5f7865a9823 0x18fc418c8651062 0x7460ac62510e2 0x108a00ec98b070e)) (q (w 0x105c2df8c11091e 0xeac2be858710f6 0xa044b0442389da 0xc3c4dd88670992) (w 0x14d45238743060e 0x1f2443484a30302 0x187c15b82d905a6 0x262c1c386590cc2))))) (q (q (q (q (w 0x18fc432842309da 0xeac4c5888110e2 0x1894394442390f2 0xcf2247c98b070e) (w 0x123c211433d860e 0x765ff8875003a 0x1d6431183630b09 0x89435d86b90efe)) (q (w 0x19b40f0829706c7 0x28cc3ca85f50cce 0x302429987470e8a 0x108e30484170b7e) (w 0x136a247c0c502b5 0x108a394c3eb07c6 0x2eca211c49b0c86 0xc3c50f88670502))) (q (q (w 0x21a40c08775060e 0x262c16c82d30f92 0x25862ed8881070e 0x287e3088b6b055d) (w 0x176c5ee89610cb6 0x21dc436842310f6 0x21941c383f3105e 0x21c44408c0b0c7e)) (q (w 0x21e424d801d10e6 0x108e4c5887517fe 0x2d6420b85bd1645 0xe8c2c3850510f6) (w 0x304c24d886d0afa 0x18fc43284230c4a 0x21cc43a898b10e2 0x69a211c387003a)))) (q (q (q (w 0x36c58e47038e06 0x26ba58eca2512c3 0x21a44338181061e 0xb6416982810f92) (w 0xe1c32d861b056e 0x2c7425f49af9316 0x137c1b6811d0232 0x1954313886d15b6)) (q (w 0x1a0450f8bdc963b 0x21b44d78655163a 0x18fc432849b07e6 0x139c27d87ed10e2) (w 0x2ffc00e88730846 0x21d420b898b070e 0x2fbc4324b1d97da 0x2c8e4c588710c7e))) (q (q (w 0xeec1b984bd01b9 0x744512811d09c2 0x2f7434082b1055e 0x2c8c32d860f0c26) (w 0x21b458e847908c2 0x21c431f886507e6 0x108c27384fb0fda 0x262c1c3801d10e6)) (q (w 0x1d9a00ecbed10ea 0x195450f4423935a 0x18fc432849b135e 0x21ec2c385db17ba) (w 0xe1c43a8871003a 0x26be43683f31316 0x103420c8ad90c0d 0x21ec2ed8587135e)))))) (q (q (q (q (q (w 0x262c43a8881003a 0x11e43078b66935f 0x176c5ee8c0f135e 0x219400e887b0b0e) (w 0x21b444088710c7e 0x2ffc4c5838707e6 0x761c3898b182a 0xc02436c3e506e5)) (q (w 0x287e43389af8502 0x21c4512c63f17e1 0x7600e898b15b3 0x29da58ec4170e3d) (w 0x1e3430c4a77881a 0xe542b94b238c2e 0x27425b8ad896cf 0x7600e898b070e))) (q (q (w 0x301a04ec7090d15 0x745c74ad98c4a 0x2e3e2e6837296d7 0x2f7a5d9c0490e29) (w 0xedc1b94bed8ba2 0x75e0eb896e97df 0xdca4b7c47d06e5 0xefc203497592ea)) (q (w 0x2ffe3a485f497e3 0x2d5a603cbcb09c1 0xedc5ec4b578bc6 0x179c2044bd98bc6) (w 0x94412a86909813 0x2d965b287ec9817 0xd8a607c28d0349 0xa5c2f885f503c2)))) (q (q (q (w 0xd8e169834283c3 0x1e0638587810c45 0x1e02548c3e11521 0x199c0f08297083a) (w 0x2d3443c85bf0cda 0x1824417886b10ee 0x1d1c519888110f6 0x188a608c7450f2a)) (q (w 0x11c43c04bc7978e 0x189c30b4297852e 0x19b414b866688e3 0x304e3ba8868852f) (w 0xdcc30083e3080d 0x305e3288b22982b 0xdca214c42914bd 0x297e2e58bb5156a))) (q (q (w 0x2b8a5dac1ef0c0d 0xa141824ae38b16 0x4544c085a09833 0x2c8c57d8557020a) (w 0x107c608846908de 0x199c183861f03c2 0x1e7c51987950cda 0x14d43a187470e8a)) (q (w 0x1824439882f10ee 0x786440887b0b7e 0x784237c49b1449 0x21c43218b4d10f2) (w 0x744378529101e 0x7f42d241e19316 0xa0456783050aae 0x56c43381050986))))) (q (q (q (q (w 0x1adc226849512ba 0x21943a1879f0e9a 0xc7c60944c38c7e 0x219c1408301060e) (w 0x2adc08281150fda 0x18fc43284c315f6 0x220429a87431376 0xe1c0f08b4d10f2)) (q (w 0x21c4407852910e6 0x2dac340801d10de 0x262c438846f10ea 0x1ea45ce8b3e83c3) (w 0x11be0b8886902de 0x1ea44348ba11315 0x5ac0b781710f92 0x203c43a81e102ba))) (q (q (w 0x2c8c23c884083c3 0x262c312855b0c2e 0x744378529070e 0x287a3d4cb6b03c2) (w 0x21940828b07022a 0x14d4261863f15f6 0x189459c865c8987 0x21e4261849b146a)) (q (w 0x21cc40788710f52 0xe1c00e886f0a52 0x130e43a8b6b03c2 0x5c40b28b6508dd) (w 0x21d440781e10986 0x11be3a4853883c3 0x128429c44c38be2 0x1f261d7859e8f53)))) (q (q (q (w 0x2fa23f6c1d116a5 0xe042bc482f88c2 0xe04604484183a2 0x21de2948b8c90cf) (w 0x13b4439801d10de 0x7860f088751102 0x198243cc3c30431 0x299243dc58f05c2)) (q (w 0x2f6a440c5e70a52 0x1a0a4c0c5e706fa 0xf9c1b94a1f8a52 0x163c16b865a944b) (w 0x18fc3128830946b 0x7841c388711316 0xe1e1b885d283c3 0x1484418c7490bed))) (q (q (w 0x264c180498b8842 0x2a262938a8894cb 0x782583c9bf05e1 0x179c00e886f1406) (w 0xaba00ec01d10de 0x254c32c41e184ea 0xfac3004b398cee 0x109c54a4b3f86e6)) (q (w 0x2d9616e8660969b 0x174433b86510c01 0x2e76241863096d7 0x2ffc2904ba18cb6) (w 0x5e45d34bdb8842 0x42c2634ba789f6 0x8405581a897d3 0x30260e7823a97ff))))))))) (q (q (q (q (q (q (q (q (w 0x13bc44e83230fdd 0x13b45fc4c1189da 0x256e27d895a97f3 0x304e18d84fb1579) (w 0x6aa60dc2cb1135 0x26c45f54c1d80a2 0x156c2dd4c1f89da 0x308e0fe82389843)) (q (w 0x1a545454c2585e2 0x30a603f888a984f 0x30ae08681110d1d 0xc5c19a82950cd5) (w 0xc3c52c8bea985b 0x43c089868c985f 0x145428883728227 0x2b4a619c54d1863))) (q (q (w 0xb0c19a4ad389de 0x1bc3d54c358612 0x4c0078834986f 0x30ee08f83029873) (w 0x185a61cc0091871 0xc0a61ec48308f2 0x1bc4454c3f8646 0x310e13182389883)) (q (w 0x118a622c55b1879 0x87411e4c4788f2 0x12c45f18a949893 0x312e131823a97c7) (w 0x14d2626c1c30ae9 0xf8c1e34c4f89ce 0xd1a628c5bb0b6a 0x31561328c5385b6)))) (q (q (q (w 0x2bba62bc2850601 0x175c5c14c59972a 0x316e0e182369707 0x317618180ad05fd) (w 0xdca62fc2db1871 0x5e43f44c6186fa 0x28ec5308a8498c7 0x296419b4a3b862a)) (q (w 0x298605481ac94b3 0x1394270847b10d9 0x21b6143861c89cb 0x309e12b8c2717d5) (w 0xaca632c5df0471 0xc044534c67839a 0x8f2634c307061e 0x74a635c1ab0352))) (q (q (w 0x31b62b9857b03da 0x92448f84370f6d 0x5dc19b4c6f8496 0x10dc3dc4c71861a) (w 0x31ce12582491252 0x15e263ac2190b75 0xe542724c778746 0x14ea63cc40b080e)) (q (w 0x147229dca8b0e92 0x19ec33c8c7b87d6 0x31fe2de85b698fb 0x15f430f8b990be5) (w 0x19625ccc6610cba 0x8ca640c61f0936 0xea42d246cf8d9e 0x321633986309907))))) (q (q (q (q (w 0x31fe2fa81fd18fd 0x2dcc232847b09c1 0xbb40dd81e088cb 0x1b5c34c8b738466) (w 0x32262c38574990f 0x322e13b831105d9 0x32362a985110255 0x323e2f3837d18ed)) (q (w 0x2e3a508ca111529 0x16443004b8f9462 0x16e2649c5dd1923 0x19dc33c84d105ea) (w 0x25f633a897c992b 0x325e2dd868109c1 0x13562d384d50d05 0x25f433d82f7192d))) (q (q (w 0x1a0c266867a8b4f 0x13542d385a905ea 0x2c45918287192a 0x30f431286190c2e) (w 0x169e56287a689ab 0x185c1ab80b109aa 0x16ea26ac6250c32 0x209a2d4c5b507c6)) (q (w 0x204a4bec7bb00de 0x1fc3d24c9580de 0x1b43d94c9780e2 0x17da64bcc971036) (w 0x105c2614c998836 0x326e03f88208987 0x230c40a816f0f5d 0x206c08387f8993b)))) (q (q (q (w 0x18fc4854c9f914a 0x2f742c787a69943 0x2d142f08b230a52 0x186430b80b106ae) (w 0x7bc32d4ca3987a 0x223c31f8908994b 0x32a64ef8916994f 0x169a655cca11121)) (q (w 0x185c1ab80b11946 0x325c00e45a78c32 0x32b612588bc9947 0x32be2d485d70b69) (w 0x13842eb83711645 0x1540288bcd0b66 0x22f403f88149963 0x3c00487509967))) (q (q (w 0x32de12c8008996b 0x20e265cc2590f4d 0x8da65dc00f0012 0x3c00481ab0352) (w 0x115457d4cbd8372 0x32ee0098cba997f 0x32f2660c1b90355 0x3c3a74cbd8026)) (q (w 0x20f2661c0130012 0x3316004800f0026 0x331e0e580db0569 0x332630c8b030c65) (w 0x9a665c5df046d 0x2ebc1c140278702 0x333e2ad857a999b 0x8da668c55b0ae9)))))) (q (q (q (q (q (w 0x118a669c1ef03d2 0x29e4317447b88f6 0x7bc0f4823a94f3 0x18b653c862c99ab) (w 0x29e620c84211201 0x335e27684ef1011 0x28c266cc43f0c0d 0x13bc3f84cdb8bb6)) (q (w 0x172c3014cdd9156 0x33863aa81a699bf 0x55a1fcc3ab07f1 0x338e28a855107d2) (w 0x2492672c5e10af1 0x335e66b87fd09f6 0x102a673c6250cf1 0xfac2e94ce98bce))) (q (q (w 0x33b62be857499d7 0x843b5c5e50ed5 0x2c9630f8b2499df 0x148e1b6836f0a45) (w 0x33b251bccd7146d 0xb741a34ced8aae 0x33ce2df882499e3 0x33ae33c8ceb0cf5)) (q (w 0x177c67ac2131485 0x14942314cf79996 0x10ec220837299f3 0xe7c2fd844699f7) (w 0x8411d45fb87ce 0x147267fc68119fb 0x1cac1f289c90a0a 0xb6440843e5890e)))) (q (q (q (w 0x147640e89ed0c7e 0x330a680c4170a6d 0xc8c61d4d0384d2 0x341619083409877) (w 0xdbc1b3843f1781 0x181c0f38cc29783 0x19e41f2867c9a0f 0x161c2ed860287cb)) (q (w 0x20a431e88109a13 0x2b14330862505ae 0x176c3034d0b8b26 0x254c2c981ef1a1b) (w 0x19bc4a64d0f9032 0x342c4a98d0f0cb6 0x15324a6c5931032 0xb5c4ed4d0f887e))) (q (q (w 0x18f44144d118cb6 0x342e6858cc29a27 0x20424a6c94d1985 0x341c2ba4d158c7e) (w 0x3444312855d0bb6 0x14e2683c819133e 0x10fc41081831396 0x20641f28ab5060e)) (q (w 0x20541ce840d0936 0x340c13385fd0f4a 0x20a21f2cd07047e 0x2f5c19a45fd8c76) (w 0x60429c874d0e02 0x2f5e16e865a9397 0x19ec18389cb102a 0xdcc3e288210c56))))) (q (q (q (q (w 0x180c2e88bdf152a 0x103424d881907ca 0x325a1f2cd07073a 0x2ad44078373087a) (w 0xf942ef85dd0bf2 0x20646618d07073a 0xf964a685871a16 0xdca2fcc3ab0991)) (q (w 0x161c4f6480f8886 0x272e08f84de929b 0x195c0fb83a30b31 0x6fc0d9827c8caf) (w 0x26434686c70db6 0x8cc17682f10036 0xccc37b89670dce 0xfc17846c7840a))) (q (q (w 0x1b1c37b8d038dce 0x340a363c2050666 0x8142d04d03840a 0x342e276881e9a0f) (w 0x70c143800d18e9 0x187458c8cc3038e 0x34462ad85e11032 0x311c3a785291961)) (q (w 0x3452309c0b10c26 0x32c640e8cc3038e 0x184e30b86130c31 0x184c3288cb10ae9) (w 0x2f641db8b890b9e 0x178440c8c4506e6 0x184e1be83810ab6 0x17845eccb471985)))) (q (q (q (w 0x1d3a309c6130ab6 0x16a41e1837308be 0x178440c86130b76 0x117e1be83810ab6) (w 0x330c309c58f0ae9 0xdcc2d483b71a22 0x206422f86170c4e 0xdf41c0855b0bc2)) (q (w 0x32c6183815488bf 0xaca22fc45f13d9 0x1c2314d1183ee 0x8fc0454d178706) (w 0x17841cb8bd89a33 0x330a5ecc9ed0ab6 0x20645ec8b510b1e 0x27b422f855b0bc2))) (q (q (w 0x15ec0f68cc288bf 0x117c4b2855b0bc2 0x2f66273867c88bf 0x346e2938435080d) (w 0x100e20186810809 0x126c25086611055 0x34762ee8606880b 0x1f3268fc2d3055d)) (q (w 0x1662690c8b5094a 0xb4c3304d23873e 0x128425287da9a4b 0x1f94251892c9a4f) (w 0x12b43eb4d299a4e 0xb3c1a34d2b9216 0x1122697c2591a5b 0x2452224c36f06e2))))))) (q (q (q (q (q (q (w 0x23da694cd291a56 0x285a698c7d50946 0x128c3ef4d338bd2 0x2a41454d35924e) (w 0x19fa69bc2b3055e 0x19fe1b8850f0ba6 0x19f402583ef00c9 0x26d269cc15102ae)) (q (w 0x330a4dac36d15de 0x161c4f94d3b84ce 0x18d422f88289a7b 0x196c2418b8e9a7f) (w 0x8ea5c7c6611486 0x290a6a0c1f303da 0x57c2474d438b26 0x126c3308d28891f))) (q (q (w 0x351e0e18cbc9a8b 0xc04181821114c1 0x352e2f486829a93 0x1b0c35e8001037d) (w 0x76c2c287570eb2 0xc7c1a140018ac2 0x60c410475785be 0x30e24c8c9910f4a)) (q (w 0x105c4454d4d84ce 0x99461c4d4f912e 0x354e28189a09aa3 0x1a3a6aacac71021) (w 0x1eaa6abc70d00e6 0x105c29c4d599882 0x18c193867c9ab7 0xdc425f4d5d87de)))) (q (q (q (w 0xd642ae4d5f86da 0x2ffe1ab8bfe8abb 0x2e8a642c4871909 0x176c5bd4ba38bb2) (w 0x317e1688c5e96f7 0x315264ec9911939 0x349c6954c558322 0x2a461aa8a909a4f)) (q (w 0x346a571c5db15c5 0x61c3ab4d1b8bd6 0x1e9e00987a68eaf 0x324a589c5291625) (w 0x17a462d442f885e 0x324e2ec8cde98b7 0x2b6a2b3c15f0acd 0xd3c22d4adb939e))) (q (q (w 0x1e062b2878088b7 0x13925f1c5d917c5 0x5ec60944e594f6 0x337e0f68d109827) (w 0x31e2688c5e91811 0x176c3ba4c798a52 0x37c00380e08eeb 0x16d402a83c681bf)) (q (w 0x14945b040e18b66 0x1e9e0dc87a68b6b 0x2c7a5b0c5e11705 0xfb46ae4b1f8bc2) (w 0x156c587838287db 0x26b429a4b0f92ca 0x241c20c87c09707 0x1e8c20c87f89a57))))) (q (q (q (q (w 0x35863ca8a849abb 0x16fc2d04d638e8a 0x359e0dc81a89acb 0x2ebc2cc4d69801e) (w 0x65c3d24d6b8aea 0x105c20d8d6d9042 0x2e2402a82189adf 0x1d742c24d719402)) (q (w 0x35ce24580b88ebb 0x100a6bac1e71a6d 0x106c47d4d778752 0x734157441b8f72) (w 0x3c0098c6a9af3 0x9640dc8cb718d7 0x3c00987869af7 0x33342bd4d7d8012))) (q (q (w 0x2f6e2df8bda999b 0x16926bfc63b1215 0x29c0934d818756 0x361629284e09b07) (w 0x33226c3c0a70601 0x71c5e14d898502 0x363629385509b17 0x6ba6c7cd7b0689)) (q (w 0x3646004800f0026 0x3c6c9c0130351 0x11f43184d958372 0x366612c83409b2f) (w 0x14c0934d9b85ba 0x280a6cecc5d0606 0xda45df4d9f8bd6 0x34025dfc35906aa)))) (q (q (q (w 0x9946614d639ac6 0x5740bc87a5068e 0x1d3a0bcc17b102a 0x19726d0ca2f1306) (w 0x2a2a6d1c79516c6 0x310a342ca850d0a 0x1e9c1824c438bbe 0x369e2f085b69b4b)) (q (w 0xbfa6d4c2650f4d 0x841584dab8502 0x8ea6d6c2811786 0x18b433c4daf8396) (w 0x36c618382fe8c5b 0x18ba6d9c2111a65 0xe1e675862d070e 0x18b600580110e9d))) (q (q (w 0x36d61cf839d0cc1 0x3721bfc37f0805 0xa043184db78976 0x36ee2938c969b73) (w 0xbf46dec0a70561 0x9343d242fd84fe 0x37060e0823a9b7f 0xacc6e1c1c70f4d)) (q (w 0x71c6664dc58562 0xacc07780dc9b8f 0x1e9c0f981e71a4a 0x37261808bd10686) (w 0x19aa6e5c1c71985 0x1e4c592c4c7164a 0x10cc3034dcd8e7a 0xb3c6e582ae9b9f)))))) (q (q (q (q (q (w 0x18ec40e4dd19986 0x37565d08d249ba7 0x163c5d0cba117e9 0x20a416786351056) (w 0x374419082811986 0x5e416d87c49ba3 0x330c18f87e902ea 0xc1c37786029baf)) (q (w 0x1d143ca8cc304ce 0x13ec6eb840d0a6e 0x1fa4190882d1042 0x1bbe6e88d3d063e) (w 0x181a5f8c52917e1 0x99c6e886ef1a7a 0x2092377c5db1986 0x375e4148d3d88be))) (q (q (w 0x163c0bc8b370cc1 0x1e6c4d689f305ba 0x13ec22f8825150a 0x208437788271a26) (w 0x20b418f87e9060e 0x37444088cc30642 0x196c5ce866082f3 0xb744f9c58f0ddf)) (q (w 0xb6c0ca8346966f 0x37462f38a029a27 0x36426ecccd31b21 0xb5c6c84bd797ae) (w 0x37766e883829bb7 0x2400780130f8d 0x215e42b861a8f8f 0x377e00980090355)))) (q (q (q (w 0x4c00780091085 0x378e08387fc9bc3 0x35326f2c5870cb5 0x161c5e94d4d855e) (w 0x6a431e8d4c9bcf 0x3c0048cb50372 0x379431287a70026 0x2f3a594c3411652)) (q (w 0x18f465a4bcf8afa 0x4c6c887a713fe 0x35341578c389a9b 0x1e9c00980090352) (w 0x2b8a6a6c1b9001e 0x2ca42c9865b0ce2 0x189432d4ae39a9a 0x353608a8de29653))) (q (q (w 0x2b426f1c63d1871 0x176c5e94de98756 0x3644169822f0b0e 0x32f26f5cae305ba) (w 0x105620a82610bbe 0x2b8e57182dd1bd6 0x37ae0dd81fd046d 0x31606a80c50fad)) (q (w 0x213a370c6e105e5 0x37b600780130012 0x24b26f7c1e90ae9 0x1fa26f8c92b0c6a) (w 0x23e26f9c10b022a 0x1fc26fac81f00de 0x31c4464df78212 0x1ee2062c0c50f96))))) (q (q (q (q (w 0x5a6fcc16702d6 0x4c65a4dfb801e 0x1eb403688129bfb 0x240c31d88f69bff) (w 0x380e2ed85749c03 0x4b268ec4371a39 0x123a702c011002a 0x79c11e4e07820e)) (q (w 0x29b61098a6c9c13 0x23ea705c1cb0ed5 0x326c47d4e0d80fe 0x384612583369c1f) (w 0x384e15e81690669 0xbb417780450419 0x385e1f785d69c2b 0x280270cc58f16c9))) (q (q (w 0x1b743c14e1b8b7a 0x1b76147827d0c46 0x1e0e31e863f1225 0x14d45eac61f17a9) (w 0x253c4644e1d8cd6 0x7bc136494f9506 0x387e2df8d069507 0x1fec28a88d715dd)) (q (w 0x2240f8826c9c43 0x97c1a24e23811a 0xd5c1b58b6c9c4b 0xa0430d4e2786b2) (w 0x17a42d7821a9c53 0x2c1e58384c88b5f 0x24225f8c5e317e1 0xb143634e2b8c6e)))) (q (q (q (w 0x38b631a86390612 0x38be3da806d1039 0x13dc3854e3190e2 0x171620e85c49c67) (w 0xbb2107c041041d 0x83c1194c239846 0x38d612d8846841f 0x13e427b82950f01)) (q (w 0x16fc5428669066a 0x13e427b870c9c6f 0x38ee1e285ba9c73 0x38ca209c4ab0825) (w 0x73c5a944ab89f2 0x38ce605875496a7 0x6fe119801b037d 0x13dc305841f0e05))) (q (q (w 0x2a143348a8b09f2 0x1be437e87951466 0xe4c29c460b866e 0x182a381c41f0be2) (w 0x88c4a5460b8b7e 0x15d46a08d6a8447 0x38fe03f881c9c7b 0x105c38a4e4191ee)) (q (w 0x1c0c27684f909ee 0x28cc4d68a851516 0x1be437e86ff0f2a 0x26aa38ac5bf066e) (w 0x2ebc1b94e43822e 0x1a2c36181be9c8b 0x391e05e815a8d87 0x25a2724c1cd0ed5)))))))) (q (q (q (q (q (q (q (w 0x88c0df4e4b8936 0x1c3438586c90eda 0x16042bf84a707b2 0x17dc2fa85390a6e) (w 0x1bf437f8a33135a 0x129e2ad87828447 0x26b42fb864b0a71 0x15fe37e86ff1466)) (q (w 0x171a2c0c3ab1211 0x20bc3fd43d987b2 0x139c27684fb1212 0x19b42f785368b8f) (w 0x1be437f8795135a 0x13b429b45ef866a 0x39361d2808e8d93 0x23a34dc69b0df1))) (q (q (w 0x193c5c14e4f830a 0x39463358a470f36 0x394432486471751 0xbc44db85a48c8f) (w 0x81a324c6e70f3e 0x12ec32e49b78222 0x184e0e186129753 0x211c728c5e50ab6)) (q (w 0x1e0c487898f1ca7 0x1bc47b4e55911a 0x24445068a429caf 0x396e12e88469cb3) (w 0x38da72ec9111cb2 0x26b43b987930e06 0x1da43b3879f0e02 0x397471bc5bf0b42)))) (q (q (q (w 0x7f433188d502e2 0x37742bc4e5f8b36 0x2f0410e8235000a 0x37764888a0d1cb2) (w 0x24243fd81891341 0x41408a810709ce 0x384c1788a850fae 0x1e7c38086990f26)) (q (w 0x37742df85a10ed2 0x263c31c8e5f1216 0x235c30c85e90aae 0x22fc1878663111a) (w 0x39542cd81fd103a 0x39726eec609114e 0x38cc4ca4e598bd2 0x322c2d0829d034e))) (q (q (w 0x1c0434c879f05da 0x16fc334879d0f26 0x377430f898f1cb2 0x198c4468845121a) (w 0x166c0fe88bf061e 0x1e0c30488a71caa 0x45457b4995911a 0x322e1d483bf1212)) (q (w 0x377629384350aa5 0x3772719c7831119 0x33ea62cc52718b2 0x39662a9854f0a22) (w 0x2e2a72ecb9515de 0x198c2038b7b07c6 0x13b448485290b0e 0x25a424d8b969717))))) (q (q (q (q (w 0x1dd45c5840d0852 0x2eca72fc17111ae 0x1c0c27c84f709da 0x16fc5428ae51c6e) (w 0x23541f98e5f1222 0x5c4304859b121a 0x10647258b549767 0x98c33487b50c3e)) (q (w 0x17a45bd86070b7a 0x396c6844e378b0e 0x2d5430f86690b7a 0x38dc20689690936) (w 0x15f464089689c6f 0x16fc58e84170cd2 0x1862640ce371222 0x24442ab85bf14aa))) (q (q (w 0x320447b8e5f1766 0x1e7c3ca8a33135a 0x1bdc37c86fd0dfe 0x5c419a898f0c72) (w 0x17a42cd888d1216 0x1e7c57c8ae49767 0x2be646b812b0dee 0xcd43eb815d1351)) (q (w 0x11740958af91c26 0x235c30c861b0aae 0x4942198c149353 0x149c2f48bc10b0e) (w 0x139c593895c95f3 0x26ec17784c7054a 0x2c9e08a86ad0dce 0xcd4542815d0f61)))) (q (q (q (w 0xc3c59386f70f26 0x1ed40b68c268f63 0x2422593c40d086a 0x186c4d4844d0f62) (w 0x26a65938527061e 0x1f5c0ae89ef0aa5 0x1e743808e13066a 0x2c9c4d4861f0cd2)) (q (w 0x149c57c89110b7e 0xc3c331888d11ae 0x26a64c785e90b36 0x98c57cc06f0f69) (w 0x235c2c3812519b2 0x3140ad4b278bd2 0x36142a681050976 0x2b9454283a909ce))) (q (q (w 0x1be4356879f0f2a 0x1f5a60ac3350dee 0x58c2a885531c42 0x242460a815d02d2) (w 0x263c187888d0f62 0x17c42588a868f63 0x1bf43da8a3319f6 0xc3c46b8335184e)) (q (w 0x1fea2f8c40d0b7e 0x1f5c543c7b51cba 0x5740b4816d02c6 0x263c46b87b10be2) (w 0xeac3b2859e8be3 0x17c42928909022a 0x186430d8557089a 0x21ec42345f18b7e)))))) (q (q (q (q (q (w 0x384c3eb876593de 0x187c334879d0e02 0x2c9c48885bf0be2 0x2ecc4c789a911ee) (w 0x17c640e830f111a 0x1ec646b84291715 0x161c2f48e5b0c0d 0x2bcc08284e29353)) (q (w 0x183c4d4840d12f2 0x126c48487b117ba 0x198427384ed0c4e 0x235c2c387751bca) (w 0x8f23d8c1710bd2 0x17a430c865b0ad6 0x69c1d78ae492f3 0x1d5438e8b010b8a))) (q (q (w 0x944605803f0eba 0xcdc4ae815b0e06 0x1adc3cf8a33135a 0x1e4c3cc879b0e02) (w 0x25e430f86690f3a 0xa843d889110b7e 0x2114486890b02e2 0xadc304859b061e)) (q (w 0x171615c82bb057e 0x23dc57285250b01 0x64c6ee81a70aa6 0x1ed43aa879f19f6) (w 0x19a412b8c0b0f26 0x189c50685bf1732 0x12ec32e86610c3e 0xae415e87d70b8a)))) (q (q (q (w 0x18242f882b713ba 0x223446b8845121a 0x395440e88bf061e 0x229c44689950f06) (w 0x1be46b089108b03 0x5c427683350eea 0x58c543890a8b8b 0x235c0ae817102da)) (q (w 0x32622f8c1690fae 0x2c0c231471d84ae 0xb7c664479b8c3a 0x1adc4ae80c515da) (w 0x187422684c70e7e 0x363a3d8c1150cc6 0x1e024bcc0c5030e 0x9dc1e7846b071a))) (q (q (w 0x131c33585370a6a 0x1e543a182ef15ee 0x1abc35686e91412 0x1b9c6e6427789da) (w 0x257415282ef0dda 0x1824276863904ee 0x9644234995822a 0x1e545048b24950f)) (q (w 0x2a1c62d8846964b 0x1abc37482f103fa 0x97c6898846964f 0x257403780c50f6a) (w 0x2e2c08a8b269717 0x26544858d9f11ee 0x25724cac8d5111a 0x9e4179497992f2))))) (q (q (q (q (w 0x243c22d859d04f3 0xe34253846b052e 0x1ec42638535079e 0x23542768af70a6e) (w 0x18e408a8609121a 0x2a1c1a2459d911a 0x1674485818f0f63 0x1abc3ca8a090dd2)) (q (w 0x1a044bc86ad0e86 0xc1c18a87fb1a96 0x167640e8909132a 0x61c1a382db108d) (w 0x140c0c789a092f3 0x235c08281070ff6 0x268612f8af8932b 0x62c1a381e9108d))) (q (q (w 0x2be6037823b0f6a 0x2be2593c1c30475 0x41c3fd8af99342 0x2e2e3408581114e) (w 0x6445d9cbe1131d 0x56c03780c50f6a 0xe3423b8780982b 0x14dc09a866b07aa)) (q (w 0xf5627d85350cda 0x305435786e91849 0x14a447b8b8b1342 0x167440e8d4b0d02) (w 0x23da4d0c8a70b02 0x352c340852915f2 0x229c18a87fb0b02 0x1604453859d1342)))) (q (q (q (w 0x1084342459d903a 0x63c67888469343 0x25e6543897895f3 0x1676446859d0f05) (w 0x5ac3fd89790fad 0x26544844b8b82ca 0x17a411d4995822a 0x2a1c1a3884703d2)) (q (w 0x16062ce815d0b02 0x395a2cec4210d91 0x93c52946c98a52 0xcdc06682bb0572) (w 0x1a5c37b815b066a 0x1bb4373806b00d2 0x242260ac30f05de 0x305408281151aa6))) (q (q (w 0x243446a8e5d0f6a 0x154a612c8d7108a 0x129c6574c9999f6 0x320471b890f1ac3) (w 0x23da6c7c5e90cc6 0x263c2f48d8f143e 0x1be43ca888d1216 0x1bfc4d686fd1466)) (q (w 0x37360ae823f066e 0x1494281882f050d 0x7f448487fb1b9a 0xbbc1768115020e) (w 0x8fc19b86f70dce 0x22fc187858104ea 0x20be0ae88a7103a 0x45448486c90d05))))))) (q (q (q (q (q (q (w 0x223413a87b5182a 0x373646a890d108a 0x244453c8c27121d 0x38862ef85eb0bca) (w 0x229c60685c7050d 0x1ed47108dcc8b8f 0x16040c481851216 0xbb2710c15d114e)) (q (w 0x1b9c2f482a71bd6 0xaf470986f70dbe 0x1b7e44687d7018a 0x30543da4deb861e) (w 0xae41ea890b0326 0x1bdc3c98335057e 0x1bb437386ab135a 0x38843fd810705de))) (q (q (w 0x23540ae882f1bd6 0x9d44468845121a 0x207445f830f0b02 0x2b921eac8a70c12) (w 0xea41df890f0c16 0x14a42e3891118f2 0x263c6c788f70bd2 0x223446b890d11aa)) (q (w 0x28cc37c87950f3e 0x41437f89ad0dfa 0x45448482ed03fa 0xcdc37b86e705de) (w 0x160413a830f047e 0x354c48545c7914e 0x41c48487fb0b8e 0x1b9c1778105022a)))) (q (q (q (w 0x235c11f83370dee 0x229c187858104ea 0xa842f78c2e8b8f 0x8e44ae891103fa) (w 0x45427682770eea 0x207418788d51212 0x2e5c1b942778c72 0x2ba421e844317be)) (q (w 0x7f470d890e8bdf 0x26b41768c810bea 0x1bfc37387951466 0xcdc37b86f90dfa) (w 0x308a417c417061e 0x305618786f70dce 0x28cc3a18c811c29 0x1acc35686e90f2a))) (q (q (w 0x308e187822f0d5e 0x434088807b040d 0x1a2c3658c2302b6 0x305419a82b90542) (w 0x2444417825104aa 0x9dc29488f70bde 0x23546e6898f0d06 0x223446b8845121a)) (q (w 0x2074304830f04ea 0x1bdc15083348223 0x17a4088427792ba 0x229c1ea85c70b02) (w 0x2bba088c8bf103a 0x14946124427884e 0x1a5c13b482f903a 0x45417786ed0dce))))) (q (q (q (q (w 0x2d8a13bc81d1212 0x12ec2a7865d09ce 0x1e4c19a82b713ba 0x41c17786e70dee) (w 0x242c41785250ff6 0x9d444682770222 0x207445f830f0b02 0x263a088c3d5114e)) (q (w 0x4440b8890b0eca 0x37aa088c81d117e 0x4443eb81690b8e 0x160413a88a707aa) (w 0x22343c1881d117e 0x641c68a508223 0xf5c01e8477012a 0x56c29a85370cd6))) (q (q (w 0x26b43c98137026a 0x1bb437386ab0d2e 0xc5408384fb05de 0x9de3648908812b) (w 0xd1c42382dd131d 0x2ba21eac25f0316 0x1034210891104c2 0x45427686e28b8f)) (q (w 0x352c2e382770d93 0x3141ea87b5131e 0x2e2c04a87fb12f2 0x2114453858104ea) (w 0x207408888d5121a 0x26543c7815a84ef 0x3143d8830707ab 0x9d44538979031e)))) (q (q (q (w 0x242c40e81110b02 0xcac3d845c784ee 0x198c1ea80c5032a 0x207413b890b0222) (w 0x229c2e387fb062a 0x263a1eac58104ea 0x2ecc3eb458195f2 0x2a1c2c087fb02be)) (q (w 0x9dc48583d502ba 0x324a088c111103a 0x18e448a42778b16 0x211c0f981ef1652) (w 0x16f45ec43d5922e 0x28cc4d685f50a6e 0x22322c0c6fd0dfe 0x18944c743d587aa))) (q (q (w 0x181a31cc67b0b8f 0x38a1d0c3a50742 0x1d960808103016a 0x2ca231cc639122d) (w 0x133430d47b18b0e 0x35040f48b28905f 0x211c2f4898f0476 0x8ea4cac111122e)) (q (w 0xf544ca4a879a8e 0xcc04749958222 0x454270890895f3 0x4ac2a64b63820a) (w 0x2ece2778be89717 0x17442c98bdf0cc1 0x235c4238bd985c2 0x308e08382ee982b)))))) (q (q (q (q (q (w 0xb84612c58f1651 0x245c719898f108e 0xc9c33d4c818222 0x26544894d478c4a) (w 0x9ee44688a704f6 0x1b7c44683d50f05 0xc1c31c43d5903a 0x9ec64088bf07aa)) (q (w 0x22343c188a70222 0x11ac1e78a5087ab 0x33406880430c73 0x2da426385350a6e) (w 0x1a5c39e89ad12ba 0x242c08a82ef0dda 0x1cac28b8909070a 0x211448688d50a1a))) (q (q (w 0x1b7e273881d11ae 0x81a4cac1071499 0x2bd406680d1007a 0x1a5c09b82270d16) (w 0xae417786ed0d56 0x235419b83350576 0x22fc4468845121a 0x1fec4ca810709ce)) (q (w 0x89e40e888d0dbe 0x33406880410c71 0x2da426385350a6e 0x26ec4d6815b05e6) (w 0x1bdc37f86ad0dce 0x26fc5b442b9822a 0x81c020804305e6 0x4540ad80cd01a2)))) (q (q (q (w 0x14d422984ae8087 0x1ab45048743098e 0x27d448980430d5e 0x12f434581b50e6a) (w 0xadc4ee82bf0576 0x2234422890d11aa 0x22fc08a838501ca 0x6142218af881a3)) (q (w 0x94c12a87b51222 0x243446a80430d16 0x1092021c23f108a 0x1c9c10682530756) (w 0x1af436681b51816 0x11ac1e7870b0e1a 0x131c29a85370092 0x28243a182f316d2))) (q (q (w 0x10c35786ad0dd2 0x45415c80d10672 0x145c48483851216 0xc243fd850d0e56) (w 0x2354113830b061a 0x223446b8845121a 0x139c40e88bf045e 0xc2c23581d68087)) (q (w 0xf3c26382a70a6a 0x1d0c7098c350672 0xae43718a090d26 0x2b4435786b10d5a) (w 0xe14485811512ba 0x143439585171212 0x235c422890d11aa 0x381a024c2bd09ce))))) (q (q (q (q (w 0x1fec18681070f1e 0x10c3eb80c50092 0x2234453827b07aa 0x207445f8111122e) (w 0xadc4fb89dc8087 0x34656288468093 0x1f5c4c789ef0c4a 0x242c088891702d2)) (q (w 0x207445f804302e2 0x1552021c88d0f06 0x75e25d862b19f6 0x33ea106c681150d) (w 0x89e2a785510966 0xbba13dc6250cf5 0x1e0a15cc335053a 0x223442382dd184a))) (q (q (w 0x10c0888917131e 0xc3c3058e1e8087 0x7bc42341118496 0x16f42068b7a857f) (w 0x187c24d866912d2 0x24445068de50cc2 0x8cc15182ec879f 0x129c65781fd07ab)) (q (w 0x17b4088890f0bc2 0x1e544d682bf079e 0x1bfc4b386e70f3e 0x8fc5f586f70df2) (w 0x21c4446890d11aa 0x20740b88917061e 0x126c5aa42bf917e 0x103433489690c3e)))) (q (q (q (w 0x34242ed86070b7a 0x3002212c911141a 0x129c2d386550ca6 0x1094088890f0bc2) (w 0x1bfc3cf8795135a 0xcd471986f70df2 0x223448688d5056e 0x20740b8830f10e2)) (q (w 0x176c5c74425917e 0x235c4888a0d1a12 0x12be03f88f688a7 0x19ac27689091626) (w 0x243c25385a70c3e 0x1e0c3cf87950222 0x92c5f586f70df2 0x263c15f842508a6))) (q (q (w 0x243446a890b02e2 0x22fc1878871111a 0x12ba15fc81d122e 0x341a212c5f10a4e) (w 0x2f8c6f3890f0aae 0x187c6f2865903de 0x10fc5bd85bd0cd2 0x244450685db024a)) (w 0x182e187887111ae 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(14,1425454),(15,1071953480082595975),(19,932336392398241927),(26,7822338328240803946633),(33,102266796630102),(36,626471110423843632184900108345),(74,20771215915279992755492794126762762269),(78,13097638680886774136866),(80,66498742345056558871937164),(81,116560246309013),(89,1049463520096608434),(95,1053945679448522926),(98,100065758928919),(104,136905573990486),(111,12215058583),(112,71939794188743398680805580),(136,492749638781130269013250838820727573307424),(137,122407096840658888262115334),(146,1121529914053107925),(148,119859250954395),(149,1013426478418354370),(164,66801121396443998319747208),(188,1008912432088178718),(204,1878069771875614780),(210,282280554095039643588122443794),(211,23757471843),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,1597608),(223,91284746309640615218200616),(233,819750800968704134),(235,5132066197918445213763341976281233),(240,101167352037427),(256,2170465435547780508135207559380998),(259,14351864145614343323654),(261,9298280541963685699792),(262,14966718639),(263,747805852612901954708832616486),(268,102266259726474),(269,128654538793098),(270,128655344099466),(273,240228304324824094957177096666585914711925151592996896),(275,68010268698590199506215057),(315,1139543212647907497),(316,11584821020907001823251),(317,1139547611231649980),(318,11289920813158069854226),(323,102266796662930),(324,133053122240658),(325,133053390676114),(331,517249969341432039186687935647780430217282),(348,792376528217830102324822147098),(351,76170591641857855576522811),(352,9150449786876590481433),(370,9150454358654328242328),(382,6936818046012461760659),(414,1950162546862784544),(433,1121502422705299616),(434,14794739153262386675778),(443,309519165923766794971811274812),(444,16617114724944771795730637837180223498),(445,1468216364308684806),(447,936862535504175239),(449,113263121064070),(451,9335169527061636006076),(461,7416487435123968778406),(464,1085498365570318473),(467,1085486271345270920),(470,8966171565502290649262),(471,12175256455500821782538),(472,12175328513094859710474),(473,827043686533867342118183862342),(483,981897982156300426),(484,1067481768373346442),(485,1053962173263995018),(486,27808651527870649867649046),(487,517287688802416591789524496837088331137055),(490,777517620784474748602292756522),(492,2515288693821595332952751874785324),(498,139104932995102),(502,9334975844786243772557),(506,19647258430245742634549270),(508,12322906976431257542726),(513,114363102478534),(514,8560117965864955469854),(521,12987052816778052313120),(522,132504104534062),(525,8265069165717538734161),(529,2974049),(530,8301422178474534379551),(531,8302012229201295851673),(532,1085484072456282306),(535,1121528814205788361),(540,16712016011),(543,1085491219483205826),(548,1080981022584717456),(553,9298280510623711101014),(555,2028466291749516060052333485178886),(557,282280555275775397087943393298),(559,16309379102),(561,119860996235410),(562,599230082477696399194557923467),(563,133055538421906),(567,1661881594719895584),(568,1121529913046376658),(573,121510666330258),(583,10551785325185745502233),(595,15772442679),(597,122408351372412926619615298),(599,113255469408287),(609,34156139369260888915304480),(618,9335174031210683580598),(620,101167351095319),(626,8191340771957957787802),(639,10551929440373620023313),(642,1139532216458084546),(654,12416393246),(655,1135030266232520860),(656,12987016787981636993041),(657,1135028616763613340),(669,2535581007247682056356713288040480),(677,1657421977235554384),(684,932347939015483531),(686,16242262243),(687,80273610948675),(691,10551947485558790660121),(694,72542670448848202592682128),(703,97020761645099918557577248),(704,794833976715789493584905240608),(706,1621361843598065704),(718,106390084321065885076029457),(723,1121530463943221474),(724,1071985919098724522),(727,131406874632330),(728,71939757259224254481219755),(730,1058469622188753101),(738,41374756934954451218825788464782835743),(739,139104664576182),(740,13429788193594314162220),(759,616567590699996018531475071121),(760,999846400638591007),(764,12765628834750780792858),(765,1067481219825541326),(766,16241057822),(773,34714700660451495667745633668492904916476704071739),(777,1121527164266995881),(784,14020088512500382261301),(785,13724918087124272185396),(790,13087424542),(800,1837534626315943990),(803,37783396411922745173442592),(804,8377184878184582828580199610146858),(811,131957033476281),(831,76473561182725834091962556),(834,37783101309053563100954672),(835,8781650092566124880007),(836,14499438098204019736582),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,3023169),(843,3514655),(844,3547451),(845,1445724207648178236),(847,100615380738099),(850,3449113),(852,3416349),(854,3383583),(858,136903694680231),(859,3547423),(860,14499591230488700059682),(861,14794739135668052885538),(862,14499591248083033849922),(863,1801505829296980022),(864,1071959527396786315),(865,50180385215554181418736295569766285346),(867,155186539079191546771280519075977541050402),(868,309514329630138465305336471574),(869,3186987),(871,1445681871819456550),(873,3481903),(875,3547439),(876,614054529363309102598229131288),(878,36272091640008663909163026),(880,1400651923061030938),(881,29319845686869884500394006),(883,3383611),(884,3416379),(887,1135044011537268920),(890,80273610948709),(896,3547457),(897,111234162421339913628229664),(898,1765477032278016054),(899,14647165200672710262850),(900,3187043),(901,14942313105852063088706),(902,15052993570294320398402),(904,3318087),(906,1393950400318465135298120220238428231199621130),(907,3219787),(909,3318091),(910,13577312602188029632529),(911,13577366650333239771216),(913,3481935),(914,3514703),(916,1067475172176052429),(917,1139532215182966941),(918,3383639),(919,3449175),(923,12802603372845937917984),(924,2842911),(926,3514715),(928,130307833077937),(932,3023201),(933,3219811),(935,80273610948638),(936,1089951383434608754),(939,1121502422637977753),(942,297137347420929252496962289698),(943,1634842402890383392),(944,3416427),(946,534845714274322056791045767302),(949,129205167055014),(952,1080944184179867760),(954,616566981956874076480680198176),(955,136355885498585),(956,11745452199),(960,297140974714950986839901093940),(961,1982519),(962,702641815480746012),(963,1116972981198831736),(964,1053922586415644778),(965,26296350451642499535708185),(966,119860996235443),(968,837771247530205330),(970,3416445),(971,1418702609883955260),(973,1094498968896159890),(975,3383659),(979,1466536),(980,12987052816778589241376),(984,1139547611231822008),(995,11275534360),(996,7343049349592778218679346689310730),(1013,11806208973589243494429),(1014,1071980970021150855),(1030,1873533183140954144),(1031,8892285521561663324305),(1047,9003105605290091569330),(1048,1589832797848731696),(1050,819735405792378934),(1052,837749804301860922),(1054,864771402066083904),(1055,133605831098485),(1056,1071984268556034183),(1057,927821796849270862),(1059,1376342),(1061,981864992377716826),(1063,1008886590141939808),(1064,1288114707726852118),(1065,8633918497494601515146),(1067,73753441168057331587858579),(1069,34156139261156903793066016),(1071,9335151511563212128460),(1073,16912810108),(1075,122059751022727),(1078,8966135548799832473746),(1083,1794255),(1084,8670902071379268845739),(1085,136903694557337),(1088,129207314800838),(1136,2312358119223893354409706884513798),(1189,13429788191944845393964),(1190,16175144990),(1191,8855301942176215605295),(1192,12322934001327489499206),(1193,121510599205058),(1194,1071978770998051017),(1195,2629919),(1196,1445673074652561430),(1197,37782510927659966457446429),(1198,10551947470165694996502),(1199,708176663915671775896394014742),(1200,101167351931015),(1201,8264979067335235330075),(1202,133606435258566),(1203,3383599),(1204,12986944725439260139551),(1205,1589788262728417302),(1206,2892091),(1207,1103497920874348738),(1208,100617260703894),(1209,130857723322563),(1210,626472924366164548418442690754),(1211,9150666055327558467782),(1212,869290945887281238),(1213,8781650092016235274438),(1214,131951059927119),(1215,954878033860771985),(1216,136904365957321),(1217,828762948495417479),(1218,11806425149669892284448),(1219,828762948696744083),(1220,101167352135703),(1221,34155991763778151360233489),(1222,16644489303),(1223,2031798),(1224,123154966519841),(1225,8965991420966902775942),(1227,13577348635934796931113),(1228,102816283074587),(1229,2629947),(1230,309514328670813196232205615135),(1231,1139543212648366288),(1232,309519165923789313518227292177),(1233,1071984269831102639),(1234,1139547611231568050),(1235,37782916796570231252451357),(1236,1121528812326477910),(1237,80273610948694),(1238,3514721),(1239,1094478076094898330),(1240,1445708812874547232),(1241,1085473625417785504),(1242,72846082666524208289546393),(1243,963137300016918435382201303046),(1244,707150362641645626),(1245,3383643),(1246,2892123),(1248,2580767),(1249,3121499),(1250,1134987379708313724),(1251,9298028310144627245212),(1252,1139534415615557826),(1253,8191345281055680061597),(1254,107214867234971),(1255,122060556427459),(1256,1414228693312036890),(1257,16913465468),(1258,100065961238662),(1259,105565330792512),(1260,12886392896),(1261,1490974),(1263,138550679928919),(1264,1008885487811026975),(1265,2892119),(1266,2434136757675242939008448914014232),(1267,16644833376),(1268,14315123807345938333762),(1269,16644522042),(1270,2031646),(1271,123709622239385),(1272,16643448862),(1273,1135044011536875689),(1274,1139547611231617208),(1276,103366643826827),(1277,67706745750898610778406958),(1278,16241918016),(1279,1139547611231699122),(1280,133606502391978),(1281,15973753039),(1282,130854166069423),(1283,3383631),(1284,3416411),(1285,1139547611231748312),(1286,136904834941014),(1287,1121520015226888345),(1288,5050909318778234461660817913299104),(1289,990912328639307915),(1290,127556637876399),(1291,130854166061226),(1292,8191291231261269811339),(1293,1134992872366907451),(1294,8929061886975671803965),(1295,15973703887),(1296,15973507238),(1297,104576695564619044209549341),(1298,1067469673946742978),(1299,66196252509633430609363084),(1300,8265123215508995563547),(1301,100616656593031),(1302,1071962826468614313),(1303,842274297670213779),(1304,1085498366644265136),(1305,3481969),(1306,136905573720233),(1307,1135030266030686301),(1308,1080987070167130256),(1309,309519165923766777377276010522),(1310,130853629116465),(1311,6494024117452704669832),(1312,34156139382775536758947882),(1313,9298244511517399384240),(1314,76171219038350532601577641),(1315,37783211921949166198521888),(1316,14056981996249688064074),(1317,1855518784631537696),(1319,19647258443769736931311642),(1320,2028448957264014187361744988487686),(1321,2028404384168011861222355525255174),(1322,1711502556964683836),(1323,1116976274834137143),(1324,19647258443765338347929626),(1325,9298028310144627376284),(1326,9150422825756194070571),(1327,9335137998014409965762),(1328,873796744135131270),(1329,1071985919098314891),(1330,73449401725068866288173190),(1331,123154966773807),(1332,3481963),(1333,2974011),(1334,1071985916481233065),(1335,13355929156954310008879),(1336,134706416476306),(1337,101167351906343),(1338,1071952929924366481),(1339,1085498367650144337),(1340,1080977166776803345),(1341,122060489121946),(1342,1085491220020134095),(1343,1139547609688088764),(1344,1080959577744744497),(1345,1080969476101775534),(1346,14020088508102268911676),(1347,15973351599),(1348,1071980420332642505),(1349,13577366650333239574576),(1350,1013431426891710658),(1351,7084252354570109820987),(1352,121510599155912),(1353,1103501219409232066),(1354,1121520016837673154),(1355,7084387452663326171179),(1356,8781650092566124912779),(1357,5050854819189338533401534304747552),(1358,1121515066820534441),(1359,136903694622889),(1360,1071985915675852939),(1361,16616688732438838669006218255830958086),(1362,66801195268999683409158331),(1363,34155991687204313848217632),(1364,1094477526070509718),(1365,1013431976446238880),(1366,136905573728361),(1367,1094477526070542490),(1368,16039886934),(1369,1013431976714641568),(1370,139104060383445),(1371,12765709898993713274909),(1372,981870486445580315),(1373,119310837670022),(1374,29319845722916825407553568),(1375,1099011914909311159),(1376,133605831188693),(1377,8966135555399117086874),(1378,136905573990569),(1379,819750799357165599),(1380,29319845722898681519357974),(1381,7674642764716689203340),(1382,10551929440923711389721),(1383,1094498968359362743),(1385,29319808829428677921341469),(1386,130855911104678),(1387,1292566082363932698),(1388,1139547611231617225),(1389,70730351792736862400528588),(1390,11806479192865420607517),(1391,262466865186225991416331452422),(1392,11806353092076122865689),(1393,139104932995265),(1394,13356005721448725102666),(1395,1121528814340014256),(1396,1121528813333381296),(1397,12986944727638752886807),(1398,869298094524833945),(1399,1013429226861772953),(1400,104576031414278396255133725),(1401,29319698112917294823981078),(1402,10551803340134145040406),(1403,12765709902292852490266),(1405,29319845736440270149648410),(1406,9298231000168224358535),(1407,14020088509751939129436),(1408,13577312604388730871887),(1409,133605831123122),(1410,1085498367248097449),(1411,27808651491857247890653210),(1412,1085473625686147217),(1413,869297544769020057),(1414,1139516820946133145),(1415,8966189605742343471304),(1416,9039999095634050605222),(1418,309517654397557380915957006361),(1419,1589839395724034140),(1420,73450914385104509913620614),(1421,8302034751047790174353),(1422,111225787599529900205940815),(1423,73450951463258936370118850),(1424,1121530462130856089),(1425,1099011914909565140),(1426,1032515441575152628765896966170),(1427,130853696299177),(1428,1139547611231748280),(1429,136904768421977),(1430,136901546549337),(1431,896317493198766215),(1432,109413756493959),(1433,1121523865061089449),(1434,13577312604388260962352),(1435,1135044011536949417),(1436,76473745668182069678317762),(1437,16175161566),(1438,10551929453568162258970),(1439,596759038582105025218346549442),(1440,869295345343209638),(1441,950360688727310483),(1442,1925342),(1443,1121527164267331753),(1444,1071984269831102633),(1445,1121527164267061417),(1446,9187491977934554128578),(1447,37783212016548400826384464),(1448,8781695138457936527554),(1449,1071980970021085319),(1450,136905574195416),(1451,1058467972183089291),(1452,1139547611231781084),(1453,1855536378965262368),(1454,1071986469457453099),(1455,11584965138294637936671),(1456,9298253519816232632522),(1457,67103500465778759087415323),(1458,1121523865061171369),(1459,1071984269831315657),(1460,12765561280205473407007),(1461,626472924403076050965243756749),(1462,9298276039463033012434),(1463,72846451601411730667274434),(1464,1121530461929537689),(1465,6369424386947692363657812164075562),(1466,76473561182725834091962572),(1467,1139544312227045589),(1468,9335151509363584729282),(1469,136905372827856),(1470,1585381974309797920),(1471,9298276039463636992210),(1472,4612172457219889520669),(1473,1932097572630626336),(1474,101167352135815),(1475,1121530462130938039),(1476,133606502392010),(1477,68010268698602297624223938),(1478,1818831),(1479,5111783787106347415652768666812592),(1480,1974494),(1481,8302034753246813462673),(1482,1013431975707648145),(1483,1121529914053034197),(1484,616559428347343398083389521968),(1485,309519165813032273038830600224),(1486,138554908754137),(1487,134156726722611),(1488,76171514204269010885206185),(1489,1085496717980950733),(1490,1085473625417711761),(1491,37783211944479808718872593),(1492,1121530462734844057),(1493,1589806406616678432),(1494,8670960626972128403595),(1495,130857051955366),(1496,76473524203656097062863002),(1497,12765583798204147130397),(1498,8892402627796627038377),(1499,846779545692643467),(1500,1058449279075721355),(1501,8929224051753676865738),(1502,72846082666534654858248352),(1503,1135039063466533059),(1504,1135039612953829577),(1505,1094477526137757862),(1506,65289816507427531120648328),(1507,2434178864865468816020628893401122),(1508,1441253589946695712),(1509,995415927595483293),(1510,76171182144862937690120394),(1511,136901546647657),(1512,1121502422705299632),(1513,8781695138456325701800),(1514,136901546647641),(1515,1121530463204958401),(1516,76473745654671818001555609),(1517,309519165923789311318398599185),(1518,8781695138458674774210),(1519,1121515617918664857),(1520,1121502421899804825),(1522,1121523865061171353),(1523,11806479192865622130720),(1524,12765561280206010277917),(1525,11806479192865622065184),(1526,76473745654671819545264281),(1527,8670924591577570017474),(1528,129207314809039),(1529,10883876259756947619846),(1530,136903694672041),(1531,1121523865061040297),(1532,309514329630174497402702397472),(1533,936828446482432033),(1534,119310837670039),(1535,116009685147786),(1536,75264413966149124732928174),(1537,1094498968963268755),(1538,133606435135689),(1539,67103463572353292891824282),(1540,130853696299143),(1541,123616834470152191827386402),(1542,5050916750343899878843975983390752),(1543,282280554205729115229634494482),(1544,57128644878783260614418486),(1545,4612122915974116933661),(1546,9335174030111305572438),(1547,75264598438093461590319316),(1548,1094477525197996179),(1549,9150404751430072582169),(1550,873792346357121158),(1551,309514329630138468605683433504),(1552,1094505567106973866),(1553,11584825526706189361181),(1554,1139547611231355049),(1555,309519165923712737481087778833),(1556,927841582420713503),(1557,123615100291544634567647238),(1558,114859759342597481028821024),(1559,37781330205425513064038426),(1560,1013431425616593053),(1561,68010268680583500262817949),(1562,11806208973589042167833),(1563,819734302320672799),(1564,12215189558),(1565,1139531114798727325),(1566,133605831155925),(1567,1139513521471725722),(1568,927841582420582417),(1569,132502896590993),(1570,133606435135701),(1571,119861331779730),(1572,8781704123664878059658),(1573,1085498363825406097),(1574,1071984269831037097),(1575,1585388571379564576),(1576,71939757254718455763255434),(1577,869291496448458905),(1578,106114214731921),(1579,1094478076094660755),(1580,68009715179155706009034897),(1581,96768768688297),(1582,103366643761299),(1583,106115288473654),(1584,954876934147858626),(1585,702614870398582801),(1586,132502963740842),(1587,101167352111254),(1588,6567734513308464062525),(1589,1071963375687499910),(1590,8781668101465398689926),(1591,65894168840314705865482287),(1592,11806208973588706598929),(1593,67707557569739948162424879),(1594,71939757254709658328088714),(1595,1071976021816295590),(1596,8781636581217151762586),(1597,8744765618765524795548),(1598,76473561110659443088392348),(1599,911195808671186456657644617771),(1601,1630414672719790122),(1602,134706416558269),(1603,1072111691360620170398830813226),(1604,1121528814340161702),(1605,7018295617251343201569222909452319),(1606,557140121215843507535409840285),(1607,119310904795302),(1608,9187564047075276095689),(1609,1139543212648366256),(1610,102259883458577),(1611,13825605679),(1612,68010268680585698883141777),(1613,123151745409071),(1614,123158188392481),(1615,927843788289327131),(1616,15033172023),(1617,13825851536),(1618,1121530463204548777),(1619,14631223386),(1620,16912924796),(1621,15033876576),(1622,7600923311624432263215),(1623,9298240007917839073450),(1624,8117274542246028476477),(1625,113262583087151),(1626,133052182446194),(1627,106114751783047),(1628,7158205993745558921362),(1629,12483625018),(1630,130853696299176),(1631,284755528881373903497283764250),(1632,770207905056112774),(1633,1376286),(1634,12886278208),(1635,824256600088977543),(1636,1135043461848514738),(1637,1085464278964977830),(1638,1071980969953902726),(1639,1094505567106941094),(1640,1094505567107219622),(1641,1071958427885191337),(1642,130854300278953),(1643,1135026963334570077),(1644,72846562326919316359364784),(1645,132505715417264),(1646,8264979100320718872634),(1647,128105386942614),(1648,27381350499),(1649,68010268631032906560807060),(1650,129208187142310),(1651,1139547611231781052),(1652,122059683872966),(1653,1139544862251368636),(1654,130853024637027),(1655,1058448728514551943),(1656,1121502421899878560),(1657,1053911039865626654),(1658,623994626362158556972380971179),(1659,76171219011303095710113958),(1660,1013432525933666450),(1661,1013426478418247825),(1662,1071953480082710663),(1663,1004399485672153223),(1664,12987016787981905813536),(1665,15237492523033526919179),(1666,1139516821147680944),(1667,13355929156955920621615),(1668,136905372827824),(1669,981853444753825822),(1670,132506722107568),(1671,72846082666534655126831298),(1672,11812593799),(1673,1013416030842986649),(1674,12214525982),(1675,8043735295270669844679),(1676,936828446482432049),(1677,1013423729169260689),(1678,1085495067438088337),(1679,1121502422369714342),(1680,9150422813659485626426),(1681,1117024664621293736),(1682,1121523865061171383),(1683,123155503849561),(1684,136354475475033),(1685,9298086833846011830353),(1686,869295345208991904),(1687,869295345141883040),(1688,927825092632322126),(1689,12282355882),(1690,8634085116382599127127),(1691,1089973376754573478),(1692,76472675504782428916056208),(1693,132504104607774),(1694,16308322334),(1695,15771574302),(1696,130857521504425),(1697,76171514199768713148104873),(1698,1044958271201542233),(1699,76473745663669671273382044),(1700,58639839069350577686372486),(1701,1818799),(1702,981870484633411611),(1703,8855364996965891448886),(1704,869294795520090166),(1706,100067236249654),(1707,16617053857906804222925970538349346822),(1708,927841588460568607),(1709,12987016787981637378080),(1710,7600761199081552486428),(1711,123159866613912),(1712,9298240007917838614583),(1713,309519165923789313519502458912),(1714,13356005721448725102634),(1715,756696556418187398),(1716,92370185109638),(1717,9150666055327558205606),(1718,869283245211238416),(1719,7121168354119737008158),(1720,1094504467595215022),(1721,134700376170642),(1722,8929061902373466022057),(1723,114363102445643),(1724,101167352135855),(1725,130854837166255),(1726,16644374648),(1727,15033327712),(1728,13355924648408021327914),(1729,981870491076845706),(1730,1013430877135913114),(1731,846779546229465235),(1732,9298276039463032807607),(1733,1094477526137757865),(1734,1013430876397756576),(1736,1859752),(1737,873790697894920326),(1738,11275657350),(1739,138554908754131),(1740,869298094524981417),(1741,1121502422705234089),(1742,8043694750228364476572),(1743,15101190319),(1744,56524071293057988377526302),(1745,126039704146252481790967868),(1746,102815747080346),(1747,129758144315562),(1748,106114886017169),(1749,1094478076094898346),(1750,1094477526137757831),(1751,1071957328440713351),(1752,102816283967549),(1753,102816619552907),(1754,136903225057464),(1755,9187491977930661314694),(1756,9298262511619103187123),(1757,123710024581167),(1758,828762948696760467),(1759,648580472037040158),(1760,1071957328440713385),(1761,12282388647),(1762,12349530262),(1763,8781668105863512268934),(1764,5050797892990843525283062301737094),(1765,12282290206),(1767,8892402627797768069296),(1768,1843407),(1769,942110),(1770,76171514204269011489194167),(1771,7651278878),(1772,1071981518300504234),(1773,136904432885943),(1774,1013428677307007121),(1775,106664104886410),(1776,13825802318),(1777,12215189619),(1778,136905574195384),(1779,75264524673635162472693928),(1780,264946977058585753522872246294),(1782,15033761888),(1783,1071984269831119017),(1784,136355684024416),(1785,85768014356507),(1786,119860592590865),(1787,6862891406993494630427),(1788,1008885483583037465),(1789,756685011411845136),(1790,16241721458),(1791,102264245534767),(1792,16242032718),(1793,132506722255014),(1794,119859855179931),(1796,1071954029838680233),(1797,1058448729051619463),(1798,1008919572671488031),(1799,123159127523375),(1800,11806425149670160719904),(1801,11806208974138932191257),(1803,138554573168781),(1804,136903694753961),(1806,7708187234437712904646561622360096),(1807,109412398870107956040917039),(1809,72543223887199210361200780),(1810,869298093920878737),(1811,138555110088899),(1812,1099011913835569335),(1813,14630723674),(1814,2454436501159933558788927737159714),(1815,9664380975),(1816,11678122070),(1817,16241836118),(1818,97318524297302),(1820,123315045737123898500644930),(1821,8781708649257690808459),(1822,9150666055327558262950),(1823,5772009519),(1824,13825130543),(1825,6899789433930282745942),(1826,8781668109163456643238),(1827,1288112508703596570),(1828,129205167120559),(1830,8597119597583875178641),(1831,7674638254519522304136),(1832,1121529913650045097),(1833,1121529913650045014),(1836,68010268680575800996765841),(1837,132503030849622),(1838,68010268581477917295583377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535828,get4 s2535828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81448785e11ac1 0x182c2f683d503fa 0x259c373879f0f2a 0x2fac37b86f90f06) (w 0x245c1878871111a 0x207445f8425047e 0x229c15f8871131e 0x176c66c460b8086)) (q (w 0x235c4888a0d024a 0x169c2de8a548c73 0x81448784a71402 0x1b9c3ca83d503fa) (w 0x2fac37b86f912ce 0x22343c186390496 0x22fc3058425061e 0x21c448b898f103a))) (q (q (w 0xafe02188a7057e 0x1982212c24b1221 0x1b9c1ea460b8b1a 0x1b43da463992ce) (w 0x11fc56081548d27 0x1344368c7908c6 0x308463a800d00a2 0x178c02188d70ab6)) (q (w 0x178c6458c788d57 0x41446b807f11ee 0x21b2366c1151212 0x2fc463a800d08c6) (w 0x26041b9842b076e 0x1fc03688f70f6a 0x129c2f085a70c4e 0x2234021887111ae)))) (q (q (q (w 0x24445068d1c8dbf 0x1d4c38d83ae8e4f 0x2a140d383d109da 0x29a43c98e1f0b46) (w 0x2a8c17686eb0dce 0x1c9c2df8243048e 0x211448688d5047e 0x99442343af91ee)) (q (w 0x387c67685f287a3 0x29a41e887270b7e 0x8cc1ea81bb0dd6 0x18e43b988f70bce) (w 0x69c6418c7887ab 0x45461589090eaa 0x1ba43b082f1020a 0x179c1d783d50da2))) (q (q (w 0x1fc03688f70f6a 0x1b7c487807300f2 0x21c446b884511aa 0xafc45389170086) (w 0x2fba1d7c88d0c12 0x1fc47b86ab1302 0x235c25385a70c4e 0xf56446804310e2)) (q (w 0xa9a355c10d136d 0x1a2c55186ab0dc2 0xadc16f8247018a 0x8cc11f833f0e4e) (w 0x2234422890d11aa 0xf4470f8726848f 0x69c17986eb14d2 0x6f434587090d56))))) (q (q (q (q (w 0x211448688d50546 0x1ed403f88f700f2 0x9ac39341bd80da 0x30ac13c42a79222) (w 0x69c3a987550d1a 0x1ba43b082a71c3e 0x62c0de82470da2 0x1fc03688f70f6a)) (q (w 0xf54487807300f2 0xc5418983110ff6 0x211446a83af060e 0x245c0218871111a) (w 0x6f630482bf114e 0xdcc2c68c051801 0x169c2f086270b52 0x7f4102890f094e))) (q (q (w 0x223445388d7037a 0x1e0c485804310e2 0x6f640e888d131e 0x65c21a8a111bb9) (w 0x23dc3da85270bce 0x207446b807f00da 0xafc0de8871131e 0x13b433541bd8086)) (q (w 0x9e62de8d08848f 0x15442a985151529 0x92c6848910854f 0x168411985bd047e) (w 0x155c2ad890f040a 0x18e437b8332857f 0x11e42e883728623 0x176c5aa8d091462)))) (q (q (q (w 0xc4411f824b1222 0x186c253890f040a 0x235c13a829d13fe 0x129c26a429d8c4a) (w 0x1c9c5ee4313911a 0x28343da85db16aa 0x8fc12582491222 0x1b4c5348233057e)) (q (w 0x243c10282ed0dd6 0x223446b829d0626 0x2fb43eb42bf8c4a 0x24445708b551a12) (w 0x1b9c11f824b0dee 0x243c10282ed0622 0xafc14e8313053e 0x223445388d70c4a))) (q (q (w 0x242c0de804310e2 0x135214ec88d0f06 0xa744c7429f8ab6 0x2e0c3b3429d917e) (w 0x243c3eb8d070302 0x155c2ad849b17be 0x14342c68b230cb2 0x139c28c872b0a36)) (q (w 0x1894673827b0b7a 0x1e0c188c90b11ae 0x263c18687fb060e 0x223445388bf053a) (w 0xa760de804310e2 0x308463c805118e9 0x235c03f88f7077e 0xcfe2ad85e110e2)))))) (q (q (q (q (q (w 0xebe423858f17ad 0xeba1eac62513fe 0x2c414343af8c4a 0x6f431283af0c2e) (w 0x6f414e828787aa 0xa764468783131e 0xebe03c80730d19 0x1612143c2870379)) (q (w 0x8ac2fa85f3071e 0x18a47224225844a 0x20721eac5e10ab6 0xf8c54a44a7818a) (w 0x211c5ac8b63158a 0x1fec48485170a4a 0x189446b8107022a 0x9ec28b87fa89ab))) (q (q (w 0xafa28cc307061a 0xa8e28c888d0546 0x196460a859116f1 0xafe31288d70976) (w 0x223415e80490fad 0xafc4884049917e 0xccc709824b0fae 0xa8c17786e70dee)) (q (w 0x223426a85190092 0x229c3c1881d117e 0x6f40218871111a 0x2ea2021c98f053a) (w 0x163c423404985be 0x263a151cb29037b 0x15da021c043050e 0x38ca143cce50aba)))) (q (q (q (w 0x45459240438086 0x7f469942bf89da 0x56c03d8c2a89ab 0x9d426a899c8a33) (w 0x38e428c80bd056a 0x352c29488f70826 0x191c0e684ed1212 0x1bdc37f86ad135a)) (q (w 0x243446a8171066a 0x229c187890b108a 0x2c72209c043122a 0x104c40e45198ee6) (w 0x243c08889108827 0x243446a8b451722 0x155c6644111914e 0x8144ce864904ea))) (q (q (w 0x13b4484833f121e 0x21c448a864709ce 0x5c419a86f70826 0x242c4538917061e) (w 0x18e629484ae867f 0xcfc32384ed1212 0x229c187890b02e2 0x245c2098871122a)) (q (w 0x18d4489433f903a 0xcfe48a833f0827 0x138c36fc0551a65 0x2984666811d0c2a) (w 0x7346338d7901b6 0x13ec48487fb0a52 0x1a0432384e709da 0x229c18788d71a96))))) (q (q (q (q (w 0x245416587d7056e 0x242c40e81710086 0x243c28c89108dc3 0x4445a28b910f3e) (w 0x1a0c2f388f70c9a 0x20740b886e110e2 0x245c19f890b122a 0x191c27689090c72)) (q (w 0x20740b886e110e2 0x229c48b830f1216 0x2452088c915067e 0x104a19fc9130c6a) (w 0xafa088c9150222 0x211a15fc11513a2 0x2f3c334451985ae 0x340c38a85a28c73))) (q (q (w 0x1bdc3cf82050b7e 0x191e187824b066e 0x2fc4617840d18fd 0x28cc37b89bb0d9a) (w 0xc3c12583370dfa 0x1b361df85e302e2 0x393a370c43d101d 0x81417646eb8056)) (q (w 0x1c5613488468e13 0x303a38dc0710f6a 0x1cd617882ed0132 0x1bfc3ca89ad079d) (w 0x1464088478f8df2 0x2f44ae480f8086 0x9d426a82ec932b 0x1bdc37381cd055e)))) (q (q (q (w 0x229c48b830f066e 0x8fc50244d58086 0x10c438880f09aa 0x267628c804289ab) (w 0x26b41e7880f117d 0xcdc37c86ff0f2a 0x245c187890b047e 0x207445f8111114e)) (q (w 0xf3c4078452879f 0x2b7a1e7c8bf0222 0x1e40398097083a 0x307c5b48d0105de) (w 0x1ab4276811512ba 0x26b437b89bb0dce 0xc3c12583370dfe 0x26dc3668908936f))) (q (q (w 0x229c48589170b36 0x13541e784af108a 0xcda1e7c81d117e 0x1b36187890b0f1e) (w 0x203c366823f08a5 0x191c4538111122e 0x235440e83cf121e 0x245c48588a7121a)) (q (w 0x2442088c8bf09aa 0x191c55843cf8bb6 0x4442f48871079e 0x242c453890d11aa) (w 0x2072088c8bf122e 0x22fc08883cf82e2 0x136417741119216 0x1ab4373895d08a7))))))) (q (q (q (q (q (q (w 0x135608a83370dee 0x24440218e5b1409 0x1934327898a89b3 0x1ed4210857f0672) (w 0x2454502823f1c6a 0x136448588bf0086 0xe8c395457f90e2 0x1b364fa8b2904f6)) (q (w 0x126c2be898b0f69 0x8fc4fa8b291c6a 0x26740e68a051a6e 0x10c43884d90afe) (w 0x211a26cc1111216 0x7dc5a4427784ee 0x10c2ad88470aff 0x13223c7c9150826))) (q (q (w 0x1b9c4dd82f116ba 0x1fec18683370dee 0x141439589091572 0x35c2407c4e711ae) (w 0x1e3c6ba499d8b96 0x211c117899d0086 0x9de08884d904ee 0x23dc50088791711)) (q (w 0x88c2f984170b7a 0x1bdc37e89671466 0x10c14d890d11aa 0xf52111c59b045e) (w 0x19f433d83d58b9e 0xc1c18687fb0e56 0x2ebc2be8223066e 0x235c42381c70aea)))) (q (q (q (w 0x156c1258663114e 0x104c48889150086 0x44445f890b04ee 0x341a111c91509b2) (w 0x1e7c4d6853914ee 0x1b1c37b86ff0c9e 0xf4c2e44277866e 0x1b443b08d070b4a)) (q (w 0x1ae43b786c5037e 0x155c13b830b0d22 0x7542c581c70aea 0x243446a8e2d108e) (w 0x198c485829b108a 0x10c4538205122a 0x1cd213bc6090bda 0x1b1c37b82c90dce))) (q (q (w 0x104a1e9c205066e 0x2f2213bc91504ee 0xb43b481fb0e02 0x2b541c185571a0e) (w 0x34742ba85790b7a 0x162c0e386030c0e 0x16242218606805b 0xb601688468887)) (q (w 0xdca2c4c043114e 0x19f433d85d10c52 0xc1c18687fb0e56 0x110c453858911ae) (w 0x8fc12487b50826 0x9de487891504ee 0x170c221c64d0be5 0x18d451983d30d8e))))) (q (q (q (q (w 0xf4e12583370dfa 0x16f43278c4f0cf9 0x26b437b8d070672 0x1b4436a89670ec2) (w 0x1d5436281a7037e 0x182410286910d72 0x16941be8d768b13 0x35ac33e85570e56)) (q (w 0x265c47b81bb0b7a 0x28cc20684170466 0x1bf42c089670f3e 0x75416483390dee) (w 0x92c10288d70b12 0x1fec184830b060e 0x245448883d3061a 0x211445380430536))) (q (q (w 0x9dc20988d5121a 0x22fc48a8223121e 0x88e26c81111216 0x235c214871b11ed) (w 0x267c6498b390c56 0x9de2c388d70b96 0x1a3c2ae86090c81 0x6ec00d80990aea)) (q (w 0x340c11982f105da 0xcdc37b89670dce 0xb43da42c9840a 0x2354164823f0492) (w 0x190c14d88a7108a 0xb648780430b0e 0xc442ae8b4b108d 0xc1c188c30d0ff6)))) (q (q (q (w 0x10c4538277005a 0x139c2de8b58805b 0x126c2be8abd0be6 0x146413bc9f51652) (w 0xcdc37e8a330086 0xedc47b43d3860e 0x103420b83ed07e2 0x32141cb853906e6)) (q (w 0x196c2bc849b156a 0x9b42c781c717ea 0x26b411788d704e2 0xf4c18383370dfe) (w 0x136401689110496 0x146445f890b0222 0x1ed2136c0430446 0xe6c29084bf0062))) (q (q (w 0x15e40fd849b156a 0x242c2c781c717ea 0x1bfc4d6826d108e 0x24441258307066e) (w 0x22fc08884d9005a 0x7ee02182230a32 0x16f43388aad0be5 0x28cc021851903f6)) (q (w 0x92c18383370dfa 0x444111802d1222 0x2fd20fdc8bf09b2 0x139c42385350936) (w 0x323c25f426d8cfa 0x18ac5ef81c704e3 0x15f432d8661108e 0x9b42de85cf0be6)))))) (q (q (q (q (q (w 0x28cc4d6841711ee 0x235c37e86ff0b02 0x15e2136c5191216 0x71c5fa839b872e) (w 0x19f440788470b1a 0x12fa1e9c8a70086 0x18ac5ef81c70736 0x235c32d8661108e)) (q (w 0x1cac53f439b8a32 0x173c1cd858d06e6 0xcdc18687fb07a6 0x10c45388d704da) (w 0xb4488824b03f6 0x136445f81110446 0xc1c0de82c883f7 0x190c14d884511aa))) (q (q (w 0x229c487824b0086 0x259c3738b7284db 0x81412583370dee 0x10c28c88a7121e) (w 0xb4488826d0622 0x88c0fd88a70086 0xb608888bf09b2 0xb642c684bd0cc1)) (q (w 0x242c1e7802c8223 0x17a4438402d917e 0x7ec2f38e4083f7 0x17ca016c02d03f7) (w 0x140c5c942238c8a 0xb2603f887084db 0x8ea188c59506e5 0x1ed443881cd1c6a)))) (q (q (q (w 0x23dc021806f00fe 0x1a0c0168527103a 0xe6e0fe8c42805b 0x34da1e9c3ab14dd) (w 0x2a542a743ed8382 0xb60fd802c87e3 0x28120fdc193044d 0x58c40e422784c6)) (q (w 0x180a26cc7fb0827 0xb3c4234589971e 0xd1a2e1c043005a 0xf4601685c307a2) (w 0x170e31b863b1289 0x13b449145c98502 0x1bc45e46c59292 0x1c6e036882c8dab))) (q (q (w 0x156411d81cb0f0d 0x28bc295806d10fe 0x1bc48245599056 0x18dc41585590a52) (w 0x1d56036801c8ab3 0xabc4dc82351b49 0x247c12e87a7198e 0xba429a852109da)) (q (w 0x203e1088bb68f1f 0x36c43cc63b0ea1 0xc0c14082350566 0x1d4243fca2f0602) (w 0xac415982810396 0x56c26380bd08aa 0x28bc276887f020a 0x240412e8de090ff))))) (q (q (q (q (w 0x14e43c784190a52 0x14a4421478f8a42 0x368443f806f1096 0x21fe4c18a2f101e) (w 0x331441e81e70d81 0x26ec43f8307066e 0x1d343a187010d6e 0x260c11f8a2f0f1e)) (q (w 0x46c7048da48d83 0x1b044e2878f8422 0x27b2360ca2f1306 0x15662ac86c10eaa) (w 0x704108811b1b49 0x1d546d7823b0f0e 0x1e1a360c4a11056 0x1d5451789830f1e))) (q (q (w 0x1564250882b0d82 0x5740cf898d145e 0x1b0631b87be8ab3 0x6a415a45598ab2) (w 0x6e40098009001e 0x18dc6be478f8f4e 0x128420c890490ff 0x23324cec5350a6e)) (q (w 0xb5443f499f8c6e 0xc022acc559131a 0x1fc48349b7865a 0x26fe14089b69373) (w 0x1aba4e8c1850b86 0x48c0ad8923164a 0x36b415881a9017a 0x41447882811786)))) (q (q (q (w 0x13ec18d89d10b86 0x18dc4a488071056 0x267c517818502ba 0x29424e8c559131a) (w 0x34c06783d7007a 0x26dc082815b026e 0x14dc4c685c30502 0x127435686a9135a)) (q (w 0x1bdc37c86ff093e 0x2b7427d831b12b6 0x23344a488071056 0x18dc477893510ba) (w 0x15640c289d1056e 0x1b44fd403d82ba 0x37b416a8a2b145e 0x1bc47d4559860a))) (q (q (w 0x73466649d18a52 0xf601e89e693bb 0x1d0c35787951c39 0x14a43db49f78d5a) (w 0x181a508c06d192e 0x12544b54a4d8b26 0xf324b5cafb0a6a 0xf364b5848d0922)) (q (w 0x47c6538a5589da 0x126c55e4a69820a 0x30e444b887b04ae 0x30e2537c3070eea) (w 0x7242bc4a7790f6 0x30e441a858f0702 0x29dc0788155009a 0x5741428a6f0606)))))))) (q (q (q (q (q (q (q (w 0xa1627681850f56 0x13b41428a6f0601 0x1eac0ae852b194e 0x14a46204285830a) (w 0xa14537c63f0f56 0x18ec408889914d2 0x61401e815d0c7e 0x29a60378906850b)) (q (w 0x72142c28513bd 0x56c03680bd18ce 0x25843a84a77820a 0x2a8e1408a7f8c76) (w 0x29fa558c2d9145e 0x36c5ff81af159e 0x46c55882b1055e 0x1e9a558c2d9145e))) (q (q (w 0x3bc1598ab583da 0x2ae616c865d0cb6 0x552568ca2b0011 0x91a570c303009a) (w 0xcdc37c8a110f2a 0x164c11b801d1502 0xbd43d381ed03e6 0x2b440d68ae1060e)) (q (w 0x2e741b580b70cc2 0xa0455c861f1b72 0xb64517818502ba 0x7b40078cc095f3) (w 0xabc07780db0cc2 0x2ac457c83050562 0xa1401e82d9145e 0x2be66d68a7e9563)))) (q (q (q (w 0xa042fe4b138e9e 0x2d260f686609673 0xac415780ef1986 0xa1416c8ab11672) (w 0x2be44e24ab1807a 0x2be616c8a2f0236 0x7b40f982370ea9 0x271457082f50f4e)) (q (w 0x2e7405b866115a2 0x28bc1408ab91b72 0x20b40c287c105b2 0x3bc5a4886296bb) (w 0x2be45ae82b1055e 0xf414282d91562 0x18fc31d8898850b 0x12444fb815a9563))) (q (q (w 0x329c3f7896b0636 0xc6c3fc4af98c7e 0x2d7603f801c9693 0xbfa5b1c5930b11) (w 0x42457c432d865a 0x2be63f784fb111e 0x30b40ee825113c9 0x1c043ca8add066e)) (q (w 0x225c680874d0e8a 0x2be4294888b0eea 0x13ec41988930c86 0x18fc4f2c7ef0636) (w 0xa1401e80e502ba 0xb8431f8c3895f3 0x2be601e8af916d3 0x2dce30f849b174d))))) (q (q (q (q (w 0x19725c1c65b0cc2 0x13ec3f44b8f97be 0x2e9e2c388969727 0x2be64ef8af91a29) (w 0x36ac5dbc63b1009 0x1be25e7c3070636 0x304c19b849b1b46 0x12444b5892097c7)) (q (w 0x2f415882810c76 0x1445e789f702b6 0x4142948a37024e 0x1e144c18b5c979f) (w 0xac25f6ca2f0ff2 0x27dc0ad80bd1546 0x13ec08282d9145e 0x14ac0918bed0636))) (q (q (w 0x2a8e16c8a2f179e 0x209c592824b1019 0x34cc3ba8281003a 0x49c31d80511052) (w 0xc6c0828529103e 0x48c589480d8fd2 0x2a8c5c9880d0a56 0x203616c8a2f02ba)) (q (w 0xc6c1808281176d 0x12444b54b13860e 0x2484414810902b6 0x2c4c5db89f70c76) (w 0xb640ae8529146e 0x285a589c80d137e 0x20a44818b5d0422 0xb64517863b14fe)))) (q (q (q (w 0x203640689bf1626 0xa0450bc63b128d 0x36c02889c49627 0x2f3e51782b105fe) (w 0xb645e782f90659 0xbe64068b13101a 0x203417c89bf142d 0xa1601e828515f2)) (q (w 0x275a17cccb30039 0x7b4662432d850a 0xac415780ef0cc2 0xa044fe480d85b2) (w 0xa14196803d101a 0xcb631f8890850b 0x1154495480d850a 0x1abc5048b25156e))) (q (q (w 0x46c06d884e95f3 0x156651785590562 0x7045ce8a9d0475 0x27ec08d8da51572) (w 0x1b400e8983109e 0xa1441085590502 0x203401e82d9145e 0x260e31d892a8ab3)) (q (w 0xa143dc8559033d 0x2c4e14089828ab3 0x19aa592c5291c19 0x187c0918795146e) (w 0x56c32e884f0d5e 0x2f407780db020a 0x57458982b1136e 0xc6c41082d9145e)))))) (q (q (q (q (q (w 0x24bc46181850ffe 0xf41428559179f 0x18fc563403d901a 0x156624d8e18850b) (w 0x1efa406c06d0f45 0x26764ce85350942 0x2fb64038d5d0f51 0x13ec4a48d2b0f51)) (q (w 0x30e23d4c99d17da 0x4244b5849b1c32 0x28dc31f8ca70fde 0x1fe24cec15d030e) (w 0x1f025f6c7a300de 0x29bc4ce4a6994d2 0x99c5b1499d8322 0x26344ce8d1496c7))) (q (q (w 0x1ecc20b87ba933b 0x99c5264a7994f2 0x2fc627d8bec949b 0x2f94600c5930f4d) (w 0xa0431d8920981f 0x310631d893e982b 0x3102621c63b0f79 0x14d42ce849b181e)) (q (w 0x152c5e8459d8502 0x31043358421060e 0x2e1c2be8c010c3e 0x1d1c519828117ca) (w 0x152e2ce87450f2a 0x2e741598ab50cb5 0x3054621854b01de 0xb440c8815d0502)))) (q (q (q (w 0x16760f68d688a97 0xabc07780db17ca 0xb445178ab58562 0xa042a58a1697cb) (w 0x26740c38a3717ca 0x29e424d8c0e8a97 0xaca50bc5370a6a 0x2e1c32d80ef03da)) (q (w 0x3724183866b0c3e 0xb4451787a71456 0x325c65b801c970f 0x29dc0918bd1002e) (w 0x1adc3ca8b8705ee 0x57450b874d0e8a 0x14a41688a2f0322 0x14a40c8818717e2))) (q (q (w 0x2ad4294819114d2 0x26741688a2f0a96 0x35ec65e454b807a 0x1b400e8a17945a) (w 0x12840848cbe94d3 0x1efc3d187b70f7a 0x1e6c6c58d908943 0x29dc53484a094ef)) (q (w 0x359a250c5c9146e 0x741828a2d0422 0x1adc0ad8c97020a 0x2f415787a90e9a) (w 0x42456447a98562 0x1ea429484a0956b 0x152c2e482b101b6 0x28bc0c8818702ba))))) (q (q (q (q (w 0x128601e899d05a2 0xc0417f80db1839 0x5e440c8b390562 0x26741688a2f0942) (w 0x29a419684a1807a 0x64425087b91042 0x43c529403d807a 0x329c4b58833110e)) (q (w 0xc642b1863f14de 0x1e54616866b0cce 0x14d43a687450e02 0x198432d849b0c3e) (w 0x75403580691a82 0x152e2c785788943 0x1e9c03684a10039 0x18fc3d544a189ce))) (q (q (w 0x275c4ef84a114a7 0x12864c6803d02ba 0x57431f89e51109 0x240a4ebc18501ca) (w 0x275c25049e580fe 0x1fc48244a193be 0x3454250898c93af 0x51409e83008943)) (q (w 0x147c26789b693bf 0xf42508a6993be 0x36e2250c98d16d2 0x128455c8a6f890e) (w 0x1b43df4ab9807a 0xa0455c85c29593 0x128601e8a690942 0x2ae632e80ef1b89)))) (q (q (q (w 0xf453785c905a2 0x1ea259cc4a1133a 0x3bc06d81790d6a 0x2ce415882af0602) (w 0xb4429484cf145e 0x61c0c8899d0a3e 0x128601e815d0942 0xc0c00e81cb13f5)) (q (w 0x51409e806d0566 0x19740cf87b901de 0x9fc53782d9179e 0x1284410863f1122) (w 0x29a425089e7007a 0x27443dc413d807a 0x4f40c381910a3e 0xf601e84a11042))) (q (q (w 0x12fa09ec63f0f95 0x197432d84810746 0x164c1348606828b 0x1fc3e244a1886e) (w 0x1ea661488108a3f 0x306c3e5499d8c7e 0xb043e749d194ae 0x32c3e242c194ae)) (q (w 0x120c6dc40cb818a 0x27ee2c38de50cc2 0x20b252bc07f0fa9 0x2ce64838a6980fe) (w 0x377a5c3c25b1b81 0x1ef25e7c1b9001e 0x173c0324be580da 0x3405a821b02aa))))))) (q (q (q (q (q (q (w 0x2fc613d867d0512 0xa2405180a901fd 0xb8456289f50c56 0x1b43d74c018062) (w 0x126c43d87a6981f 0x306e3128b22982b 0x339a600cc010f4d 0x2b1a614c27b18f6)) (q (w 0x4244b54c4f830a 0x313c4b5c7ef09de 0x305431f8ca71022 0x3056196852902ba) (w 0xdcc07f800b13a9 0xb84330859703f2 0x112c1a9840281ff 0x16b407f84bd17be))) (q (q (w 0x86c5e785cb0b9e 0x19f433d81390c56 0x277c18082ff13f2 0x364207fc323030a) (w 0x4e631289ff158a 0x112e009800f024d 0x16ce2d9835517dd 0x313e24d81391561)) (q (w 0x329c448896b1021 0x305407f8c4f0c7e 0x1a0401e852902ba 0x15745a58bce81ff) (w 0x29fc08d8bb90606 0xa0416c8a2f0d02 0x1a0401e832301fe 0x19840f681b892d7)))) (q (q (q (w 0xbfc4fc80ef0356 0x25ac15882af170a 0x28bc340803d0646 0xf324b5c0ff05b2) (w 0x30562778bb98212 0x18ec49588051242 0xa044b5852902ba 0x3fc14085fd01fe)) (q (w 0x3bc2ce866092d7 0x25ac15882af170a 0x3fe07f82d9145e 0x1a4a2cec1e717a5) (w 0x313e00e896b830a 0xa844ad8bd5148d 0x242c27789f702b6 0x256e3fd831b0212))) (q (q (w 0x1cc06683d715bd 0x2bdc09b853700f2 0x1aa44d685c502b6 0x1be437f86ad1376) (w 0x256c15b83350dee 0x42448584ef108a 0x2f8a1ebc7fb0636 0x17164fd89110496)) (q (w 0xc6c1eb888d05b2 0x20741f9815d122e 0x242c3fd84ef117e 0x1e0a4adc5291212) (w 0x3002151c88d0546 0x211a151c2a301ee 0x1a2435049fb97ea 0x56c03c807301ae))))) (q (q (q (q (w 0x2bec3a684590d6e 0x3944fd849b0a6a 0x244c14d810909de 0x14a4484881d0ff6) (w 0xa040ae88d5108a 0x244438a872688b3 0x256c22c82a28e4f 0x207400e8c4f033e)) (q (w 0x2072151c0ff1216 0xfcc0ae83d712d6 0x20742948909117e 0x19840f6884688b3) (w 0xb6415882af01de 0x7448b8459111a 0x311a22cc2a301fe 0x18944fa861b10ae))) (q (q (w 0x223429487830626 0xc4c17088468627 0x19840f6800e8627 0xabc5c280ef1356) (w 0xc4c16c8a2f0562 0x3fe07f82a308b2 0x172c49e42a3931a 0x172415143139282)) (q (w 0xb543c742a381fe 0x1e3e31b892288b3 0x170a422c0ff0a52 0x45c10d85ab0f36) (w 0xc0417f89f90cfa 0x201a2d5c9df0646 0x215e0ae882b182a 0x2ad222cc4590561)))) (q (q (q (w 0x18dc42b495b89de 0x14a415188450b56 0x279c340803d01fe 0x3fc4c742a381fe) (w 0x741518e2e8b57 0xcdc02c8d18908b 0x1aa437b8307026e 0x1abc356840d13f2)) (q (w 0x3640ad86e31356 0x57405e80ed01b6 0x6143fd810909de 0x116440e85291212) (w 0x211431a89130502 0x242c45f89150b56 0xc0202cc0ff0546 0x1434191811f17e2))) (q (q (w 0x9ea076c19f1876 0x141419b80ff860e 0x130c3be88d30e02 0x15f424d84bd0be6) (w 0x18942de865b13ea 0xfbc04542a38496 0x17ec2c981f30ba6 0x1e9c07a80f70cb6)) (q (w 0x3d60c286251802 0xa24006821b18b9 0xf8c05884e28b57 0xbdc33a85d30512) (w 0xd4c63642898b56 0x17446008bdf0016 0x61407a855d0512 0x234a07ac681007a)))))) (q (q (q (q (q (w 0x30045ef828980fe 0x14ac0c280f50b9e 0x3d6340803d003a 0x300430b835917bd) (w 0x18945ac84cd0a12 0x3b40c280f51562 0x164340803d0a56 0x364407b8c2481db)) (q (w 0xf455889ff0272 0xc02076c0ed0d02 0x2d6207ac67d099e 0x180a07bc625105e) (w 0x4e6340859304d2 0x2402267c07f1bc1 0x34522d5cde10272 0x2f6409c40ed81da))) (q (q (w 0x3b6076898c8b9f 0x20aa2fdc07f104d 0x16b41e446a980fe 0x19f453884e300aa) (w 0xc8c08f867b04f6 0x240a1e4cc3b0a1a 0x574151882f8c76 0x1e9c05f484585b2)) (q (w 0x211448085cf0b96 0x2cd2422c01d11a6 0x29c427148578496 0x209c151882889c7) (w 0x25ae16c863b00fe 0xa043d3855d1609 0x21144b585cb017e 0x211600e815d0d02)))) (q (q (q (w 0xb6442286711571 0x19842cb87a6908b 0x25ae16c8bdf06e6 0x121c4b582890c59) (w 0x19f433c80f50a12 0x20ba07ac2d9145e 0xcdc37e8a3304ee 0x9de16c85ab0496)) (q (w 0x26b42fb8b2d0a71 0xcdc37e86ff1466 0xaba144c24b082e 0x2400785ab8352) (w 0x4e43d381b90c5b 0xc1c13b82890bf6 0x28bc0ae884501ea 0x258207ac01d05b2))) (q (q (w 0x3d4659413985b2 0xf240cf8e0f003a 0x14ac07682d9145e 0x164340803d003a) (w 0x3d63d3830081db 0x27b20cfc6371209 0x21160cf827780fe 0x3b60768059003a)) (q (w 0xe1e1818217070d 0x1d2642b87491a01 0x34024b5c24b1965 0x247a418c4171062) (w 0x1eda4efc94309da 0x20c2523c7c109da 0xc6c4fb4a718496 0x2ae6685882c956b))))) (q (q (q (q (w 0x2b7e401831b1285 0x2bee3d38bcf0609 0x7407680591c81 0x237c5ec8dec80b3) (w 0x2f3c225830481db 0x2cd608a83cc965b 0xb25eac63f1105 0x345402c8285850a)) (q (w 0x1fba5ecc059005a 0x329c59a84ef0c7e 0xb4196852917aa 0x2f640c28d1517c7) (w 0x2f6602c802d02ba 0x22945f8c07f1025 0xf961f288269803 0x267400e4c158496))) (q (q (w 0x2f6602c802d17b2 0xf3261dc06d0f59 0xb2627c11509de 0x1fc4524c5d931a) (w 0x1646ff801c98f7 0x32065dc87f098ff 0x22a4641ccdd1771 0x1fc4016815d0a52)) (q (w 0x2fc65f8801c9917 0x6144098c8b18f5 0x31fe02c801d18fe 0x1b45088a471669) (w 0x324e294801d1917 0x1354183827b1885 0x18ec3d887bc9887 0x2cd42738c431502)))) (q (q (q (w 0x740ae806d1422 0xb40ae8c9305b2 0x1ec663f8bd900b2 0x27dc13a898915e9) (w 0x23643fe8925012a 0x286c59a891b1092 0x114c57a4095946e 0xcdc37b86ad0dce)) (q (w 0x2a060838989861a 0x92c6378ae9123d 0x2a04294801d047e 0x2eda540c5290ffa) (w 0x2ede26a830704f6 0x92c401843715d1 0x139c2778bb7047e 0x254540ca81166a))) (q (q (w 0x57429487b1030a 0xb6402c802d003a 0x2bd23d8cc7f17b2 0x1ab44d684fb15d6) (w 0x1bdc37f89070ff2 0x2bae50d833700fe 0x1fe448084fb1819 0x92c03f8681120e)) (q (w 0x1ec46514aeb95d6 0x1fe464f8988976f 0x240a4c4c07f05b2 0x2404469863b0bde) (w 0x2624125823f00fe 0x1ec45db81850bdf 0x164016801d02ba 0x20923d8cc7f17b2))))))))) (q (q (q (q (q (q (q (q (w 0x303422f88270c8e 0x20b455c863b1052 0x14a441188170d02 0x126c2be898a9313) (w 0xf942fe89f51652 0x310e0ae87a5176f 0x126c31d89f51051 0x310c0c287e915a6)) (q (w 0x14a440f8989182a 0x3034413498982ba 0x206c41684fb0512 0x325c0c28a1b0fd2) (w 0x2b4e16c815d0d02 0x5743d28c15176d 0x23e408587f8976f 0x26245db8ad29887))) (q (q (w 0x2f6463f87b105b2 0x2ede02c801d005a 0x206c186828907c9 0x2b4c5db81850fd2) (w 0x57463f87b11312 0xb6402c802d003a 0x2ba4494428997b2 0x135411f8c730496)) (q (w 0x574497830f07cb 0x1ec6294891905b2 0x92c49480ed0c09 0xc3426a823f18e6) (w 0x1ec44f081850ffe 0x57434085291232 0x22ac5ec82d9003a 0x7470680590512)))) (q (q (q (w 0x3b614488210512 0xa26076805913d5 0x2b223d8c1c71a6d 0x18dc40349898c6e) (w 0x1e3c59a84ef15a7 0x5741448989030a 0x3b402c802d003a 0xa2607689e70a52)) (q (w 0x743c7c07f033d 0x3b402c802d15d3 0x3b44f642898512 0x173c6f640ed8512) (w 0x313c3f9428991be 0x14a44608c0f030a 0xb400e8cb302ba 0x164076889f1186))) (q (q (w 0xbc202cc0ed102a 0x1bfc37683370462 0x8c62c3866081db 0x36b43cd89f9035d) (w 0x294c3da4bb78502 0x3a5ecc01d00da 0x18ec00b87bd1b16 0x28bc03687b50272)) (q (w 0x2f6600e8bd905b2 0x1d54360c6c10f69 0x38a25eccbd918df 0x31fe31289f5188e) (w 0x32de3d38bcf05fd 0x15ce1ac83530ae5 0x10ac65fc0631c45 0x169c4c0862706e6))))) (q (q (q (q (w 0x2efe3408bbf0ab6 0x1262660c529194d 0x1cb41bd845788ae 0x14ec3a1841f083a) (w 0x2a6a29dc4ed0a6a 0x127c24e89e9083a 0x1a3c389853b0936 0x225408785bf040e)) (q (w 0x198c2768bbf079a 0x1e444388331126 0x14ee2f6801d00e6 0xc8c312829f19d5) (w 0x17b4125853b113a 0x18fc6608171003a 0x36446f3453b9562 0x1c4e34084a10bdb))) (q (q (w 0x13b4608827b1139 0x14ec44b4a9b89ce 0x2a6c1e681590e26 0x5c4660863f1562) (w 0x1c4e03180888a77 0xc443d8bdf0856 0x304646b8847177f 0x12d4614453b8a76)) (q (w 0xadc1838c2993ea 0x1c041258985157a 0x2ee2660c5350e9a 0x2ac465387ef1536) (w 0x14a40b88a9b8c7e 0x337602c8bd90a76 0x13bc660849b01a1 0x1c9c31289090ff6)))) (q (q (q (w 0x22341eb89170f06 0x16429d8cdd1212 0x14a45ec8171003a 0x173c6f040d1931e) (w 0x18fc44543d791a6 0x34606888f70a77 0xa046d681af0f35 0xc40f380868b9f)) (q (w 0x173c6c8805d0e4f 0x28bc1408bc30f36 0x445df8cb49983 0xb64517863b14fe) (w 0x14a416c8a7f9982 0xf344924bbf9822 0x41466b81711546 0x2ee440243cd8a52))) (q (q (w 0x26fc551c63b1242 0x2efc66b8171079a 0x14a402c8bd901a2 0x2f42e282b0879b) (w 0x42455a831b02b6 0xf3448487fb122e 0x14a40b8801d19ae 0x2f640688bbf05b2)) (q (w 0x14a455143cd80b2 0x248427788048b8b 0x14a40b885c50c76 0x2a8e5fa800e8b8b) (w 0x371405e895b0936 0x24243fd89611356 0x2efc1e68c7f0b8a 0x5c402c82d9145e)))))) (q (q (q (q (q (w 0xf3629480d117b2 0x36c013c1d1004d 0x46c72145c58056 0x1e6c2e281ae956b) (w 0x45c08d85290502 0x2efe2e1833e9773 0x36453b4bb99772 0x33246c8845905aa)) (q (w 0x14a42e184598502 0xcfe2948459067e 0x1741c384370111 0x170c4d543878646) (w 0x28ac140827f070e 0xc8c07a83010062 0x112a19fcbb9067e 0x7cc2bc43878a52))) (q (q (w 0x22404383ff03ce 0x49c02583870062 0xe1e2948681145e 0x14a41c382d50895) (w 0x2f6406883cd067e 0x21fc423438780b2 0x3e424280a28897 0xac06d8b850202)) (q (w 0x116656987fa8147 0xc1443fc1c7179d 0x29de5df82811786 0xb54569c7a71659) (w 0xf3419f838714ee 0x3445ec80590a52 0xc143938bce867f 0xe1e02e82811786)))) (q (q (q (w 0x23dc09c8843105e 0x23dc0cf8a2f023e 0x1c9e16c819e879b 0x28a1e6c8f7079a) (w 0x48442140a38e4e 0xa0441747278246 0x3da53bc8f7136e 0x138a07bc2810546)) (q (w 0x1414223865b0776 0x2240438db503e6 0x17c5ef8bf48547 0x378401880f70546) (w 0x234c53b83d71202 0x28c51788430e4e 0x34429588f7079a 0x16400e817117b2))) (q (q (w 0xcfc47b819f067e 0x17c16a8de080bf 0x17e5ae80d1067e 0x28e00480131bf5) (w 0xc451f81f31741 0x4b2068c2d9001e 0x4b207bc005000e 0x388a151c013001e)) (q (w 0x40409f8bdf0856 0xa8c250803101f2 0x3dc4ea8e050d02 0x329c52a889c867f) (w 0x1a042f643cd8c7e 0xf3408a888287af 0x14a41e6c63f194e 0x14ec02f802d02e2))))) (q (q (q (q (w 0xa8a223c05f005a 0xa14294833f05c2 0x40400480e2867f 0x18ac1b980330b2e) (w 0x32fc5ef86610cba 0x1416031814e89c7 0x40c25e8bdf0e56 0x138c05a80130062)) (q (w 0x544368ab089c7 0x19722f6c35906ae 0x10ac1b98bdf0c56 0x12841eb47278862) (w 0x17b4340872709c6 0xa1419f8b69005a 0x164223853b005a 0x1982142c05f005a))) (q (q (w 0xca40a9433f8b26 0x18c5ef810287af 0x2d4009814f0062 0x7403f8284888f) (w 0x746498c3a850b 0x2b44c344e382e2 0x248436489468bdb 0x3f405e863b1166)) (q (w 0x10c41b980b70c4e 0x10ac5c78bdf081a 0x1cae29481711c46 0x138c39584a10545) (w 0x38142f6812d0096 0x17c01680590d02 0x17b6294828505b2 0x20e4395c4ed1669)))) (q (q (q (w 0x4400a89c51096 0x24241cc1710016 0x121c0a849878066 0x19740888373016e) (w 0x275616c8bdf0652 0xf5c1f58b7b1c45 0x138c4ea842b00c6 0x16429485ed1072)) (q (w 0x10ae142805f005a 0x138e28380b7029d 0x47408c8a2b036d 0x141e46989d51bc2) (w 0x47408c8ad11085 0x141c285806307ae 0x164215852b1946 0xdca1ebc28500be))) (q (q (w 0x2f7c32e862b0222 0x1b400b442b85b2 0x141e0058011002a 0x19844fa81ed1a6d) (w 0x17b661287b08a17 0xa8e29482d90546 0x34dc00780090351 0x18b2285c9f50a16)) (q (w 0x7b4594462d8f4e 0x3ac15882b30516 0x28ac0db8061029e 0x146c16c850b0c5a) (w 0xacc0f580f880c3 0x18405a80d90026 0xb64283842b0546 0x18622380608a0f))))))) (q (q (q (q (q (q (w 0xb64215851b0546 0x1a041ac8b4a8547 0x7428382a30372 0x47408c88428547) (w 0x325c6f08a2b00c2 0x14ac469850d0856 0x7402c83d70546 0x18614282d900be)) (q (w 0xaca142c1ad0b55 0x1fc03042a383d6 0x5c45f14061803a 0x14ea1ebc05f00c2) (w 0xb400e83d700fe 0x320445443d780be 0x5c404a8cd702e2 0x5c457588a4812b))) (q (q (w 0x7404a852916ba 0x313c3d1409585b2 0x7461d806d0f6e 0x1fc2215c52902e2) (w 0x2a040b888a91906 0x5c400e85290856 0x31ec00e442b85b2 0x2542158ca30bde)) (q (w 0x5c400e806107ae 0x2522030c05f005a 0x27ac31b89230e56 0xf5e2948171012b) (w 0x1612215c41f1aad 0x1bdc2fb833903c6 0x1d6c35986ad1466 0x1244297870b12be)))) (q (q (q (w 0x13a449a88ef093e 0x6d2223c92309d6 0x1c2c2f9833903c6 0x1ab420f8a330dee) (w 0x5c44af8af30d66 0x141e42e893511de 0x1e9a285ca5d1279 0xadc36c82b103aa)) (q (w 0x10ac2c0452f8536 0x34c067852f0672 0x19f42de8507017a 0x23bc183830b0612) (w 0x13a408a885d126a 0x2cd4273844709d6 0x34e00e81711246 0x5c426a82d51af9))) (q (q (w 0xc464783a68857 0x17446be8373038e 0x19ec33e89410c52 0x170c215830701a6) (w 0x741eb898901ca 0x5c459a84e711e2 0x35f2069c5291246 0x92c4a08d1d0b16)) (q (w 0x744c480d3047e 0x317401689eb0c6e 0x72069c05f00c2 0x34c57443a793ae) (w 0x17e02f802d00c2 0x3782023c0470761 0x18d4481406190f6 0x1ba437b82b881a7))))) (q (q (q (q (w 0x213a15cc6af0d5a 0x24ac4b0828113f2 0x721d8ca2f0c76 0x17c65543d7964a) (w 0x213c02e8e228857 0x111e16c8a2f0272 0xc1c21582d90761 0xec602f890b125a)) (q (w 0x141e16c8a7f1215 0xac405e8af902b5 0xb644978a371626 0x14be51487ff1232) (w 0x141c2978c7f1305 0x242c00e805913c2 0x24b416c8a2f0762 0xf5c295842b00be))) (q (q (w 0xe3c3c043b180be 0x19a42fa84f309e2 0x15a1c7c66d0be6 0x111c1fe872701a2) (w 0x1741c38ded0942 0x1a0409c884f0236 0x15e16c8a2f11be 0x2f7c51380eb1b89)) (q (w 0xe1c27186310cba 0x47c568884f00ba 0x28bc02b852b0792 0x26443ff842b05b2) (w 0x16449683b102c6 0x242c31b805f11be 0xb641f2405780be 0x14a448c830f13ce)))) (q (q (q (w 0x34dc0e38dec80b3 0x279c46f82d90d9a 0x7402c80d1925e 0x10ac02f80571156) (w 0xe3c14a8668870f 0x16fc643877d0f3a 0xc3c14d82050d8e 0x3643cd438f8496)) (q (w 0x2d2c6f643b18562 0x37b21e4c6810ab6 0x249c1c789290942 0xb6431d892b0792) (w 0x213400e86810c86 0x14a448c890b11ba 0xe1c4c880d113ce 0x17c02b88ab0856))) (q (q (w 0xe1e02f8ca081a3 0xa24494824b09a9 0x7416c806d0f72 0x22ac18685291232) (w 0x24bc4f387ff02c6 0x58c1c3889100b2 0x22ac00e80d10ffe 0x37b202cc05f00ae)) (q (w 0xb644958329184a 0x15c48589e70c76 0x15e215805900be 0x1a0402cc5870b11) (w 0x15c70640d185b2 0x371a02bc05f003a 0x37ba02fc6810ab6 0x207a144c68103ee)))))) (q (q (q (q (q (w 0x15c4ed43878a52 0xf263408c50871f 0xcfa1ebc0d90e9d 0x30544f6433f85c2) (w 0x23fc2df890087cb 0x10ae05b810287fb 0x3c00480130f09 0x20a46e58bc2888f)) (q (w 0x138e40e851d0c76 0x330c31d8c251051 0x13c640e89ed0a3a 0x204c1c7805709c5) (w 0x18c046438f80ae 0x17e515805e89c7 0x276c4f680d1104d 0x8fc12583e51032))) (q (q (w 0x14e2068c057003a 0x2dec206843d193a 0x187c5ef86690b7a 0x25346f284050cc2) (w 0xf9628e89ed1032 0x2a1432385311515 0x1df43ce83e5104e 0x20b41878c870e9a)) (q (w 0x117c412820509e2 0x208c4ed851d1052 0xb431d80d1102e 0xe3c1748057003a) (w 0xa8e151810081a3 0x15e02b80d11041 0x128466240d185f2 0x15c4ec42f98d02)))) (q (q (q (w 0xf96308865a871f 0x2d7a202c1650fe5 0x5944ad443d840a 0x2ca42c78cc489e7) (w 0x199a283c2d913fa 0x131c2df844d107e 0xbe439e87931192 0x10f464e86ed0dce)) (q (w 0xa0444f8115166a 0x22fc16c83b104ea 0x230446184ed102a 0xbe460743b18a52) (w 0x29ac70f42f9902a 0xabc44f8275087a 0x71c662452f9786 0x155c17c88c90a5e))) (q (q (w 0x141c46789fd0762 0x21a440a838f05b2 0x34429488c1118e 0x2d2c66240d180ae) (w 0x1a0406889fd0ab6 0x22fa068c38f00ae 0x34446682f98c6e 0x270c333405780ae)) (q (w 0xe3e0c88c9681a3 0x330a1d8c265192d 0xec41a34507899e 0x14be1908cb68763) (w 0x207a298c07f1049 0x1fc0bc458180fe 0x1e9c009879a8b57 0x16062c088f88bdf))))) (q (q (q (q (w 0xec2333c58f1b21 0x5bc3d143b185b6 0x17ec48046cd82ca 0x1c9e6df88268bf7) (w 0x229241cc7a70f35 0x81449c483f97e2 0x1bc00b484d9162 0xec61d88506929b)) (q (w 0x18b60dc80130c59 0x15c00e838f0761 0x1b3463187a4871f 0x207422f85fc8763) (w 0x2e1406c81a88d9b 0x1f024c1c2b1055e 0x322c5ea471b8e36 0x211a4c8c3b10a52))) (q (q (w 0x38ba4eacc390c7e 0x289e3408191007a 0xb6c2c78b291561 0x263c14e805713aa) (w 0x29565588e329453 0xc8458685291852 0x275416d8a29131e 0xf32514c38f00ae)) (q (w 0xa744ed8a5302de 0xa7662a85290eae 0xec44ed8a9b1321 0x1a4c62a8529053a) (w 0xe3c4c78c5513b6 0x28a402b89d5003a 0x61c01e832a853b 0xf634083470682)))) (q (q (q (w 0x275462a829d14cd 0x1eb214ec057003a 0x284403687a3189e 0x15c168862c879b) (w 0x27e40934757853a 0x2cd464049918602 0xf361d883cc93ab 0x79c69280ef0565)) (q (w 0xc84682834303e6 0x31541688b0d079a 0xc845db8bbe93f3 0x13c44fc83cd145e) (w 0xb445868c550a52 0xe3c02b829d0eae 0x1d5c62a8e31003a 0x31544f043cd80ae))) (q (q (w 0x15c278c8210eae 0x1a4a1e6c3cd10ea 0xec61d88a1113aa 0x1a0432d86111695) (w 0x10840b786c890eb 0x242448888a70f6a 0x21d44f68989122e 0xacc1578d37017a)) (q (w 0xd1c13381f303ce 0xb4429481871616 0x3bc1a1487598aa 0x2e0c69282b3060e) (w 0x1fa401e81f303ce 0x207441687a513da 0x271a4c4cc5505a2 0xacc5ce80ef1786)))))))) (q (q (q (q (q (q (w 0x7cc0f38d250cb6 0x289c19540ef85a2 0xb440778bd1068e 0xabc2e483b081df) (w 0x28dc168803d03ce 0x14a4077898918aa 0x315443a89890d26 0xf3402b829d0eae)) (q (w 0x15c00e84f1071e 0x5c40b587ce807b 0x5c40c087c480af 0x18940a2827a81df) (w 0x33143128a34853b 0x22fc4fe8637119a 0x1a4c31d8be4871f 0x14b4117803d053a))) (q (q (w 0xf3603687a08763 0xb4c1a1818b0761 0x9946be43b1864a 0x18dc564818b068a) (w 0x9945e744f1864a 0x62c1e883451b56 0x2efc2788693064a 0x4c6c8883889e3)) (q (w 0x3c004884a8b93 0x18dc3f247578026 0x13c2425c7d71073 0xa7441443b18762) (w 0x20744f6863b05a6 0x8bc01e83b1053b 0x1f1a1d8c3250a5a 0xc842f644f182d6)))) (q (q (q (w 0x18b243ac2d30c5a 0x2f441a1819b04ca 0x21d629682d310ea 0x2626491895b100d) (w 0x18dc3fd895b1211 0x71c316495b9312 0x18dc06387e49313 0x3714167884713ab)) (q (w 0x21d4694895b017a 0xec4296822f007a 0x17b4316495b8a52 0x27b414e82d302f2) (w 0x8bc01e895b053b 0x5943e1495b8a5a 0x5d43f449e182d6 0x256c0bac9e10f8a))) (q (q (w 0x14b4117803d0762 0x18dc4a0438f871e 0x1e3e3c784ae8763 0x14b4117803d10ea) (w 0x133e16784ce90eb 0xa724a0c2cf1985 0x14b4117803d10ea 0xd0c0c58c96853b)) (q (w 0xa7419284cf10eb 0xa7419288751282 0x23da14ec38f1966 0x1a4c4f6419f833e) (w 0x25604a89ec871f 0xb4c26084cf908e 0xb4c13b8de08d27 0x21d4294875690eb))))) (q (q (q (q (w 0x327c56646938d26 0x1fc5c948758faa 0x13ec483495b94d2 0x256e4ad89e18ff2) (w 0x1a4c278c4f11985 0x1a4e296822f007a 0x4540368acd0f41 0x2541c749f99876)) (q (w 0x161c69240958982 0xe1e5088386871f 0x289e4a184fb1005 0x18b2514c07f1a61) (w 0x14844ef46938d26 0x14d453c8529148e 0xf2c1bf49df8a72 0x374011857886ff))) (q (q (w 0x7cc15982af0152 0x1a4c167834103ce 0x14b4117803d0d02 0x1f9c25189168d27) (w 0xac45c280dc945f 0x34e0698904948f 0x112a529ce2b1245 0x2efa52ec62d05a6)) (q (w 0x79c0f98bc31baa 0x1a4c52e82cf0682 0x34c44f085348d27 0x141c29484ce93c3) (w 0x29a631a8dfc899f 0x133c6c88d7d1b12 0xf4278862d05a6 0x2932267c52d045e)))) (q (q (q (w 0x62c67844f18d02 0x10345264a6b84ca 0x277e340853913be 0x994526c18b068d) (w 0x133c1678c9714ef 0x27e64fc8e2e94ff 0x277c51784ed13ed 0x17f24efc6ad0e86)) (q (w 0x209c21086851a7a 0x1e9455c8b630e4e 0x38bc4fc882d1032 0xf4340838713be) (w 0xe1e294852d045e 0xe1c4f680951421 0xc1c18f8a7714fe 0x25626782cf0d26))) (q (q (w 0x79c0f98bc31ba9 0x13c45134387859e 0x14d429c8417081a 0x187c51a44f193c2) (w 0x256c59c86858cd6 0xf427887450f2a 0x133c04a8307045e 0xf451486930a5a)) (q (w 0x2541958179045e 0x1a12278c6930a5a 0x128c29a87450f2a 0xf449287d91212) (w 0x256e2968a37045e 0x1f9c48b85671011 0x1d1435b87950d0a 0x256c2ac85350e9a)))))) (q (q (q (q (w 0xf42788529146e 0xcac0bc8307045e 0x1a4c29684cf012a 0x15666c58bbe89e3) (w 0x133c04a832b059e 0x1f1204ac4f10d26 0x1e82278c16f02fe 0x1a1627887a502d6)) (q (w 0xb3c04a817514ee 0x14b4117803d099e 0x133e16789b2812b 0x19b21d8c3b11221) (w 0x3312349c90707fa 0x2e23f3c29d012a 0x256e0a681530912 0x2d2c4d9cb111469))) (q (q (w 0x18dc46682d7038e 0x1f9c4efc68113fa 0x25445f829d012a 0x2e342834095853a) (w 0x1f9e0b58cc2853b 0x26e634185e71371 0x325c1328a6b14b5 0x2f6a422c2cf108a)) (q (w 0x2e3442249e1849a 0xcbc04a8663053a 0x36443d389fe908b 0xcbc04a829c93ef) (w 0x1aa6354819e853b 0x27e619780951719 0x26e619780951371 0x27fe31d8c2513c9)))) (q (q (w 0x26e416786370d52 0x2545c68845053a 0x4c523429d865e 0x3944f282d30502) (w 0x18dc354829d0c76 0x179c4ff46a993f2 0x15646c58b370d06 0x25414e86a9059e)) (w 0x29d865e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,14794586003383372562438),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(14,1425454),(15,1071953480082595975),(19,932345738247078023),(22,12886425686),(26,7822338328240803946633),(30,123160269013145),(33,12483739734),(35,12175328513094859710491),(36,1121530462734917785),(43,864774697848676383),(44,76171514199768710463815856),(47,73450914515719344736247961),(48,1121515068296732750),(74,1004403328727646255),(78,13097638680886774136866),(80,66498742345056558871937164),(81,11275468816),(89,1049463520096608434),(95,1053945679448522926),(98,100065758928919),(101,819738700904062999),(104,1562817797959811164),(105,136355683876942),(111,12215058583),(112,71939794188743398680805580),(118,129357461045743320324898842),(119,83569393803297),(122,103366643744922),(123,119859250946183),(127,1139547611231649853),(136,136902688039065),(137,122407096840658888262115334),(146,1121529914053107925),(148,119859250954395),(149,1013426478418354370),(156,136901479833735),(158,100065759387672),(162,9187577550176569983128),(164,66801121396443998319747208),(186,85772108308513),(188,1008912432088178718),(204,1878069771875614780),(207,16644685902),(210,282280554095039643588122443794),(211,23757471843),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,1597608),(222,16712015958),(223,91284746309640615218200616),(233,819750800968704134),(235,5132066197918445213763341976281233),(240,101167352037427),(253,8302034753245873905809),(256,2170465435547780508135207559380998),(259,14351864145614343323654),(261,9298280541963685699792),(262,14966718639),(263,747805852612901954708832616486),(268,102266259726474),(269,128654538793098),(270,128655344099466),(273,13577348638134156230704),(274,111234457600773036735569960),(275,1085498364362350737),(280,136905372663992),(291,14020088509750865256508),(310,8302034752697057648785),(312,8265118742703143960728),(315,16643645487),(316,136905372336237),(317,1139547611231649980),(318,11289920813158069854226),(322,7158165463545855164550),(323,133056477839526),(324,124259780731049),(325,133053390676114),(331,517249969341432039186687935647780430217282),(334,58337422741633831140581401),(335,1139547611231772854),(337,65288783485260751829147798),(339,75263934305757314929655965),(348,86742825904327642453377050),(351,8458542304514273450104985848602655),(352,1116998270905163831),(356,95663283626015),(370,9150454358654328242328),(380,12885893184),(382,6936818046012461760659),(392,8892380098803105546409),(393,9335169524304802873450),(406,123157516910679),(414,1950162546862784544),(415,1121528812863299737),(433,1121502422705299616),(434,14794739153262386675778),(443,309519165923766794971811274812),(444,16617114724944771795730637837180223498),(445,1468216364308684806),(447,579421832517504857892526833799),(449,113263121064070),(451,76171513983567890065268905),(455,1121528812863496375),(461,132502896386091),(464,1085498365570318473),(467,1117005968963469343),(470,8966171565502290649262),(471,14942159963120948469778),(472,16644964464),(473,827043686533867342118183862342),(483,981897982156300426),(484,71032730835103358228185226),(485,1053962173263995018),(486,684626311351885848),(487,53332085841953),(488,102265319989334),(489,109411771653779054783848495),(490,76473598089726430331551910),(491,6752197464743073595422),(492,2515288693821595332952751874785324),(498,9187573050975391776947),(502,8929061902373466005673),(504,75263934305763912670789792),(506,19647258430245742634549270),(508,12322906976431257542726),(510,8855491110951476633678),(513,114363102478534),(514,7084252339176946802719),(521,47283362340893),(522,132504104534062),(525,8265069165717538734161),(529,2974049),(530,1080911193931391023),(531,8302012229201295851673),(532,1085484072456282306),(533,65289853400915678606860424),(535,1121528814205788361),(540,16712016011),(542,94904624852840169098043423),(543,1085491219483205826),(545,13577348635934797013040),(547,11275567132),(548,1080981022584717456),(549,2031784),(553,94907466065759236446699543),(555,3813563557017258452111071658619218261641871366),(556,16644276252),(557,282280555275775397087943393298),(559,16309379102),(561,119860996235410),(562,599230082477696399194557923467),(563,133055538421906),(567,1661881594719895584),(568,1121529913046376658),(573,121510666330258),(583,10551785325185745502233),(592,9187564047073329619089),(595,100065759379479),(597,122408351372412926619615298),(599,113255469408287),(609,34156139369260888915304480),(615,1085473625350676640),(618,3732416480631746550397719739105311),(620,85767678861345),(625,7674768869354546372753),(626,8191340771957957787802),(632,83569393541137),(633,3579078226246335963158),(639,10551929440373620023313),(642,66498483964537087903039633),(643,13825802287),(645,9150639005139001606187),(652,136901614297174),(654,12416393246),(655,83568185696280),(656,12987016787981636993041),(657,1135028616763613340),(663,139101174456488),(664,128649974636591),(669,113261912186958),(677,1121527162387898534),(686,16242262243),(687,80273610948675),(691,10551947485558790660121),(694,72542670448848202592682128),(697,15973810371),(703,1071980968544755881),(704,119860592590895),(706,1621361843598065704),(708,623997044324505297010971574448),(718,71939646574234220350521511),(723,1121530463943221474),(724,1071985919098724522),(725,8265010643666360459311),(727,131406874632330),(728,71939757259224254481219755),(729,71939794188743398278160584),(730,1058469622188753101),(737,16644980823),(738,932345738448478343),(739,139104664576182),(740,16309239976),(743,73450287164279157398061194),(758,9335173999871179284649),(759,133605831164072),(760,999846400638591007),(764,12765628834750780792858),(765,131955220676655),(766,16241057822),(773,136903694819512),(777,1121527164266995881),(784,14020088512500382261301),(785,13724918087124272185396),(790,12349530280),(796,114857140170669537115316284),(800,1837534626315943990),(803,20771479611373918284407259527203119136),(804,8377184878184582828580199610146858),(811,131957033476281),(819,16712016099),(831,76473561182725834091962556),(834,83572548182049),(835,8781650092566124880007),(836,14499438098204019736582),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,940910601039015841510602686524),(842,3023169),(843,3514655),(844,3547451),(845,1445724207648178236),(847,100615380738099),(850,3449113),(853,117570471193471488694116358),(854,3383583),(858,136903694680231),(859,3547423),(860,14499591230488700059682),(861,14794739135668052885538),(862,14499591248083033849922),(863,1801505829296980022),(864,16644177936),(865,50180385215554181418736295569766285346),(866,9298276025712023183453),(867,155186539079191546771280519075977541050402),(868,309514329630138465305336471574),(869,3186987),(870,1925150),(871,1445681871819456550),(873,3481903),(874,927847080649809937),(875,3547439),(876,614054529363309102598229131288),(878,36272091640008663909163026),(879,111612712575115),(880,1085484072456175761),(881,29319845686869884500394006),(883,3383611),(884,3416379),(885,7674638254519522304135),(887,1135044011537268920),(890,80273610948709),(896,3547457),(897,111234162421339913628229664),(898,1765477032278016054),(899,14647165200672710262850),(900,11585037196439035723823),(901,14942313105852063088706),(902,15052993570294320398402),(904,3318087),(905,7674768860558251925640),(906,132503030603862),(907,3219787),(909,138548129792047),(910,13577312602188029632529),(911,13577366650333239771216),(913,3481935),(914,3514703),(915,1080943078694838302),(916,1067475172176052429),(917,37782510941182860168790047),(918,3383639),(919,3449175),(922,52174511276858908223245567086349860904),(923,12802603372845937917984),(924,2842911),(926,3514715),(928,130307833077937),(932,279807093454708262015361998880),(933,3219811),(935,80273610948638),(936,1089951383434608754),(938,11677196305),(939,14631108698),(942,297137347420929252496962289698),(943,1634842402890383392),(944,3416427),(946,534845714274322056791045767302),(949,129205167055014),(952,1080944184179867760),(954,616566981956874076480680198176),(955,136355885498585),(956,11745452199),(960,297140974714950986839901093940),(961,1982519),(962,702641815480746012),(963,1116972981198831736),(964,1053922586415644778),(965,26296350451642499535708185),(966,119860996235443),(967,136353266655263),(968,837771247530205330),(970,3416445),(971,1418702609883955260),(973,1094498968896159890),(975,3383659),(979,1466536),(980,113261911916591),(984,1089973376754573481),(995,11275534360),(996,7343049349592778218679346689310730),(1011,92365486563353),(1013,11806208973589243494429),(1014,1071980970021150855),(1030,702640709861367836),(1031,846779546028187787),(1047,133054732099662),(1048,34155991763780352463994912),(1050,819735405792378934),(1052,136349643104280),(1054,864771402066083904),(1055,113262181335098),(1056,1071984268556034183),(1057,927821796849270862),(1059,1376342),(1061,16644243480),(1062,8855491099955487432747),(1063,1008886590141939808),(1064,1288114707726852118),(1065,8633918497494601515146),(1067,111225344855148633803726895),(1069,34156139261156903793066016),(1071,9335151511563212128460),(1073,16912810108),(1075,122059751022727),(1078,8966135548799832473746),(1082,5801279234161369998748403661799455),(1083,1794255),(1084,1089951383434608727),(1085,136903694557337),(1087,12282323111),(1088,129207314800838),(1136,2312358119223893354409706884513798),(1184,106115288719390),(1189,13429788191944845393964),(1190,5387097863744825974815),(1191,8855301942176215605295),(1192,12322934001327489499206),(1193,121510599205058),(1194,1071978770998051017),(1195,2629919),(1196,1445673074652561430),(1197,56825417187140972361957516),(1198,10551947470165694996502),(1199,708176663915671775896394014742),(1200,101167351931015),(1201,8264979067335235330075),(1202,133606435258566),(1203,3383599),(1204,12986944725439260139551),(1205,927847083938291759),(1206,2892091),(1207,1103497920874348738),(1208,100617260703894),(1209,130857723322563),(1210,626472924366164548418442690754),(1211,9150666055327558467782),(1212,869290945887281238),(1213,8781650092016235274438),(1214,131951059927119),(1215,954878033860771985),(1216,136904365957321),(1217,7158165463548002771082),(1218,11806425149669892284448),(1219,62871559003799853940744332),(1220,12349530279),(1221,34155991763778151360233489),(1222,16644489303),(1223,2031798),(1224,8043627195683594010770),(1225,8965991420966902775942),(1226,10552217703737335218207),(1227,13577348635934796931113),(1228,102816283074587),(1229,2629947),(1230,113261912186927),(1231,136352327458880),(1232,309519165923789313518227292177),(1233,1071984269831102639),(1234,1139547611231568050),(1235,37782916796570231252451357),(1236,1121528812326477910),(1237,80273610948694),(1238,3514721),(1239,1094478076094898330),(1240,1445708812874547232),(1241,75264598411048771732709542),(1242,72846082666524208289546393),(1243,9298023807094353002650),(1245,3383643),(1246,2892123),(1247,76171292618135405923106970),(1248,2580767),(1249,3121499),(1250,1134987379708313724),(1251,9298028310144627245212),(1252,1139534415615557826),(1253,8191345281055680061597),(1254,107214867234971),(1255,122060556427459),(1256,1116992773347090489),(1257,16913465468),(1258,1116976276310319127),(1259,1117005965338992671),(1260,12886392896),(1261,1490974),(1262,8781668105863512318086),(1263,8228112648619571208256),(1264,309519165923789311318331490321),(1265,2892119),(1266,1089984367172116511),(1267,16644833376),(1268,14315123807345938333762),(1269,16644522042),(1270,2031646),(1271,123709622239385),(1272,16643448862),(1273,1135044011536875689),(1274,1139547611231617208),(1275,139104933011624),(1276,932351238019489839),(1277,136903694671958),(1278,16241918016),(1280,133606502391978),(1281,15973753039),(1282,130854166069423),(1283,3383631),(1284,3416411),(1285,1139547611231748312),(1286,136904834941014),(1287,1121520015226888345),(1289,990912328639307915),(1290,127556637876399),(1291,130854837215407),(1292,8191291231261269811339),(1293,1134992872366907451),(1294,8929061886975671803965),(1295,15973703887),(1296,15973507238),(1297,104576695564619044209549341),(1298,1067469673946742978),(1301,100616656593031),(1302,1071962826468614313),(1303,1134990677303369817),(1304,1085498366644265136),(1305,3481969),(1306,136905573720233),(1307,1135030266030686301),(1308,1080987070167130256),(1309,309519165923766777377276010522),(1310,130853629116465),(1311,6494024117452704669832),(1312,34156139382775536758947882),(1313,9298244511517399384240),(1314,76171219038350532601577641),(1316,14056981996249688064074),(1317,1855518784631537696),(1318,869295894964707473),(1319,19647258443769736931311642),(1320,2028448957264014187361744988487686),(1321,16644784218),(1322,1982646),(1323,927825089276403736),(1324,19647258443765338347929626),(1325,9298028310144627376284),(1326,12953510056),(1327,9335137998014409965762),(1328,873796744135131270),(1329,1071985919098314891),(1330,73449401725068866288173190),(1331,123154966773807),(1332,16241721465),(1333,1121502421430018193),(1334,1071985916481233065),(1335,9298262516566905512115),(1336,279805884528888647386187292704),(1337,101167351906343),(1338,1071952929924366481),(1339,869295894494945425),(1340,1080977169931051089),(1341,122060489121946),(1342,1085491220020134095),(1345,1080969476101775534),(1346,14020088508102268911676),(1347,15973351599),(1348,1071980420332642505),(1349,13577366650333239574576),(1350,1013431426891710658),(1351,7084252354570109820987),(1352,121510599155912),(1353,1103501219409232066),(1354,1121520016837673154),(1355,7084387452663326171179),(1356,8781650092566124912779),(1358,1121515066820534441),(1359,136903694622889),(1360,1071985915675852939),(1361,136903694672011),(1362,66801195268999683409158331),(1363,34155991687204313848217632),(1364,1094477526070509718),(1365,1013431976446238880),(1366,136905573728361),(1367,1094477526070542490),(1369,1013431976714641568),(1370,842259452384034902),(1371,12765709898993713274909),(1373,119310837670022),(1374,29319845722916825407553568),(1375,1099011914909311159),(1376,133605831188693),(1377,8966135555399117086874),(1378,136905573990569),(1379,819750799357165599),(1381,7674642764716689203340),(1382,10551929440923711389721),(1383,1094498968359362743),(1385,119859318161564),(1386,130855911104678),(1387,1292566082363932698),(1388,1139547611231617225),(1389,70730351792736862400528588),(1390,11806479192865420607517),(1391,9298239962829606625341),(1392,66497856896835771717288075),(1393,139104932995265),(1394,13356005721448725102666),(1395,1121528814340014256),(1398,869298094524833945),(1399,1013429226861772953),(1400,104576031414278396255133725),(1401,29319698112917294823981078),(1402,10551803340134145040406),(1403,12765709902292852490266),(1405,12550733978),(1406,9298231000168224358535),(1407,14020088509751939129436),(1408,13577312604388730871887),(1409,133605831123122),(1410,1085498367248097449),(1411,27808651491857247890653210),(1412,1085473625686147217),(1415,8966189605742343471304),(1418,309517654397557380915957006361),(1419,1589839395724034140),(1420,73450914385104509913620614),(1421,8302034751047790174353),(1422,111225787599529900205940815),(1423,73450951463258936370118850),(1424,1121530462130856089),(1425,1099011914909565140),(1427,130853696299177),(1428,1139547611231748280),(1429,136904768421977),(1431,896317493198766215),(1432,109413756493959),(1433,1121523865061089449),(1434,29319845736439718850330655),(1437,16175161566),(1438,10551929453568162258970),(1439,596759038582105025218346549442),(1440,869295345343209638),(1441,950360688727310483),(1442,1925342),(1443,1121527164267331753),(1444,7600761188634916823101),(1445,1121527164267061417),(1446,9187491977934554128578),(1447,37783212016548400826384464),(1448,8781695138457936527554),(1449,1071980970021085319),(1450,136905574195416),(1451,1058467972183089291),(1452,1139547611231781084),(1453,1855536378965262368),(1454,11677589535),(1456,9298253519816232632522),(1457,623997044324505276120183537833),(1458,1121523865061171369),(1459,1071984269831315657),(1461,626472924403076050965243756749),(1462,9298276039463033012434),(1463,72846451601411730667274434),(1464,1121530461929537689),(1465,74054712901327310658183185),(1466,76473561182725834091962572),(1467,1139544312227045589),(1468,9335151509363584729282),(1469,136905372827856),(1470,1585381974309797920),(1471,9298276039463636992210),(1472,4612172457219889520669),(1474,101167352135815),(1475,1071957328373555345),(1476,133606502392010),(1477,68010268698602297624223938),(1478,1818831),(1480,1974494),(1482,1013431975707648145),(1483,1121529914053034197),(1484,616559428347343398083389521968),(1485,309519165813032273038830600224),(1486,138554908754137),(1487,134156726722611),(1489,1085496717980950733),(1490,1085473625417711761),(1491,1121524412534620214),(1492,1121530462734844057),(1493,1589806406616678432),(1494,8670960626972128403595),(1495,130857051955366),(1496,76473524203656097062863002),(1497,12765583798204147130397),(1498,8892402627796627038377),(1501,8929224051753676865738),(1502,72846082666534654858248352),(1503,2031858),(1504,1135039612953829577),(1505,1094477526137757862),(1506,65289816507427531120648328),(1507,2434178864865468816020628893401122),(1508,1441253589946695712),(1509,995415927595483293),(1510,76171182144862937690120394),(1511,1401000),(1513,8781695138456325701800),(1515,1121530463204958401),(1518,8781695138458674774210),(1519,1121515617918664857),(1520,1121502421899804825),(1522,1089950282311655455),(1523,11806479192865622130720),(1524,12765561280206010277917),(1525,11806479192865622065184),(1526,927827294809219100),(1527,8670924591577570017474),(1529,10883876259756947619846),(1530,136903694672041),(1531,1121523865061040297),(1532,309514329630174497402702397472),(1533,936828446482432033),(1534,119310837670039),(1535,116009685147786),(1536,113262180384815),(1537,1094498968963268755),(1538,133606435135689),(1539,67103463572353292891824282),(1540,130853696299143),(1541,123616834470152191827386402),(1542,5050916750343899878843975983390752),(1545,4612122915974116933661),(1547,75264598438093461590319316),(1548,1094477525197996179),(1549,9335174031210079535316),(1550,873792346357121158),(1551,309514329630138468605683433504),(1552,1094505567106973866),(1553,11584825526706189361181),(1554,1139547611231355049),(1555,309519165923712737481087778833),(1557,123615100291544634567647238),(1558,114859759342597481028821024),(1559,37781330205425513064038426),(1560,1013431425616593053),(1561,68010268680583500262817949),(1562,11806208973589042167833),(1563,819734302320672799),(1564,12215189558),(1566,133605831155925),(1567,1139513521471725722),(1568,133057014005847),(1569,8043708243427744768027),(1570,133606435135701),(1571,119861331779730),(1572,8781704123664878059658),(1573,1085498363825406097),(1574,1071984269831037097),(1577,869291496448458905),(1578,106114214731921),(1579,1094478076094660755),(1580,68009715179155706009034897),(1581,96768768688297),(1583,106115288473654),(1584,954876934147858626),(1586,132502963740842),(1587,101167352111254),(1588,6567734513308464062525),(1589,1071963375687499910),(1590,8781668101465398689926),(1591,136351119966239),(1592,11806208973588706598929),(1593,67707557569739948162424879),(1594,71939757254709658328088714),(1595,1071976021816295590),(1596,8781636581217151762586),(1598,76473561110659443088392348),(1602,134706416558269),(1603,1072111691360620170398830813226),(1604,1121528814340161702),(1606,557140121215843507535409840285),(1608,9187564047075276095689),(1610,102259883458577),(1611,13825605679),(1612,68010268680585698883141777),(1613,123151745409071),(1614,123158188392481),(1617,13825851536),(1618,1121530463204548777),(1619,14631223386),(1620,16912924796),(1621,15033876576),(1622,7600923311624432263215),(1623,9298240007917839073450),(1624,8117274542246028476477),(1625,113262583087151),(1628,7158205993745558921362),(1629,12483625018),(1630,130853696299176),(1633,1376286),(1634,12886278208),(1635,824256600088977543),(1636,1135043461848514738),(1637,1085464278964977830),(1638,1071980969953902726),(1639,1094505567106941094),(1640,1094505567107219622),(1641,1071958427885191337),(1642,130854300278953),(1644,72846562326919316359364784),(1645,132505715417264),(1647,128105386942614),(1648,27381350499),(1649,68010268631032906560807060),(1651,1139547611231781052),(1652,122059683872966),(1653,1139544862251368636),(1655,1058448728514551943),(1656,1121502421899878560),(1657,1053911039865626654),(1658,623994626362158556972380971179),(1659,76171219011303095710113958),(1660,1013432525933666450),(1661,1013426478418247825),(1662,1071953480082710663),(1663,1004399485672153223),(1664,12987016787981905813536),(1666,1139516821147680944),(1667,13355929156955920621615),(1668,136905372827824),(1670,132506722107568),(1671,72846082666534655126831298),(1672,11812593799),(1673,1013416030842986649),(1675,8043735295270669844679),(1677,1013423729169260689),(1678,1085495067438088337),(1679,1121502422369714342),(1680,9150422813659485626426),(1681,1117024664621293736),(1682,1121523865061171383),(1683,123155503849561),(1684,136354475475033),(1686,869295345208991904),(1687,869295345141883040),(1689,12282355882),(1690,8634085116382599127127),(1691,1089973376754573478),(1692,76472675504782428916056208),(1693,132504104607774),(1694,16308322334),(1695,15771574302),(1696,130857521504425),(1697,76171514199768713148104873),(1698,1044958271201542233),(1699,76473745663669671273382044),(1700,58639839069350577686372486),(1701,1818799),(1702,981870484633411611),(1703,8855364996965891448886),(1704,869294795520090166),(1706,100067236249654),(1708,927841588460568607),(1709,12987016787981637378080),(1711,123159866613912),(1713,309519165923789313519502458912),(1714,13356005721448725102634),(1717,9150666055327558205606),(1718,869283245211238416),(1719,7121168354119737008158),(1721,134700376170642),(1724,101167352135855),(1725,130854837166255),(1726,16644374648),(1727,15033327712),(1728,13355924648408021327914),(1729,981870491076845706),(1730,1013430877135913114),(1731,846779546229465235),(1732,9298276039463032807607),(1733,1094477526137757865),(1734,1013430876397756576),(1736,1859752),(1737,873790697894920326),(1738,11275657350),(1739,138554908754131),(1740,869298094524981417),(1741,1121502422705234089),(1742,8043694750228364476572),(1743,15101190319),(1746,102815747080346),(1747,129758144315562),(1748,106114886017169),(1749,1094478076094898346),(1750,1094477526137757831),(1752,102816283967549),(1753,102816619552907),(1754,136903225057464),(1755,9187491977930661314694),(1756,9298262511619103187123),(1757,123710024581167),(1758,828762948696760467),(1760,1071957328440713385),(1761,12282388647),(1762,12349530262),(1767,8892402627797768069296),(1768,1843407),(1769,942110),(1770,76171514204269011489194167),(1771,7651278878),(1772,1071981518300504234),(1773,136904432885943),(1774,1013428677307007121),(1776,13825802318),(1777,12215189619),(1778,136905574195384),(1780,264946977058585753522872246294),(1782,15033761888),(1784,136355684024416),(1785,85768014356507),(1786,119860592590865),(1787,6862891406993494630427),(1788,1008885483583037465),(1790,16241721458),(1792,16242032718),(1793,132506722255014),(1797,1058448729051619463),(1798,1008919572671488031),(1799,123159127523375),(1800,11806425149670160719904),(1803,138554573168781),(1804,136903694753961),(1807,109412398870107956040917039),(1810,869298093920878737),(1811,138555110088899),(1812,1099011913835569335),(1815,9664380975),(1816,11678122070),(1818,97318524297302),(1820,123315045737123898500644930),(1821,8781708649257690808459),(1822,9150666055327558262950),(1823,5772009519),(1824,13825130543),(1827,1288112508703596570),(1828,129205167120559),(1830,8597119597583875178641),(1832,1121529913650045097),(1833,1121529913650045014),(1836,68010268680575800996765841),(1837,132503030849622),(1838,68010268581477917295583377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c25f8d911879 0x18721d1cb2913ea 0x12ba2acc2af0ae2 0x62c1e8429d853a) (w 0xd04132819a8317 0xa72354c32b0686 0x15c4664429d93f2 0x29343544845855e)) (q (w 0x162c52146a984ca 0x1edc08a87ac9373 0x35f24ffc15b00da 0x2545c84a1194d2) (w 0xb4c6ea4a27865e 0x6e40048d929453 0x163c1d14a47801e 0x2e3425743a39652))) (q (q (w 0x1c9c52687e894d3 0x16fc54589a7047e 0x2d144124a4d904e 0xcbc04a82d3149a) (w 0x209c20b882d1026 0x272526c29d1036 0x18844cb81a70486 0x20942df8e1f1516)) (q (w 0x293441586351a7e 0x1d143cf8a330f2a 0x105c29c87430e8e 0x208c4058a27104e) (w 0xa7440d8813105a 0x90e5358cc2813b 0x39429686a91985 0x1e9414e8941053a)))) (q (q (q (w 0xa74072809d09e2 0x1d1c5198a4c813b 0x34942c388271a02 0x27424d84ad1056) (w 0x325a310c29d1036 0x188427d87e90486 0x274256882b105a 0x90c3d24621853a)) (q (w 0x20ac310817509e2 0xa74072809d095a 0x18d4415409d93f2 0xe8e16983a28487) (w 0xb4c1d187b11985 0xa7429680e5013a 0xe8e6f982ee813b 0x27614e809d13d9))) (q (q (w 0xbfc15880a71839 0xa046d681790602 0x374c41444ad9032 0x274256c4ad09e3) (w 0xa744a0829d0a5a 0x4c0d48d1e813b 0x3c0dc87a70012 0x2e345fe8576853b)) (q (w 0xacc68f865b0c22 0xa740e38e190b1e 0x295a310c32f012a 0xcbc04a809d171a) (w 0x25065c68c969017 0xcbc04a83430322 0x1a0c3d38844932f 0x188619780950c42))))) (q (q (q (q (w 0xf3629686a90799 0x61c1a382651281 0x18841e689970656 0xf361978095013a) (w 0xa72310c16f0145 0x1ec450883cd0f62 0xcac1b143cd879a 0x25434146a98322)) (q (w 0x10845454845865e 0x321c41387a50efa 0x330c11f8d3b04ca 0x8145768347060e) (w 0x20b404e87c5030e 0xf34409845f104a 0xe3c5b98de4830f 0x209c39389a0871f))) (q (q (w 0x1aa427d87a5071e 0x1fa418a845f104a 0x61c4f6882d1026 0x13c41e6809d0f8a) (w 0xb3c3e34187879a 0x61e04e818705a2 0x1a0c3e285e714ad 0xe3e04e832f012a)) (q (w 0x24141e6c06f0f7d 0x2ca42c789f689f7 0x2e344eb46a985a2 0xe3c354832f012a) (w 0x2e343c74727830e 0x1c9c321832f012a 0x250631d89e48e4f 0x250416887b1108d)))) (q (q (q (w 0x1ff2422c8450bce 0x21124cbcaf512ba 0x2efa393c38f0e4e 0x1aa42fe48458c86) (w 0x1c9c0c3838f103a 0x2ffa0c3c72713da 0xac43418559001e 0xe3e5e181c70502)) (q (w 0x2545c68941095d 0x202c168838f065e 0xe3e1978095030e 0x15660e381f30ae9) (w 0x2743e282d10959 0x2761c7852d030e 0x61e3f084a31221 0x229a1c7cd35121d))) (q (q (w 0x269a256c7cd0946 0xa8c01c45fd8b7e 0x8bc4a742a38202 0x1c9e2ed8b048d53) (w 0x32a405c5e11841 0xc8c65d40cb8536 0x62e0c5802c9283 0x12824a7c5e91345)) (q (w 0x178458744a18bba 0x268e0548d869343 0x37624d3c3671369 0x17a450249b58bd2) (w 0x27e6340823a93af 0x31622b0c5610eb9 0x158c1ec475d830a 0x158e0c28e5c87b3)))))) (q (q (q (q (q (w 0x301a2f6c2d70bd9 0x6c41124a2794f6 0x29365718b62844b 0x2dd252bc55b0c2d) (w 0x176c6064a7f8c52 0x2a6e62089109503 0x2ac6330862b097d 0x249a55cc2651a59)) (q (w 0x374464b4ac98b7e 0x2ba603686c095a3 0x185a575c0c715e9 0x34844534aed86ae) (w 0x2be604e8a66914f 0x12ce2a784b31779 0x28a21c3c3870539 0x42c51d4a2983e6))) (q (q (w 0x4c0d48ccc9477 0x6a60dc8009001e 0x12943ef4b059b22 0x17a400e47df921e) (w 0x35aa586c6831617 0x72587c1cd0bd2 0xe8401c4b1193ae 0x28461678a108743)) (q (w 0x1052587cd91161d 0x38340bc4415899e 0xbbc5cf8be8899f 0x25f2589c6e71376) (w 0xb3c3d8497d832e 0x2cb618a8c22964b 0x1fa440f84f51475 0x28ee4138813104a)))) (q (q (q (w 0x206a59bc2d1068d 0x1bc3d6487590ea 0xd1a5afc8a51673 0x353440f4b6384b2) (w 0x13ec4154b699be6 0x1a0c2f38e0e89f7 0x725b9c01d013a 0x2dcc0cb8ad195a2)) (q (w 0x2b465688b7296eb 0x37445688ab90a0d 0x352c5b98b75003a 0xabc11a82fe8a0f) (w 0x9fc65c4ab98f4e 0x2b460e682af13ae 0x20525b9c1ab195d 0x6725bac05701de))) (q (q (w 0x22e047808b00ba 0x8ca0bfc17f0f5d 0x474513419d92d6 0x2e0e02e808c92d7) (w 0xcda5c7c41707f1 0x1c044c246cf8d9e 0x11be23785f69727 0x11bc3a6864d1725)) (q (w 0x2612326c24b0a72 0x192c32785f70d2a 0x5fc3e7464b8496 0x2d40c280f882ff) (w 0x193e018801281f3 0x38ea202c4051029 0x6140a64215842a 0x5ec0b887e8829b))))) (q (q (q (q (w 0x206a202c4051727 0x1d3a5cfc8bd02e2 0xbc25d0c83d02e2 0xa0c6014bb78a16) (w 0x2ef62ee840a9773 0x8da5e8c25d1b81 0x177c5e842378382 0x2d0e0588b4297a3)) (q (w 0x18725eac30d05e1 0x1e82056c0ad015e 0x206a0c1c1830302 0xbba5ecc8250bf2) (w 0x1bfc37683350d3e 0x1bb613a87088d3f 0x2f6e0e585eb1891 0x2f3a5f1c1690fa9))) (q (q (w 0x2fc611d823d03de 0xc12601c3fd0cd1 0x165c5994c078422 0x340918464981b) (w 0xeec09184e088cb 0xf0454c84e0981f 0x304612585f29533 0x305656d83c509b5)) (q (w 0x119260ec57f0f61 0x32c25344658782 0x7f46d886688197 0xdc422e8ada894f) (w 0x2dce0d78b729843 0x225a611c31b1509 0x1c7644587ab0e3a 0x19825ddc3bf1775)))) (q (q (q (w 0xf2c2054c2985c6 0x310647483729877 0x21b2610ca8d1841 0x313e1ac8357002a) (w 0x382628c0bb01f5 0xb044424c598b96 0x5b40b187a28583 0x318e03787b698bb)) (q (w 0x257439c8115098d 0x1f6c6fc882098f7 0x98465146858d0a 0x2e7e5cf88fa84c3) (w 0x249e4938171118d 0x31fe40f81711181 0x2c1a493c9271049 0x1ff2640c3ab1be6))) (q (q (w 0x2052641c81f02c6 0x322e3f987cf02be 0x2c1a3e1c1690f85 0x14ca647c10b062a) (w 0x5a445d4533937a 0x32061028c80937b 0x1ee2649c06f0f5d 0x60e0c187db02fa)) (q (w 0x290a3dcc03d0d05 0x31fc48c4c9f8b0e 0x328615b8be698ff 0x266e177899b17cd) (w 0x1e4265ac5931665 0x3442fc47918152 0x270c2fc40d18b7e 0x1ba415f45f9950a))))))) (q (q (q (q (q (q (w 0x19642b48616857f 0x270e67988268ad3 0x33c265bc18f054d 0x2c3254ec2dd153a) (w 0x58c3e14cb980fe 0x2b2656489288f87 0xf4a65fc25919e1 0x105c48f43d38b7e)) (q (w 0xb6c5b14cc191f2 0x335e1d58ae496c7 0x34ca58dc4411635 0x192c3264cdd80a2) (w 0x19361868a4a8c97 0x230c3ff81631041 0x8fc5884405880a 0xb16162868a8fff))) (q (q (w 0x5fe0c1817f1185 0x186a0c1c161002d 0x1a0450b4a4b8cde 0x326e64d801c942f) (w 0x2c4a50aca150039 0x5cc3f44b138216 0x5ce64587c30f8a 0x233a5a4cb49120d)) (q (w 0x123a404c80902c6 0x176c4dc448f8212 0x29964078a649373 0x6aa645c99310a5) (w 0x36ac4d78051022e 0x31ae0048c6a99cb 0x1682676c117035d 0x168648388ff07fa)))) (q (q (q (w 0x152e2f481c30a95 0x264c08b81ab05fd 0x184a532c80f14ca 0x46c67646138bd2) (w 0x2b26564892e99db 0x1e92679c2110355 0x20aa0bbc7e902ee 0x2042681c92d02e2)) (q (w 0x36aa685c89102e2 0x5da68ac9af00a2 0x9d4527417798ba 0x73463382b5056e) (w 0x34665f8801c98bb 0x21f25b2c59316c9 0x2bb2690c90300fe 0x17441b98aed86b2))) (q (q (w 0x2042692cb590c4a 0x323a062c0c50196 0x273453d40cb89ea 0x29ee2a2865c939b) (w 0x323e0ad895d1bed 0x17dc2fa822b0ac1 0xcdc098815a9a57 0x1df415087010d6e)) (q (w 0x105c2fb8831154e 0x34b618d866a954f 0x293e15282a1149d 0x53a19ec33d0e99) (w 0x2d142ae4d3180ba 0x8fc1268b109a6b 0xcdc70887fe9a77 0x20a46e889e48fff))))) (q (q (q (q (w 0x319c01183829a7f 0x2fd416b854b096e 0x1e0c44c8dfd1aa7 0x34fe69f801d1ba2) (w 0x163c5fa8abb0aed 0x2d142ae857a9aaf 0x319a6aec1d10702 0x17a46b0c1cd17e2)) (q (w 0x34fe69f8bbe9acf 0x226404e824b1195 0x35a669f892b0f06 0x116e235848d08b5) (w 0x1e0c44c8bf51bf9 0x219c1e0875088d7 0x35c629485e7080e 0x11ae24d846b0b85))) (q (q (w 0x198432e859112dd 0x7345688d368b87 0x24ac04e801d11da 0x226446582d31a7e) (w 0xa2a4b7cbbf0f06 0x73469982af0422 0x8c2a580088517 0x23b40e682af14c2)) (q (w 0xa2a476c7831132 0x1e0c44c88ed001a 0xa2e3c1889918ce 0xa2c476c2d71bf9) (w 0xfb2145c7831132 0xa2c5df43ed83de 0x372568cd210517 0x20a2690c005001a)))) (q (q (q (w 0x34fc4958d3782e2 0x34744f24d7592de 0x35de414828b10fa 0x161c6bb82691bf9) (w 0x26c24c4d77977e 0x34ac0da838b075e 0x11bc2fa81e30456 0x114424c438b8522)) (q (w 0x1c4438583af06f6 0x115c490445180f2 0x3642048d7106ea 0x6d416387e3007a) (w 0x1074228875b044a 0x1e4039838b083e 0xce419b815b0522 0x1c0435b872d1466))) (q (q (w 0x24cc3a687430e8e 0x1e0c44c885911d6 0x179c6b4863712de 0x20a4235807f1206) (w 0xa2c43e80bd1aea 0x294222bcd3f1256 0x248204dc46d0136 0x1c3c2948689021e)) (q (w 0x23ac1ba837b0812 0x24821bac90310b2 0xdee049810f1ae2 0xbac236c1d90465) (w 0x38e4112831d036a 0x1a3c1d786f10eb2 0x4c41bd80030d12 0x28cc19c83370522)))))) (q (q (q (q (q (w 0x1ccc39887010dae 0x1cc04d83750932 0x23ac499815b00f2 0x35a431b896f10b2) (w 0x2f403f89030bce 0x107c29a828b10fa 0x11ac22b8539083a 0x34fc4958d751052)) (q (w 0x2484279831c8007 0x19944a58d71040a 0x1f8c2f9823301b2 0x6d416381e303b2) (w 0x1bcc3ad876d044a 0x2164475893308a2 0x240c31b87831132 0x107c29a80bd00fe))) (q (q (w 0x11ac22b8539083a 0x1cbc69f892b1052 0x1acc3698a330d62 0x1bdc19b83390522) (w 0x21f46b480030d5a 0xe4b78d750516 0x28cc19c838b066d 0x1d0c3a387010e5a)) (q (w 0x103429c8af30e9a 0x35dc49f8d690006 0x24cc489863708d6 0x34fc495885911d6) (w 0x2f4145887d12de 0x20a45f288291aea 0x244a001c28b10fa 0x24cc3458207019e)))) (q (q (q (w 0x8ca04dc85911d6 0x1e0c44c822114e6 0x4c6001828b10fa 0x34fc16387b90fc5) (w 0x25bc38083390516 0xdec10341d98bba 0x76404d868b15e6 0x1cc48184370262)) (q (w 0x1b43de807900fe 0xce419b82b70522 0x25bc42c88eb1266 0x1b5c380828b10fa) (w 0x34fc49585390e9a 0x2efc2c38d1c8443 0x21f412487bd047e 0x2794175c96f0516))) (q (q (w 0x886145887d0442 0x248218ec5db15cd 0x6d40ad8113143e 0x1e403981d90136) (w 0xce415b82910262 0x1b5c35b82eb157a 0x24cc29a874d0e02 0x34fc495885911d6)) (q (w 0x1774145887d12de 0x2d2c6fe409b95a2 0x4c65bd85cb0aba 0x13b40ecc8771241) (w 0x22645df8131128e 0x103469f892b0f06 0x26c56885dd0442 0x11ac489409b9052))))) (q (q (q (q (w 0x252a04dc09b0263 0x19e2110c20517d6 0x83c2df89471562 0x21f46b48d3f05d2) (w 0x22cc53985bd0516 0x1b9416680e50442 0xe141b086cb0ede 0x34ac34586910d72)) (q (w 0x78c183822b0d86 0xcdc2fa82b70522 0x1c0436b8a330672 0x14e42be874d0e8e) (w 0x226442c893308de 0x25bc69f892b0f06 0x26c49f8d690006 0x3964a2828b10fa))) (q (q (w 0x3712107c1e30ac1 0x22640018221856e 0x3c3a8422b8f06 0xc15982fd03a2) (w 0x2942175c7831132 0x3a406080c908ea 0xbac16c87e301ce 0x8cc02081fd1226)) (q (w 0x24cc0ea81e503b6 0x1e0c44c885911d6 0x107420f89451ad2 0x14d437d86a501ca) (w 0x24fc4c286ff135a 0x25bc145887d0136 0x762020cd3f1256 0x16143ac86bd09d2)))) (q (q (q (w 0x107c47589330082 0x39420b8903083a 0x1bfc4d68535060e 0x21f404d893f130a) (w 0x34fc495896f0516 0x199433e89468083 0x30627383070b7a 0x14d406080410be5)) (q (w 0x8ac4c286ff135a 0xa2c43e8d6912de 0x26c49f8d3f1256 0x30611083388083) (w 0x25bc020877d0e02 0xa2c43e8d690006 0x1e0c44c809b127e 0x259c37b80c08083))) (q (q (w 0x25bc3c188990082 0xa2c43e8d690006 0x37f2020c09b127e 0x23b43c188990f62) (w 0x251402087831132 0x30623686c28083 0x369c27483bf1241 0x24ec475866307b2)) (q (w 0xefc6d340c98b7a 0x3244a38bf91242 0x25bc69f892b0b7a 0x7f404d893f1ad2) (w 0xa2c43e82051276 0x15840ea8dfc8193 0x35a442c80c90be6 0x240c20f828b10fa)))))))) (q (q (q (q (q (q (q (w 0x34fc49580e5082e 0x2382074c09b127e 0x1b3c01f80990036 0x23ac07482f105da) (w 0x24ac55e878310b2 0x1bdc3738d691a7e 0x25bc70886fd1466 0xa2c43e809b127e)) (q (w 0x26400d8bf281d3 0xbb436781bf007e 0x14a45dd401b85e2 0x1af423484e91242) (w 0x24ec2f985850eb2 0x6cc00d82050192 0x2164475893301d2 0x240c20e841f0f06))) (q (q (w 0x2af427380e5082e 0x259c6b48d3f1256 0x1bf451986f70dce 0x26c49f896f1c22) (w 0x6a01fc28b10fa 0x23ac01f81b103fe 0x259c6b4878310b2 0x25bc70886f70dce)) (q (w 0xa2c43e809b127e 0xfe16b87a68037 0x1b3c0dd82b3056a 0x25bc4a28d690006) (w 0xa2c43e809b127e 0x30fa001c7831132 0x159c5668805020a 0x244c3f188291242)))) (q (q (q (w 0x34fc5c6803d0a52 0x2c43a840c98516 0x272c54c8867060a 0x20144908529023e) (w 0x3244a38c1309da 0x6c459800303fa 0x2af437b84e70d5a 0x240c2f380411c22)) (q (w 0x24ac072840d082e 0x24fc6b4896f1a7e 0x2114145887d0136 0x24ac4b78d370262) (w 0x50c04440039a7e 0x1062f28a6c8037 0x3c405c409b803a 0x1340aa8153090a))) (q (q (w 0x2c608d800d0606 0x3260c98aef0aa9 0x2f32072c31b1c21 0x92c55e40e989a2) (w 0x1a046e040f189de 0x14f460689c88263 0x6c627684c48287 0x6ce13f80a70609)) (q (w 0x2b120dfcbb1136d 0xac20ecc49b0c3e 0x7342bd41db85ae 0x7fe0e38d5683cb) (w 0x14aa04ac0951185 0x36d425f41218242 0x9740f7803d0cc2 0x88634085930c06))))) (q (q (q (q (w 0x1a04115c07f1a31 0x164c65286068517 0x9a465142eb8d02 0xdcc2ca8cd904ba) (w 0xbac2a18ac484d3 0x180c2a18bf685fb 0xc1634085930c02 0x132a1b0c3ab1279)) (q (w 0x253446943758e72 0xdee0058011002a 0x2dba1c5c3e1078d 0x7f463243af885e) (w 0x161c2ed8572877f 0xb064e882c087b3 0x153a1f0c32304f5 0x2d42217c517031a))) (q (q (w 0x323c45444518ae6 0x2d9c5a84457932e 0x11ae293819e88d3 0x2c8a236c197068d) (w 0x149c58f850f0cde 0x2f1223ac55b0a4a 0x3a242c9c90066 0x156c1e4876b0386)) (q (w 0x134610985250a4e 0x14ea2b0c5271c01 0x149c23588f705a6 0xc1c13d89068b2b) (w 0x1f52332c33517ce 0x2cf4566888b05b2 0x241c28b87f88cf3 0xcd45f38665061a)))) (q (q (q (w 0xadc33c86ad0dee 0x1f5416c853a8ccb 0x22f433281690cf3 0x45423588f70b2a) (w 0x149c47c881b114a 0x21ba2cac5610a4a 0x29dc1a38c9704b2 0x8ea332c527031e)) (q (w 0x11b2365c6811af6 0x2ca419546f184ca 0x325c4378d9b1a82 0x378437886810cca) (w 0x16542b0846b0a4e 0x156c1878c028ccb 0x2ca45ee861f120e 0x1bce46986610cb6))) (q (q (w 0x1e54379858f1bc1 0x1a040b48acd0d5e 0x229408a846b11ee 0x158429288f91036) (w 0x149c33288bd0b2a 0x1f5425d80608b2b 0x186293846b0b2a 0x222a2cac1691599)) (q (w 0x2f7447b863f1bb6 0x11ac29388d30d02 0xcd44cc85948ccb 0x1bce0b487010d6e) (w 0x1da43ce84a70b41 0x222a253c90707fa 0x1bcc31f88bd05a6 0x129c15b881b11ee)))))) (q (q (q (q (q (w 0x187c2ab855b0c22 0x15843328a0b0cb2 0x19e4293806108d6 0x129e293846b11ee) (w 0x149c25382891bc1 0x3740538c8a894f 0x36b46bc82b11a42 0x240c29d89a10c22)) (q (w 0x12ec25b8bdd0c76 0x1a0425386610cb6 0x11ac29388f711a6 0x15ac5e144a780c2) (w 0x184253863f1116 0x305a2b0c52711ee 0x33e22d0c5250962 0x18fc4458acf1686))) (q (q (w 0x15842d0865d0c4e 0x184235852711ee 0x149c47b882f094e 0x1840fb8de080c3) (w 0x173a030c527094e 0x24f2235c2811b7a 0x12540ad44a78c6e 0x239457887848ac3)) (q (w 0x36622d0c00b0022 0x2ae41a045cf859e 0x1a0451645cf8b9e 0x19e60e6801c8ccb) (w 0x1bce1598bfd0cc1 0x3e237dc02b011d 0x26ac5e7803103ee 0x235c40782391a92)))) (q (q (q (w 0x1bec55a85df0c0e 0x22fc26c815d04c6 0x32f207cc15d1c4a 0x84c2ea44d998a6) (w 0x7b40488ccb07de 0x1fec19188470062 0x3e426c88bf0826 0x98c303860502ba)) (q (w 0x2cdc02140f98bbe 0x177c26c46fb805a 0xf3c45f44d984c6 0x3e4222890b09b2) (w 0x3e6131815d0df6 0x33d226cc1691039 0xc841a38cd303ee 0x136445f8b09197a))) (q (q (w 0x1f5c13185df02ba 0x105402140f981f2 0x57411780f9005a 0x1f5c0af881c81f3) (w 0x1fec1a382d1082b 0xb4021818b04d6 0xb6c20a418b82ba 0xc7c42382d18ff6)) (q (w 0x5741358b09068e 0x136445f418b8316 0x104c45f426b8316 0x32220ac18b0827) (w 0x23c1f780331862 0xf42228605011a 0x1fec40e85f10d02 0x235c13587d7082a))))) (q (q (q (q (w 0x62c45f80f902ba 0xf3c48540f98e2a 0x9ae0ae83d08317 0xb421e7c07f00c1) (w 0x9941a28347063e 0x9ae0ae826b108e 0x141457742d18826 0x145428243458a7a)) (q (w 0x14fc71a898687a3 0x104e46b814f1862 0x52c0198d4901f5 0x7a4081414b9862) (w 0x211c71a80830476 0x1a04209814b0192 0x17c446b8345005a 0x1f5c4d580b507a2))) (q (q (w 0x9ac45f881d02d2 0xb240ae82d10ff6 0x22fc40e85f100c2 0x40a041c0f904d6) (w 0x14fc0198b831506 0xd140a784131862 0x1f5c07c815d11ae 0xb443fd805d02d2)) (q (w 0x9ac45f881d0be2 0x211c5658b828297 0x1740a580b719f6 0x1fec0ae88d70106) (w 0x20740b487d705a2 0x2fea041c26b117e 0x2dc67d80830056 0x22fc40e81690fae)))) (q (q (q (w 0x235c16887fb04d6 0x18c0a380c88297 0x235c05b8cfb0296 0x5a43eb82d10ff6) (w 0x52e13588bf103a 0x40c07d80210515 0x20c015814b068a 0x17c40b480610fae)) (q (w 0x3e40ae88d7103a 0xb443fd826b117e 0x3ec010822a8107 0x1a040ae85430206) (w 0xac2f880f900c2 0x22fc40e81690fae 0xb443fd8083156a 0x32207cc26b005a))) (q (q (w 0x57446b80f90e26 0x20740b487d70056 0x1fec0418ab5117e 0x3e6135802d05a2) (w 0x57407c853f0035 0x5a43eb802b0be2 0x20c55a88bf103a 0x9ac01682d10ff6)) (q (w 0x4fc67d80888037 0x1f5c015801b016e 0x20c55a881d02d2 0x22fc016815d11ae) (w 0x62c16887fb04d6 0x38c200dc26b117e 0x20740b688bf12f2 0x2072041c01b0f6a))))))) (q (q (q (q (q (q (w 0x1ed404187fb02c2 0x59c40e40838036 0x6c3da80830fae 0x269c61884b28037) (w 0x3e627685348107 0x343209fc4af10e1 0x122405d414b8b16 0x243c31f88948177)) (q (w 0x196c3088e028317 0x3472115c1ef03ce 0x32a2135c5870e2a 0x163c5948d4501f2) (w 0x263c00d88471506 0x329c6e8803d1216 0x1e0c2f386830a52 0x22a164c8f7111a))) (q (q (w 0x18444c9865b03ea 0x15e42ba83ff0702 0x22e2f388470b1e 0x32a407c81d9048d) (w 0x10c1838323108e 0x22a0ecc98f0036 0xc040fe82330376 0x9ac16481d90606)) (q (w 0x56c24781050ff6 0x1ab44b38795135a 0x1ed437b86f90dfe 0x329c15e806d0672) (w 0xf429487d7018a 0x37442f3890b0d06 0x6c46b807f11ee 0x10c4468783131e)))) (q (q (q (w 0x22e40e822f065e 0x1fea123ce53121d 0x13b4277891707c2 0xe040d5426b89ce) (w 0xc0c62b854b0422 0x126c609421181ea 0x2ca433087fb1952 0x163c1c08bf1156a)) (q (w 0x17a44c781c30a96 0x1e0c021808b003a 0x741088847111a 0x263c44687830116) (w 0x116a108c04311ae 0x424263815b019a 0x14dc3fd841f083a 0x26ec3ca89ad03b2))) (q (q (w 0x1bdc37c86ff0d5a 0x8441838337157a 0x6c48684c10a56 0x22c00e8d4b0c7a) (w 0x336485881d111a 0x2f74082861118d1 0x198432d815b1952 0xcdc15b82a11652)) (q (w 0x15f438086b70672 0x23dc68088310e9a 0x235c06689090a52 0x352c2f4898f0036) (w 0x22343c1808b003a 0x1622066c90b103a 0x2ca407a83010456 0xce419b82b7060e))))) (q (q (q (q (w 0x10344d441d98bd2 0x2142108c01b0a6e 0x1adc19c81d90542 0x8443a681d98e02) (w 0x10c0668911141a 0x1e0c4c7801b11ae 0x2074045801d111a 0x161c0ec40cd9216)) (q (w 0xbac24d8b7c83b3 0x6c31288471416 0x84472d8a428423 0x161c0ec874d1ca6) (w 0x20742f4801b11ae 0x746a5898f1216 0x22343c180430116 0x25a415b8b2a83b3))) (q (q (w 0x1dec38089ad0672 0x2a2c123422b8efa 0x17d42de8b591952 0x14a447b841709ce) (w 0x352c4c7826b1212 0x91e44687830086 0xc1c3fd811f01e9 0x15f42c78337154e)) (q (w 0x91c3be822b0e02 0x23dc0ec8911082e 0x33413589090a52 0x263c00d890b103a) (w 0x10c045801d1a96 0x3362066c88d0f06 0x17a446b81251cb6 0x245c1458b2881eb)))) (q (q (q (w 0x184c0e1855715ca 0x23dc1d58769108e 0x3d44888ca71ba2 0x2074268818b037a) (w 0x740668d4b0a4a 0x263c44687830116 0x12ec3eb408b8086 0x3d615b82bd0cc2)) (q (w 0x3d419c87010115 0x263c00d80cd037a 0x70c365408b911a 0x3d66a58847019b) (w 0x7662768b1701f1 0x3744294890b194e 0x293448885bf027e 0x3d400d88d70d02))) (q (q (w 0x2ca46548e190936 0x196c30f888d0f06 0x29a409fc98f05ba 0x22c45f80f5003a) (w 0x263c0de881d108e 0x8ae01e84be837b 0x2f7460282479ba2 0x189c423858f1c32)) (q (w 0x2d142f085a701ea 0x22fc0de890f0ab6 0x1e0c4c788d70116 0x91c5ee408b911a) (w 0x169c5a383970c4e 0x156c5a285e112ca 0x163c446878311ae 0x350c21240f5931e)))))) (q (q (q (q (q (w 0x8fc70c8a0b117e 0x374472041bd8b1e 0xd0409f8178848f 0x15e412581e9117e) (w 0x8ac66d83971222 0x163c11f8043048e 0x3d434081bd0316 0x22343c1808b003a)) (q (w 0xcf4108413f931e 0x92c48889b904f6 0x2f5c32d88bf056e 0x30f431384811216) (w 0x1a040de813f0962 0x8fc44687830036 0x744c7858f0116 0x65c2d540f581ea))) (q (q (w 0x1ed416e8cf10682 0x92c12688f7117e 0x2e4434189110bce 0x8fc021801d01ea) (w 0x2a1a021c98f0116 0x22c11f80430bd2 0x38fc0304043908e 0x3d65ef89f48117)) (q (w 0x101c20483b518c1 0x12e458d413f92fe 0x8460fd89c9037b 0x1974315848503ad) (w 0x62404141d78326 0x37945ce82308107 0x93638e8884848f 0x1c32135ca8d0a9d)))) (q (q (q (w 0x2212164c49d093e 0x94c16242d1984e 0xb1619b8335049e 0x1faa180c5e71511) (w 0x7345e1433d82c6 0xf4664188c0868b 0x12e454884351b19 0x58c40343e19bba)) (q (w 0x179c20343ff919a 0xf861f084350a4e 0x102648f81151161 0x8ca02bc0571185) (w 0xe1c1a342338496 0x2704596438785a6 0x10563408cbc8827 0x215a1d7c5cd075d))) (q (q (w 0x1c2a212ce110d2a 0x149c01e44118822 0x12165d480dc88b7 0xa043a8863b1355) (w 0x163c143448984fe 0xa0401182ad0f4e 0x5a402b44898912 0x15e5ba87db1042)) (q (w 0x13c2247c63b0005 0x2a2a259c6ad02b6 0x270c5a744d18496 0x209c41687e909ea) (w 0x6341f844d9903e 0x32221f8cc31172a 0xa042ae84ef8bb6 0x297c1184505855a))))) (q (q (q (q (w 0x85c2e58da7077a 0xaac24480110a0a 0x14165ef80dc877b 0xaac14083bd048d) (w 0x24a45648c10848f 0x61c49443bd9186 0x5141b88974830f 0xef22d5c6510456)) (q (w 0x36cc24443bd963a 0x6a2f8c01d0b9b 0x2c234ac281091e 0x3c5fa85050a36) (w 0xa1a058c011000a 0x142463e82878ca2 0xa1c33d451b86e2 0x142828bfd0a36))) (q (q (w 0x2fd43d342878022 0x122405882870a37 0x2c6140827f055a 0xaac377858f0f4d) (w 0x1212058c2810162 0x2b7c19b4287973a 0x2d245cc44859192 0x1fc4808907117a)) (q (w 0xff45d688f88d97 0x1fc3fc89070212 0x39445e46fb82b6 0x1fc48087f9120e) (w 0x1b2c37d86ad0dee 0x92c46746cb817a 0x32b448046fb9286 0x19746cb86cb00fe)))) (q (q (q (w 0x372365c005050e 0x122400280b1141e 0x36746d3470f84fe 0x16f44e18217175a) (w 0x20b418d824b1732 0x1b2c41388150fd2 0x365c34a82470be2 0x2c4143865d14de)) (q (w 0xa0413f8489000a 0x2b82365c70f0556 0x29bc365848b0236 0xa04143865d1b72) (w 0x122400282ab04fe 0x62405c42878162 0xc0c026815502a6 0x15740ff40b98236))) (q (q (w 0x141408217179e 0x17cc54d411b8912 0x1aa42be84b30ee6 0x12ec0eb8a0f0cc2) (w 0xc0c08280dd017a 0x18ac2de80b90236 0x9fc140867b0cfa 0xaac2448011000a)) (q (w 0x2c434a82470be2 0x12dc30540b9850e 0x2c414380b91392 0x2c615584890022) (w 0x2e664284390cb5 0x2a8a08dc03d01b9 0x1408d8c0f0a0a 0x29c440a41d78022))))))))) (q (q (q (q (q (q (q (q (w 0x7fe413881b1042 0x24a440184f3123d 0x92c55e8e0c850f 0x10140ff82871966) (w 0x146c24d8307017a 0x2c405c81d7146e 0x122412385f1045e 0xa04377857d04fe)) (q (w 0x27426741ff8556 0x7fe2f880b103fe 0x1fe447d84f311f1 0x3c440f428780fe) (w 0x209c41088150fd2 0x7fc1908405050e 0xc1c05e851b0936 0x8bc05880b903ae))) (q (q (w 0xaac24482470be2 0x369205cc28104fe 0xbdc05c832313e6 0xa0415580b105ea) (w 0x3c6db8bf48163 0x1224002827f0162 0x29e420d89288163 0x3c62478e2e8173)) (q (w 0x46a0ebcb8d0161 0xfcc2e681d700c2 0x122400282470162 0xfc15940b184fe) (w 0xaa46e2403f8162 0x37c201fc0b1007e 0x299a0ebc01d013a 0x7fe1a0809d1b52)))) (q (q (q (w 0x7fe0ff85cf0039 0x1a043d38259046d 0xa040ff82f503ae 0x75e01f82811422) (w 0x75c68f81c70539 0x75c4c482ae83ff 0x2f3c19d82fe846f 0x279a123c2cf082a)) (q (w 0x740ff827f813a 0x75e0eb8237048e 0x2b0430b84cd1645 0x8de12f8a0483ff) (w 0x29ac50b8af90039 0xd040eb832b0c5a 0x18442ac424785a6 0x7cc5148b410cb6))) (q (q (w 0x18b4340824703ce 0x75c31685ed05a6 0x27441041d785a6 0x740eb827e813b) (w 0x158455b41d7942e 0x91e4dd86ad0212 0x19b4123845f1385 0x123c37b86f90f2a)) (q (w 0x10fc300427f89ea 0x161c41085bd0962 0x1dd43368b550bb6 0x34b418d861f04fe) (w 0x1e5441588151032 0x18dc37b86f9048e 0x176c64f427f89ea 0x276c22f87ff104e))))) (q (q (q (q (w 0xa1e19b823f091e 0x1aec42a87ff1065 0x187c3118de50efe 0x19b411684770aca) (w 0x4dc09a8d2d185a 0x42412386a70f26 0x18dc31d863f050e 0x77415b84f50cc6)) (q (w 0xa1e56e831b066e 0x30b41208477178d 0x1e4c00e81351a5a 0x42412389d70d4e) (w 0x20ac44d893510ba 0x18dc31d863f050e 0xcdc0ee823f09ea 0x227a143cadd0636))) (q (q (w 0x7f41d48abf0196 0x32e5008b890ab6 0x1f3c063802901cd 0x2d5415b82d90936) (w 0x231c2df88c91bca 0x1e043bf86bb0196 0xa642de861f0c46 0x19ac11683dd08ee)) (q (w 0x13d409b81350cda 0x231445c883b119a 0x76c5e740298212 0x36ac4d78d151b06) (w 0xc1c18a889f0502 0x1a8c35387930052 0x23344428815048e 0x18fc097827f050e)))) (q (q (q (w 0x130431b863b091e 0x32e36a87ae8053 0x4be45d86e10852 0x13b47148b35113d) (w 0x189c5cb88c308f2 0x23245bd812f024a 0x132a097c5bd0b7e 0x4de39e815b092a)) (q (w 0x17842ad8b4b0bdd 0x123c09788c7045b 0x221431b88cd0982 0x22f2097c8150c7e) (w 0x8b4247424796ba 0x221431b88cd0982 0x1adc09b422d8c7e 0x4de2d187690ece))) (q (q (w 0x91e2f485e7048d 0x1b44aa83f10f5d 0x22f409b85270752 0x18dc466807f040a) (w 0x9fe12381151176 0x2d342198bf504e5 0x22f42938d1b1432 0x7f402a81370756)) (q (w 0x22ec6998c490476 0x73431b88cd118e 0x9fc434863f110a 0x45439582471186) (w 0x172209bc8c705d2 0x91e0e68bc305ae 0x331413fc2d71b15 0x4bc1168137113e)))))) (q (q (q (q (q (w 0x23343f98885102a 0xa431b848f0c7e 0x4de3568e46825f 0x131c2df8719008d) (w 0x123414b8707098a 0x340420e841f093a 0x1d343ce85370a6a 0x221c31b863b0e7e)) (q (w 0x11e276863f1126 0x222a116c6130bdd 0x74563807f0942 0x70c12e8cf6850f) (w 0x2992143c58f050e 0x1c041c08337060e 0x359403787691116 0x8fc12d81fd0f56))) (q (q (w 0x155c11d823d112a 0x8b40e180410a96 0x225c444848f0bd2 0x198c31b889b050e) (w 0x33c0ad40418c7e 0x1b0c0da82010226 0x1adc19b83170632 0xfc2100c7010dae)) (q (w 0x804023889100c2 0x15e4668837d112a 0x221c31b889b091e 0x92c44488931066) (w 0x18fc44585e7112e 0x10340c6808e845b 0x1df402384d11122 0x224c41988870402)))) (q (q (q (w 0x32c2023c24b0c7e 0x2941b98e1707d6 0x2c0c2d986cf022e 0x7f410b81ab0c3a) (w 0x156c6578b191302 0x7240f580470316 0x179c11681bb03ce 0x1fc03c824b1116)) (q (w 0x225c020801d158e 0x13040ea858f050e 0x18dc44d848f0cc6 0x30ea020c63f1112) (w 0x10461c404786e2 0x10631f88110fde 0x17a40e68bf11785 0x18cc0ed85ee814b))) (q (q (w 0x2b3c3cd8b030156 0x123a0e4c281157e 0x156c24740a5814a 0x348416a85c883ab) (w 0x2abc43f8bc31552 0x806247828110a6 0x2f419a89591055 0x2f0c55482b71bb6)) (q (w 0x85c0e385c8842f 0x2fc1838201020a 0xa0431b80a503aa 0x7a45e740a5891e) (w 0x10405281c883ab 0xa433184c1091e 0x71c6c84041825e 0x376c4d985c8814b))))) (q (q (q (q (w 0x184432e412f814a 0x80630882b48393 0x220c260812f091d 0x10431b88b50c7e) (w 0xb6425d8660825f 0x179c5a58cba842f 0x22d44a7801d1802 0x8b631f88830c6e)) (q (w 0x4bc116858f1975 0x10631b8041116a 0x280449e8d091271 0x8b61ec88e8825f) (w 0x225c5d38b290b11 0x8b62f4822d13ae 0x7411689d71135 0x8b611f82510482))) (q (q (w 0x8f61b18321070d 0x2bd2128c97b0815 0x79c2b642878826 0x2f41434297868e) (w 0xb4c68f82b304ea 0xb3c3788ca2850f 0x75c2938de10cca 0xfc6bc41d78a0e)) (q (w 0x2c605882b2807f 0x9601280231551 0x2aba14ccbe31035 0xd5c56741d583aa) (w 0x2b3a14ec1ab035e 0x340d980ab0b5e 0xac40ea82b48367 0x15c405641d58502)))) (q (q (q (w 0xa040d982b503aa 0xa040e882b48367 0xac415a81e91b2a 0xb5469042a98502) (w 0x378442181c71786 0x1a0c15481b30bce 0x378416b819e8367 0x1a0c0d98dad0bce)) (q (w 0xaa61888cd88367 0x73e2f481cf175d 0xaba155c5df0c0d 0x8fc4fc40b18162) (w 0xaae2c982aa859f 0x7160e282d70161 0x1fcc40a81610f5d 0x36c1eb42f782ee))) (q (q (w 0x8562f282148623 0xc0218bc6250c2d 0x17846684301885a 0xcae1b88a7e8633) (w 0x373a19dc15f15d5 0x179c60443638bba 0xf5e2f48c4c870f 0x30521eec5291531)) (q (w 0x14a423244139426 0xf860c983e0882b 0x293208dc5270235 0x15cc234441b85ba) (w 0x10e60dc8c6a885b 0x1682232c3570b85 0xc141104469802a 0x15dc5fe8b328443))))))) (q (q (q (q (q (q (w 0x15d42f382d70566 0x3162182c58f038e 0xb6c00444778bb2 0xed61da8d8488f3) (w 0x343a091c123180d 0x289420344898a4a 0x63c2a7449d92aa 0x7403f809c8943)) (q (w 0x75c2838a17013b 0x133603786c08967 0x12cc4f6819703ae 0x28c0378cc2899f) (w 0x325c00e8d2f09a3 0x133e26781d707e6 0x133c2838681046d 0x8dc13b801c846f))) (q (q (w 0x37415a423783ae 0x4c52380090f4e 0x163c5948b2484ef 0x133e52e823705a6) (w 0x7cc32d86110609 0xd1c0f38a291a3e 0x141e11b8a5d05a6 0x146e283897d03ad)) (q (w 0x2e6403885451619 0xc5469d86cd1386 0x8dc16987e9105a 0x75c28d8507031e) (w 0x75c64a81d700de 0xc560e68ca280e3 0x1eb43e08d6d050e 0x75c1f980710f46)))) (q (q (q (w 0x65c0ae82370a5a 0x2c2038c507031e 0x8dc1698071062a 0x75c1f98507032e) (w 0x7340cb826e80e3 0xb4c058823d03ce 0x8f603884cf046e 0x1c411e8d05099d)) (q (w 0x75c04e823705a6 0x27620b85fc80e3 0x1c60388a171a95 0x9820cbc1971749) (w 0xb4c0cb81d707e6 0x65e03884b3046e 0x65c1ec85db00b1 0x8dc169807115c6))) (q (q (w 0x44282846480b3 0x1e4430d4071801a 0x28bc27687d8832f 0x75e29c85370946) (w 0x80211bc6270ad1 0x806340857f03d2 0x8f6340825d164d 0x1a041e48a630605)) (q (w 0x4a4025815684c3 0xb2c45a404b825a 0x7cc62d41298f9a 0x7b4523426f87ae) (w 0x2292169c57b050f 0xc0e40d88f9022a 0xf2096ca630259 0x1a0453a43158476))))) (q (q (q (q (w 0x164173862c8793 0x5740a9840488cb 0x133e68188cc8967 0x23ea18ac6810629) (w 0x95c3d245079936 0x7cc1f2451b904e 0x7046ed8131055e 0x18140f986008263)) (q (w 0x163c33043e58d02 0x15860e189f88a97 0x7a1e4c1c30791 0xc6c45b401f8d02) (w 0x5422b4ca1b0fe2 0x9743d3404b8096 0x7345508a608adb 0x16ea2c4cc671af2))) (q (q (w 0xf044b545a1979e 0x16ce01b8bc48b5f 0x16ee2408953167d 0xb601680590085) (w 0x185a2e1c24b0039 0x105c45840e981d2 0x5745b18c9c8b9b 0xaae12e82aa8b9f)) (q (w 0x19b461682290d15 0x176619b833503ba 0x17c63f4830d0745 0x17f61918dad19c9) (w 0x330a2e7c5cf0d09 0x11041f8460584b6 0x6f454843f1854e 0x149c68d8ddd03f6)))) (q (q (q (w 0x28cc22183328c17 0xcce3ce87990e02 0x145c2178ab31525 0x1fa40b98adc885f) (w 0x10441fc4443902a 0x69c249844f0ea6 0x207c1d58cd7098a 0x26ec3cf84430a06)) (q (w 0x1e743c98701140e 0x20b415b861f15fe 0x163450586610cb2 0x208c40b83850222) (w 0x16469e84e70c12 0x41414081be8823 0xddc2fc8813089a 0xeac2df831b1702))) (q (q (w 0x30c440f882d0fd2 0x139c40c8a8d1392 0x10420dfc059102a 0x6fe69e81bf096e) (w 0x5740bb860b02e5 0x1fa451d8029003a 0x2724618881f105a 0x1840d98301151a)) (q (w 0x16440a81bf1036 0x20744ed89ed08be 0x330a0dfc8271032 0x161c2ed85bb1666) (w 0x27b42788819037e 0xb645d4437793b6 0x110e39c85668823 0x5440c81830f09)))))) (q (q (q (q (q (w 0x27220c1c00b0022 0x145c16d8aef0b66 0x37d2227c5130a1e 0x1d5a22fc5250a4e) (w 0x1fc047887304b6 0x272422f87b70066 0x149c40f88f911b6 0x117e2a0853f0a4a)) (q (w 0x20a40fe8a4b0b6d 0x2f6417882750752 0x17c4264844d08aa 0x20545f4810b061a) (w 0x1b9c27387e91026 0x268c4c8410b9376 0x7bc0078066898b 0x144c28b8089011e))) (q (q (w 0xb2033c5410a7e 0x19c5e244c9891e 0x14f42a0850f0a2e 0x1b0408887aa80cf) (w 0x159e03787b50c7e 0x19c293837b1392 0x97421c45b380c2 0x149c2d98c97003a)) (q (w 0x31c22d9c68100ce 0x1fa4409810b0dee 0x7bc66145b7902a 0x143c28b85b3178a) (w 0x328a2d9c53d0a82 0x13446f045bb8a4e 0x8ec0f484d18a4e 0x14f45e285bb0d02)))) (q (q (q (w 0x16cc28b850f0a82 0x42c326406780ce 0x42e3f488151026 0x26ec22b8495098d) (w 0xb427385250d5a 0x2fb224ac5171be6 0x149c24a86f70fd6 0x149c5af82b70a2e)) (q (w 0xcc17b810b0196 0x149c34089c90197 0xb4033845f0a2e 0x1fc2085c011056e) (w 0x272224ac1091be6 0x1fdc4e444c79176 0x168423445b38a2e 0x26ec1ac88d308d3))) (q (q (w 0x1a043f586f71392 0xddc28b84e70a4e 0x228c4e445db8b66 0x17c40b185da8be3) (w 0x32c1bb84c70b66 0xadc0fa810b0716 0x145c29285270d02 0x32e016806708be)) (q (w 0x204c2f880331671 0x42e0338527114a 0xe2e03380330acd 0x31c437b8b13091d) (w 0x181c300823f0cde 0x1fe403087b3061a 0x139c29386810716 0xe9422f853f0a2e))))) (q (q (q (q (w 0x146a1c5c0670066 0x1e942db823f0742 0xdc019802f0716 0x117c28b85270d02) (w 0xbe085802d00ce 0x3204583839b0039 0x37cc23b88e50756 0x21e21c5c8d306b2)) (q (w 0xe41c5859913ea 0x27240058011002a 0x139c292852703f2 0xe2e28b853d0a26) (w 0xe2c34085731391 0x117c01785b3061a 0x42c065802d00ce 0x131c0198c92805f))) (q (q (w 0x149c01788bd102a 0x49c57d402f80ce 0xc44e48011002a 0x19c01785170a4a) (w 0xddc293837a8197 0x2b4a065c0cb1392 0x19c01780cb006e 0x1342017c5250a2e)) (q (w 0x38c62840378102 0x19e02c801308f2 0x1504017844f006d 0x19e0338148806f) (w 0xdc03380330145 0x113c29e850f0a2e 0xce4e48541005e 0xde6a684951151)))) (q (q (q (w 0x1abc16d8a0908d1 0x2ec0848b3d01fa 0x1fdc469888901c6 0x2c00a835511b6) (w 0x149c340803306b2 0x150428b84e70a4a 0xbc02c80430a7a 0x60c62a81b880cf)) (q (w 0x145c01780670066 0x20642278cc28067 0xbe2a0802f0066 0x10a019c05913b5) (w 0x31ea033c0590c6e 0x1f9445a808182be 0x16465340bb900e 0xd601a808e8197))) (q (q (w 0x19c1e6410b84ca 0x2bb41f280610216 0x2a7417286730cea 0x14fc01980590b92) (w 0x144c2a0853d005e 0x2ea085c5250a1e 0x2a94033894508aa 0x10c2738a9d05ca)) (q (w 0xcc0658059018a 0x144c2a0853d005e 0x42c29285170a1e 0x32ec22a808080cf) (w 0x14bc3e384471bfa 0xcc065810b00ce 0x149402c8043018a 0x19e017851709ce)))))))) (q (q (q (q (q (q (w 0x10a040c48f108d 0x123c5df88d70286 0x18dc40e40818102 0x2ec56c882a8177) (w 0x2ee040853d06ee 0x27544f58de91279 0x32e016863714a6 0x42e29285c90101)) (q (w 0x32e29280cb00c1 0xf943378aed04d1 0x139c29386810196 0x5cc29f85130a1e) (w 0x42c040802f00ce 0x2b12017c5170176 0x2ac55440678c4a 0x263c71481c708c6))) (q (q (w 0x1494287802f0177 0x14f4040810b00ce 0x13140e082b48197 0x19cc4c78281075a) (w 0x145c292802f0196 0x14f4040810b00ce 0x11d40e38a20805f 0xbc08580810d02)) (q (w 0x2040858067131e 0x24c142402f8a7a 0x348413a81a5170a 0x1a7c19b83a3043e) (w 0x248c403830d0f16 0xb04094893511e2 0x1bdc35786e90d2e 0xdc0168acd0d5a)))) (q (q (q (w 0xb0c15e82b702e6 0x692040c2cb058e 0x2ffc04989a51266 0x9d45c282af01ba) (w 0xcdc1d1821f1a42 0x1a5c186878b0d3e 0x1ab437b86af0dd2 0x22ca049c02d159a)) (q (w 0x2012065c02f1a8e 0xbc06580931a8e 0xb0c15e8173006e 0xadc2928081058e) (w 0x8fc046824c8127 0x15f419b8b6b07de 0xc342a18545152a 0x22245ac89f51652))) (q (q (w 0x1a0444c87ef1106 0x28cc0b9802f0a4e 0x32e35686f70d66 0x32c0498d471241) (w 0xbc15b82bd0102 0x149401b802d159a 0xcf445a408182e6 0x287413d8637100e)) (q (w 0xbc0408335060e 0xb456686ad0dee 0x18ec0b98525006e 0x18ec0164081805a) (w 0x23344ef89f68127 0x232c065c63713b2 0x20601680810126 0x1f2c085c5ed13ed))))) (q (q (q (q (w 0x18dc31f81278fca 0xb4040848f005a 0x1fe418688bc8103 0x50e10288fe8253) (w 0x22ea0a4c4bb0461 0x33ec064418382c6 0x60e0c187f68373 0x1b040c9825b0119)) (q (w 0x1bc13d83e707de 0x19f4030807f003a 0x204264802f064e 0x6e45c38c4e843f) (w 0x9ec340821f0d82 0x18403f801d00de 0xbc193867b0c52 0x14942e480810992))) (q (q (w 0x313c154421f8992 0x23c2126c25d140a 0x6e464b42698c6e 0x18a4126801d04d2) (w 0x19f433d827b0ba2 0xbc2938681064e 0x87c2648081005a 0x87e22280c88103)) (q (w 0x1324126c5250b91 0x42c4f640818102 0x204154c4f113b6 0xaf621f83e48103) (w 0xb0604080590b8d 0x19a161c0cd16b9 0xb0c15442db952a 0xb0e04085250b92)))) (q (q (q (w 0x74102878b0fa9 0x99c06688ff1a26 0x1fe403088a50b96 0x19ec2e483070586) (w 0x149429382c10cee 0xaa4040802d005e 0x1d5a040c02d091e 0x1bc00e87b7170e)) (q (w 0xc0c08a888f00fe 0xb0629285270d02 0xb0e66280591871 0x32cc3d78b870039) (w 0x17241928303910a 0xc9417243278cf6 0xc0c16142e580b2 0x574193862505ca))) (q (q (w 0xb042ca8acd09fe 0xb429285270d02 0xaa401780810992 0x63c13d82e48583) (w 0xaca161c02f064a 0x9ba100c1c70402 0x168c2cf850b0aae 0x348449e821d0756)) (q (w 0x17240e3820107aa 0x263c0cf8a5311e2 0x19f433d827b0b7a 0xbba10ec02d0c6e) (w 0x294c08a81c703c2 0x172415b8c25131e 0x1bdc10e8307066a 0x1abc35686e90ec2)))))) (q (q (q (q (q (w 0xaa429382c102d2 0x132404082c30196 0x49c292802f005a 0x18fc264802d0c6e) (w 0x42c2474127805a 0x49c016863f1106 0x3ea085c12713d6 0x3405380650c9e)) (q (w 0x2dc025815102ae 0x196317877706e2 0xe0c1f780f702a5 0x15542bc85d30972) (w 0x8ec3a081f304ba 0x1a046dd801d0386 0x42c0c485250a4e 0x29e017867d0102))) (q (q (w 0x29c2ad805f10d9 0x34e405a8cf90a4e 0x18a4040810b0312 0x1942e4802f0cf6) (w 0x20408581890cf6 0x6e202fc02f0a4a 0xfbc04440a784d2 0xc405380b587ce)) (q (w 0x19431485c900be 0xbc292867d0cf6 0x2040858189005a 0x2d410f85d280bf) (w 0x624017867115da 0x19608580310102 0x9a40dc8cfb0e25 0xb4017806516ee)))) (q (q (q (w 0x42c01880810312 0x18c21d808880cb 0x42c01880810312 0x40c0fb89a0814f) (w 0x6e4577836f016e 0x149c0188065014e 0x2040858189005e 0x67a032c02d04d2)) (q (w 0x172403282a9099a 0x17e02f85250a4e 0x196442816d0f55 0x17e016805f091d) (w 0x20603f8d410039 0x1324053c06713ed 0x17e085805f0976 0x1e9c5e7894105fd))) (q (q (w 0x295205bc2e915a6 0x17c05b80a705ae 0x17c05b854b0a4a 0x1a0404040f78a4a) (w 0x3ee5998a548103 0x276c085c63f186d 0x2bb416d80b5024f 0xbf40218061091e)) (q (w 0x195416b81f50cee 0x2ca205ac545005e 0x5462928c1b0cce 0x10c0abc1c70161) (w 0x2d40a8805f091e 0x149405b80f70962 0x87c17b40b580be 0x2d45df40f782e6))))) (q (q (q (w 0x6e613488d682a3 0x22fa0f0c727131d 0xadc1fa40cb8196 0x4244b882af017a) (w 0x263c5298281038e 0x3dc06589ed08b2 0xc1c0a880b50372 0x149401780b70646)) (q (w 0xaf207bc05f0642 0x3dc1b883690ba2 0x3de292805f016e 0x80408481370ded) (w 0x294c1d881630ffe 0x4de4f68459131e 0x15e210ec0250705 0x87e0e38bc303ee))) (q (q (w 0xc1c0a880b5026d 0x17c29280b70646 0x32c017867701ee 0x9a602f832102a2) (w 0xdc413486710175 0x149405b8151016a 0x1fc69e40bb80be 0x174c030859b0136)) (q (w 0x149405b80f70176 0x200a04dc05f02a2 0x19da05dc82702c6 0x54405a809b026e) (w 0xbc05b8323060e 0x26e07b805f0a4a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,1982578),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(13,704545),(14,1425454),(15,1004399485672038535),(18,1094484123408851079),(19,932345738247078023),(20,7084112724291506929693),(22,1523798),(23,139103322235101),(25,1581086),(26,524949448326766574443886280849),(27,981886983817388059),(30,123160269013145),(31,1121499123901980847),(32,7084112724291507142688),(33,1491030),(35,589330189051624737216392642698),(36,1121530462734917785),(37,544759510679549847462585991314),(43,123158188458017),(44,1581239),(47,139103322235066),(48,131956496654414),(50,7084369458605110599711),(51,1139547611231617193),(56,616566985130195992902158606470),(64,1049461320065867807),(65,8892344075502973329561),(69,1080987620593025071),(73,1523827),(74,8265145753304180457519),(77,1139534415749685313),(78,309519165923789306371334471709),(80,66498742345056558871937164),(81,11275468816),(82,15235211431),(83,139104933011672),(86,133605830647955),(88,1121499123901980838),(89,1049463520096608434),(90,139104932864223),(91,139102852178088),(92,1080987069696835665),(93,1080949679992610849),(95,1053945679448522926),(96,50180385222982426264936842372453842978),(98,12215058455),(100,68010194857576208979402897),(101,1139544311354359872),(102,122608499941545),(104,309520072839559989372977274906),(105,136355683876942),(111,12215058583),(112,71939794188743398680805580),(114,96718677764131256539545629),(116,5111771408310491263138880143728859),(118,129357461045743320324898842),(119,83569393803297),(120,16241524783),(122,76473745663660875314561177),(124,12987070831177367224352),(125,1121529363693240489),(127,1139547611231649853),(133,819734302857748511),(136,136902688039065),(137,122407096840658888262115334),(141,8228180197664971964550),(144,8265145761001031032979),(145,986391134678147211),(146,1121529914053107925),(147,100065222516815),(148,7600923335263932358715),(149,1013426478418354370),(150,71939757254718454420955282),(151,73450951197518514231312490),(152,75264598411070212209500329),(156,136901479833735),(158,100065759387672),(159,71939277607844043455742097),(161,8634004010904221769771),(162,9187577550176569983128),(164,1121528813467402393),(165,132505111232681),(166,56825306493165181198278796),(168,139104463102175),(171,1121499123901980841),(185,105563586494497),(186,85772108308513),(187,85771571175457),(188,1008912432088178718),(191,1008911879848984609),(193,878307490922766367),(195,1080987066072694873),(197,15704965226),(203,9003105598140916899991),(204,1878069771875614780),(206,91281500304216125042147366),(207,16644685902),(210,282280554095039643588122443794),(211,23757471843),(212,130857051996328),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,12765709902292852555850),(217,1094496767792570446),(218,14905419600110310195234),(219,873791246241448070),(220,2031811),(222,1013431975439179921),(223,1094506665947668510),(226,1121499123834757255),(228,9187573048225874510003),(231,124258304254087),(233,819750800968704134),(234,1094477526070411414),(235,871585958027008451779867836448),(236,37783211994024354503131168),(237,1121496924475957398),(240,136355616932009),(242,1071980969417171119),(253,8302034753245873905809),(255,1099011914909606109),(256,9039999093434960126102),(259,14351864145614343323654),(261,9298280541963685699792),(262,14966718639),(263,36271648728984866989113378),(264,9335065933272002535569),(266,1058470171944280203),(267,1121523865665069209),(268,102266259726474),(269,128654538793098),(270,8966045471310599381175),(271,8966189585398358270121),(272,75264524664626315964063913),(273,13577348638134156230704),(274,13578425000094364835885),(275,1085498364362350737),(277,8265145767050023076014),(278,73449032483875540515037229),(280,136905372663992),(281,11142342363015744405542),(283,9187573042178359443655),(286,132506117857449),(289,16643940382),(291,9187573043276126019759),(294,133605764096168),(296,1071978770998075590),(304,581900131001166710606501732522),(309,68010268694098697191440544),(310,8302034752697057648785),(312,8265118742703143960728),(315,12282298520),(316,136905372336237),(317,1139547611231649980),(318,11289920813158069854226),(319,1121529910428885161),(322,7158165463545855164550),(323,1908903),(324,124259780731049),(325,1004404432869908511),(331,72542670448848202525573264),(332,927825091357057057),(334,73449143448125039587704966),(335,1139547611231772854),(337,4381495706021814894946548746158214),(339,75263934305757314929655965),(341,1121528812326477993),(348,86742825904327642453377050),(351,1032515439619671655611281924127),(354,7870367244415686452791706793541649),(356,123314123386405015691821122),(359,122607291908145),(360,31905163606905011477421262028679675921),(361,130857521922246),(373,9187577559522553233577),(379,105563586428961),(380,12885893184),(384,15101190345),(386,136904365760681),(392,824242854582894622),(393,9335169524304802873450),(394,1008928923890008217),(395,1139547611231699154),(396,133606435258534),(398,136905372598448),(405,9335147007963584798933),(406,123157516910679),(409,115154648939325402485588016),(413,10551929455767118389273),(414,11806208973589243486237),(415,1121528812863299737),(418,1094477526137757871),(432,9150638968849547518027),(433,1085495068646301872),(434,14794739153262386675778),(442,1292583126337929242),(443,123709890822174),(444,16617114724944771795730637837180223498),(447,579421832517504857892526833799),(449,113263121064070),(451,113811266068615),(455,1053965468308422745),(467,1117005968963469343),(470,8966171565502290649262),(471,616566986015720788630431178946),(472,16644964464),(473,827043686533867342118183862342),(474,8302025745497736192154),(478,4103680161037077476063644573151854575995183151),(479,132502963740715),(483,981897982156300426),(484,122607291932817),(485,1053962173263995018),(487,1080987620592705567),(488,981890282352754721),(489,896306371543924372040243961903),(491,127558516859049),(492,16712081603),(494,8781641091414251659403),(496,123708950913169),(502,8929061901823307538601),(504,75263934305749616066535569),(506,19647258430245742634549270),(508,12322906976431257542726),(510,8855491110951476633678),(511,9150449837458353037343),(513,114363102478534),(514,123158188490785),(516,8855419042361449373723),(520,1121530462734835865),(521,8191345281055680200843),(522,1089991520239968395),(525,9187564047072457400489),(529,2974049),(530,279807093454649707523289243680),(531,8302012229201295851673),(532,1085484072456282306),(533,65289853400915678606860424),(534,1071984269831315662),(535,5132056288353391080125960614551697),(540,15973343400),(542,94904624852840169098043423),(543,1085491219483205826),(545,12802450262551355957273),(548,1080981022584717456),(549,2031784),(552,1071984269831291080),(553,94907466065759236446699543),(555,86446239720617418101612566),(556,16644276252),(557,122609439457433),(561,119860996235410),(562,136351724142744),(563,133055538421906),(565,73450287164279157398134922),(566,1013416031379914897),(567,34155991763778153507848224),(568,1121529913046376658),(573,121510666330258),(578,792357796324581029851909455904),(580,72846082657526906116276418),(583,1982551),(590,71939831023677053624467650),(592,8302034753247350628509),(595,136355146186839),(597,122408351372412926619615298),(598,837753100084912186),(599,113255469408287),(601,67707963330606158870315041),(609,34156139369260888915304480),(610,8043627195683594010775),(611,9335065932722649694272),(614,136349106167839),(615,1117015865776078881),(618,3732416480631746550397719739105311),(620,5111761502069281859863923512705054),(625,7674768869354546372753),(626,8191340771957957787802),(631,136905372745894),(633,3579078226246335963158),(637,136353267449976),(642,75263639076779642816970886),(643,123159128162400),(645,9150639005139001606187),(652,136901614297174),(654,12416393246),(655,83568185696280),(656,12987016787981636993041),(657,1135028616763613340),(664,128649974636591),(665,1562802403186245712),(669,113261912186958),(684,1071980968410489001),(686,16242262243),(687,80273610948675),(688,122607359090857),(689,8302034738949739716753),(692,1135009371148263485),(694,132503165083823),(697,15973810371),(703,1071980968544755881),(704,119860592590895),(706,1621361843598065704),(708,71939757110584574446264454),(714,10551929459065653248025),(718,71939646574234220350521511),(720,1071985919098699944),(723,1121530463943221474),(724,1071985919098724522),(725,23112771409782076346010623522433519873348854988952),(727,8191340770858311590027),(728,71939757259224254481219755),(729,1139534415615557660),(730,1058469622188753101),(733,123710024827024),(737,95665095450673),(738,932345738448478343),(740,16309239976),(742,8855274878243026100282),(743,1008902535140999201),(748,64475265903537215234865257122017591328),(758,1139547607406141609),(759,133605831164072),(764,309519165923766794971609792538),(765,131955220676655),(766,76473524082046262538854557),(770,97318524297246),(777,136904365695145),(784,756683908745273375),(790,12349530280),(796,114857140170669537115316284),(800,1837534626315943990),(803,20771479611373918284407259527203119136),(804,8377184878184582828580199610146858),(805,36574175444396339576037408),(811,131957033476281),(828,12282290222),(831,76473561182725834091962556),(834,123155504037921),(835,8781650092566124880007),(836,14499438098204019736582),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,940910601039015841510602686524),(843,3514655),(844,3547451),(845,1445724207648178236),(850,3449113),(852,1080969473349263407),(853,117570471193471488694116358),(854,3383583),(858,136903694680231),(859,3547423),(860,14499591230488700059682),(862,14499591248083033849922),(863,1801505829296980022),(864,16644177936),(866,9298276025712023183453),(867,155186539079191546771280519075977541050402),(868,309514329630138465305336471574),(871,19647258394225192691089440),(873,3481903),(875,3547439),(876,614054529363309102598229131288),(878,36272091640008663909163026),(879,111612712575115),(881,29319845686869884500394006),(883,3383611),(884,3416379),(885,7674638254519522304135),(886,11585361481450796834863),(887,1135044011537268920),(889,75264192488111804352225446),(890,80273610948709),(893,9298239982621621100591),(896,3547457),(897,111234162421339913628229664),(898,1765477032278016054),(899,14647165200672710262850),(900,11585037196439035723823),(901,14942313105852063088706),(902,15052993570294320398402),(905,7674768860558251925640),(907,3219787),(909,138548129792047),(911,13577366650333239771216),(913,3481935),(914,3514703),(915,132506319249577),(916,1067475172176052429),(917,37782510941182860168790047),(919,3449175),(922,52174511276858908223245567086349860904),(923,12802603372845937917984),(926,3514715),(932,279807093454708262015361998880),(933,3219811),(935,80273610948638),(938,11677196305),(942,8301967184955329159313),(943,1634842402890383392),(944,3416427),(946,534845714274322056791045767302),(949,129205167055014),(952,1080944184179867760),(956,11745452199),(960,297140974714950986839901093940),(962,702641815480746012),(963,1116972981198831736),(964,1053922586415644778),(965,26296350451642499535708185),(966,119860996235443),(967,136353266655263),(970,3416445),(971,1418702609883955260),(973,1094498968896159890),(975,3383659),(979,1466536),(980,113261911916591),(993,702645109115854879),(995,11275534360),(996,7343049349592778218679346689310730),(1007,1053925883809448025),(1011,92365486563353),(1014,1071980970021150855),(1023,11806740428032691372064),(1028,9298023790048297885727),(1029,133606435012778),(1030,702640709861367836),(1048,34155991763780352463994912),(1050,819735405792378934),(1052,136349643104280),(1054,864771402066083904),(1055,113262181335098),(1056,1071984268556034183),(1059,1376342),(1061,16644243480),(1062,8855491099955487432747),(1063,1008886590141939808),(1069,34156139261156903793066016),(1071,9335151511563212128460),(1073,16912810108),(1075,122059751022727),(1078,8966135548799832473746),(1082,708163969013839111175342243872),(1083,1794255),(1085,136903694557337),(1088,129207314800838),(1107,1116994972370542650),(1171,1053965470992777249),(1191,127558516924591),(1192,12322934001327489499206),(1193,121510599205058),(1195,2629919),(1197,56825417187140972361957516),(1198,10551947470165694996502),(1199,708176663915671775896394014742),(1200,101167351931015),(1201,8264979067335235330075),(1202,133606435258566),(1203,3383599),(1204,12986944725439260139551),(1205,8191340768109532520587),(1206,2892091),(1208,100617260703894),(1209,130857723322563),(1210,626472924366164548418442690754),(1211,9150666055327558467782),(1215,954878033860771985),(1216,136904365957321),(1217,7158165463548002771082),(1218,11806425149669892284448),(1221,34155991763778151360233489),(1222,16644489303),(1223,2031798),(1226,10552217703737335218207),(1229,309504657079788838461712367642),(1230,113261912186927),(1231,136352327458880),(1232,1094503917638238408),(1234,1139547611231568050),(1238,3514721),(1239,1094478076094898330),(1240,1445708812874547232),(1242,124806986326186),(1246,878307482668359705),(1247,76171292618135405923106970),(1249,1080992561818869790),(1250,1134987379708313724),(1251,9298028310144627245212),(1252,1139534415615557826),(1254,999919526887243932),(1255,122060556427459),(1257,16913465468),(1258,1116976276310319127),(1259,12282364079),(1260,12886392896),(1261,1490974),(1262,8781668105863512318086),(1264,309519165923789311318331490321),(1265,2892119),(1267,16644833376),(1268,14315123807345938333762),(1269,16644522042),(1270,2031646),(1271,123709622239385),(1272,16643448862),(1274,1139547611231617208),(1275,139104933011624),(1276,122607359090854),(1277,136903694671958),(1278,16241918016),(1279,708167595791243854139286085654),(1280,133606502391978),(1281,15973753039),(1283,3383631),(1284,3416411),(1290,127556637876270),(1292,8191291231261269811339),(1296,15973507238),(1297,104576695564619044209549341),(1299,8191340768109532520602),(1301,100616656593031),(1303,1134990677303369817),(1304,1085498366644265136),(1305,3481969),(1306,136905573720233),(1308,1080987070167130256),(1310,130853629116465),(1311,6494024117452704669832),(1312,34156139382775536758947882),(1314,76171219038350532601577641),(1315,1376423),(1316,14056981996249688064074),(1319,19647258443769185967489047),(1321,16644784218),(1322,1982646),(1323,134156727967954),(1324,19647258443765338347929626),(1325,9298028310144627376284),(1328,873796744135131270),(1329,1071985919098314891),(1331,123154966773807),(1333,1121502421430018193),(1339,869295894494945425),(1341,9187577550726460014753),(1342,1085491220020134095),(1344,616566981956874076480680189984),(1346,14020088508102268911676),(1349,13577366650333239574576),(1350,1013431426891710658),(1351,7084252354570109820987),(1354,1121520016837673154),(1355,7084387452663326171179),(1358,1121515067424448672),(1359,136903694622889),(1365,1013431976446238880),(1366,136905573728361),(1367,1094477526070542490),(1373,119310837670022),(1376,133605831188693),(1377,8966135555399117086874),(1378,136905573990569),(1379,819750799357165599),(1383,1094498968359362743),(1386,130855911104678),(1387,1292566082363932698),(1389,70730351792736862400528588),(1394,13356005721448725102666),(1396,136349105905695),(1398,16376553667),(1399,1013429226861772953),(1401,29319698112917294823981078),(1403,12765709902292852490266),(1406,9298231000168224358535),(1407,14020088509751939129436),(1408,13577312604388730871887),(1409,133605831123122),(1410,15973597352),(1413,1957934),(1415,1117024661265572008),(1416,12282363950),(1418,309517654397557380915957006361),(1419,1589839395724034140),(1422,111225787599529900205940815),(1423,73450951463258936370118850),(1424,1121530462130856089),(1425,1099011914909565140),(1427,130853696299177),(1428,1139547611231748280),(1431,896317493198766215),(1432,109413756493959),(1433,1121523865061089449),(1434,29319845736439718850330655),(1436,837748700830187551),(1437,16175161566),(1438,10551929453568162258970),(1442,1925342),(1443,1121527164267331753),(1446,9187491977934554128578),(1447,37783212016548400826384464),(1449,1071980970021085319),(1451,1058467972183089291),(1452,1139547611231781084),(1453,1855536378965262368),(1454,11677589535),(1456,9298253519816232632522),(1457,869290946692645017),(1458,1121528812863496361),(1460,119857236893723),(1462,9298276039463033012434),(1464,1121530461929537689),(1465,623994324130717167960246534278),(1468,9335151509363584729282),(1469,136905372827856),(1471,9298276039463636992210),(1474,101167352135815),(1475,1071957328373555345),(1476,133606502392010),(1477,68010268698602297624223938),(1478,1818831),(1479,100949475383920686996774982),(1480,1974494),(1481,85768417058849),(1482,1013431975707648145),(1483,1121529914053034197),(1485,309519165813032273038830600224),(1487,1008919579114192929),(1488,7084207325725359611937),(1489,1085496717980950733),(1492,1121530462734844057),(1493,1589806406616678432),(1495,130857051955366),(1497,12765583798204147130397),(1498,8892402627796627038377),(1499,6369290704535133481679323430084634),(1500,1094498968963309715),(1502,1085489569880162502),(1503,2031858),(1504,1135039612953829577),(1505,1094477526137757862),(1506,65289816507427531120648328),(1508,1441253589946695712),(1509,995415927595483293),(1511,1401000),(1512,132503433502889),(1513,8781695138456325701800),(1514,11584848044703789326362),(1517,70729798237272470224715911),(1520,1121502421899804825),(1523,11806479192865622130720),(1525,11806479192865622065184),(1527,8670924591577570017474),(1528,130854300278950),(1530,136903694672041),(1535,116009685147786),(1536,113262180384815),(1538,133606435135689),(1541,123616834470152191827386402),(1548,1094477525197996179),(1550,8929296112644034846889),(1551,309514329630138468605683433504),(1552,4929204957636010165084883179339970),(1553,114852565058373786924490781),(1555,309519165923712737481087778833),(1556,75264192533143952200892568),(1557,123615100291544634567647238),(1558,114859759342597481028821024),(1559,37781330205425513064038426),(1560,1013431425616593053),(1561,68010268680583500262817949),(1562,11806208973589042167833),(1564,12215189558),(1565,589330189051624733917656432778),(1566,133605831155925),(1568,1080980472493310064),(1569,8043708243427744768027),(1570,133606435135701),(1571,119861331779730),(1572,8781704123664878059658),(1573,1085498363825406097),(1575,133603750527158),(1578,106114214731921),(1582,453138950417373309717425946650),(1583,106115288473654),(1585,981863889644412959),(1587,101167352111254),(1590,8781668101465398689926),(1591,136351119966239),(1593,67707557569739948162424879),(1594,71939757254709658328088714),(1595,1071976021816295590),(1596,8781636581217151762586),(1597,27808651527885493341773846),(1599,1008926176184057889),(1603,1072111691360620170398830813226),(1606,557140121215843507535409840285),(1608,9187564047075276095689),(1611,13825605679),(1612,68010268680585698883141777),(1614,123158188392481),(1616,11806749441829015871520),(1617,13825851536),(1619,14631223386),(1620,16912924796),(1621,15033876576),(1623,9298240007917839073450),(1625,113262583087151),(1626,1121528812863414441),(1627,75263934305757314929926301),(1628,14898815007),(1630,130853696299176),(1631,1121502421832769696),(1632,8855419053355559501905),(1633,1376286),(1634,12886278208),(1635,824256600088977543),(1636,1135043461848514738),(1638,1071980969953902726),(1639,1094505567106941094),(1642,130854300278953),(1643,109412398870107956041179215),(1644,72846562326919316359364784),(1646,100617059262603),(1647,128105386942614),(1648,27381350499),(1649,68010268631032906560807060),(1650,73449401725068868234485894),(1651,1139547611231781052),(1652,122059683872966),(1653,1139544862251368636),(1654,1022419930287661190),(1655,1058448728514551943),(1657,7158178969948368552070),(1660,1013432525933666450),(1661,1013426478418247825),(1662,1071953480082710663),(1663,1004399485672153223),(1664,12987016787981905813536),(1667,13355929156955920621615),(1669,1008906376451637281),(1672,11812593799),(1674,1094478076094898315),(1675,8043735295270669844679),(1676,130854300205102),(1680,10201784459),(1681,1117024664621293736),(1682,76473745663681218024734920),(1683,123155503849561),(1684,136354475475033),(1688,66496823744058005491163275),(1689,12282355882),(1690,16242204894),(1694,16308322334),(1696,130857521504425),(1697,76171514199768713148104873),(1698,1044958271201542233),(1700,58639839069350577686372486),(1701,1818799),(1703,8855364996965891448886),(1704,869294795520090166),(1705,9187491971885495083177),(1706,100067236249654),(1708,927841588460568607),(1709,12987016787981637378080),(1710,8929296110446420877447),(1711,123159866613912),(1712,130854166061206),(1713,309519165923789313519502458912),(1715,12282355862),(1717,9150666055327558205606),(1719,7121168354119737008158),(1721,134700376170642),(1724,101167352135855),(1727,15033327712),(1728,13355924648408021327914),(1730,1013430877135913114),(1732,9298276039463032807607),(1733,1094477526137757865),(1736,1859752),(1743,15101190319),(1749,1094478076094898346),(1750,1094477526137757831),(1753,102816619552907),(1754,136903225057464),(1755,9187491977930661314694),(1761,12282388647),(1768,1843407),(1769,942110),(1771,7651278878),(1773,136904432885943),(1774,1013428677307007121),(1776,13825802318),(1777,12215189619),(1778,136905574195384),(1782,15033761888),(1797,1058448729051619463),(1799,123159127523375),(1800,11806425149670160719904),(1804,136903694753961),(1807,109412398870107956040917039),(1811,138555110088899),(1820,123315045737123898500644930),(1822,9150666055327558262950),(1824,13825130543),(1828,129205167120559),(1830,8597119597583875178641),(1832,1121529913650045097),(1836,68010268680575800996765841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2535828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c02f83210195 0x13144b8409b82a2 0xf3c69e40cb8502 0x166c2e58213003a) (w 0x17c0a8809b0cfa 0x184413040f7805e 0x149429380f705fe 0xbc04d867b00be)) (q (w 0x2d44c7402f82a2 0x33940f78cfc81ef 0x25c41d680cb0bfa 0xbc0dc80f70502) (w 0x2d40a8809b016e 0xbe02f85250d02 0x12943e2405f968a 0x2c4016409b9056))) (q (q (w 0x22f205ac48f177e 0x41c62e40b78532 0x22d402c88cd061a 0x41c0ad80bd100e) (w 0xb2065c807116a 0x41c065889b167a 0x1f92065c807116a 0x149c48a803d0676)) (q (w 0x32c00e807f120a 0xeba065c807116a 0x156c05640f786e2 0xc6466f8d6a815b) (w 0x263c0e8857b0046 0x156c2f08a630f0e 0x2c0a09bcbbf015a 0x7845d183730f4e)))) (q (q (q (w 0x15ec012812d026e 0x2b43c381d1175e 0x263c2ad85e114c6 0x56a096c8f1177e) (w 0x41c35686e708a6 0x16a09bc98f13d6 0x4cc09a869d07b6 0x1cc0678293040e)) (q (w 0x16540ad86d900f2 0x252202dc85d11de 0x1e62de83130cd2 0x187c03c81fd025d) (w 0x142c13a855b0c32 0x1ba417882ef040a 0x914120805b0d5e 0xcdc19a8e11047e))) (q (q (w 0x4dc37b86a70f26 0xa6c5df810700da 0x24544c78059119a 0x333a02dc9eb003a) (w 0x6f454640798bc2 0x27d454a8144825f 0x209a07ac62501ea 0x4ce46487bb02da)) (q (w 0xdca032c0651021 0x210209acc45180a 0x8fc4c541378bce 0x230c00e84a319fa) (w 0x15f42f38527012a 0x1f3c09b85871192 0x16431b88cd0272 0xec0b380270d06))))) (q (q (q (q (w 0x16342f381390f9e 0x18dc46681370b1e 0x14e2013c0590f5e 0x15c2d284a30846) (w 0x10d41d482051186 0x227c624801d081a 0xfcc0d988670816 0x1f3c2f3857b0aae)) (q (w 0x74403c88c70b8a 0x312201dc0590702 0x14a404a801d048e 0x2054013803b0a4e) (w 0x179c0e8838100f2 0x22fc31b89fd119a 0x15a013c059107a 0x454265403b80b2))) (q (q (w 0x6e62f387ec82a3 0x72c2f58bf11b59 0x6cc2f38d5c83c3 0xe7c1bf424187e6) (w 0x2c2122c00506da 0x91e0e881b91bb6 0x6e42ae821f08c9 0x149c01e86810702)) (q (w 0x906123824104c3 0x9040dc81e10ab9 0xad40fb87a683c3 0x1e45df42418566) (w 0xe0403c80f084d3 0x784705801d03a2 0x1f940b4882a81e3 0x7dc10f80b483c3)))) (q (q (q (w 0x4dc2f384371a46 0x9be078838103a2 0x9bc433826904c1 0x1662130c1d10702) (w 0x2e1c6258137048a 0x9842f581cb0ed6 0x3c612380f110ee 0x4da122cddb0371)) (q (w 0x72c11d800903e6 0xedc63a41cb8bd6 0x10242ca87e0848f 0x161c09b4261904e) (w 0xdc4115865c84d3 0x14a45c283cb0c22 0x11bc20688670806 0x6e42c680790afa))) (q (q (w 0x92c0e88381026e 0x740028007004e 0x3b2137c52d0396 0x2cd434b84e701fe) (w 0x24a400e826100ae 0x9c02c81cb0272 0x123c4588005000e 0x3c4204891f005a)) (q (w 0xf8c62040ed84d2 0xcac5bc812b0802 0x2c31280ed0a4e 0x1e4134858d0bce) (w 0xb424781d10702 0x942076c13701e2 0x30ec29383810bce 0xe042f380050a4e)))))) (q (q (q (q (q (w 0x24a402b872a81ff 0x3b44a180ff0272 0x7441c0807900b2 0x3c4458802d091e) (w 0x9a44138269123e 0x4e402384be81db 0x16341c085e7000a 0x219a023c877026e)) (q (w 0x1e40058047169a 0x3b2023c38103a2 0x258401d849b04de 0x195c02388770a4e) (w 0x24ba076c13704d2 0x22ac4948c731736 0xf2c201840d01da 0x12fc00e85ab06e2))) (q (q (w 0x149c4b08c490076 0x179c0058657008e 0x3c409b857d0b1a 0x1c1348877004e) (w 0xe040e88079000a 0x7440e482ae8077 0x123c122803b0372 0x257201dc0f1005a)) (q (w 0x2f6a023cbe712ae 0x92c23740ed800a 0x2bc05581d481ff 0x4de1408acf0f36) (w 0x5cc20283e105ed 0x58c3c241c980b2 0x6f413541cb907a 0xbc10842458a4a)))) (q (q (q (w 0x1f0c1f081768423 0x1fe43f4832f080a 0x1544213854e82ef 0x18d406182cc84c3) (w 0x1ae40d2868d0dca 0x30e04b828d036a 0xa5444d82790cd1 0xc3c103868b058a)) (q (w 0x8fc44388331126 0xb20d2c24f04a6 0x1e4c0d2c1a5019e 0xbbc03586e70dee) (w 0xc3c17482090186 0x94c44388331126 0x1ac0d2424f849e 0x1b9c37b879300d2))) (q (q (w 0xc3c174824f05e2 0x9f431d80d6834b 0x1a2416386db0d42 0x25c14680c30d1a) (w 0x80c37382ef00d6 0xcdc61786f70412 0x20cc449830f034a 0x97461c40c3910e)) (q (w 0xa3c33485bd0c06 0x18ec4c6827d0b0e 0x1b7206bc5eb005a 0x11cc12b85f30c8a) (w 0x16fc54286690c1a 0x1a3436d80d7112e 0x222c034806b012e 0x1e54519806f05de))))) (q (q (q (q (w 0x1bdc37c86fd0dce 0xc3c036801d05d2 0x225a034c8871066 0x2fac19a82570186) (w 0x225a034c30f00d2 0x2fac11f8257077e 0x1ab437486f705e2 0x74034815b0d5e)) (q (w 0x56a034c30f00da 0xc3c03482b9149e 0x1ae31f804280d3 0x364427740978536) (w 0xc3c15c40c3948e 0xa94150899a81af 0x69618780d712ba 0x80e2c98bb50cc1))) (q (q (w 0x157c3c486471079 0x8264e287710dea 0x7920cbc1970cbd 0x34cc44d41e58bd2) (w 0x93e28581fd13e2 0x19fa129c3231b55 0x15445ca8cfb085e 0x32ba134c517005e)) (q (w 0x40a109c2130bca 0x177c625426b828e 0x8ec0e680e284df 0x10b213cc387001a) (w 0x9f62c3831d06c6 0x3312149c5030a9d 0x16418c89d703e6 0x2f3c6994295839a)))) (q (q (q (w 0xa5472483ed0533 0xa5602c886913ae 0x15742f48c1d179d 0xa9602c8869052a) (w 0x9046a4855919f9 0xa9417a82fb0f4e 0x253c2f481cd1176 0x16443482950aba)) (q (w 0x35e42bf8bce8483 0x17a414a855d0482 0x21a4699805910d2 0x15b44eb424180b2) (w 0x16417c42959af2 0xaa602c8cc4854b 0xaa42ac81310d05 0x8ec12082a5119a))) (q (q (w 0x16443485e9039a 0x90613a8d788263 0x1f1a152c5170a9d 0x28cc11142a997ea) (w 0xcdc19986fd0cd2 0x1e603c80028447 0xad627484eb13d1 0x1f1a077c0ef0fb5)) (q (w 0xafc00142b994d6 0xafe02c8a54857b 0xa160c61d0005 0x16742ba42c39842) (w 0xb1e0178682858b 0xa166c9a50005 0x2fd466242db9832 0xb431b83ff0976))))))) (q (q (q (q (q (q (w 0x10140b9881505d2 0x12ec12242e593b2 0x33ec313865c848b 0x206425d85550a3a) (w 0xbd60ae81bf13da 0x34408289bf006d 0x20241e88b1f1002 0x5cc3fb81770422)) (q (w 0x101417b81631bba 0xfac12284e702ba 0x189c67d83730aaa 0x1fbc08884110c3e) (w 0x116400d84bb0c7e 0x2ec17a81630fee 0x10140b982f702ba 0x12ec19f80c282ef))) (q (q (w 0xffa17ac40502e6 0xbe64f6801b0c6e 0x15ac05842f585ea 0x276416c8217026e) (w 0xb9444f82f9048a 0x57417a81771176 0x5de202817305ee 0xbc4608029119d)) (q (w 0x4c2122c8bf0a4a 0xb964ec8095812a 0x9163f98177048a 0x23e43fc802911ed) (w 0x89c3da42f5920e 0x1fc0378911003a 0x13d4021890f0bf2 0x42608480290636)))) (q (q (q (w 0x1fc00e8d530531 0x32a44e982998a4e 0x42601786810212 0x424653829914a5) (w 0x149401782f5048a 0x1fba084c1770a4e 0x11643fd863f0532 0x149c0bb82f50212)) (q (w 0x20b2084c02f0a4a 0x1fa440e881f0052 0x14940bb810905f3 0x5dc17c4109805e) (w 0x32a17cc02f0a4a 0xa440140cb8532 0x116217dc6fb123e 0x384417d827d00b6))) (q (q (w 0x8fc15b89d7003a 0x1ab437b8337066a 0x5dc17a86370196 0x15a401686810a4e) (w 0x156c09b802f048a 0x16e17c85250212 0x1fba065c58b0b91 0x18fc6548ca70052)) (q (w 0x1494017805b0086 0x3bc3e7402982ee 0x16c0c082e480b7 0x29ac3f382b880b7) (w 0x5d629681750d0a 0xf402d852d007a 0x14b402d42458a5a 0x1884408405b82ea))))) (q (q (q (q (w 0x1645f08b6304be 0x5d600d863f02ba 0xb9400d863f1a15 0x14b4122805b02ea) (w 0x275c3028c9c84fb 0x5d4172817104fa 0x16e02d82450a5a 0x2f820bac60513ad)) (q (w 0x123c045424584be 0x28fc018843884bf 0x1a0412f801d0472 0x10e211cc4450a8e) (w 0x97a13ec68104b6 0x8e413e801d088a 0xcfc21c85ba8473 0x150c29386810892))) (q (q (w 0x10fc2ff857284bf 0x49c03042b98d02 0x97c15c82170086 0x7cc16f8272824f) (w 0xae612f82b9024e 0x14945d485c90c61 0x49c0f9825f005e 0x184405941278572)) (q (w 0x1874156857a8167 0xa8c06c8cf90166 0x149c34089610706 0x18c41cf85470a86) (w 0xb64208825f005e 0x33f465142a3842e 0x328a156c5270d02 0x49c1568101003e)))) (q (q (q (w 0x7e29385430a8e 0xa400f80390ec9 0xa8c2a3812717c2 0x18c42a1887b1b6a) (w 0x7e12f802f1752 0xb8412682a314a9 0xb6452a401f803e 0x29844c18a548073)) (q (w 0x3f4081802b0472 0xbc318836b0916 0xe45d4801f0a8e 0xa64444402b8a86) (w 0x33ec46b88190c7e 0x11140308ba90c4e 0x172200fc02b003e 0x1494015801f05c2))) (q (q (w 0x189c56285c8803f 0x15ca015c5430a4a 0xac67d8aed0ca6 0x325c68c402b8d02) (w 0x149c34085c903d2 0x2c12015c5250056 0x3f629380398d02 0x10a093c27705c5)) (q (w 0xac15f42398c76 0x49c0fb80fa84bf 0x7c2a1802b04be 0xae2a18231003f) (w 0x7c330858f0499 0x22c00e40fb8a86 0xb402180b1039a 0xac00f80fb091e)))))) (q (q (q (q (q (w 0x7c26689ec803f 0x3ee00f898e8057 0x49e3d281690f41 0x49c0be816d0f89) (w 0x5f600f89ec824f 0x149c00f802b033d 0xb409b80428057 0xe0c1448b2e83ef)) (q (w 0x10b44bb85990ade 0x7c2938681131e 0x8c60158441088a 0x93608a830f05dd) (w 0x8c412fc55b177d 0x22c50a4277803e 0x10c10e821f1a46 0xac2228441005a))) (q (q (w 0x15743408527003e 0x3642045c23104ee 0x149c340821d043e 0x8c42ae802b0882) (w 0x132c24983f8843b 0x1d9c08a87250e7a 0x129c66b83ab13d6 0x5f42ab80fb043a)) (q (w 0x7c015844500c2 0x22c1188277081a 0xec4292801f14a6 0x274c00f802b088a) (w 0xbc200fc02f003e 0x2804001408b861e 0x5f630b800281f7 0x157210ec55b0005)))) (q (q (q (w 0x1844001421f8c12 0x9de30a80028463 0xa144c60f0005 0x117400142a38c4a) (w 0xae63048466855b 0xa15fc4610005 0x189c00142818502 0xa0e141800285c7)) (q (w 0xa17acacf0005 0x2db400142f99586 0xbf65ac800285f7 0xa17fcb7f0005) (w 0x4940014303972e 0xc4e4b28002824b 0xa190cac10005 0x2e2400143279606))) (q (q (w 0xcbe59180028657 0xa199cc3d0005 0x2d84001433b8b4e 0xd8e6c48002867f) (w 0xa1bdccc90005 0x36b4001437f9342 0xe1e6d580028703 0xa1c5cbc30005)) (q (w 0x339c001439b9b16 0xe867138002873f 0xa1d1cb290005 0x9ec00143a590da) (w 0xeae3cd800284f7 0xa14fc29f0005 0x394400143af9016 0xf363048bbe877f))))) (q (q (q (q (w 0xa069c60901a5 0x2ee400143cf94ae 0xf56304841487a3 0xa1edcd150005) (w 0x313c00143e199ca 0x9fe13f800287c7 0xa1f2c6091a69 0x172400143e7955e)) (q (w 0xfb62f7800287d7 0xa18bc3170005 0x349400143ef95da 0xffe235800287f3) (w 0xa1a2c3450005 0x26bc00143198632 0x6ce0d980028803 0x1bba0ffc1ff0005))) (q (q (w 0xa7400144098c12 0x7560ea8002853b 0xa116c22d0005 0x8dc0014025804a) (w 0x10562388002846f 0xa05ac6090169 0x27dc00141bf837e 0xeb61d680028847)) (q (w 0xa100c2010005 0x3a4001406780ce 0x94e129800281d3 0xa07ac0f50005) (w 0x4d400140ad815a 0x65e0cb8002826b 0xa053c0a70005 0x5dc0014137826e)))) (q (q (q (w 0x426084800282ef 0xa065c0cb0005 0x2cc00140298052 0xe0fb80028167) (w 0x1552097c12f03f5 0x231a015c54f0056 0x230440a889f087a 0x109e24d865e83ef)) (q (w 0x38f2216c25b001d 0x1e4c334443d8bd2 0x24b45d988068883 0x3be0c080ee888b) (w 0x225444b8b8f1115 0x113e10887aa888f 0x2042229c16b1021 0x145c22ac7ef02be))) (q (q (w 0x11763e584531122 0x5940b0844f1121 0x1174227c8111112 0xc9462f834288bf) (w 0x145c230cd0b110a 0x57422e845f0fde 0x8440ae846088bb 0x113c3f742119112)) (q (w 0x11543e542118422 0x10bc33d444f8422 0x22140178b95064a 0x20440b581691122) (w 0x222410887cb089e 0x338a0b5c45d02ba 0xd0c0178aef01e6 0xc943e588910056)))))))) (q (q (q (q (q (q (q (w 0x2044032816702de 0x1eac22e815d1112 0x58440840f382d6 0x5ac3d580f30fde) (w 0x10ec4f7855481e7 0x57c0b087cb0f56 0x5ae3f7815d1022 0x5be44881651021)) (q (w 0x7ea0b5c7ef02d6 0x1eac064c0c9003e 0x5940b087cb1122 0x22240b5881102be) (w 0x5bc3f741658fde 0x121c024898e82d7 0x5843d5888919f6 0x3f2024c15f0f96))) (q (q (w 0x594024855318aa 0x57c3e581610f56 0x20443f7815d02d6 0x20440af87cb13de) (w 0x2042024c16b0fde 0x1fbc024888502c6 0x2bbc13585548093 0x342c6a8888482bf)) (q (w 0x596685888482c3 0x23c031815f02c1 0x1240ae88890112 0x342c1a3888482d7) (w 0x33ea042c08502ba 0xfa40428aef0856 0x216024815d1112 0x214043856302c1)))) (q (q (q (w 0x1240ae888902d6 0x5863d48864810b 0x317c44285631a15 0x21604280491112) (w 0x21604280311871 0x57461c8b631aa9 0x1960428065010a 0x2214042cb631871)) (q (w 0x57422d85271a16 0x574042416b80ca 0x216032803d02ca 0x23c03181ef02bd) (w 0x57444480310112 0x194042801f0092 0x196408816b1ab2 0x30e2042c0af19f1))) (q (q (w 0x7d461c406580ca 0x20440b4888508da 0x2042044c0650f96 0x263a057c88502d2) (w 0x7c0ae815f87e2 0x22404780491112 0x3544057404982ba 0x12603287cb0092)) (q (w 0x1243d581671021 0x2242024c0650f96 0x1943e5804908a6 0x1a0466a8c388093) (w 0x30c4726898f0cc2 0x222400f818d0aaa 0x22612d8c3880cb 0x224046406580ca))))) (q (q (q (q (w 0x22240328a9500c6 0x5844c7801f031a 0x63472c40658a4e 0x1940c6815e8113) (w 0x2366ac80659112 0x2042015cc8d0055 0xf5c2d0408d811a 0x19445ab8247076e)) (q (w 0xb8c5c5812b06e6 0x179c293821d0676 0xc3c34d40af8602 0xa8c44e85bf17d6) (w 0x223a095c0490c3e 0x57e0828115076a 0x1bdc13d8307066d 0x56c03486ad113a))) (q (q (w 0x32dc442825702be 0x12ec54a8b4d018a 0x8e440880491112 0x149c44b80650f56) (w 0x227420682d082c3 0x5840538c330942 0xc0461880af112a 0x8e444180491112)) (q (w 0x149c44b80650f56 0x32dc5a6802a815f 0x3562015c527031e 0x2be0328811015e) (w 0x30cc10185911851 0x3dc44a40838106 0xfe40af889d00d2 0x12dc54a84b10a92)))) (q (q (q (w 0x177444282a70106 0x234293802b0866 0x222403287ab015e 0x220c11c88110092) (w 0x84c5e9402b931e 0x1946cf8ac680d3 0x20440328d591022 0x20e0178d4a80cb)) (q (w 0x2c0088ba111bd 0x2be31e80f2811b 0x2ba079c637099d 0xe5c63b40af80b2) (w 0x145c057805681ef 0xbda0afc0af02e6 0x2bc2634161815e 0x6f42d9837702c6))) (q (q (w 0x57e0b0815f005e 0x2be0af80af0809 0x46608c811d1069 0x28cc58e85bf0c71) (w 0x57e3a287950e8e 0x27e20b0cd410871 0x1b144964163839a 0xb5c6ed81a882cb)) (q (w 0x5be2f48b5282d7 0x6a62b48a8f119d 0xa4a0dec4e71a01 0x14941364211831a) (w 0x91e5d0884e8427 0xfcc0d983d50571 0xdc40388a3884d7 0x37401d89ec80e3)))))) (q (q (q (q (q (w 0x2c844f6426d8156 0x311c231847d04da 0x1c2149c0ab0a52 0xc4406d82d902ea) (w 0x118c1888a1913da 0x1df2038c2930156 0xc3c12585f3190e 0x20b4413857d0b7e)) (q (w 0xb6405383030cbe 0x205400e820513da 0x11f40388dd700b2 0x204c62384630572) (w 0x2ac149831104d6 0x337402a8c7880e3 0x34cc1ab831100e2 0x16c407640558bce))) (q (q (w 0x374078802302de 0x179c0558d3300aa 0xa4c67440558526 0x9b403883110782) (w 0x31e40828a5882df 0x179c1ab87a50492 0x15400e82050782 0xc344108b931bae)) (q (w 0x5bc1be85af0fd2 0x16440a80711ba6 0x9b4188826b1026 0xab409f80ab0526) (w 0xa4c2f3835700e2 0x2e2a02acdd304da 0x36dc20881bf05c6 0x27b428e80550292)))) (q (q (q (w 0xa4c13680db1ba6 0xdd202ac0ab06ae 0x1eb44ff8071822a 0x1c44ae41498f6e) (w 0x2b54156837280e3 0x22043438251043e 0x179c2bd83570a52 0x34a429c89e682df)) (q (w 0x1ab4293840d0e86 0xf2c4ae840b0806 0xdc403c8a5313d6 0x36c0b784630572) (w 0x15ec0d7803b01e2 0x15405580bd0bce 0x84c623417597fe 0x49c2938089086a))) (q (q (w 0x2ac1ab805702e6 0x213c3ae80168113 0x5b404480db0396 0xd5c013817502e2) (w 0x9e02a80590156 0x226294850304c1 0x3274201843109c9 0xf040e4811d0112)) (q (w 0x2260ae80590a52 0x1740a7805319d1 0x1640bb815d193a 0x13c029814e81b7) (w 0x5742a780da809f 0x32745c3800e80a7 0x14c3408527007a 0x11ec23182b908fe))))) (q (q (q (q (w 0x1641ab8089188e 0x1a04216827880a7 0x2262938d21007a 0x22451c8bd107d5) (w 0xf405582b908c6 0x100c01385271a42 0x3484293803d0dbe 0x1b7c0134089804e)) (q (w 0x1ff41028bd481b7 0x132c460891d1152 0xdc35786e91412 0x1b40a4403788ae) (w 0x7401b804f030a 0x2f41d483c301b6 0x34840298059089a 0x118c23f847b00aa))) (q (q (w 0x2ac013808904d6 0x33a201bc08919d2 0x9c01b83c10a52 0xd5c2f38c78804f) (w 0x231a01bc4d30782 0x203438d8a8b01ca 0x10a417e86a9090a 0xf7424e8ae9081a)) (q (w 0x1bdc2f3813f075e 0x56c35986ad1466 0x14408e801d02ee 0xdc270810519ba) (w 0x14a402c8357055a 0x9ac016863b0782 0x2ac02a80bd0a52 0x13e0c28d30806f)))) (q (q (q (w 0xf9c6e88cf30079 0x41402784570366 0xf2029c3f302b6 0x3240d980899b66) (w 0x374404440db805a 0x1112044c3f30366 0x248c4f58051009e 0x149c01e8b211a66)) (q (w 0x4b421b85d281cb 0x1b1402784070cee 0x1c463d84450752 0x32449189eb13ce) (w 0xdc422683571642 0x27aa027c47d08fe 0x64c2aa40c9976e 0x133c027412d886a))) (q (q (w 0x11f402c80e51642 0x4b431b80890bce 0x36c226847f188e 0x11ec15c846306e2) (w 0x133a027c3f306ae 0x1cfc35b80531642 0x18dc23e8059009e 0x36c23f8c47025a)) (q (w 0x11ec15c846306e2 0x4c2027c3f306ae 0x14e360816d00da 0x12a036c059133d) (w 0xc1c18684590312 0x12e35686f70ffe 0x6240a7804d1a65 0x27fc22b8105003a))))))) (q (q (q (q (q (q (w 0x12c4f5408982b6 0x14c03680890762 0x29f4208826b005a 0x11fc23d8c470a4e) (w 0x31ba025c46308fa 0x33546bc40539432 0x8ec21e827304ee 0x179c02c803d039a)) (q (w 0x2f3a029ca3900a6 0x14c6378d3317a2 0x11f4027804b1642 0xdc62384630572) (w 0x8c06e8055017a 0x112a01bc0270156 0xb64142404b836e 0x37401b83570096))) (q (q (w 0x9e05580270046 0xde0d48569113d 0x38c011802102dd 0x28e2025c0270156) (w 0x13e201840b0a4e 0x13c029c0790795 0x8c01080050bce 0xdc415c802701c6)) (q (w 0x13e055804b08c6 0x15e202ac95f1199 0x100c01e8cff0bfe 0x8400283cb177a) (w 0x29f403c85dd0046 0x8c01080df009e 0x11ec623802701c6 0x12c23183710572)))) (q (q (q (w 0x14c205404f8156 0xae40118021000a 0x38c025846306e2 0x33fa010c0270156) (w 0x179c010803d04fa 0x311c23d804f025a 0x2ac07180df0096 0x278c24c4021804e)) (q (w 0x191c3e740238a72 0x12b451787d10fba 0x9e0c384a3071e 0x2352025c06b0091) (w 0x1fc40b404f8c7e 0x1ae03f886a80a7 0x1b61a7834d02a1 0x2261a7834d0361))) (q (q (w 0x105c0bd8a0716b5 0x143446e87f512a2 0xd341a584e70a02 0x36e03688168157) (w 0xb8c06fc63711dd 0x157c0e88baf06e6 0xd241e785b50826 0xf442f088d50a4a)) (q (w 0x38e0278887043a 0x941b983b918e9 0x157c0e88079175e 0x8741e885e10692) (w 0x3612012c04f110e 0xab401283c514c6 0x38e10e85e101c6 0x940e383c50b41))))) (q (q (q (q (w 0x38c54684fd175e 0x221c1a485e1043a 0x5745f54025809e 0x1c04053854f11e6) (w 0x169431b876911de 0x22e41a8834d040a 0x21ac027888700b2 0x14e02981b281c7)) (q (w 0x22e412580e31142 0x1494027888700b2 0x94471886b11aa 0x29f41b782c281c7) (w 0xd2407188e70912 0x308a071c0250a4a 0x2f043fa88e71492 0x2a34280850311e6))) (q (q (w 0xd441a4834d09ce 0x13c44380591172 0x14c44340e591c6 0x23ca029c86b009e) (w 0x29042de85bf05fa 0x1da436b82330002 0x14c45082050b4a 0xd741a8834d0496)) (q (w 0x16445c835f06b6 0x238c435804f110e 0xa2432d400191de 0x30c394872705ae) (w 0x239c21f858716f6 0x23bc54a84b10002 0x9407280e30c6e 0x149402788870692)))) (q (q (q (w 0x62928d4b11aa 0xbf2012c87711a1 0x167c47985bd0156 0x16445c835115ca) (w 0x1c843b0804f110e 0xd3400088dd12a2 0xab420a40018696 0x157c0e88baf06e6)) (q (w 0xc142d083b9078a 0x238c2f0821d07a2 0x18dc47780250002 0x13c443834911aa) (w 0x965c8800191ce 0x14e294806b11a1 0x14a4029816b0529 0x205c00080250d02))) (q (q (w 0x2352000c04f110e 0x447740258c6e 0x32d40614001804a 0x157a029c04f110e) (w 0x4e0098009001e 0x14c035c02511dd 0x874393801280a7 0xd8a009c04f110e)) (q (w 0x1e7c22040ab936a 0x21ac1878d070c3e 0xb5c15588a11bca 0x2dec2de80c304fe) (w 0x221c02c88b906a2 0x4c47188f3009e 0x13b4299401380d6 0x49421f40898112)))))) (q (q (q (q (q (w 0x94477808911ba 0xd244798013081a 0x14c24d800111b2 0xe8c6ed83328027) (w 0xe74035858707f2 0x13c443834912a6 0xe8a012c01300a6 0x161c18e842303de)) (q (w 0x4e009802500d6 0x4dc2b88ddb0715 0x9602788870002 0xa6440b40538d06) (w 0x1d9c392895111ba 0xd2c10e88e315ca 0x13c4438351069a 0x14aa035c01311ce))) (q (q (w 0xfcc03588f3058e 0x13c4438137004a 0x3642012c0530002 0xa04166802103b6) (w 0x221c4688001026e 0x23ca010c025009e 0x205c0b880210082 0x14c012806111ba)) (q (w 0x236402c88b911aa 0x221c17480130002 0x8646a80df009e 0x3122012c3bf07d5) (w 0x179c182800f0042 0x3e0278887039a 0x8c424c8161084d 0x319c6bc872f017a)))) (q (q (q (w 0x7f42d28ddb0ec6 0xd441a6834b1a66 0x13c44385e7069e 0x401288e3001e) (w 0x1cf406d400f91aa 0xd3410285a50ece 0x236401088a106a2 0xa0c19340258002)) (q (w 0xf0c1db855f06e6 0x8744c083050b42 0x3c435802511c6 0x18dc477803b0bce) (w 0x13c443834911aa 0x7f4045400f91a2 0x22e40418d3311e6 0x1cfc34c811500b2))) (q (q (w 0x4c473895111ba 0x1cec391807f10d6 0x228400088d900da 0xd341a5800f0042) (w 0x640b804f110e 0x6000863b11a9 0x3e3808a3d0671 0x54c0aa81891ae5)) (q (w 0x1e414383128027 0xdcc6e18bae8043 0x9610e85e10b52 0x13e017866f0a99) (w 0xbfc5a380c300d1 0x118c01283a5009e 0xf1c197800d0756 0xdcc1be83950732))))) (q (q (q (q (w 0x16a409a83af01f6 0x841a9821d0bc2 0x29f457e8382804b 0x17842d4813501f6) (w 0xc841b7802106a6 0x3ec2eb821d004a 0x17c10e85e10b52 0xd4c1be8bee804b)) (q (w 0xbfc328837e809f 0x8410e8d1702fa 0x2d1c1f5405380be 0x14e029821d0bc2) (w 0x14c17f878d06f5 0x178402780e106da 0xcac02f8021043a 0x149c1fd854c809f))) (q (q (w 0xdc4199832101c2 0x8742f0832b009e 0x32c1bf404f8042 0xdc419f8a7d06de) (w 0x9402785ad00be 0x1a610e83330642 0x840298d1705fd 0x862029c06900be)) (q (w 0x2f4c1d58137001a 0x33640f382350f4e 0xdb45d78399067e 0x841a9821d0bc2) (w 0x9402785ad00be 0x149c24e405f80d2 0x16b4034805f00a6 0x841a98025009e)))) (q (q (q (w 0x2aec5a340218bc2 0x256a012cc6d03a6 0x4c2a08c310222 0x16409b83290052) (w 0xbec3bc8683004a 0x34028804d08c6 0x280c19780050022 0x343bc821a801b)) (q (w 0x194c228400d8042 0xa429189c70c66 0x150429385250d02 0x18fc015401383fe) (w 0x940e383ec804b 0x333400682db0026 0xc842318085000e 0x149400185270d02))) (q (q (w 0xbec5a380fc800f 0x14f43408321000e 0x163c16b8408800f 0x4e0e28008801b) (w 0x7404380f1192d 0x2405581ef03ea 0xeaa009c3810026 0xa0408f811719da)) (q (w 0x94c09d81410026 0x17ec00e4013870e 0xae56b815a804b 0xaba026cd410745) (w 0xc140e38a350462 0xc62027cca705ae 0x149c2c040518b1e 0x15542cb8c3080a7))))))))) (q (q (q (q (q (q (q (q (w 0xb8401484bb0cc2 0x1a631f804880bf 0x2052025c0590095 0x49c3e787af02ce) (w 0x22ec3898a9480d7 0x276a036c01f02ba 0x18c05083290162 0x1b40b48819152a)) (q (w 0x7c40f781e700d6 0x57454f84b10a7a 0x149c05b851f005e 0xb8c28a803480c7) (w 0x1b600f8ac50aaa 0x1b4042c4e31529 0x5740b488bb00db 0x21e0358029003e))) (q (q (w 0x147c043881900d9 0x7405b806b00c6 0x57400f85270052 0x357c01a40638096) (w 0x5fc115839d02ba 0x8ac1b3804b00c6 0xb5c034403580c6 0x120c00d858f0cb6)) (q (w 0x2fd44484035806a 0x6c17280ef0c7e 0xd60258063006a 0x196c17180f70455) (w 0x79c0f781f30cc2 0xd63408063006a 0x196c6da82e3097d 0x8ec0f581e9011e)))) (q (q (q (w 0x1a040bf825b1a82 0x26f43e9406382ba 0x96c042806d9032 0x18c00f802900d6) (w 0x12e01a804b02ba 0xd40258a9f0419 0x2440b68016806b 0x51c00580111176)) (q (w 0x7c2aa805f06ee 0x2f14080809f062a 0x165c0fc81f30206 0x2a7435a866105c6) (w 0xd4170815d158a 0x17e00a808c8097 0x96c018808f12fe 0xf40ae852b0b9e))) (q (q (w 0x12d425d803d197e 0xc60ae80350096 0xd617086810099 0x62c020812b112d) (w 0x10c654863f05ca 0x196c30982311af2 0x8fc12e825903e6 0xd42b08031009e)) (q (w 0xf41df803d05c2 0xd425d887a806b 0x71c3798578806b 0x12e2c7868105ae) (w 0x10c026c63f00c9 0x18e29380290096 0x2044138d6f09b1 0x29ec330861f0afa))))) (q (q (q (q (w 0xb741a3818f0a8a 0xbc6a1806100c6 0x32fc65140638d02 0x19842a2852704ca) (w 0xa2042c1ef03e6 0x10c042804d809a 0x8403185270096 0x106c1b584be80c7)) (q (w 0x1a041338b651462 0x175c4b98134810b 0x18c04286811abe 0x16414f8e19006a) (w 0x1fbc24d84f2810f 0x5e431f8e191122 0x99453b8341018a 0x16402182dd009e))) (q (q (w 0x9c2044c03500c6 0xa5c0f9865b05c6 0x14ac0cd8347153a 0xd4031808505ba) (w 0x8c416240898112 0xd0405f81f30cb6 0x1643408089063e 0x2c9a044c08705ba)) (q (w 0x226340808904b2 0x1eac44b849b13c1 0x18fc654818b1c32 0x10c066801d14ce) (w 0x296a045c08500b2 0x224045826514ee 0xb7403180350062 0x51442f4089810e)))) (q (q (q (w 0x22403382a31abe 0xd416e8085010e 0x163c1d1408580c6 0x14e45d582e4810f) (w 0xc1c175840d1956 0x12fc240827b12ea 0x214018868101ee 0xfbc0338d5f0936)) (q (w 0x7a416b82b70546 0x4d401a8063010e 0x19c1518d5f07de 0x4d2033c063006a) (w 0xfbc01a80631abe 0x2c5402040878caa 0x225c3e584ed0b7e 0x18fc654818b1122))) (q (q (w 0x1a040438a4505ca 0x18c01a8031009e 0xadc04280670086 0xe74648408583de) (w 0xb8c57f84bf112e 0x196c2ea88950c3e 0x1d143ca858f026a 0x222444e84ed01f2)) (q (w 0x357c24d86811122 0x13c02180850c7e 0x19c03180350062 0xabc0548504810b) (w 0x28d40e382010076 0x1a042c785730096 0xd46af808505ae 0x2165fa803b80c6)))))) (q (q (q (q (q (w 0x32a2043c21d168d 0x62a044c067010a 0x1a0444b85bf010e 0x187c25181d90c7e) (w 0x10c09e8043158a 0x75c2de8b16810f 0x21c101840d0442 0xb8c30f868109da)) (q (w 0xec0428043158a 0x224018803500ce 0x214021832d009e 0x2ab4580403180c6) (w 0x360201ac5bd0ce2 0x25b407c403b8f3e 0x213401389310e6a 0x8b44eb801d1c22))) (q (q (w 0x2fac15b823f03ba 0x14b402c829b17ce 0x19b2013c30f05d2 0x9c37c87951386) (w 0x190c1878b351502 0x14b4172805b09da 0x93c39a402780b2 0xa6c3318b35004e)) (q (w 0x159401686370d32 0x19b411481dd0cd6 0xcdc27687450f2a 0x3bc3a68701066a) (w 0x13e2968059012a 0x13c4f58de51161 0xcd430f82b70ffe 0x25407784ed0cd6)))) (q (q (q (w 0x1d34380852d00b2 0x102027c7450f2a 0x3bc016804f061e 0x13e2968059012a) (w 0x11641f08d110759 0xadc19c823f1bb6 0xc6c1ed840107fe 0x130409b8359060e)) (q (w 0xadc052838a80b7 0x13c09b805b066a 0x3bc260874d0e02 0x13e2968059012a) (w 0x1afc3eb84a906c9 0x42968d27121a 0x16c013804080b7 0x10741c6829b0cc6))) (q (q (w 0x130401880c3030e 0x13c29b85351a52 0x14b402c809501de 0x18dc016402789da) (w 0x18dc29484fa809f 0x18e0c8824480b7 0xb5c59981ed0161 0x21e000837880cf)) (q (w 0x2f9a044c525025d 0x1a3a045c4ed1362 0x4383408d8002 0x246000870a811f) (w 0x1c3204fc00113d1 0x435e40a18002 0x2a60008206814b 0x44a055c0010f01))))) (q (q (q (q (w 0x461540b78002 0x30e00086c6817f 0x38e2065c0010955 0x432340cd8002) (w 0x37e00086aa81b7 0xad2070c0010591 0x4c1f340018002 0x25602c80948027)) (q (w 0x1eaa071c5e30b11 0x2214441889d184e 0x218a072c897112a 0xe6c43140ef85ae) (w 0x3e407789d281f3 0x1614048875a81df 0x17dc2fa81e30b82 0x846248b5c8123))) (q (q (w 0x1842928681079a 0x3e64f681d1000a 0x3ee016863703c1 0x840158c490a15) (w 0x3ec1e6863713aa 0xb42928681000a 0x112a015c11503a2 0xc3c4f6802b1456)) (q (w 0x3ee65981308057 0x274a080c52700b2 0xae01781010056 0x74407c826f1671) (w 0xac4098527114a 0xac452881316ba 0x1494029402b8a4e 0x741378c6280a7)))) (q (q (q (w 0xac40f88f900a6 0x3e4293852503a2 0x14e01880fc8057 0xac01685250c76) (w 0x18ec2578dd28057 0x87c2bd40f98a4e 0x7446338b3119de 0x1a0407c801d17e2)) (q (w 0x2fc207cc1d10056 0xac0e8838b0d02 0x84009821b01f2 0x1402c80f90052) (w 0xbba002c02b0a4a 0x1f82015c2ed008a 0x5c40b489290ac6 0x209c47480bb0266))) (q (q (w 0x2a5c46340459192 0x3e610e83a48177 0x40644f81711025 0x40e4168171119d) (w 0x15ca089c5e90435 0x6bc0d5835305a6 0x45c2f08112822f 0x273c28689cc8227)) (q (w 0x44e00a8112822f 0x356c1488393041d 0x1bdc3a183370672 0x17b416b8156823f) (w 0x52c65e400d801a 0x97405141258d02 0x289a051c12504c6 0x40445541258776))))))) (q (q (q (q (q (q (w 0x40e081892e8203 0x1d3c00b816d1079 0x49e0f088cc802f 0x2062050c6910141) (w 0x3c4076412b8306 0x7466a8d4481db 0x206340807f0102 0xaa2096c0590081)) (q (w 0x1f5c09e8d290936 0x126c0338846825f 0x128c021802d1a52 0x4be6bf8067825e) (w 0x34a409780311bd9 0x19c6f6412f80ce 0x208429488fb0102 0x27ea033c067025e))) (q (q (w 0x8e431d83cd0936 0x1bdc01d87de8103 0x7f4183833504be 0x22fc00983e10596) (w 0x16400285570052 0xb4484800311ee 0x149c2928043122a 0x19c01780810742)) (q (w 0x841b080708077 0x26c04088a7091a 0x14944918527120a 0x4b44a4407180ce) (w 0x14942528923005e 0x31c038898d05d2 0x19c01d84a50136 0x1c614c80668077)))) (q (q (q (w 0x149404080530075 0x1494029403b80ce 0x4b603380810137 0x1f2a097c03b1095) (w 0x1f143eb863f00e2 0x19c293803b0faa 0x1644c6403b825e 0x6c252812700e3)) (q (w 0x204029412f8076 0x14e0338525025e 0x14c01d88390035 0xc8c1f0403b825a) (w 0x25c417382b080a7 0x14c3fd84f3017a 0x3c412f8027122e 0x16401d852b103a))) (q (q (w 0xa04484800311ae 0x46a013c3cd005a 0x275c15982af0506 0x6e42258559038e) (w 0x302033c68104be 0x32428583310616 0x217449a89eb003a 0x35e414180dc8103)) (q (w 0x19c04080ed18ce 0x282033c29b056e 0xce4185839103be 0x30d403383f501ce) (w 0x1ba435286d30dee 0x1ab457984eb09d2 0x2cd435786b10d66 0x24d442e8055022a))))) (q (q (q (q (w 0x18dc52989eb05ca 0xf3429580590076 0x201a033c027018e 0x10427980ef00a6) (w 0xba402c863714a6 0x19c078813706b2 0xec29589ed018e 0x1efa013c027079a)) (q (w 0x7403789d704fa 0x20ac294890500fe 0x2fc46bc4053804e 0x19e1408681039a) (w 0x103420c80a30761 0x3c3a685391ab6 0x2d7401d8681039a 0x23dc40e8059117e))) (q (q (w 0x22fc16580270a52 0x14c31b805300b2 0x6044f3400f93ce 0x3e4c7800f012a) (w 0x3c29283cd0041 0xc1c3af8d80804f 0x4c1f0855703fa 0xb2c31a80030212)) (q (w 0x243c02c8005117e 0xb446b890911ee 0x149400d8043122a 0x9c31d80038a4e) (w 0x8fc0b14013801e 0xc3c03f84d5003a 0x22d41cd83ea8077 0x226c4a489230076)))) (q (q (q (w 0xadc02380408077 0x252429289230076 0x31c2938905005e 0x49c31f88cd1056) (w 0x3c01380030026 0x3c013800300e2 0x3c01380030c6e 0x3442340039096)) (q (w 0x3631d80430006 0xc007c08507d5 0xd145ae40138086 0x10c01680030a32) (w 0x34009852911ee 0xc006800e8027 0x1a040b5862c801f 0xa013c5290006))) (q (q (w 0x82400e40538096 0x9e029802680df 0xfaa007c00f0a52 0x1c600180538062) (w 0x2d72040c0650051 0xb8c25f80f70386 0x163c340865b0cc2 0x7a414540858006)) (q (w 0x14a44458c39010a 0x18fc007808100e2 0x374c009c013001a 0xc40098cc28103) (w 0x276a050c0030102 0x4e00980a1004e 0x4c040852900e1 0x10c31d80528027)))))) (q (q (q (q (q (w 0x9e001801300b2 0x30e400182dd0109 0x10c4ed863f1116 0x34294801300b2) (w 0x110c5114003804e 0x62c032888b0fde 0x276c653863f1952 0x149c01780210086)) (q (w 0x1494006801300b2 0x3c09e40038006 0x2d2001c0030fae 0xc01e82d9039a) (w 0x258c48c400d879a 0x360068238801f 0xb41e682d9007d 0x3902009c63b0006))) (q (q (w 0x4c00e800d0a4e 0x2772006c2390c76 0x162938681000a 0xa52004c0091999) (w 0x4e0e6868117e2 0xb540e082cf09a9 0x8c467540278006 0x275c07183070ab2)) (q (w 0xb5451580271af2 0x294c59a81650896 0x254006863713ce 0x4c34081cd1442) (w 0x27ac0168003007a 0x4e295800d00a6 0x4c013c98d0059 0xb2009c00d00a6)))) (q (q (q (w 0x34029801301e6 0x330a01fc9ed0027 0x3401f80310026 0x4c02c80268027) (w 0x19a009c00d00a6 0xf4009898f001a 0x4e00680530006 0xc65878681044d)) (q (w 0x1fbc44a809d112d 0xe201fc88b1106 0xf201cc0130a52 0x4a029c0030792) (w 0xe4029802d00b6 0x2e431f80e480b7 0xb842c7823d0746 0x327402d80510096))) (q (q (w 0x3401c81c300a6 0x4c2948003007a 0x135c1f34039805a 0x340d7829d05ea) (w 0x36409081d48097 0xa040918cc70096 0x14a4001803d001a 0x42c021404b8026)) (q (w 0x2c9a028c0390096 0x1a0431f8c3904fa 0x12c0218003007a 0x14a429d803900a2) (w 0xe402580430026 0xe601c804b13b6 0x12e01c8059131d 0x18c019863f1ab1))))) (q (q (q (q (w 0x14a4001803d0096 0xe402c80430026 0x18431b803a8027 0xc07e82d517a2) (w 0x34292802f005a 0x8bc09880130536 0xf24018403393da 0x9e01980268063)) (q (w 0x7400985270f1d 0x132013c9ed004e 0x14541ac83730222 0x12ec2aa80070a22) (w 0xbc016801f004e 0xc00680290312 0xb7c4e340278026 0xbc31f898f00ca))) (q (q (w 0xc0ca8059005a 0x10a013c0270026 0xb541cd4029809a 0x4c292800307d6) (w 0x4c0138029001a 0x26c4c74027801a 0x9c02c8013001a 0x5b401886c0804f)) (q (w 0xc6013822f0262 0x104410b82d90165 0x3400180050062 0xa400940058026) (w 0x145ae4029801a 0x4c293819f0052 0x15540598006800b 0x12ec208821705b2)))) (q (q (q (w 0x340018029000a 0x574009802f003e 0x1e4f68005804e 0x1494010820b037d) (w 0x1554002802f001a 0x7c00180070976 0xe013815d0026 0x6c001805900d1)) (q (w 0x1665c8003804e 0x3172003c0031721 0xadc120400d817a 0x1abc3748047049a) (w 0x454187800d12ba 0x4e06a802c801b 0xb200fc0031689 0x1fc06940278c7e))) (q (q (w 0x6345a282688053 0x26546b0402f8006 0xc619c86f70d5a 0x49a019c0031719) (w 0x359c00e40398ac6 0x1c1d8403b80fe 0x11e0018d4a807b 0x105c325804b803a)) (q (w 0x13645288b51156 0x14620b811f0bed 0x14460580e10c81 0x1bdc3ff830b0612) (w 0x1acc35684eb1466 0xa6c4ae86e315e6 0xea028c417022a 0x24144968051017a)))))))) (q (q (q (q (q (q (w 0x134027893510ba 0x2f46b3403b931e 0xf3401d8a52809b 0x20c4e9403b807a) (w 0x2d744f5803b001a 0x8fc1114053833e 0x249418785bf0476 0x22a42f481cd0106)) (q (w 0x2d74010891d1246 0xec01e805311f2 0x24201dc98f079a 0x10842908031093e) (w 0x1d0c3598a3304ae 0xc659a84e90d5a 0x1efc11d842d1891 0x179c0e6802d0062))) (q (q (w 0x2612018c93d126a 0x74285824b0182 0x1ffc18583090062 0x1acc35686d30dee) (w 0xc642e89350536 0x1a2c20f858301fd 0x2a418583090002 0x33c125807314b2)) (q (w 0x742858491166a 0x2f400c8d67005a 0x2174496803100aa 0xec44f58115126a) (w 0x13c00f80070076 0x367c3aa87be8003 0xc344a48807005e 0x664788307061e)))) (q (q (q (w 0xbc405e8d670a15 0x1bdc35686e712ba 0x13c08a80190ffe 0x401083b113d6) (w 0x294c01d83cd000e 0x13c4664001931e 0x23c401c40018002 0x6c31b89e70d82)) (q (w 0xc0b6817102ee 0x6c4cf8001079a 0x13e429b40018002 0xc3414019881e) (w 0xab405680f8805f 0xc6001821d05f2 0xe9a01cc1e50039 0x201dc0031a96))) (q (q (w 0x6027803b10ee 0xee0d0823310a9 0x2d7201ec0030089 0x23ec48c892f001a) (w 0x95419c40459156 0x1360268af2809f 0x2292029c72b0059 0x28d421140558b9a)) (q (w 0x9c6a7405b8546 0x18e013889080c3 0x111a032c0271105 0x18fc3a18497140e) (w 0x29c24d896915e6 0x329c0328115005a 0x16c14f806300c2 0x250c006802480c3))))) (q (q (q (q (w 0x1ffc15e86f8804b 0x9420b8907061e 0x253a031ccc100aa 0x874418801d0afa) (w 0x30b44578c0b1802 0x1c043cf879519ae 0x1d343a18745034e 0x1c1432085370e96)) (q (w 0x229445884ed0082 0x190c4568837116e 0x307a020c29b0002 0x2d72006c00d0b86) (w 0x1440168491009a 0x34483893710c2 0x190c0208025022a 0x1c7c1d9400d8002))) (q (q (w 0x1c5c05283890726 0x27c06f815a804b 0x1c1424f849100f6 0x14dc00c84f7004a) (w 0x281c51989ad12d2 0x1bdc37e86ff0d5a 0x249448f830f0ffe 0x22a4424891b11f2)) (q (w 0xa6c0228063001a 0x1c04980610c86 0x1cdc57b400d8002 0x35c4ae83f70542) (w 0x6608a84171286 0x45406b801312b9 0x330402a8019120e 0xaec02740199a9e)))) (q (q (q (w 0x6d411285d8804b 0x30b405b80a90eb6 0x4c3714041821e 0x1d4012807b0082) (w 0x1d143808a330f2a 0x13b429b874d0e8e 0x22dc45288b11106 0x2272009c8ad106e)) (q (w 0xa84364402580a6 0x4c0128ca90116 0x329c03080190c86 0x3400080070126) (w 0x24bc0d288908027 0x4c4558919001e 0x1c0498061001a 0x11c41f400d8002))) (q (q (w 0x87c1828de0801f 0x40028013803e 0x960018b3a8033 0x2ebc1b982ad046d) (w 0x945b981d100f2 0xee41e28135014e 0x87418283d10b42 0x47409240258bc2)) (q (w 0xcfc03740418006 0xda41ec811703ca 0xd4c008801506aa 0x11600183590016) (w 0x11e1518a351bc1 0xa3c0d3802b0f91 0x23c05587530e32 0x1c0c27c84f70196)))))) (q (q (q (q (w 0x28cc4d686930cd2 0x1bfc373879f0f2a 0x1ffc37b86f90dfa 0x11c483830f07fa) (w 0x23fc47e80071202 0x640228025000a 0x13040008643001e 0x1e5c177400f801a)) (q (w 0x137c13a861f020a 0x6600182c102fa 0x2fc04380e10045 0x1d403d810d02b2) (w 0x1ba414682ee8047 0xfd407086af1816 0x141a015caf302b6 0x3e00780031a96))) (q (q (w 0x378a022c00307c9 0x2d7400080450c26 0x116007863d1116 0x3d43f782b70679) (w 0xd2023c50d0a12 0x9ec17e83071792 0x1d1c3808a33008e 0x29c24d8d5b0e9a)) (q (w 0xac37580c4806b 0x2b6c082811907be 0x20cc44984df09b6 0x197a023c003047e) (w 0x1d342be87011942 0xac2488d5b0986 0x11c22682890046 0x216c27384f709f2)))) (q (w 0x62c01f85bf1ac6 0x35644198893043a 0x225c01a889d061e 0x353c016888307c6) (w 0x3f9116 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,223),(2,647199),(3,241),(4,1071980969953919142),(6,554663031657942712200563261471),(7,554659404363948011002140033055),(9,1121509569194778702),(11,7084207329024163233825),(12,4584369330238999902557572564484155),(13,704545),(14,1425454),(15,235),(16,129207717544050),(17,9135466937892494219793403373544589505631277539355),(18,9187537015029332631666),(19,1523767),(20,1117005965003448351),(21,692762822216536973845106307817330811382659587145969385494),(22,1523798),(23,238),(24,8670956120072355496050),(25,207),(26,189339823154722491187180324187174957428874464192626719),(27,1135012671697158205),(28,124258102992942),(29,11142914320168420458531),(30,131954281152545),(31,186345845796034818059707419023907931715474985551396895),(32,986401031759044747),(33,1491030),(34,554659404363947973618744688671),(36,12214255649),(37,46),(43,123158188458017),(44,1581239),(45,139104932520050),(47,123158390112289),(53,105563317993505),(54,107215269855265),(68,1013430325701976209),(70,1841990940500246534),(73,1523827),(75,55),(83,139104932790386),(86,129203019341938),(87,1139532212229529633),(88,1121499123901980838),(93,8633941019883402027051),(97,18943669318712983088976300106284654626),(102,15053106169082507141192),(104,309520072839559989372977274906),(109,2535581007247792759326507889188896),(116,5111771407403723097935866404495474),(125,113262584062016),(128,1008911882129981473),(129,1135030264285593633),(136,136902688039065),(137,107213860454534),(148,7600923335263932358715),(149,107215269888033),(156,136901479833735),(161,8634004010904221769771),(166,56825306493165181198278796),(175,7160307139843803676287237167374396),(185,105563586494497),(187,105563586183201),(197,15704965226),(203,616567892599378012461369319538),(204,1878069771875614780),(206,91281500304216125042147366),(214,873796743799586950),(217,999901933895303246),(222,12987503185538090393632),(223,1080987620459036702),(231,124258304254087),(251,777497074875311477968066723887),(253,8302034753245873905809),(264,8302034752697594519697),(266,1058470171944280203),(267,1121523865665069209),(270,15772442738),(280,134705409581170),(284,1491059),(289,16643940382),(291,8265006116423945207841),(315,124808731189362),(317,1139547609687883890),(338,9335065933273478987933),(339,75263934305757314929655965),(351,120410684416114),(369,136905641074802),(379,105563586428961),(382,1139547610761887858),(395,1139547610090717298),(449,113263121064070),(463,1139547610761625714),(466,8338874179505261527154),(478,4103680161037077476063644573151854575995183151),(488,1017933924591100018),(489,896306371543924372040243961903),(497,107214867447922),(504,75263934305749616066535569),(514,123158188490785),(520,1121530462734835865),(530,279807093454649707523289243680),(548,1080981022584717456),(552,1071984269831291080),(601,67707963330606158870315041),(609,34156139369260888915304480),(664,128649974636591),(720,1071985919098699944),(765,131955220676655),(777,136904365695145),(804,8377184878184582828580199610146858),(805,36574175444396339576037408),(828,12282290222),(844,3547451),(854,3383583),(871,19647258394225192691089440),(883,3383611),(886,11585361481450796834863),(896,3547457),(900,11585037196439035723823),(932,279807093454708262015361998880),(944,3416427),(965,26296350451642499535708185),(970,3416445),(975,3383659),(980,113261911916591),(1069,34156139261156903793066016),(1082,708163969013839111175342243872),(1171,1053965470992777249),(1203,3383599),(1205,8191340768109532520587),(1230,113261912186927),(1238,3514721),(1252,1139534415615557826),(1270,2031646),(1305,3481969),(1324,19647258443765338347929626),(1349,13577366650333239574576),(1350,1013431426891710658),(1354,1121520016837673154),(1365,1013431976446238880),(1407,14020088509751939129436),(1413,1957934),(1416,12282363950),(1447,37783212016548400826384464),(1460,119857236893723),(1464,1121530461929537689),(1465,623994324130717167960246534278),(1478,1818831),(1482,1013431975707648145),(1487,1008919579114192929),(1509,995415927595483293),(1523,11806479192865622130720),(1536,113262180384815),(1569,8043708243427744768027),(1599,1008926176184057889),(1611,13825605679),(1612,68010268680585698883141777),(1614,123158188392481),(1625,113262583087151),(1628,14898815007),(1633,1376286),(1648,27381350499),(1664,12987016787981905813536),(1667,13355929156955920621615),(1703,8855364996965891448886),(1709,12987016787981637378080),(1713,309519165923789313519502458912),(1736,1859752),(1754,136903225057464),(1769,942110),(1799,123159127523375),(1800,11806425149670160719904),(1807,109412398870107956040917039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2535828 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x340430f81990e89 0x137a023c4e701d2 0x13600183a5015a 0x73c1b983b90b41) (w 0x11c02682bf16e6 0x225c1f182150062 0x17a4441889d061e 0xe1422840318c26)) (q (w 0x23426180cd0afa 0x8c01580cf0922 0x13dc27c8019089a 0x16fc6b1885b09ce) (w 0x20cc44980310316 0x225c01a889d061e 0x1d403d888307c6 0xb43d4801d0bd2))) (q (q (w 0x57a00cc88b1a9e 0x1d343808be7056e 0xfc0c5849b1ab6 0x22741878019043a) (w 0xf8c4458897006a 0xb4003863f1106 0x4022800f001a 0x16465c888a801b)) (q (w 0x2dc200cc0270006 0x2e3400c402385c6 0x23467040198006 0x1fdc28184dc8057) (w 0x41408a810711b6 0xc6001835506ae 0x6402c80271021 0x9e00185528033)))) (q (q (q (w 0x153a01ac0030a99 0xc270403f8006 0x1360018aaa808f 0x1922027c0031729) (w 0xc0fd40518006 0x15600182a680a7 0x326202cc0030365 0xc1f840618006)) (q (w 0x196001821080c7 0xa92033c00312d5 0x96c00e40038006 0x2c0088112803b) (w 0x266c8800880d3 0xc01f80af02ed 0x13c0b9400382ba 0xc25d8a9500d6))) (q (q (w 0xc25d806c809f 0x646594003809e 0x1be0c68062809f 0xd641aa80690b71) (w 0xee0d1803a80d3 0x16f44d681bd05f9 0x1c670884250dfe 0xe7c27385bd0e91)) (q (w 0x1c6038830704f6 0x179c65980190019 0x383c00c804b005e 0x36025802f0bce) (w 0x208441380711035 0x8c030402f902a 0x18ec00d40718976 0x1ce00c80ba8037))))) (q (q (q (q (w 0x6444280451021 0x3ea022c033012e 0x1d601980450032 0x11403a800f1ba5) (w 0x20aa007c0330032 0x36c325882d005e 0x209c4108825082e 0x204c41188151036)) (q (w 0x7c007804b001a 0x2292006c0330032 0x2962007c0330286 0x2294621800f0252) (w 0xaba007c0330032 0xadc0dd86e70dda 0x384406186cf0dee 0x1ea2017c2050496))) (q (q (w 0x13a022c0970066 0x44f6404f8066 0x68436740758032 0xbe102824b005e) (w 0x92c52c82050a61 0x86012802080f3 0x1f3c039878b0fe5 0x9600c889f102a)) (q (w 0x20b4545840d0069 0x21d403f8825037e 0x1bdc37e86ad1466 0xdc012824b1c22) (w 0xb40198019014e 0x12c02280930042 0xda01ac00d00ea 0x1ce00c830704f6)))) (q (q (q (w 0x296402880990055 0x1dc03e82050e12 0x300401d807f104a 0x1ab44b386e710ea) (w 0x941258e110dee 0xd425b8a8d00e6 0xb4019806f0112 0x1d402580450042)) (q (w 0xcc64b8093001a 0x64c03840258096 0x2724039402b85b2 0x1e201bc019006e) (w 0x3c01b8c0116d2 0x1bc0158035096e 0x94027824b0066 0x3403a80450042))) (q (q (w 0x12c64b804b0126 0x17ec025400d8066 0x2062006c033001a 0x3e00680190002) (w 0xbc18b830f11e9 0xb400f88e50c76 0x228c4748039001e 0xd5c1a988891176)) (q (w 0x25c00c800d06b2 0x182007c01b001b 0x12ec2088053090e 0xdca00dc06302e6) (w 0xb642248db5009a 0xbdc03580550976 0x5740198019193a 0x25c006804900ea)))))) (q (q (q (q (w 0x2c4400e80088043 0x840198b0b0cf2 0x2604b800d0092 0x3ac5e5858d032d) (w 0xc3c0a684b303ee 0xbcc3848105060e 0x8c468387690d32 0x16c081855704ee)) (q (w 0x25c0248057080a 0x640808927040a 0x1dcc1de401d84ea 0x15f463f83d30f3e) (w 0xe0c1b985770082 0x17400e81110046 0xacc15780d9035a 0xb640198b9f0202))) (q (q (w 0x249c2df81390012 0x3c02d8103003e 0x15c010803d080a 0x6403a80970092) (w 0x187c57f401d801a 0x163425e84e70cbe 0x91c08e8067008e 0x155c63f83a907a2)) (q (w 0x1e5470f83d30b46 0x6ec0ce86d10ec2 0x249c10285bf003a 0x2e7c0808139003e) (w 0x40c00482d90066 0xf4202800f00b6 0x1d404b804900ae 0x8400d800d0032)))) (q (q (q (w 0x12403a815d0032 0x1a2004c097001a 0x3445a788e50b7a 0x23d446d840d09ce) (w 0x9c01f861f0afa 0x104410b800300ca 0x5c00080310976 0x17c40c812b00da)) (q (w 0x34024815d0032 0x234c47488a3012e 0x2c00a80330022 0x164000c0070012) (w 0x71c05880008007 0x4c11c400185ae 0x1e0258029000a 0x1c000c0011985))) (q (w 0xcc00382430472 0x1c0028002800f 0x12c4ce80428007 0x12001c003000b) (w 0xc4f680030002 0x66 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h79 h86 h90 h95 h107 h114 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2535828 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3956,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1027,Z2005,(R Z2906 u128 128)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1274,(R u98 Z2154 98),(R u127 Z3260 127)⟩,⟨⟨Z616,Z4110,Z616,Z616⟩,(R (R Z1496 u95 95) u125 125),Z2358,Z3619⟩,⟨Z796,(R u115 Z1791 115),Z2665,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3972 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2031,Z2978⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u59 Z1351 59),Z2229,Z3424⟩,⟨⟨Z663,Z4130,Z663,Z663⟩,Z1530,Z2379,Z3682⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3992,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1184,Z2055,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z516,Z4069,Z516,Z516⟩,Z1404,Z2276,Z3496⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,(R (R Z1654 u95 95) u128 128),Z2465,Z3756⟩,⟨Z948,Z1893,Z2756,Z3917⟩⟩,⟨⟨⟨Z282,Z4015,Z282,Z282⟩,Z1217,Z2109,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4089,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1440,(R Z2326 u125 125),Z3574⟩,⟨Z779,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u127 (R u115 Z2843 115) 127),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R Z2009 u71 71),Z2912⟩,⟨⟨(R Z401 u71 71),Z4037,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1285 u90 90),(R u98 Z2161 98),Z3319⟩,⟨⟨Z622,(R Z4114 u107 107),Z622,Z622⟩,Z1501,Z2363,Z3637⟩,⟨Z816,(R u34 Z1801 34),(R u115 Z2679 115),Z3855⟩⟩,⟨⟨⟨Z161,(R Z3978 u79 79),Z161,Z161⟩,(R u18 Z1089 18),Z2040,Z2997⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1369,Z2236,Z3452⟩,⟨⟨(R Z667 u79 79),Z4137,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1548 u86 86) u90 90),(R u127 Z2422 127),Z3694⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2730,Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3997,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,Z2060,(R u59 Z3075 59)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,Z1412,(R (R Z2300 u47 47) u61 61),Z3506⟩,⟨⟨Z716,Z4167,Z716,Z716⟩,Z1659,Z2474,Z3762⟩,⟨(R u115 Z953 115),Z1901,Z2779,Z3922⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4019,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1227,Z2117,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z591,Z4096,Z591,Z591⟩,Z1447,Z2330,Z3591⟩,⟨Z783,(R u98 Z1731 98),(R u115 Z2623 115),Z3809⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R u127 (R u115 Z2850 115) 127),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3964 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,Z2014,Z2947⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R u18 Z1299 18),(R u59 Z2180 59),Z3328⟩,⟨⟨Z632,(R Z4120 u107 107),Z632,Z632⟩,Z1507,Z2368,Z3649⟩,⟨Z820,(R u34 Z1812 34),Z2690,Z3868⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,(R u7 Z1132 7),Z2044,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R u65 Z452 65),Z4061,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),Z2261,Z3463⟩,⟨⟨Z681,Z4145,Z681,Z681⟩,Z1617,Z2450,Z3721⟩,⟨(R u18 Z890 18),Z1875,Z2745,Z3905⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4003,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2068,Z3111⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,Z1426,Z2307,Z3538⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R Z2485 u128 128),Z3767⟩,⟨(R u115 Z963 115),(R u34 Z1910 34),Z2793,Z3926⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4023 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1232 u86 86),(R u34 Z2131 34),Z3221⟩,⟨⟨Z604,Z4100,Z604,Z604⟩,(R (R Z1471 u31 31) u61 61),Z2335,Z3602⟩,⟨Z787,(R u98 Z1739 98),(R u115 Z2633 115),Z3823⟩,⟨(R u82 Z1008 82),Z1955,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3968 u79 79),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1070 u86 86),Z2020,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4047,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1308 18),(R Z2192 u47 47),Z3339⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1515,Z2374,Z3665⟩,⟨(R Z824 u79 79),(R u98 Z1828 98),(R Z2699 u114 114),Z3877⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1179 u71 71) u95 95),Z2051,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4065,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1395,Z2267,Z3488⟩,⟨⟨Z698,Z4158,Z698,Z698⟩,(R (R Z1631 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3735⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90) u114 114),Z1886,(R Z2751 u125 125),Z3909⟩⟩,⟨⟨⟨Z247,Z4011,Z247,Z247⟩,Z1213,Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,Z1430,Z2320,Z3553⟩,⟨(R u7 Z735 7),(R u98 (R u65 Z1695 65) 98),(R Z2512 u51 51),Z3794⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R u127 Z2834 127),Z3930⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4029,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1247,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,Z1481,Z2343,Z3615⟩,⟨Z792,Z1764,(R (R u115 Z2645 115) u123 123),Z3830⟩,⟨(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),Z2888,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R Z2006 u71 71),(R Z2907 u128 128)⟩,⟨⟨Z392,Z4034,Z392,Z392⟩,Z1277,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z617,Z4111,Z617,Z617⟩,(R (R Z1497 u95 95) u125 125),Z2359,Z3632⟩,⟨Z797,(R Z1794 u107 107),Z2666,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2033,Z2989⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u59 Z1356 59),Z2230,Z3432⟩,⟨⟨Z664,Z4131,Z664,Z664⟩,Z1536,Z2380,Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3994,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1186,Z2056,Z3071⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,Z1406,Z2294,Z3498⟩,⟨⟨Z706,Z4164,Z706,Z706⟩,(R (R Z1655 u95 95) u128 128),Z2466,Z3758⟩,⟨(R u115 Z950 115),Z1894,Z2757,Z3918⟩⟩,⟨⟨⟨Z288,Z4016,Z288,Z288⟩,Z1218,(R Z2112 u107 107),Z3177⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4093,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R Z1441 u90 90),(R Z2327 u125 125),Z3575⟩,⟨Z780,(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3805⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u127 Z2846 127),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3961 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1044,(R Z2010 u71 71),(R u59 Z2914 59)⟩,⟨⟨(R Z402 u71 71),Z4038,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1286 u90 90),(R u98 Z2163 98),Z3323⟩,⟨⟨Z628,(R Z4115 u107 107),Z628,Z628⟩,Z1502,Z2364,Z3639⟩,⟨Z817,(R u34 Z1802 34),(R u115 Z2680 115),Z3857⟩⟩,⟨⟨⟨Z172,(R Z3979 u79 79),Z172,Z172⟩,(R u18 Z1094 18),Z2041,Z3003⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,Z2240,Z3456⟩,⟨⟨(R Z668 u79 79),Z4138,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1551 u86 86) u90 90),(R (R Z2430 u79 79) u107 107),Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z2733,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1191,Z2063,(R u59 Z3079 59)⟩,⟨⟨Z522,Z4076,Z522,Z522⟩,Z1413,(R (R Z2302 u47 47) u61 61),Z3517⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),Z2479,Z3763⟩,⟨Z960,Z1903,Z2781,Z3923⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4020,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1228,(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z595,Z4097,Z595,Z595⟩,Z1455,Z2331,Z3594⟩,⟨Z784,(R u98 Z1732 98),(R u115 Z2624 115),Z3813⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R u127 Z2852 127),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3965 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2016,Z2948⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,(R u18 Z1302 18),(R u59 Z2184 59),Z3333⟩,⟨⟨Z633,(R Z4121 u107 107),Z633,Z633⟩,Z1509,Z2369,Z3651⟩,⟨Z821,(R u34 Z1813 34),Z2691,Z3873⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,(R (R Z1151 u31 31) u55 55),Z2045,(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R (R Z1392 u95 95) u123 123),Z2262,Z3464⟩,⟨⟨Z692,Z4147,Z692,Z692⟩,(R (R Z1628 u31 31) u64 64),(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨(R u18 Z891 18),Z1877,(R Z2747 u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1199,Z2070,Z3112⟩,⟨⟨Z530,Z4080,Z530,Z530⟩,Z1427,Z2309,Z3540⟩,⟨Z721,(R u98 (R u65 Z1689 65) 98),(R Z2486 u128 128),Z3773⟩,⟨Z964,(R u34 Z1911 34),(R (R Z2802 u86 86) u114 114),Z3927⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4024,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1234 u86 86),(R u34 Z2134 34),Z3222⟩,⟨⟨Z607,Z4101,Z607,Z607⟩,(R (R Z1473 u31 31) u61 61),Z2337,Z3603⟩,⟨Z789,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u115 Z2641 115) u123 123),Z3826⟩,⟨(R u82 Z1009 82),Z1958,(R (R Z2881 u55 55) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3969 u79 79),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u86 86),Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2223,Z3341⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,Z1516,Z2375,Z3668⟩,⟨(R Z825 u79 79),(R u98 Z1829 98),Z2700,Z3878⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3987,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1180 u71 71) u95 95),Z2052,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4066,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1399,Z2268,Z3489⟩,⟨⟨Z700,Z4159,Z700,Z700⟩,Z1643,(R Z2461 u64 64),Z3738⟩,⟨Z917,Z1887,(R Z2752 u125 125),Z3914⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4012,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1214,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,Z1437,(R Z2323 u125 125),Z3560⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1714 34),(R u115 Z2525 115),Z3799⟩,⟨(R u18 Z974 18),(R u34 Z1923 34),(R u127 (R u115 Z2837 115) 127),Z3931⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4030,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1248,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z613,Z4105,Z613,Z613⟩,Z1490,Z2345,Z3616⟩,⟨Z793,(R Z1769 u51 51),(R (R u115 Z2646 115) u123 123),Z3831⟩,⟨Z1021,Z1985,Z2897,(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R Z2007 u71 71),(R Z2909 u128 128)⟩,⟨⟨Z395,Z4035,Z395,Z395⟩,Z1280,(R u98 Z2158 98),Z3317⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3633⟩,⟨Z814,Z1799,(R Z2671 u51 51),Z3852⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2034,Z2992⟩,⟨⟨(R u65 Z441 65),Z4053,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u59 Z1357 59),Z2233,Z3434⟩,⟨⟨(R Z665 u79 79),Z4132,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1542,(R u127 Z2411 127),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3995 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1187,Z2057,(R u59 Z3073 59)⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,Z1407,(R (R Z2297 u47 47) u61 61),Z3500⟩,⟨⟨Z713,Z4165,Z713,Z713⟩,(R (R Z1656 u95 95) u128 128),Z2468,Z3759⟩,⟨Z951,Z1898,Z2767,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4017,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1225,(R Z2114 u107 107),Z3197⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,(R Z1444 u90 90),(R Z2328 u125 125),Z3582⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨(R u18 Z986 18),(R u98 Z1942 98),(R u127 Z2847 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3962 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1046,Z2011,(R u59 Z2916 59)⟩,⟨⟨(R Z403 u71 71),(R Z4039 u107 107),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1290 18),(R u59 Z2173 59),Z3325⟩,⟨⟨Z630,(R Z4116 u107 107),Z630,Z630⟩,Z1503,Z2365,Z3641⟩,⟨Z818,(R u34 Z1810 34),(R u115 Z2681 115),Z3861⟩⟩,⟨⟨⟨Z173,(R Z3980 u79 79),Z173,Z173⟩,(R u18 Z1095 18),Z2042,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,Z2242,Z3460⟩,⟨⟨(R Z670 u79 79),Z4139,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1552 u86 86) u90 90),Z2435,Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2736,Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3999,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,Z2064,(R u59 Z3080 59)⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,Z1418,Z2303,Z3524⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R Z2482 u128 128),Z3764⟩,⟨(R u115 Z961 115),Z1905,Z2782,Z3924⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4021,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1230 u86 86),(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z596,Z4098,Z596,Z596⟩,(R (R Z1469 u31 31) u61 61),Z2332,Z3595⟩,⟨Z785,(R u98 Z1735 98),(R u115 Z2627 115),Z3816⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z2859,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3966 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1065,Z2017,Z2958⟩,⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1303 18),(R u59 Z2186 59),Z3335⟩,⟨⟨Z634,(R Z4122 u107 107),Z634,Z634⟩,Z1510,Z2370,Z3661⟩,⟨Z822,(R u98 Z1826 98),Z2692,Z3874⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1156,Z2046,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R (R Z1393 u95 95) u123 123),Z2265,Z3465⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,(R (R Z1629 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3730⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R Z2748 u125 125),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1200,Z2076,Z3113⟩,⟨⟨Z531,(R Z4081 u107 107),Z531,Z531⟩,Z1428,Z2313,Z3542⟩,⟨Z722,(R u98 (R u65 Z1692 65) 98),(R Z2487 u128 128),Z3774⟩,⟨Z970,(R u34 Z1917 34),(R (R Z2804 u86 86) u114 114),Z3928⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4025,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,(R u34 Z2135 34),Z3223⟩,⟨⟨Z609,Z4102,Z609,Z609⟩,Z1478,Z2339,Z3613⟩,⟨Z790,Z1746,(R (R u115 Z2642 115) u123 123),Z3827⟩,⟨(R u82 Z1010 82),Z1959,(R (R Z2883 u55 55) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3970 u79 79) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1074 u86 86),Z2025,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4049,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u59 Z1345 59),Z2224,Z3372⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,Z1525,Z2377,Z3670⟩,⟨(R Z826 u79 79),(R u98 Z1836 98),Z2710,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3988,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1181 u71 71) u95 95),Z2053,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,Z1400,Z2269,Z3493⟩,⟨⟨Z701,Z4160,Z701,Z701⟩,Z1644,Z2462,Z3739⟩,⟨Z922,Z1888,Z2753,Z3915⟩⟩,⟨⟨⟨Z275,Z4013,Z275,Z275⟩,Z1215,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4085,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1438,Z2324,Z3561⟩,⟨Z777,(R u34 Z1715 34),(R Z2539 u114 114),Z3800⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R u127 Z2840 127),Z3932⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4031,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1259,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z614,Z4106,Z614,Z614⟩,(R Z1494 u95 95),Z2356,Z3617⟩,⟨Z794,(R u115 Z1778 115),Z2647,Z3832⟩,⟨Z1023,Z1986,Z2901,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R Z2008 u71 71),(R Z2910 u128 128)⟩,⟨⟨(R Z400 u71 71),Z4036,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1282 u90 90),(R u98 Z2160 98),Z3318⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,Z1500,Z2362,Z3635⟩,⟨Z815,(R u34 Z1800 34),(R u115 Z2678 115),Z3854⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3977 u79 79),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1088 18),Z2039,Z2994⟩,⟨⟨(R u65 Z443 65),(R Z4054 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u31 31),Z2235,Z3451⟩,⟨⟨(R Z666 u79 79),Z4136,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1547 u86 86) u90 90),(R u127 Z2416 127),Z3690⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2729,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3996 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1189,Z2058,(R u59 Z3074 59)⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,Z1411,(R (R Z2299 u47 47) u61 61),Z3505⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,(R (R Z1657 u95 95) u128 128),Z2470,Z3761⟩,⟨(R u115 Z952 115),Z1900,Z2778,Z3921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4018,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1226,(R Z2116 u107 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z590,Z4095,Z590,Z590⟩,(R Z1446 u90 90),Z2329,Z3589⟩,⟨Z782,(R u98 Z1730 98),(R u115 Z2621 115),Z3808⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R u127 (R u115 Z2849 115) 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3963 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1048,Z2013,Z2946⟩,⟨⟨(R Z404 u71 71),Z4040,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1297 18),(R u59 Z2178 59),Z3327⟩,⟨⟨Z631,(R Z4119 u107 107),Z631,Z631⟩,Z1504,Z2367,Z3644⟩,⟨Z819,(R u34 Z1811 34),(R u115 Z2682 115),Z3866⟩⟩,⟨⟨⟨Z176,Z3981,Z176,Z176⟩,Z1129,Z2043,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),Z2247,Z3462⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,Z1606,Z2446,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),Z1874,Z2739,Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4000,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1196,Z2065,(R u59 Z3081 59)⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1425,Z2306,Z3536⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R Z2484 u128 128),Z3765⟩,⟨(R u115 Z962 115),(R u34 Z1906 34),Z2787,Z3925⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4022,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1231 u86 86),(R u34 Z2125 34),Z3220⟩,⟨⟨Z598,Z4099,Z598,Z598⟩,(R (R Z1470 u31 31) u61 61),Z2333,Z3596⟩,⟨Z786,(R u98 Z1736 98),(R u115 Z2630 115),Z3817⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z2875,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3967 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1069,Z2019,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R u59 Z2190 59),Z3337⟩,⟨⟨Z650,(R Z4123 u107 107),Z650,Z650⟩,Z1513,Z2371,Z3663⟩,⟨Z823,(R u98 Z1827 98),Z2693,Z3875⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R Z1177 u95 95),Z2047,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,Z1394,Z2266,Z3467⟩,⟨⟨Z695,Z4151,Z695,Z695⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3733⟩,⟨(R u82 Z901 82),Z1881,(R Z2750 u125 125),Z3908⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4010,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1202,Z2077,Z3117⟩,⟨⟨Z536,(R Z4082 u107 107),Z536,Z536⟩,Z1429,Z2315,Z3543⟩,⟨Z723,(R u98 (R u65 Z1694 65) 98),Z2488,Z3793⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R (R Z2805 u86 86) u114 114),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4026,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1236,(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z610,(R Z4103 u107 107),Z610,Z610⟩,Z1479,Z2341,Z3614⟩,⟨Z791,Z1751,(R (R u115 Z2644 115) u123 123),Z3829⟩,⟨(R u82 Z1011 82),(R u7 Z1962 7),(R (R Z2884 u55 55) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3971 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z2028,Z2965⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u59 Z1350 59),Z2228,Z3378⟩,⟨⟨Z654,Z4129,Z654,Z654⟩,Z1529,Z2378,Z3680⟩,⟨(R Z827 u79 79),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3991,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1182,Z2054,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z513,(R Z4068 u107 107),Z513,Z513⟩,Z1401,(R Z2271 u107 107),Z3495⟩,⟨⟨Z702,Z4162,Z702,Z702⟩,(R Z1653 u95 95),Z2463,Z3741⟩,⟨(R Z941 u51 51),Z1892,Z2755,Z3916⟩⟩,⟨⟨⟨Z277,Z4014,Z277,Z277⟩,Z1216,Z2100,(R Z3121 u123 123)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4086,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1439,(R Z2325 u125 125),Z3572⟩,⟨Z778,(R u34 Z1716 34),(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u127 Z2841 127),Z3935⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4032,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1273,(R u98 Z2152 98),(R Z3229 u128 128)⟩,⟨⟨Z615,Z4109,Z615,Z615⟩,(R (R Z1495 u95 95) u125 125),Z2357,Z3618⟩,⟨Z795,Z1779,Z2664,Z3847⟩,⟨Z1025,Z1989,Z2904,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
