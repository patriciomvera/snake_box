import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7084382990303170461848) (lf 3326247) (lf 9518817198302440800262)) (node (lf 86321931657363) (lf 15906611405) (lf 3539321) (lf 86321931657363)) (node (lf 53328528777241) (lf 136904298930377) (lf 917534) (lf 53328528777241)) (node (lf 1360113478899417126) (lf 16980484269) (lf 639043) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 12953518240) (lf 3506497) (lf 13356032135)) (node (lf 118207768879251) (lf 50033618231379) (lf 123154966773776) (lf 118207768879251)) (node (lf 123708011454609) (lf 53332555816989) (lf 917539) (lf 123708011454609)) (node (lf 102816619602099) (lf 2007157) (lf 16241279054) (lf 102816619602099))) (node (node (lf 95118293082253) (lf 1745101) (lf 3440993) (lf 95118293082253)) (node (lf 7969822190145161576596) (lf 14832803989) (lf 10201382936) (lf 7969822190145161576596)) (node (lf 1482925) (lf 1585320401323032608) (lf 16241279022) (lf 1482925)) (node (lf 16443187381) (lf 136905573990584) (lf 15033221216) (lf 16443187381))) (node (node (lf 97316510998665) (lf 14564270217) (lf 3309933) (lf 97316510998665)) (node (lf 990878240020267148) (lf 66526426882073) (lf 10469900316) (lf 990878240020267148)) (node (lf 15637815465) (lf 1612345848116297766) (lf 117660227125306) (lf 15637815465)) (node (lf 66524279136281) (lf 3260675) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1597575) (lf 12550815914) (lf 3440943) (lf 1597575)) (node (lf 1237015) (lf 1712209) (lf 83572547584016) (lf 1237015)) (node (lf 35736342700049) (lf 8265118743802991411352) (lf 376867) (lf 35736342700049)) (node (lf 35737416622121) (lf 1657386792527724592) (lf 15033983072) (lf 35737416622121))) (node (node (lf 110510650499207) (lf 811075) (lf 3227973) (lf 110510650499207)) (node (lf 118209782145171) (lf 118211795902611) (lf 138548129792016) (lf 118209782145171)) (node (lf 352291) (lf 139103322218701) (lf 12214255662) (lf 352291)) (node (lf 102816619585683) (lf 139104664576213) (lf 123159664394326) (lf 102816619585683))) (node (node (lf 3154255879) (lf 56630687948871) (lf 3539297) (lf 3154255879)) (node (lf 50029859676187) (lf 1540279456911376406) (lf 138548666662936) (lf 50029859676187)) (node (lf 56628540203047) (lf 123709823844560) (lf 13087719478) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 942171) (lf 138553498501216) (lf 1396146674501730326))) (node (node (lf 936845489248239752) (lf 50033081278475) (lf 3441009) (lf 936845489248239752)) (node (lf 18144022470681) (lf 123709622509781) (lf 1335326) (lf 18144022470681)) (node (lf 1400875) (lf 62129454243913) (lf 138550948364346) (lf 1400875)) (node (lf 136901614297269) (lf 3449251) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 1335443) (lf 102816283967642) (lf 3424567) (lf 1335443)) (node (lf 47830836387863) (lf 62128917192721) (lf 9664053264) (lf 47830836387863)) (node (lf 88521223381137) (lf 6241869899) (lf 12885426211) (lf 88521223381137)) (node (lf 62126769446953) (lf 134706483716307) (lf 16241942642) (lf 62126769446953))) (node (node (lf 110511187435657) (lf 1859779) (lf 3457359) (lf 110511187435657)) (node (lf 963870385950048390) (lf 7852466261) (lf 10200924184) (lf 963870385950048390)) (node (lf 1400995) (lf 139103053652125) (lf 1597486) (lf 1400995)) (node (lf 6863008549520194945170) (lf 1135043461982617780) (lf 136353804124246) (lf 6863008549520194945170))) (node (node (lf 3154370571) (lf 14027399367) (lf 3342691) (lf 3154370571)) (node (lf 102264984453258) (lf 972895731106496662) (lf 100066027552796) (lf 102264984453258)) (node (lf 92370185240710) (lf 1013430876934635680) (lf 123157516910646) (lf 92370185240710)) (node (lf 101167352135830) (lf 139104597410012) (lf 16912449638) (lf 101167352135830))) (node (node (lf 10403111059) (lf 7315529805) (lf 3539313) (lf 10403111059)) (node (lf 18144022437905) (lf 136904298930391) (lf 12885426206) (lf 18144022437905)) (node (lf 7315234859) (lf 1941731) (lf 12885639232) (lf 7315234859)) (node (lf 101717107875993) (lf 3424537) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11208302727) (lf 1441187618913452064) (lf 3350935) (lf 11208302727)) (node (lf 47832446984211) (lf 123159329734856) (lf 13087408144) (lf 47832446984211)) (node (lf 123705863938193) (lf 1810525) (lf 14362632278) (lf 123705863938193)) (node (lf 105564995944616) (lf 134156727894226) (lf 737358) (lf 105564995944616))) (node (node (lf 13624254603) (lf 1679555) (lf 3473751) (lf 13624254603)) (node (lf 101715094446217) (lf 14295916693) (lf 10201186328) (lf 101715094446217)) (node (lf 10773348927599370633250) (lf 1843297) (lf 15033172014) (lf 10773348927599370633250)) (node (lf 7852204085) (lf 1693419987324829752) (lf 16241279066) (lf 7852204085))) (node (node (lf 5301985287) (lf 14564335817) (lf 3506535) (lf 5301985287)) (node (lf 121506572181645) (lf 1777753) (lf 117658213859356) (lf 121506572181645)) (node (lf 11342766217) (lf 827491) (lf 138550679928886) (lf 11342766217)) (node (lf 66524279136309) (lf 139104597410012) (lf 138554706460786) (lf 66524279136309))) (node (node (lf 14161240211) (lf 13758980237) (lf 3252619) (lf 14161240211)) (node (lf 53328528793617) (lf 136903762043033) (lf 14362001438) (lf 53328528793617)) (node (lf 15906218155) (lf 129757540335786) (lf 12885819456) (lf 15906218155)) (node (lf 136901614280857) (lf 3178789) (lf 136901614280857) (lf 136901614280857))))) (node (node (node (node (lf 1138823) (lf 9150418326558640242840) (lf 3244331) (lf 1138823)) (node (lf 99516339658901) (lf 14832738445) (lf 3187075) (lf 99516339658901)) (node (lf 35736342732817) (lf 123709622395033) (lf 16241279006) (lf 35736342732817)) (node (lf 1450033) (lf 139104127393965) (lf 1597518) (lf 1450033))) (node (node (lf 891803995751907463) (lf 12953452704) (lf 3522881) (lf 891803995751907463)) (node (lf 100615582834823) (lf 63228026216531) (lf 9664512016) (lf 100615582834823)) (node (lf 1008911880453062808) (lf 68725987057693) (lf 1335408) (lf 1008911880453062808)) (node (lf 133602945179827) (lf 112434676543674628493180980) (lf 16643981390) (lf 133602945179827))) (node (node (lf 112710479126669) (lf 116561924391106) (lf 3473761) (lf 112710479126669)) (node (lf 7969822186296669536392) (lf 1761367) (lf 10201464856) (lf 7969822186296669536392)) (node (lf 98967590600866) (lf 1585320401054597152) (lf 16643981358) (lf 98967590600866)) (node (lf 1499191) (lf 1024115) (lf 15033303136) (lf 1499191))) (node (node (lf 114910844559501) (lf 15638012041) (lf 3342701) (lf 114910844559501)) (node (lf 990879889489035404) (lf 66526963769429) (lf 133051376877596) (lf 990879889489035404)) (node (lf 12416524425) (lf 1612345848116068390) (lf 12482986042) (lf 12416524425)) (node (lf 66524816023577) (lf 3285391) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1204363) (lf 12550815898) (lf 3522863) (lf 1204363)) (node (lf 17044108140563) (lf 53331750412361) (lf 85771570872336) (lf 17044108140563)) (node (lf 53328528744465) (lf 9150562459341049888920) (lf 1335342) (lf 53328528744465)) (node (lf 35737416622097) (lf 1657386792259289136) (lf 1597542) (lf 35737416622097))) (node (node (lf 92919001325703) (lf 1630403) (lf 3293509) (lf 92919001325703)) (node (lf 118209782145159) (lf 133605092909203) (lf 85772107743256) (lf 118209782145159)) (node (lf 417827) (lf 123709890863261) (lf 12482723886) (lf 417827)) (node (lf 133603213631667) (lf 139104664576181) (lf 14362132566) (lf 133603213631667))) (node (node (lf 3154370577) (lf 118210990497927) (lf 3162467) (lf 3154370577)) (node (lf 102814874558611) (lf 119311441748167) (lf 10469228572) (lf 102814874558611)) (node (lf 88858040197222780681601030) (lf 123709823844512) (lf 12214452278) (lf 88858040197222780681601030)) (node (lf 1396146124410372118) (lf 745531) (lf 917605) (lf 1396146124410372118))) (node (node (lf 936845490254913672) (lf 13758980235) (lf 3457393) (lf 936845490254913672)) (node (lf 18144022470673) (lf 136903762043093) (lf 376862) (lf 18144022470673)) (node (lf 10994520700901422022666) (lf 66527500755017) (lf 13087801408) (lf 10994520700901422022666)) (node (lf 106115288719529) (lf 3482023) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1597587) (lf 35738221977629) (lf 3473719) (lf 1597587)) (node (lf 47830433718279) (lf 101553310987325458780586000) (lf 100065222246416) (lf 47830433718279)) (node (lf 106113677893785) (lf 6241869851) (lf 12886237248) (lf 106113677893785)) (node (lf 62126769446929) (lf 134706483716275) (lf 16644595832) (lf 62126769446929))) (node (node (lf 900812294115631238) (lf 696397) (lf 3244369) (lf 900812294115631238)) (node (lf 84628054252200188107210772) (lf 14564368595) (lf 100065759117336) (lf 84628054252200188107210772)) (node (lf 1466531) (lf 1135030266232471756) (lf 639022) (lf 1466531)) (node (lf 8929043885775664726162) (lf 1693419988130267224) (lf 15033172058) (lf 8929043885775664726162))) (node (node (lf 5301854219) (lf 14564270279) (lf 3359079) (lf 5301854219)) (node (lf 121506840682651) (lf 118761685926038) (lf 105563585773596) (lf 121506840682651)) (node (lf 3825606697) (lf 1859683) (lf 12214648886) (lf 3825606697)) (node (lf 101167352037526) (lf 16980541676) (lf 16241279088) (lf 101167352037526))) (node (node (lf 12013723795) (lf 7315628109) (lf 3178869) (lf 12013723795)) (node (lf 35736342749209) (lf 123709622509721) (lf 548894) (lf 35736342749209)) (node (lf 4094042157) (lf 1941675) (lf 123158187999296) (lf 4094042157)) (node (lf 136901614297257) (lf 3359007) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 13355786375) (lf 1441187618644951072) (lf 3375425) (lf 13355786375)) (node (lf 47832447049751) (lf 114912656949392) (lf 9664315408) (lf 47832447049751)) (node (lf 106113677861009) (lf 53332555817045) (lf 1335386) (lf 106113677861009)) (node (lf 97318323159184) (lf 134156727894194) (lf 15033172046) (lf 97318323159184))) (node (node (lf 11476885643) (lf 1745091) (lf 3539291) (lf 11476885643)) (node (lf 119309428007061) (lf 14832836821) (lf 117657945423896) (lf 119309428007061)) (node (lf 1482915) (lf 53332555800609) (lf 827438) (lf 1482915)) (node (lf 12416622771) (lf 136904835801273) (lf 16643981402) (lf 12416622771))) (node (node (lf 5301985311) (lf 15638077641) (lf 3539303) (lf 5301985311)) (node (lf 720662262378037388) (lf 66526426882133) (lf 10469720092) (lf 720662262378037388)) (node (lf 15637749927) (lf 893029) (lf 105565599039546) (lf 15637749927)) (node (lf 35737953558553) (lf 3162371) (lf 138555109113976) (lf 35737953558553))) (node (node (lf 14161436819) (lf 14832771277) (lf 3375481) (lf 14161436819)) (node (lf 53330676293663) (lf 136904298930389) (lf 737310) (lf 53330676293663)) (node (lf 11879686285) (lf 1941613) (lf 133053792796736) (lf 11879686285)) (node (lf 106115288604825) (lf 3260709) (lf 106115288604825) (lf 106115288604825))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 3309867) (lf 1204359)) (node (lf 117108525703317) (lf 44535523139655) (lf 3219847) (lf 117108525703317)) (node (lf 53328528777233) (lf 136904298930329) (lf 16643981342) (lf 53328528777233)) (node (lf 35737416622125) (lf 1657386792527921232) (lf 14362894422) (lf 35737416622125))) (node (node (lf 84122371432583) (lf 106115221553312) (lf 3547567) (lf 84122371432583)) (node (lf 118207768879239) (lf 50033618214931) (lf 9664593936) (lf 118207768879239)) (node (lf 1008911880453062800) (lf 139103322218709) (lf 16241680498) (lf 1008911880453062800)) (node (lf 102816485367955) (lf 139104933028083) (lf 16912449614) (lf 102816485367955))) (node (node (lf 112711552966797) (lf 1630279) (lf 3490145) (lf 112711552966797)) (node (lf 7969822190145161576584) (lf 1540279456911474758) (lf 133051108442136) (lf 7969822190145161576584)) (node (lf 1368103) (lf 123709890961617) (lf 16912449582) (lf 1368103)) (node (lf 1396146674501828646) (lf 1024091) (lf 133055940280416) (lf 1396146674501828646))) (node (node (lf 792721505079361672) (lf 8560262142083443769480) (lf 3285391) (lf 792721505079361672)) (node (lf 1288047087694594070) (lf 66526963769417) (lf 138548935098396) (lf 1288047087694594070)) (node (lf 15637881001) (lf 1908841) (lf 123157785346106) (lf 15637881001)) (node (lf 106115288719541) (lf 3293443) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 1335435) (lf 12550750362) (lf 3277107) (lf 1335435)) (node (lf 17044108140551) (lf 62128917192783) (lf 9663922192) (lf 17044108140551)) (node (lf 53330676293657) (lf 9150593986187708924056) (lf 12215148598) (lf 53330676293657)) (node (lf 62126769446959) (lf 1990771) (lf 917571) (lf 62126769446959))) (node (node (lf 110511187370119) (lf 1663171) (lf 3359055) (lf 110511187370119)) (node (lf 819738705199775878) (lf 963886882651390098) (lf 10200793112) (lf 819738705199775878)) (node (lf 811043) (lf 139103322218653) (lf 12885426222) (lf 811043)) (node (lf 133602945163411) (lf 1135043461982863540) (lf 14362214486) (lf 133602945163411))) (node (node (lf 5301854225) (lf 109964519030918) (lf 3228003) (lf 5301854225)) (node (lf 102814874558603) (lf 119311441748119) (lf 10940022812) (lf 102814874558603)) (node (lf 100616656707719) (lf 123709823778976) (lf 117659958689846) (lf 100616656707719)) (node (lf 828762948696850582) (lf 2072701) (lf 917606) (lf 828762948696850582))) (node (node (lf 3422740499) (lf 112163810721930) (lf 3482023) (lf 3422740499)) (node (lf 35736342749213) (lf 119311441764505) (lf 12214255646) (lf 35736342749213)) (node (lf 12550774955) (lf 136904835670185) (lf 12885540928) (lf 12550774955)) (node (lf 106115288719513) (lf 3547567) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 873787397950750854) (lf 1581121) (lf 3506487) (lf 873787397950750854)) (node (lf 47832447000599) (lf 123709085556881) (lf 102264245534736) (lf 47832447000599)) (node (lf 123705863938201) (lf 6107586587) (lf 1597603) (lf 123705863938201)) (node (lf 106114751766673) (lf 134706483585203) (lf 16913031292) (lf 106114751766673))) (node (node (lf 352267) (lf 11953940565911115726914) (lf 3359063) (lf 352267)) (node (lf 101715631349911) (lf 14832804051) (lf 105563317338136) (lf 101715631349911)) (node (lf 1859747) (lf 1008927826794610844) (lf 14362001454) (lf 1859747)) (node (lf 4094074931) (lf 1693419988130267192) (lf 835674) (lf 4094074931))) (node (node (lf 5301985291) (lf 15638012103) (lf 3424615) (lf 5301985291)) (node (lf 121506572230805) (lf 118761685827734) (lf 13087506460) (lf 121506572230805)) (node (lf 11879653543) (lf 13060808269526108487714) (lf 12214730806) (lf 11879653543)) (node (lf 100617260679318) (lf 16980541660) (lf 16643981424) (lf 100617260679318))) (node (node (lf 14161207443) (lf 14027432139) (lf 3309941) (lf 14161207443)) (node (lf 53328528793625) (lf 136903762043081) (lf 1597470) (lf 53328528793625)) (node (lf 7315267629) (lf 15906660523) (lf 12885729344) (lf 7315267629)) (node (lf 106115288703129) (lf 3440927) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 11208417415) (lf 106115288670369) (lf 3440961) (lf 11208417415)) (node (lf 47832446984199) (lf 123159329702032) (lf 117657408552976) (lf 47832446984199)) (node (lf 123705863905425) (lf 53332555817037) (lf 15033720928) (lf 123705863905425)) (node (lf 1466419) (lf 134156727763122) (lf 835662) (lf 1466419))) (node (node (lf 13624369291) (lf 1679561) (lf 3318163) (lf 13624369291)) (node (lf 6789122479188201341064) (lf 16443449557) (lf 10201284632) (lf 6789122479188201341064)) (node (lf 1417385) (lf 1585320401323098192) (lf 835630) (lf 1417385)) (node (lf 16443154611) (lf 136905574121688) (lf 16912449626) (lf 16443154611))) (node (node (lf 9961593097067841011718) (lf 14027399305) (lf 3178861) (lf 9961593097067841011718)) (node (lf 990879889489084564) (lf 66526963769431) (lf 123155772080156) (lf 990879889489084564)) (node (lf 12416589993) (lf 958565) (lf 13087752250) (lf 12416589993)) (node (lf 66524816023607) (lf 3195139) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 7748434236364146507923) (lf 15906513101) (lf 3424633) (lf 7748434236364146507923)) (node (lf 18143888220177) (lf 123709622493337) (lf 15033171998) (lf 18143888220177)) (node (lf 15906250925) (lf 13429788191944442740780) (lf 136352327729216) (lf 15906250925)) (node (lf 136902151184553) (lf 3309861) (lf 136902151184553) (lf 136902151184553))))) (node (node (node (node (lf 1335431) (lf 102816283967642) (lf 3359023) (lf 1335431)) (node (lf 954862087519248530) (lf 1504246261309063238) (lf 3383707) (lf 954862087519248530)) (node (lf 53330676293661) (lf 136903761928345) (lf 16912449566) (lf 53330676293661)) (node (lf 62125695688749) (lf 1657386792527921200) (lf 1597530) (lf 62125695688749))) (node (node (lf 92918464454791) (lf 680003) (lf 3178821) (lf 92918464454791)) (node (lf 118209782161559) (lf 133605092925651) (lf 136349106503696) (lf 118209782161559)) (node (lf 319523) (lf 123709890928797) (lf 16912769148) (lf 319523)) (node (lf 133603213615283) (lf 136905641320629) (lf 14362034262) (lf 133603213615283))) (node (node (lf 3154255883) (lf 56630687899719) (lf 3514795) (lf 3154255883)) (node (lf 1269787) (lf 1540279456911474710) (lf 136349643374616) (lf 1269787)) (node (lf 56628540153895) (lf 123709890961569) (lf 105565330604086) (lf 56628540153895)) (node (lf 1396146674501828630) (lf 1024059) (lf 136354475212896) (lf 1396146674501828630))) (node (node (lf 936836693155217544) (lf 50033081294923) (lf 3375473) (lf 936836693155217544)) (node (lf 1318945) (lf 66526963769369) (lf 286750) (lf 1318945)) (node (lf 15637749897) (lf 66528037642343) (lf 133053390143546) (lf 15637749897)) (node (lf 101717107974297) (lf 3350935) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1597579) (lf 102816283967642) (lf 3359031) (lf 1597579)) (node (lf 30238650343447) (lf 62128917192781) (lf 10939924496) (lf 30238650343447)) (node (lf 53330676293649) (lf 6241869907) (lf 12483584058) (lf 53330676293649)) (node (lf 62125695688721) (lf 7852679219) (lf 1597552) (lf 62125695688721))) (node (node (lf 92919001391241) (lf 1728707) (lf 3440975) (lf 92919001391241)) (node (lf 963853893275631750) (lf 1089987672217763986) (lf 10939990040) (lf 963853893275631750)) (node (lf 1368227) (lf 139103053717661) (lf 548910) (lf 1368227)) (node (lf 133603213598867) (lf 1117027414004367540) (lf 133055269191766) (lf 133603213598867))) (node (node (lf 5301985297) (lf 1646665) (lf 3309923) (lf 5301985297)) (node (lf 85772310036618) (lf 118761685926086) (lf 10469359644) (lf 85772310036618)) (node (lf 100066833784994) (lf 123709555343520) (lf 12214550582) (lf 100066833784994)) (node (lf 101167352135846) (lf 68727329366077) (lf 16241279078) (lf 101167352135846))) (node (node (lf 10403094675) (lf 1679437) (lf 3506545) (lf 10403094675)) (node (lf 53328528793629) (lf 123709622509769) (lf 12482723870) (lf 53328528793629)) (node (lf 12550758539) (lf 15638003880) (lf 117660629778496) (lf 12550758539)) (node (lf 136902151184567) (lf 3211535) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 188423) (lf 1441187618913452080) (lf 3522871) (lf 188423)) (node (lf 30238650327059) (lf 123709085524113) (lf 105562780467216) (lf 30238650327059)) (node (lf 106113677893777) (lf 12765561280206010400794) (lf 1335374) (lf 106113677893777)) (node (lf 106114751733905) (lf 133605898215603) (lf 14362001486) (lf 106114751733905))) (node (node (lf 10403029131) (lf 1646787) (lf 3424599) (lf 10403029131)) (node (lf 119309428007063) (lf 16443416787) (lf 13087473688) (lf 119309428007063)) (node (lf 434221) (lf 1135028616360984732) (lf 737326) (lf 434221)) (node (lf 7852171315) (lf 1693419988130136120) (lf 917594) (lf 7852171315))) (node (node (lf 3154370567) (lf 13490512009) (lf 3457383) (lf 3154370567)) (node (lf 121506572230797) (lf 118211594469526) (lf 10469621788) (lf 121506572230797)) (node (lf 12416524455) (lf 133056142262434) (lf 136351656640566) (lf 12416524455)) (node (lf 1515577) (lf 16980476124) (lf 16912449648) (lf 1515577))) (node (node (lf 12013756563) (lf 14832738507) (lf 3342709) (lf 12013756563)) (node (lf 35736342749201) (lf 119311441666201) (lf 639006) (lf 35736342749201)) (node (lf 11879686315) (lf 1859755) (lf 12885737536) (lf 11879686315)) (node (lf 136902151184565) (lf 3522847) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 13355901063) (lf 12953518256) (lf 3473729) (lf 13355901063)) (node (lf 100615582834835) (lf 1728595) (lf 9664413712) (lf 100615582834835)) (node (lf 123708011454617) (lf 68725987057755) (lf 1335398) (lf 123708011454617)) (node (lf 92487031319405306755432466) (lf 133605831098546) (lf 917582) (lf 92487031319405306755432466))) (node (node (lf 86321394720907) (lf 1745097) (lf 3375457) (lf 86321394720907)) (node (lf 7969714099905612644488) (lf 16443482325) (lf 123155503644696) (lf 7969714099905612644488)) (node (lf 1482921) (lf 1585320401323098144) (lf 917550) (lf 1482921)) (node (lf 12416622741) (lf 136905574121656) (lf 15033213024) (lf 12416622741))) (node (node (lf 1187857) (lf 15638143177) (lf 3244397) (lf 1187857)) (node (lf 990879889489084556) (lf 53332287348761) (lf 10469818396) (lf 990879889489084556)) (node (lf 11879653513) (lf 1612345848116297798) (lf 12482887738) (lf 11879653513)) (node (lf 66524279136297) (lf 3227907) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1220629) (lf 14027432077) (lf 3449251) (lf 1220629)) (node (lf 35736342732825) (lf 136903762026649) (lf 835614) (lf 35736342732825)) (node (lf 15906218125) (lf 16980484301) (lf 138551351017536) (lf 15906218125)) (node (lf 136902151184537) (lf 3326245) (lf 136902151184537) (lf 136902151184537))))))
set_option maxRecDepth 65536 in
private def p2576098 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b21adc35b06f9 0x125a0c9c18f0326 0x64e0c98491031a 0x90a2eec28d050d) (w 0x64c1c545df84b2 0x178e02584a28bc3 0xfca2f2c48708a5 0x11fc20443f3890e)) (q (w 0x17041b385c68bcf 0x170c17384c28bd3 0xfb421145eb8baa 0x11f22f6c21b0847) (w 0x17c620e85ef88fe 0x17ce23e847f08d1 0x101a2fac2f70485 0x11fc2204407890e))) (q (q (w 0xd0c2fcc47d0bef 0xeca2fec3b70bf7 0xfcc21f45ff86ce 0x180e243847a8c03) (w 0xd7c302c5e508f5 0x1232303c3670bfe 0xff2304c5010522 0x8d409c842b087a)) (q (w 0x18361f584568c17 0x103a2f1c5e309fd 0x121c23346038c06 0x18462fc83b68c1f) (w 0x117a309c3ed07ed 0x8d41be842908f2 0x185e0a481808c2b 0x138230cc18d0435)))) (q (q (q (w 0xb5230dc5b70642 0xd9c2f0461d814a 0x3ec07b84a08bc3 0x4cc0d780148c3f) (w 0x188e0ee81c48c43 0xb52312c1c10761 0x114a128c25104b2 0x6c2313c3850c1e)) (q (w 0x5e41e946298376 0x10a623c84288c57 0x52316c1f50285 0x1112317c5850a32) (w 0x18ce2108631888e 0x1042218c46d0861 0xf142b443e987d2 0x146c00a446d8ac6))) (q (q (w 0x32c066851b8b0e 0x165400a45638ac6 0x144c00a45698a4e 0x162400a45138ad6) (w 0x143c00a451d8a3a 0xc94121450f8aba 0x5f411146358652 0x7ec316463787ae)) (q (w 0x17d617685f48c5b 0x106c207c487081d 0x10da31dc1c90c73 0x18fe1fa863d88fe) (w 0x11ec320c4870869 0x19161f483f48c87 0x14362a4850d0029 0x10fa1f6c3ed0815))))) (q (q (q (q (w 0x7742e3440b8c82 0x1032323c5510ae6 0xf8e1fd819f07c6 0x8221fdc5190285) (w 0x146631681310266 0xffa293c5270285 0xf021f3c13907ce 0x5dc10443ff874a)) (q (w 0xec104462d843e 0x4cc0ea46498416 0x8bc16b464b825e 0xe941cd464d8456) (w 0x1946243842c8c9f 0x1042306c60d0871 0x47c11044118bce 0x194e1b383628bcf))) (q (q (w 0x195628585310029 0x192e326864b0029 0x1bc16080d5010d 0x160c28b801481ab) (w 0xbb415482d28a2f 0x195e09781508553 0x196604f81a903a1 0x150a32dc3eb08d5)) (q (w 0x80a32ec53505ba 0x86a32fc13d0282 0x55c0a746618316 0x153c0a485b4829f) (w 0x9960b282648cc7 0xf6a332c1bb0415 0x41fc83db8906 0x180c1dc43f98272)))) (q (q (q (w 0x77426346678392 0x774296466983b6 0x4d41ab466b8a52 0x19b61f5841286af) (w 0x10b2337c3670771 0xfac20f460f8c1e 0x19c61d083d087d7 0xfae10d83eb08d5)) (q (w 0xb42235c1dd09e1 0x19ce00985f50142 0x128233ac37b0ce1 0x19e627e86778096) (w 0xf5a22bc66d08ad 0x5240e2466d86f6 0x19ee15f83d6838b 0x63429f818b0949))) (q (q (w 0x19fe32084668cfb 0x125a340c1e10af9 0x11fc22a4683809e 0x1a1e15e82428d0b) (w 0xba617482ef0485 0x119a344c3010485 0x115c0e4468b881e 0x5941b7445786c6)) (q (w 0xed2346c3bd0782 0x55c32b468f8742 0x754349c1d10d23 0x12dc25780148d2b) (w 0x1a5e234838a895f 0x8d400083db084d 0x8840ae820287b7 0xd4c1cd46998446)))))) (q (q (q (q (q (w 0x1a760d581d48d37 0x1a7e1a7827b0695 0x73a350c1ab0421 0x54609f81e502a2) (w 0x1a8e1a682590695 0x11ba352c2910685 0x6ac10546a7888e 0x18762fa861c8d53)) (q (w 0xef2355c16f0419 0xf02356c36d05ea 0xb4a0b2c3bd02ca 0x86a357c2d704a6) (w 0x12c24946398c72 0xf542a246b18a52 0xe3c1f181388d67 0xa0c03441b7836e))) (q (q (w 0x18fc163428384f6 0x180419f438f81ca 0x6ac1cf43e381ca 0x48414a834c8c03) (w 0x6f41ca83ae8c7f 0xd2c08c829a8d6b 0x1ade120823f0692 0x1ae6164840b0685)) (q (w 0x10ca35dc1130441 0xa4e14982350852 0x10a615282a107b5 0x10ce18182fd0485) (w 0xee217dc2fb0d11 0x17ee1b382e70bf6 0xe6a344c6a70889 0xf1429b46a78356)))) (q (q (q (w 0x1afe1e5852a8d7b 0xea4360c3c50a89 0x1b16110852c8d87 0x1b1e08e804d0921) (w 0xcfa322c645038d 0xb1a21bc4370bee 0xfdc21a80e5062a 0x112421f8425090e)) (q (w 0x17de146838487ef 0xd7a350c16f0d41 0x822364c44f06aa 0x1af42a246cb8356) (w 0x1b3e01280bc8d9b 0x12c2368c1e30a59 0x18141dc46d3814e 0x14f429f836706be))) (q (q (w 0x189e313835e8dab 0x189a36bc3710731 0x1b5a313c367051a 0x5bc31046d78d86) (w 0x1b5e36b85368db3 0x13aa36dc11d069d 0x17cc1c246dd809a 0x14f429f83670bfe)) (q (w 0x105e21284168be7 0x7e167801f05a5 0x109629f828d0be5 0x17ce1c286890679) (w 0x1b7e00f824d059d 0x1b02370c28d0711 0x14c436b824306fe 0x74400e86568daf))))) (q (q (q (q (w 0x1b5c29b46e3839e 0xe1433f82c48daf 0x39233fc28d0492 0x9f41a446e58136) (w 0xdfc36646e78502 0x112c24184268dd3 0xf143594427846a 0x90c15b82b50a6e)) (q (w 0x1ace36b85310dd2 0xf4a36bc36706bd 0xf142a286e9874a 0xe941e846eb8d66) (w 0x1bae37585368ddb 0xf941b4843d0d91 0xa9400b80010852 0x177416282c904d2))) (q (q (w 0x121c22c842d086a 0xcf4222843f088e 0xdba00bc28d0492 0x244258415b82b6) (w 0x102c19e42698592 0x10ac11a43698592 0xe7c0de83b0846b 0xc442ee41bd8732)) (q (w 0x11fc21f842f067a 0xa342298455090e 0x10ae0ba86968817 0x117423e837d08fe) (w 0xe8424183b3084a 0xd4c1aa83990896 0xe3429d85090a5e 0x14fc146853d06ce)))) (q (q (q (w 0xcf418c83d086fb 0x114c1d08487087e 0x14f41b3835f0c0e 0x19c2212c53f051a) (w 0x11ec19e85ff0632 0xe4c104442d887e 0x5bc1bc842f87a6 0x5413583cb0a56)) (q (w 0x91416b80a50142 0xb64186837d084a 0x142c29c85330dbe 0x14c4121826f0d66) (w 0x1af42a286eb0a86 0x10d631a83d684d7 0x151429886b304d6 0xdf4212426b8d7a))) (q (q (w 0x1acc32e85330492 0x14d42a1826f0a7a 0x10d429c437d8a8a 0x151429b826b06fa) (w 0x14c412186b30d7a 0x5d430a426b8dd6 0xe2c17282e306fb 0x14bc233842d070a)) (q (w 0x10962a283670a76 0xb9c16980a10961 0x1b74248442d85b2 0xf141e98544886b) (w 0x111e04d81c6888b 0x114e29e86d70a7d 0x14b433581e30da5 0x14dc361844488ab))))))) (q (q (q (q (q (q (w 0xe2a135c6b304d6 0xaec1a744458512 0xca43604459869a 0x11f631a83d088bb) (w 0x1b02243c2490bb9 0x82c35f450b87ae 0xadc1ca82ad00f2 0x14c435e854508fa)) (q (w 0x177629b826b0d66 0x1242303c6430589 0x1856026852d0242 0xa9c121845d0a6d) (w 0x1176298826b0bba 0x14da2eec1db0435 0x1176359845d0a16 0xab21abc23106ad))) (q (q (w 0x4cc0d942ad845e 0xabe11782ae8367 0x932136c22d04d9 0x4cc0d8424d8456) (w 0x142e09986288363 0xe8a0a7c12f029d 0x4a40b543a386ba 0x67e095819e82d7)) (q (w 0xd520a5c1270295 0x284154412d825a 0x54609d81508553 0x6da1aac3270d6d) (w 0x89c21441b786ba 0xd761f28000844f 0x21eec3dd0001 0xf8400043df87be)))) (q (q (q (w 0x4e61fe81388003 0x112a1f0c47f07e1 0x12141ee43e58906 0xfc623c844c87bb) (w 0x21efc47907bd 0x10f41ae400188ca 0x8d621e823486bb 0x521fec4190801)) (q (w 0x4ec00a412f825e 0x4d609a80148277 0x52098c1310029 0x13a400a41338266) (w 0x106628f80148803 0x52214c5250029 0x133400a443d8a46 0x5624780148897))) (q (q (w 0x50a003c0070285 0x440a1400d801a 0x50e28a81428023 0x4b61ac82290259) (w 0x4d2114c2b70d69 0x13d420041358462 0x10062c5841886b3 0x10f220cc5910851)) (q (w 0x135422544298b1e 0x5624c8014887b 0x17fa095c12b036d 0x1c09941b78c0e) (w 0x1d434a444b801a 0x33c105444d800a 0x11e603c820a88cb 0xade1cd82b7073d))))) (q (q (q (q (w 0xab203ac0750559 0x4641a6447f80f6 0xee2241c32b052a 0x1952242c21b0be2) (w 0x123e0068011000e 0x14da24cc19d0d35 0x1174266c5410792 0x7dc0fe848e89d3)) (q (w 0xe1430782868a2b 0x148e07284ea8a3f 0x90a226c07b0899 0x12c2292c32f0662) (w 0x7d424745f1821a 0x6e41d1460783f6 0xa9c1cc460f8772 0x183c1d946298752))) (q (q (w 0x190e1d5839a8c1f 0x19c607381070d89 0x12c213cc27900cd 0x404338852d0c0e) (w 0x2242914607820e 0xe2c139837c8a47 0xcfa139c367070a 0xfc06f437d8c66)) (q (w 0x1846308833c8ce3 0xa8419e85f90c1d 0xa861e283c9061e 0xa840db86750cfd) (w 0xd7c09683e508e6 0x14f412483670816 0x15141e4853f051a 0xcf20dbc537078a)))) (q (q (q (w 0x10c422082870622 0xa1e16284390c7a 0x197429a81b70a85 0x5c1338486836f) (w 0xcf421f86510a7a 0x14bc29d853f051a 0xf2432e85350a12 0x5e0db83190a6e)) (q (w 0x11dc1ad82330c1d 0x54c0dc83e708c6 0xe2c2ff83b902ea 0x110c220865b0bde) (w 0x54e1b3833d0be6 0x14f414685090a76 0x17bc30741b78a7e 0x9cc11a846908ea))) (q (q (w 0xd9c0a9831d0636 0x4b413384268373 0xa341b386270a3e 0xb3c122866d0467) (w 0xa340dc82d905c6 0x9ac127853d0a7e 0x14dc284852f0a76 0x10aa139c5410a8a)) (q (w 0xa86229835b0d0a 0xf142a286b307ad 0xb1629b83c90a82 0xc461d581a70735) (w 0xc6e189833b0a45 0x133c24880cd0ce1 0xd04073860701f2 0x11bc30986310636)))))) (q (q (q (q (q (w 0xdec1c0838508e2 0xf142a283cb0a56 0x187432a83d709d6 0xf142a2853105aa) (w 0x14dc1e485410556 0xc6e17384b105b2 0xe541bc803d0421 0xdec1e8816f0722)) (q (w 0x91412582330caa 0xd9c0dc82e30636 0xb1411e824f0a7a 0x9cc155853f051a) (w 0x150c284852f0a76 0x15041e5852b002e 0x14dc1e285450792 0x3bc1f985228373))) (q (q (w 0xb5427584250192 0x9bc19882d9099e 0xa9c29e824302a6 0x14ec298826b0d66) (w 0x15042a285430a12 0x832108c53f0632 0x1954139c16f019a 0xb3c25882ab0c3a)) (q (w 0x14f40a982d905ce 0x84411e823f066a 0x150c284853b0a62 0x150429f83190a6e) (w 0x4b415041538672 0x8cc11a844f08c2 0xd9c17282e304de 0xa9c29e81b70486)))) (q (q (q (w 0x14bc29d853104d6 0xf242a083c50a86 0x10b2108c53f051a 0x6dc13986550556) (w 0x8f411f824b066a 0xa340a982450422 0x14ac19c85430a7e 0xf242a083c50796)) (q (w 0x6e418c80170a6e 0xb641818268802f 0x6de0d581ce82a7 0xd8c0eb866b028a) (w 0x119c21185e50436 0x17840c9810308e2 0x6e61b384910a5a 0xe042f7868f07a5))) (q (q (w 0x5741c5819b08d2 0x88c110818303ae 0x86c22a82508423 0x11c412484230a6a) (w 0x17840c981b90206 0x14f41b382110a5a 0x133c14482970922 0x14fc22e86a3065a)) (q (w 0x254049814a8373 0xb241b183fd0322 0x19042f284510436 0x120423d812d0846) (w 0x3fc0f183b90daa 0x24e29f853d06ce 0x2540a2869d0a51 0x179416483630112))))) (q (q (q (q (w 0x75c1dc847b0c82 0x924049852d0442 0x14d4258853d06ce 0xd3c16c82ef0606) (w 0x150c1e5852b0372 0x14dc19684cf071a 0x14e4266845d0d46 0x24e29f86cd002e)) (q (w 0x133422e82970869 0x14e41a480170a72 0x484368414b802e 0x13423d84910772) (w 0xd9c12481530c82 0x24c29f82d909d6 0x12c417785350a86 0x133422e814b0606))) (q (q (w 0x52e29e80170a72 0xe8c0b983e708ed 0x86c0a381b50562 0x71c1da83b90432) (w 0xfa42f7841b0392 0x23c07283f507e6 0x14c1fc414783c6 0x84c0c8808b011a)) (q (w 0x86410d80e502e6 0xd6a029c4230c26 0xe2c1c2846102ea 0x114c1338285046a) (w 0xe6c14f8353062e 0xee41d082b1073a 0x116c2388481076a 0x14a40d580530876)))) (q (q (q (w 0x14bc29d81e3028e 0x93c1c683cd0a12 0x1b1c258831901ce 0x13ac19684cf0192) (w 0x14f4049853f06ce 0x14dc1e5852b08ba 0x133400b85390296 0x13ac30a85430d9a)) (q (w 0x5e00b85390126 0x87a029c24b05a9 0xbac121408b83de 0xbfc121408d85ea) (w 0x9ec2ef4093860e 0xe041eb41478576 0x83403b81b28297 0x6a40ea41538412))) (q (q (w 0x5d62f8852c82e7 0x123a0c8c0950a51 0x6ce1c084e906da 0x14fa0dac0e700cd) (w 0x5b410441b9851a 0x84618c83d4838f 0xd02119c6330685 0x69c1ce42358d12)) (q (w 0xdfc1e94245874e 0xe94298808d049f 0x99e26686cd002e 0xc1c25881ab0321) (w 0xda414f826b073a 0xf2c143852b061e 0x6e429e824905b2 0x1b3400b83a50a72)))))))) (q (q (q (q (q (q (q (w 0x14dc1338535099a 0x14540fc81748323 0x1040324175891e 0xe140ba82348373) (w 0x14e4374837b0702 0xef41b283c102ca 0x64429c828d074a 0x14fc00b86cd099a)) (q (w 0x133436683a50422 0x11fc1cd4175802e 0x6ac37141918732 0x6ec1b8839a8423) (w 0xef41e083d30366 0x133422e8301074a 0x5e3668175002e 0xdba0bac1bb0411))) (q (q (w 0xe041e941b382c2 0x99e3448388846b 0xcd2134c5f9067d 0x7bc110426b847e) (w 0x88c0ca8518850b 0x2a416942878442 0x17b4224429f8556 0xe1434483428543)) (q (w 0x5e00b85328563 0x1a94162c6890715 0xa8c16342eb8522 0xd3418086348547) (w 0xeac1ea42f5869e 0xa4413386a485ff 0xc061c9837884cf 0x155a183c6470769)))) (q (q (q (w 0xec098431783c6 0xc7602d854a8637 0x90a19dc05b09d9 0x14321a9c32b064e) (w 0xd7e0038011001a 0xd9615e82b30731 0x82203ac2b300e9 0x7ec11242b3834e)) (q (w 0x7d41104369832e 0xe160ca822286db 0x12121c8c1af0415 0xd8a1d1c18d06ce) (w 0x38a1b1c3b90c0a 0xe6a037c0df00de 0x8221e8c1a7074e 0xd7a1f2c20d00ee))) (q (q (w 0x132a1fcc1f503f6 0x18ec10d43fd820a 0xdbc1df440b83b6 0xf4c1408334884b) (w 0x6342ee442787aa 0x97c12a82d48857 0x10c60a485c0885b 0x1a9a1c1c38307ad)) (q (w 0x2340c84435874a 0xe941cc824f045e 0x8d4225408d86ca 0x2341e081650376) (w 0xe6c1cc822f00f6 0x16c246408d874a 0x12c24d424f809e 0x1a421cc24f09ee))))) (q (q (q (q (w 0xbc417c81228877 0x1a403580430322 0x1662034c43906ca 0x5a091c5a5078a) (w 0x8bc1b2824300d2 0xdbc0b081670732 0x5841dd821f04be 0xac2034c25f06de)) (q (w 0xf142db4161851a 0x16c27e41678bae 0xdbe21885508563 0x125a1ddc09b058d) (w 0x10c62b984f101f2 0x13ea0e2c1c5002d 0x141a227c4bd01ea 0x113c18f84c901ea))) (q (q (w 0x59c146833d0686 0x17241e285b282cf 0x113c0b38122889f 0xb640e284150c62) (w 0x153c1e2855882cf 0x16d41e285d0838b 0xbc417c81c502ce 0x1a41df81d70322)) (q (w 0xd941cd819d011a 0x53e0a7802280d3 0x53c1df815b0045 0x1b640b6844b004e) (w 0xe6c03d822f07a2 0xa741cc82cb059a 0xa6413e827506f2 0x9641b2819105e2)))) (q (q (q (w 0x4fc212402380d2 0x96401181b10a16 0xe6c1cc807b00d2 0x15fc1e285708047) (w 0x1a621d8016804f 0x5a0a7c03d04d9 0x98c034415b8872 0x8c1de868d04b6)) (q (w 0xde40a7820c80d3 0x9b20a7c16d02fa 0x1a40bf83790072 0x5b4346823d029e) (w 0xf040dd844b0a16 0xe64117807b02ca 0x13c2011c0230736 0x1a62b6803980b6))) (q (q (w 0x4400680070a1d 0x53e15a82ae80f7 0x44003800d06b1 0xf4c15f83ae82cf) (w 0xe6c15b862482ff 0x6c613483b68323 0x9662bb82490add 0x52e1c0817f0295)) (q (w 0xeba0bfc2b50559 0xb405f42638cf6 0x98e13183ac805b 0x9a618f832109c9) (w 0x9b62dd82e70979 0xcac1a6827f01c5 0x13e0278492853b 0x9a426d83230b79)))))) (q (q (q (q (q (w 0xa8e21b82a284d3 0xb2e11e823f066d 0xe7217cc1fd0449 0x90a18fc39100f2) (w 0xcd214ac295052e 0xafc292827b0c6a 0xf1c0b684ee84f7 0xcde14683408647)) (q (w 0xd9628383c509f5 0xe1a1c8c4f50c6a 0xebe0c683ad86ce 0xf4628183c909f5) (w 0x9ee1e9827b07ad 0x105627783cb09f5 0x12fa212c1fd043d 0x171a21bc2dd05c2))) (q (q (w 0x10de21b84c705be 0x16c42d482e70975 0x192c3174437886e 0xb3c12a86de8877) (w 0x114e12e803284ab 0x7f60fe81f702cd 0x13f2019c2570065 0x43e30f848d021e)) (q (w 0x95e0ca819706bd 0x1d21afc2e9069d 0x1e40a74075859a 0xb360f683f8829f) (w 0xdb2087c10f0861 0x46c1b4436d8226 0xfe6008844a86d3 0x18720a5c1410295)))) (q (q (q (w 0x50c1fc44318012 0x6be0d7831e87f3 0x139218fc65f043d 0xe6a225c5c901de) (w 0x87a1d8c2b70762 0x50c097445583ca 0x91c113445d801a 0x118603880ac844f)) (q (w 0x732231c0710415 0x11c600280710cae 0x642239c0a703a1 0x5540db41918356) (w 0x4409a41558422 0xfe2108c007001a 0x4409741a18342 0x83401e80ce88eb))) (q (q (w 0xd9c1da447787ca 0xd5e1ab837888ff 0x12160ca81970341 0x6ac0db801d03a1) (w 0x5340d081d0836f 0x98c1e9401d803a 0x5b4365814a84c7 0x123e0d48208890f)) (q (w 0x13da248c18f0919 0x47c11244b18492 0xb8404a8666899b 0x7cc10844cf83c2) (w 0x4425744e983d2 0x4c2275c007001a 0xec2284c011000e 0xec60f781eb0422))))) (q (q (q (q (w 0x4400680070a2d 0x16740a4854a8a17 0x14561d283be8a1f 0x12ea28bc1170871) (w 0x115a28fc09b011e 0x1c28e44578292 0x1532291c00d0022 0x147e28f84b30122)) (q (w 0x14ae07880f50941 0x14ce253804b0a09 0xfae0c683eb075d 0x188c1b083a10931) (w 0x17bc1f48685076a 0x14ee0b686ca8933 0x171229ec2b10b35 0x15e229fc5c90786))) (q (q (w 0x6620c9c67d0326 0x8ec0de419982ba 0xe720dec231045e 0xf2c2d345418356) (w 0x127402584f88a87 0xf242d345458a6a 0x77c0ec83e68a9b 0xed41e7838687cf)) (q (w 0xd2c1938294870f 0x120c2198327869e 0x16a424e84d9076b 0x39c07d80f701da) (w 0xf3e07984bb0b0a 0xade1cf82b70559 0xa5224ec5430ac1 0xbf61a5834d05fa)))) (q (q (q (w 0x179a2a1c3a507a9 0xa342fd455983ea 0x169e1c086e88ac3 0xcf22cbc05b0b2d) (w 0x7dc11042e585ca 0xd3c19582fa83ef 0x1a2c311432b869a 0xd722e2c149075e)) (q (w 0xf521aec05700a2 0x119c1d745d18752 0x147c27c45d7880e 0x177e0e083d28bbb) (w 0x6ca2f0c09f0c5d 0x6ce1ff851504be 0x14542a1825f0a49 0x68c321451587fe))) (q (q (w 0x17b617d834a8bcf 0x38a08ec11d05f9 0xf0c2dc42fd8082 0xf242ec45f1878a) (w 0x5a2ecc5f10b7a 0xf1424f45f18096 0x16c2d245f38952 0x135e02d84d68bf3)) (q (w 0x17ee04d86450dc9 0x5a302c30f071d 0xbc061460780b6 0xe541cb8022805f) (w 0x30e01d86ca8047 0x1ac2252c04b0949 0x3241f1460f8dca 0xa4416e85d48193))))))) (q (q (q (q (q (q (w 0x168a148c341067e 0xf0c28343e380b6 0x97c18446158a06 0x97e1e083bf0576) (w 0x12ca184c31d09d9 0x12d218bc669062e 0x12b21dfc6690d02 0x1876161851f012a)) (q (w 0x187e25e83c50991 0x141a312c3c30989 0x14222d2c5a500b6 0x125a284c143001a) (w 0xf242bd46278096 0xf2413984188c5f 0x10661e484188c77 0x15c2321c64908c9))) (q (q (w 0xc84064462f8c5e 0x142e02d850a8193 0x174e2e983c90b6d 0x16862cc83c90b41) (w 0x1402322c3c90ae1 0x16c282464780b6 0x192e0c686e08c93 0xcda328c12f039d)) (q (w 0xcda325c64b0d12 0x63432ac28d058a 0x38618c80e08cbb 0x18ce19b86330c31) (w 0x11b41e583c70b79 0x16cc1e58564878f 0x127e1e5849e88db 0x13be2af805b09dd)))) (q (q (q (w 0x156e2ad83cb0ae1 0x1a2afc1d703a5 0xb141a045658a76 0x16f61898604858b) (w 0xcfa302c04300cd 0x16ba1fbc3f70b7a 0x52c0d0454d8a9a 0xc00280ce8b5f)) (q (w 0x106620c851a8b7b 0x194232fc0830179 0x5640e946518266 0x74e1f1801682b3) (w 0x19a60f381a308e5 0xf02145c28b05c9 0xee20fcc1f9074e 0x1002172c1dd05ba))) (q (q (w 0x8221d3c00f0026 0x19ae28483c187f2 0x19c62a581dd0b45 0x3400380110879) (w 0x172c2c6860a8ceb 0x564062460b8a42 0xe7c23c82b682b3 0x14b6034852c88f3)) (q (w 0x89e16382270591 0x144a164c0ef09a5 0x46c21c467b819a 0x19fe0bb85088cfb) (w 0x59a340c1970871 0x16c27f450b8a16 0x166402d84fa8d0b 0x3bc07c848a8d13))))) (q (q (q (q (w 0x1a36323859e8d17 0x88a248c4910a01 0x112c283468f8236 0x1a2c1fe848c8897) (w 0x125624f849487fb 0x140224fc0eb09b9 0x97c1ea44a5894a 0xf241e5856684bf)) (q (w 0x3ec07a84b48acf 0x3ec08684ac8d17 0x12f41e484c48d2f 0x24416f83f6898b) (w 0x34003851a87ef 0x3bc255469b8022 0x40426546a581ea 0x16aa352c6a5095a))) (q (q (w 0xb9c2d140918122 0x121c0b346a78972 0x1ad608b83848d67 0x6860d085090411) (w 0x1ee34d83cb00f5 0xd9c2bb469b832a 0x132417385da8d6f 0x140c19186ca8bb7)) (q (w 0x45c17c43238786 0x16c2cc4117832e 0xbe41e285f885f3 0x1a9c14685ea8787) (w 0xd0619c833f0682 0x42e07c810b0959 0x42c24680f50911 0x130c08084e08217)))) (q (q (q (w 0x140e1fb85708203 0x1aa22fcc3f90c9d 0xbe2327c0af00e2 0x1b8a17cc0f507ee) (w 0x7941d846bd890a 0xec40aa821e8763 0x87a1d8c1ab0a76 0x18b422e46bf890a)) (q (w 0x11d222ec6bf039e 0x11d60068143000e 0x137e26f80c90b69 0x13bc1e5c3cb0d11) (w 0xb5c129830c89df 0x324271425385a6 0x6dc09842d78b72 0x1424117844d03d6))) (q (q (w 0x14ec1bb85e70c02 0x1b2c0d5820b0076 0x138e1e184ef089b 0x16e60e884850871) (w 0x65c242815108b9 0x165c21c80ab0152 0x22e0f7808b0b72 0x10e40a8c1970d79)) (q (w 0x7ac0d0445d843e 0x52c22e81e50343 0xf0c27782f90116 0xbe620a808b89c6) (w 0x8240e880710635 0x13d40d581b70416 0x22c17c8615090b 0x7ac191816689c7)))))) (q (q (q (q (q (w 0x22c28384e303ca 0x12141e8432385f2 0x1aca242c08b05f2 0x12140f281ef03d6) (w 0x22e04582f90646 0xbaa0cdc17d0335 0xec4312418f831e 0xbae277808b0992)) (q (w 0x7b40aa867d0449 0x5562ec84ef05d6 0x13aa175c45d09dd 0x7b40f781eb090e) (w 0x22c0aa82eb03ca 0xb7c2d6408b89de 0x70c30e41558986 0x1ce03984628387))) (q (q (w 0xed203bc07708e1 0x18ec2b341ed8222 0x32607780c883df 0x82217cc1790a11) (w 0xbe613182f90b5e 0x13fa191c1e50441 0x8bc1cc43b58962 0xd3c22c830a88bb)) (q (w 0xf9406681328617 0x139222cc20d0412 0xd3a231c50701d2 0x27c23244718866) (w 0x127c27e41cd839a 0x10e21fec3fd0942 0x22c29e84658242 0x121e07484dc890b)))) (q (q (q (w 0x79421c81950a15 0x14fa0f2c2eb03d6 0x794111808b08ca 0x7961e383b1002e) (w 0x56a175c3e30a09 0x6820a8c21d02a2 0x52c0a8821f08aa 0x7ac17c414b83ca)) (q (w 0x7940a583230442 0x5a0a5c1e5089a 0x6861108151890a 0x88c00b869b0871) (w 0x5440d081eb0646 0xb742e1414b8296 0x94a0a8c5d50b5a 0x6b4054839d057a))) (q (q (w 0xe8a0d0c2ab053e 0x10a425781e583c6 0x13c20f5c4010a26 0xee210ec68b0d2e) (w 0x108c2f786190d6e 0x94e1a184490882 0xa7e0d586930d39 0xaf61e385d90c9e)) (q (w 0xbe60d480a90d29 0x112430980e506c9 0x31c0668269067e 0x9b2134c1eb0d42) (w 0x5c13485db078a 0x8740d086950112 0x52c19c85d90356 0x5ca0d0c3c7057a))))) (q (q (q (q (w 0x5ce04f86590d22 0x6f409a81910ca1 0x30e06186a08323 0x6842ec81730322) (w 0xc841514173878e 0x6462b7857b0ae2 0x68632286a10af5 0x33426980c90ae1)) (q (w 0xb9c28981a104d3 0x6862788089096a 0x68405485030add 0x18ba054c4b509e2) (w 0x87405481a1853e 0x64413984d28153 0x27c28982690d42 0x13c40d08089014e))) (q (q (w 0xbe0f8802e8323 0xb742b780a70341 0x9cc09941918322 0x3bc269820b0352) (w 0x19ea099c56b09e2 0x13c407784d30196 0x52c05481910266 0x63c0f184888153)) (q (w 0x4ce2f183670746 0xe8c0f186a90989 0xfc03f80e0831f 0x18c426f80b3067e) (w 0x186420e842107c2 0x63c26084ff03c6 0x131203fc0890266 0x1672059c3a303c6)))) (q (q (q (w 0x13040f18253051a 0x52c03f829f0166 0x82a03fc0a9002e 0x52c03f81eb0352) (w 0x32425e407f802e 0x13fa059c4ad0956 0x2cc0f183a309be 0x16d41e485ce8167)) (q (w 0x13140f183a301c3 0x3340598089053e 0x24427f4133802e 0x2cc26281e30746) (w 0xbe403880cb053e 0x52c03f813303d6 0x131203fc0a9002e 0x1312048c2e70d42))) (q (q (w 0xb9c048803b0d96 0xb9c21b82f9095e 0x52c10e833900fe 0x6ac1e4859080ff) (w 0x146c106820b0262 0x6a420c4091813e 0x246048829f0416 0x83410581a90261)) (q (w 0x1fc35580908167 0xb5c1e485988123 0x22436583d100b6 0xdec0b085a08267) (w 0xec01e836706ae 0xec099829f01c2 0xf60488017019a 0x146c0f781ab056d))))))))) (q (q (q (q (q (q (q (q (w 0x29c04f8135019e 0x6041bd85d68267 0x5a409f814504c6 0x6a42478077039a) (w 0x158a03bc18d019e 0x75c03b80cb03de 0xa7c10280170746 0x4cc14f80e10266)) (q (w 0x2a40b98091007a 0xbc092403d80fe 0x1782017c1f102b2 0x4c0594077814e) (w 0x1aac03b843b0167 0x49601e82dd00fe 0x29c099c59709f1 0x195c2af83ea827f))) (q (q (w 0xae41ec802f06f6 0xb4c157814f0452 0xa7c070854d0d2a 0x52c00580cd027e) (w 0x1532017c0170672 0x1dc14f843b05f2 0xb6416e8125005e 0x1fc0548173007a)) (q (w 0xf606684ca805f 0xf426580cb06b1 0xbc08380fb0122 0x1a842e9402f8152) (w 0x1de14f85d2807b 0x10a201ec02f0079 0xf6017803d0166 0x3242f580a702a1)))) (q (q (q (w 0x16dc2e9829f0112 0xce4066850109c2 0x10a4038807680ff 0xbe017803d00fe) (w 0xbc01ec4ef002d 0x156c07d8414805f 0x20408880bc80e3 0x1fe16484f080ef)) (q (w 0x1fc08380fb0995 0x15b407d84f680ff 0x15dc07d84fe8123 0x144c07d83588153) (w 0xbc0e985048167 0x32607d8504805f 0xb52070c2590ad9 0xdfc23e40218042))) (q (q (w 0xe1c10b4107847a 0x1794211846708f6 0xaac1cf411188b6 0x8ac1674125835a) (w 0x70c2ee413f845e 0x53e178813e828b 0x45405a83ff0595 0x5460a48622816b)) (q (w 0x17320acc2e10971 0xb420a8c55502a2 0xefc2a341618496 0x3dc076848a82e7) (w 0x12fc29584fc831f 0x2442cd410b8216 0x13ec07d85708123 0x13ec07684da8323))))) (q (q (q (q (w 0x12d407484f08343 0x3cc25541a989a6 0x70e079856a835b 0x16ca026c04d092d) (w 0xa5c1a741918322 0x12e407a8340839b 0x6b20e9c59b09ee 0xa5c36d41ad81da)) (q (w 0x13dc07b849a83d7 0x92c21841ef8ada 0x137407684fc840b 0x2fa03fc07f0ae6) (w 0x9aa10bc0810142 0xa342804229847a 0x2ac029422b89ee 0x73609081cc80a7))) (q (q (w 0x1a62129c3cb002d 0xbbc31a42598a2e 0x6f40a7833284c7 0x132a0a7c2390476) (w 0x6a40d684ad01fe 0x1a74010829e81ff 0x1394076857e8043 0x128c0a484928353)) (q (w 0xec0658130835b 0x4d201dc6cb0d52 0xdf421541bd8196 0x167c2a584b9021a) (w 0x6f2086c59b0ada 0x16c29b41bd819a 0x9ae1e285a484d3 0x1b7a136c1dd0931)))) (q (q (q (w 0x17ca139c2b50576 0x9ac00b42a381f2 0xabe1bb86ca84d7 0xade15a82bf0a81) (w 0x9ac27d82690b31 0xe2c136846884d3 0xf6a135c367031a 0x16402a806d05c6)) (q (w 0x188c0e4836b067e 0x1084207826d0c62 0x52410d841b083a 0x9b420e405583ba) (w 0xd9c2a5850f0c32 0x11141a740598b3a 0x16413680e708d2 0x98c1b3818d0a1e))) (q (q (w 0x19c42a5859f0b3a 0x9b210dc56d0b46 0x191c00b42b986ce 0x1a140a482b88577) (w 0x19240ee8619083a 0x5c10d80170576 0x5c10d803904d2 0x5c10d833b04d2)) (q (w 0x40c246403984d2 0xa540c7c18f0996 0x9a41928263069e 0xa5434142b981ce) (w 0x39c15c8263069e 0xc9400b821b0072 0x1642cf403984d2 0x182a02cc5a30ce2)))))) (q (q (q (q (q (w 0xcfc145821305c6 0x84e20e84410432 0xb54126801b0505 0xb6409583b68037) (w 0x724044806d0036 0x84c2f783e902a2 0x60c0c98189030a 0x170c0ee814900aa)) (q (w 0x14842c684e10b9a 0x9bc18c85d50b96 0x524136401b80b2 0x18642e085e9083a) (w 0xbac02ac1dd0c66 0x8a412983190036 0xd9c32e401b80b2 0x4ae2a885530aaa))) (q (q (w 0x5c02c801b0aae 0x8a418c8273066a 0x6e01c807f0072 0x4b41ad83f108bd) (w 0x179432d83610bee 0x195421f8443030e 0x5242bc8367066e 0x9cc19a801704de)) (q (w 0x9a41e6838d0632 0x15f42bb856d0452 0x6c2a3807f0ae6 0x154323401b8072) (w 0x164324812b0632 0x6c1968319002e 0x3242e3403984d2 0x154407d84ec80ab)))) (q (q (q (w 0x14040a4826a80b3 0xac407d80a90456 0x24402a8059002e 0x9a400d832d0072) (w 0xdc4217401b8a5a 0x7340ad403986ee 0x9a400d863504c6 0xaac1ca86428123)) (q (w 0x1464340821e8193 0x142406486df061a 0xa0413b837902da 0x18a41148335084e) (w 0x5c01c83110122 0x246134801b007a 0x88c28c817708b1 0x32608986bb040a))) (q (q (w 0xe400b831104b1 0x24419885250192 0x6e134803d0036 0x109a01cc15d0365) (w 0x8442fc409184e6 0xdd42de820e8193 0xbd405a86e9015a 0x96c21682ab0046)) (q (w 0xbc431a83bd04aa 0x6c04683a5007a 0x8a4048402384d2 0x9a400d83a50046) (w 0xdd40ba82108047 0x1454356808d0702 0x8c3748525074a 0x6e134803d0036))))) (q (q (q (q (w 0x1aa436580530635 0x8e092863504c6 0x74c0c681e30541 0x15b42d1859f0972) (w 0x9a4157802280a7 0xac2011c01b007a 0x14c01080ab005e 0xa7a010c017061a)) (q (w 0x19a423981f1000e 0x8a403f8021014e 0xadc0d583190046 0x8600d803d0a76) (w 0x66400c80650871 0x2ac0db80170d3a 0x1aa401d80d301ae 0x6c01e853b0042))) (q (q (w 0x74200cc01b0296 0x14ec27483ff00ea 0xe9421a81ab0a82 0x9a400d8019007a) (w 0xb6430185fe8033 0x52409f858f0c46 0x14342b583a70a62 0x2400780130c02)) (q (w 0xe641d0839f033a 0x6e2c98231045e 0x8617983470d31 0xcd418680b70d75) (w 0x8dc09f864d0042 0xe9400d82390476 0x53c18886010732 0x64118822f0aba)))) (q (q (q (w 0x8c422e401984a6 0x147c0a284ec8037 0x160c02d84f48043 0xd2c0e683528047) (w 0xd1406b8066805f 0xd3403180e28077 0xd4c130803a80a7 0xd2c06a80be8077)) (q (w 0x1d6073822080c7 0x742048c28d0465 0x5d40a940a783ce 0x12d404a8546816b) (w 0x2de18b8172812b 0x35e19681190695 0x102a092c13f0b09 0xbea095c08f01e6))) (q (q (w 0xec0174145820e 0x1364332858500a6 0x88c0df84f901d2 0x127411081f50976) (w 0x3d427c402f81ce 0x7d425d802f0b52 0x88a017c0e70442 0xe1401783fb032e)) (q (w 0x940da402f81ce 0x15bc1e784f88077 0x1aea017c545005e 0xb04043405383f6) (w 0x53e03c82ac810f 0x14d2095c18d0255 0xc0c0f541338266 0x2d208ec11d0c6a))))))) (q (q (q (q (q (q (w 0x2d60bb817d0dd2 0xf541ce81af02fd 0x5ce0d383ab02a3 0x154a0a7c2b5029d) (w 0x19fa0c2c5570cde 0x626111822102ba 0x64e1c083010469 0x15ca0ccc1a10ae1)) (q (w 0x6340c041a18d16 0x6be13a82788303 0x16820d9c3550531 0x4541a641b580b6) (w 0x18e431141b7865a 0x6d41e841d383ba 0x76c0e441b5802e 0xa6014806683b7))) (q (q (w 0x1302033c1ab0369 0x78e27f85c101ea 0x12fc27e80f30341 0xfdc26041a1843a) (w 0x16d427f85ab0b82 0x120c08c85ec83cf 0xca41c141eb86a6 0x5560aa85c283e3)) (q (w 0xa12053c1a3014d 0x166c0d1c15b0242 0x84e0a580170116 0x4c409a822f0c01) (w 0x8663658073026b 0x1ce0028073053d 0xddc0ba853b0421 0x6ac0ea81d102ae)))) (q (q (q (w 0x7540ab85648423 0x6ac0e8839b0382 0x86c061812e8437 0x180411781d500e6) (w 0x11e2097c1ab0422 0x2ac36581ab06ee 0x2ae09780c30432 0x17fa061c14102a5)) (q (w 0xb7419f412f85ba 0x6ae03381ce82a7 0x125a0a6c14d03e6 0x63c26984f101d6) (w 0x7561d28398839f 0xfda0f9c23d0409 0x8fc0d9420581ea 0x78e0f181e68367))) (q (q (w 0x6ca083c239020d 0x7d400341b38482 0xd9c26741e783f6 0x6c210cc1490423) (w 0x11ac27641b185ba 0xdb408981888437 0x13fc1da86528227 0x8a627c85050a02)) (q (w 0x84a0a5c1a30295 0x52c00b808b0562 0x1a9424384be8117 0x39c34c821c8297) (w 0x39c06f807e8347 0x171c2f483068427 0x1542be421d8b86 0x86e10d850480ab))))) (q (q (q (q (w 0x8ae27f847f0a09 0x15f425a85610af1 0x8ce2b9856d0aee 0x1da11ac27d07ad) (w 0x17d410b40778142 0x168c35381e4846f 0x7962ce859f0972 0xff203ec0a100f9)) (q (w 0xa342b6423986da 0xeb42d1423b8af2 0x8f61c4828d0b3a 0x7ae195829703d5) (w 0x82411fc1a70369 0x6ce0d982948483 0xcb406b86a30d0d 0xd7c17481b281af))) (q (q (w 0x26c22b41b38906 0x1ba40da424d8492 0x6600c81b484ab 0x96606281bf017d) (w 0x50a12dc6cb0369 0xe940b2414386d2 0x5ce0b981b482cb 0x1a62130c38d0369)) (q (w 0x3dc24942638116 0x594064426b8a8e 0x6341c440c9836a 0x141417084ac84df) (w 0x8340d3818884e7 0xbb416941a78416 0xcbc2e84275854e 0x15442fd84fc84f3)))) (q (q (q (w 0xfe401c84248503 0xe61d281510566 0x6d2135c26b09d9 0x14ec0da40ab8156) (w 0x16ec10285048507 0xa162d885c7098e 0xa2e28980ed0879 0x135408e83c50351)) (q (w 0x8540c780ff00fe 0x63e10a81990996 0x171a048c0910c31 0x8562a884bf099e) (w 0x81a0d9c1190365 0x47c23842078226 0xa5e196834a851b 0xa6625686070971))) (q (q (w 0x13aa150c08d0369 0x5b40614117822e 0xe9418f40c38116 0xa9e045862b02ee) (w 0x88411180b50d31 0xc7a05ac1410116 0x22c1eb85430336 0x11dc0c942ad827a)) (q (w 0x2d409082ad01a6 0x30c153820d0412 0x10cc12e80628327 0x3c058828d0c6a) (w 0xcb41f280cf0b7a 0x47c0d386370312 0x7c406181410116 0x17ec28240638326)))))) (q (q (q (q (q (w 0x2c614081b10aae 0x141425380f90b8d 0xedc3018446819f 0x19dc07c82dd0926) (w 0x182416e8610823f 0x2c4067811f09fa 0x8241e9819d0742 0x7fc0be80c70632)) (q (w 0xe1431b818903ae 0x4cc1108223034e 0x5c03180c30282 0x17ec35840b18116) (w 0xb742fe8609019f 0x6740e3411f8502 0x39c0318133023e 0x22c0eb80b10236))) (q (q (w 0xc640d88678823f 0x31c106817907ae 0x5c0318133023e 0x75c058811b01ce) (w 0x12341338500823f 0xa0416e80cf0922 0xdec0ce820d018e 0xe841e981510c56)) (q (w 0x18c0618133023e 0x46c073808b002e 0x7fc29981d70162 0x33e058811b002e) (w 0x47e25382910b8d 0x10fc08f81530ced 0x5c045860f07e6 0xb141b384fe823f)))) (q (q (q (w 0x140427e85050c12 0x1ba40638319023e 0x5dc0be820d07ae 0x46c067821f0306) (w 0x30c09980b101ce 0x9dc1bc40b180c6 0x34c1d48393066a 0x6540be82ad07a6)) (q (w 0x83405a8063043e 0x30c05882a70412 0x18c2d3820280c7 0x50409e80c30162) (w 0xdd401c40638116 0x6d403186e9011a 0x6b410884a28073 0x12940258489094e))) (q (q (w 0x141410c84fe8097 0x23625684ed0a02 0x1ac4025c08b0096 0xe40998017011a) (w 0xdcc0ba40b18116 0x48411086990bbe 0x2c601c808b0162 0x7040dd81510369)) (q (w 0xe404582210d32 0x170c1b38214816b 0x30e2e3836f0b82 0xc5433181cb0a9d) (w 0x105c32080e5058e 0xcfc224843f0c26 0x16ea067c08d0186 0x103c189847b076e))))) (q (q (q (q (w 0x87c0eb84470bf6 0x22c046804b032e 0x12cc102854e8097 0xc641ea83a10096) (w 0x39c21b819d019e 0x18c0b9866b016a 0x23401080b10186 0x22c0998039002e)) (q (w 0xa1409785b68097 0xc3c1ea83a103c6 0x17bc21f833f0632 0x3941c783f507e6) (w 0x234025820b018e 0x2d407384370042 0xe405880170186 0x56a01cc08b0266))) (q (q (w 0x18c28c82210236 0x18f411340398072 0xe7c0da404b8812 0x152c12b804e80c7) (w 0xf140cc404f8116 0x3fc2b5811d0352 0x63a046c07f039e 0xd92046c08d01da)) (q (w 0x73c07f84f5023a 0x1222046c08d00fe 0x12b2058c48d01e6 0x2c6058810901ee) (w 0x6d205ac6210369 0xe940da40cf872e 0x3b61d481b481a7 0x6d2079c2ab0369)))) (q (q (q (w 0x18040da4109872a 0x48637681b4823f 0x6d2097c69d0369 0x150c0da413d848a) (w 0x54e1ff81b482a3 0x6d20b9c29f0369 0x9b40da41758b4e 0x5e60ea81b482ef)) (q (w 0x6d200dc01b0369 0x1cc0da4135826a 0x5f617f81b480e7 0x6d20b2c1650369) (w 0x9d40da418984f2 0x64e0fc81b4831f 0xd2a053c0a70369 0x34406f41998032))) (q (q (w 0xbf416640d180de 0x69e08e849281bf 0x13b20d4c0f509d9 0xcb40d6c4d101d2) (w 0x6a625981a90aa2 0x3bc07581a70aa1 0x6a4075c4ed0a92 0x154407c84ec834f)) (q (w 0x6c60d384d1065a 0x7d416682570371 0xc402c85470442 0x149419681b10926) (w 0x15240d481a709a2 0x2e40dc403181ce 0x7d406f82cd04ae 0x39c02c85470442)))))))) (q (q (q (q (q (q (q (w 0x1662a4811d0062 0x16602c80eb09a1 0x2e602c81ad0965 0x154424180d707a9) (w 0x12cc05c84ed01ea 0xc4073854900b2 0x10cc05d829c80b3 0x12cc2a8834b0442)) (q (w 0x13b413580f101f2 0x124c01880e70a92 0x13c29440b980b2 0x156431b82cd099a) (w 0x40c25985510a8e 0x2e426880fd020a 0x39c01880590926 0x4641934031838a))) (q (q (w 0x16611a81b6809f 0x162205cc28f0679 0x2ee004800f0166 0x5206bc013046d) (w 0x105206fc51d01f2 0x32075c0190072 0x88c110815d037e 0x40e35284fc81fb)) (q (w 0x1472015c02b0179 0xd3c0d040b38166 0x69e07d8578820b 0x3206fc0df06b1) (w 0x832006c6b506da 0x57c11241138226 0x6a61b4815a82bf 0x2b40d4800d02b5)))) (q (q (q (w 0x6aa006c08b0006 0x760a081e9003a 0x14bc2c0805b09e5 0x16414d834c8283) (w 0x16619686a3023a 0x1a0d4c01902a1 0x16c086414d829a 0x6ae342850e821b)) (q (w 0x68407f81b30161 0x125c07884f0835b 0x12da058c0b1096a 0x2ea0d8c4f50386) (w 0x6cc2f940bb8026 0x141c07a80f10b92 0x532078c59508c6 0x1a3400b401d803a))) (q (q (w 0x85c0b180c0829b 0x30604082f3022a 0x55430d8101067d 0x3cc03e41018b86) (w 0x4560a083de80fb 0xf72000c1410001 0x5041ae41558282 0x5060a0829282c7)) (q (w 0x40a005c00b0019 0x640bf400d8296 0x149c0f3865e8207 0x10c0328197032a) (w 0x3ec254857f004a 0x39c2e4844b01f2 0xbcc34f414b8a0e 0x15a40f982430296))))) (q (q (q (q (w 0x13240c780e70b2a 0x204071414b81e2 0x3e425480430032 0x90c17985c90896) (w 0x52c07986af05a6 0x63c28380e70b2a 0x1402078c0f10992 0x180c1d940f3834e)) (q (w 0x4fc04482d90396 0xbcc056414b8c9a 0x5a056c64d027e 0x8e00981310046) (w 0x4c6052802504b1 0x39c075817d04c5 0x4fe07a836501ea 0x88408586b503f9))) (q (q (w 0x3d419c80e70d4a 0x39c0fb40f5827e 0x3d4352810b022e 0xce408586b50672) (w 0x640be410b8d4a 0x3d4045861f0346 0x39c11140f58216 0x2400980ac8217)) (q (w 0x36a056c08b0366 0x72206dc03f01fa 0x17041b786170822 0x171c0f0824102d2) (w 0x23c0c1808b03ee 0x5c056852309fa 0x11b40ca81970532 0xc4073810b015a)))) (q (q (q (w 0x18fa047c0f50116 0x13d417782e90722 0xd2c0e68390815b 0x135c00b40ad815a) (w 0x3407380ad01d2 0x5c21c8299011e 0x23e1798198801b 0x50a056c0e7001a)) (q (w 0x32074c36d0d6a 0x1a3c00640f586d2 0x65433f83c081fb 0x45e05286ce8217) (w 0x45c09d80cd01b5 0x3a408581f50106 0x3f40ca80f501ce 0x69410340db801a))) (q (q (w 0x3406d80cb0022 0x36e07e819501ea 0x1dc030801900dd 0xfc00c80e280c3) (w 0x20c08b80610276 0x3a406d807b03ea 0x65407a80e7001a 0x3bc291406181fa)) (q (w 0xda41c2867502ce 0x184056800d01ce 0x1840fa807480c3 0x2b411c8061801a) (w 0xac003406f801a 0x37a015c0a503ce 0xff400680a10016 0x88a005c0ad00c2)))))) (q (q (q (q (q (w 0x2f2015c02b02f6 0x19ca03ac1fb02be 0x4402280d70066 0x2c06f807900ea) (w 0x37407180370056 0x1841fe800d01ce 0xb2005c06f015a 0x2a008c2f7014a)) (q (w 0x3e4283400b8032 0xd92015c5c90952 0xb603083cd0546 0xb425085f109f9) (w 0x18da016c0ad00c2 0x14c335811301aa 0x2b403086788067 0x125201bc0ad0a72))) (q (q (w 0x1bc01b803301f2 0x184016802b07fa 0x3400580e7015a 0x2c07583d68017) (w 0x88411181fb0336 0x184016802b01ce 0x192005c00d015a 0x992006c06b04fe)) (q (w 0x10412180070496 0x43a003c0090086 0x2c073803b069e 0xd4401483528057) (w 0x39c01581a10162 0x412014c0090016 0x42015c00b01ce 0x241a8835301b2)))) (q (q (q (w 0x2fc04280068023 0x43c0128131018a 0xa401580a50022 0x1fa003c00b01ce) (w 0x2c0738007069e 0x4605485c0800f 0x1fc08780250c09 0x2c07382f30bea)) (q (w 0x2c2003c0070012 0x684014c0ff0366 0x1e004800b000e 0x73c17983530695) (w 0x2c07380b1021e 0xae003825d0012 0x940d081b301fd 0x96004800b0056))) (q (q (w 0xae004800b0051 0xd2c1a9810302c1 0xbcc0528009000a 0xd2a016c0e70056) (w 0x96405f802d010e 0x39c01580a505e6 0x342015c025000a 0xc1bc80cf0412)) (q (w 0x9f413f81af003e 0x4c4062815d0cfe 0x2140f98243001a 0x68401280a5017e) (w 0x43c003800900fe 0x6401580e70016 0x7e038846c801b 0xf5c07883c50321))))) (q (q (q (q (w 0x51c13e80a50006 0x3400380090bea 0xe005802b0342 0x1e32686af0485) (w 0x114a006c00f0365 0x39c05082170182 0x144a012c2f30006 0x561ac801501ee)) (q (w 0xa2015c0f30b85 0x2c0d080298362 0x23414b83c6805b 0xb4179800b01ce) (w 0x1f200fc00b003e 0x2cc05a80cb0102 0x1fc0d0801f0006 0x84a016c00b0176))) (q (q (w 0x334087803f0032 0x7c005807f005a 0xaa414a834e803f 0xbcc161812501ce) (w 0xd64027828a805b 0x2c1618125005a 0xb600f82f30006 0x73c00a8025069d)) (q (w 0x2c07382f3005a 0x2c014801f0006 0x7c0068003803e 0x7ba006c00b011a) (w 0x2c00684f1009a 0x3404781ac801b 0xc00780e70016 0xdfc0904003803e)))) (q (q (q (w 0x49c0c085208017 0xa54351830a801b 0xcb408e81b30232 0x7e0bb841c802b) (w 0xfba012c1590b45 0x8a014c05d02aa 0xba011c009001e 0x64c064402d8006)) (q (w 0xcc4005402f82ea 0x11d2005c02f0126 0x8c1bc403382ae 0x192a011c231045a) (w 0x54412a831906f6 0x13c427e850109ee 0xee0bf8150806f 0xf201fc23f0079))) (q (q (w 0x5bc01e404182da 0x11605a803c8087 0xf2026c2090079 0x83c01e404f841a) (w 0x176129816a80a7 0xf2030c253033d 0x47c01e406580ce 0x1ae097803c80cf)) (q (w 0xf2037c25b0079 0x5cc01e4071827a 0x1de0de803c80eb 0xf203cc0ab0079) (w 0xe401e407b826a 0x1f6141803c8073 0xf203fc2870079 0x1cc01e401d803a))))))) (q (q (q (q (q (q (w 0x60430b81aa807b 0x46c03f4073831a 0x4a4006851080ff 0x206202805c801b) (w 0x1ae2041c37500a5 0x12d404a823b05be 0x216161857301c2 0x21e28781db0971)) (q (w 0xa84022808307a5 0x10c027404581a6 0x75c12f4045808a 0x106c21f81010c32) (w 0x31c03b80e507e6 0x5c01b80d3008a 0x68409980850542 0x432022c1a90042))) (q (q (w 0x80418c816505b2 0xdc069825f07aa 0x6a403881a1002e 0x6a402280050076) (w 0x740578074800b 0x7603e803d0352 0x1c41ba814f00a5 0x54410083d3007e)) (q (w 0xa84069815302ca 0x51400e8004806f 0x34c00e81a9006e 0x196c11e821c800b) (w 0x186420e841f0bde 0xe841bd8233031a 0x2dc00b83d507ae 0x6840028019029a)))) (q (q (q (w 0x794048868c803b 0x68405b82330186 0x5c00e8133086e 0x143c095401d800a) (w 0x41c1d0822b00b6 0x17bc16c82e9030a 0x5c0018619083a 0xa24336826e806f)) (q (w 0x107c32d80370692 0xa6403480190c32 0x1405b801d0006 0x9201bc14d002e) (w 0x21a012c27300b6 0x106c207830900b6 0x141201dc68d0c32 0xec28084ff0746))) (q (q (w 0x9605b8069004a 0x23405881890029 0xdc0998021004a 0x1e40028017003a) (w 0x563038122800b 0x160028365000a 0x17042e385e902ed 0x7600b855106de)) (q (w 0x1c23085170b79 0x98c027804d0212 0x5f41bf837301da 0x5c00c83d707aa) (w 0x1404580390352 0xd9400b83c3000b 0x1e0178005800a 0x1c049837f04a9))))) (q (q (q (q (w 0x722010c269000a 0x106c02d840f0a1e 0x961f181dd0c32 0x58c040402f802e) (w 0x1cc11e817100a2 0x101c00e865b001a 0x186420d841d083e 0x5c0c683e303ba)) (q (w 0x14b4010802f012e 0x7a006c017063a 0x141430c814906ce 0x13c4276821b09fe) (w 0x53400b8021001a 0x1c00a400d80f2 0x560068005060a 0x26c00b80250299))) (q (q (w 0x5c08e8626803b 0x7e0068027000a 0x94414d86e704f5 0xd240a680250112) (w 0x47400b82f30032 0x740994019800a 0x7c00a800d0032 0x5c18480170786)) (q (w 0x141828006802b 0x18409b805c800f 0x408a840d0806 0x724024804700da) (w 0x106c203840f0c2e 0x86c282866103a6 0x474246818b000e 0x13c4273800d000a)))) (q (q (q (w 0x13b413084ff0292 0x541b28017002a 0x2c002400180f2 0xd8430683ba800f) (w 0x11440b1812d054a 0x77c13083e70272 0x5c0a4866703b2 0xc3c05c400b8136)) (q (w 0x190431883bb044e 0x3604d846708de 0x5c4138804b0c2d 0x61c00683ad0716) (w 0xd9c02b80510016 0x64400b82dd0136 0x14442ba85730022 0xac0038055005a))) (q (q (w 0x502005c001011a 0x196c1d7838b04e2 0x934123841305b6 0x17a422b81c90cce) (w 0x6342df801106de 0x26c00580fb03ba 0xb4018810f00be 0x234015800700aa)) (q (w 0xa2005c0170002 0x9241f68617006a 0xd8c240809d0132 0x5241b382e50cce) (w 0x13fc10d818d05ba 0x2c27384f109fa 0x5c00380550056 0xc4087805f011a)))))) (q (q (q (w 0x9c003c001005a 0x3ec003844e8017 0x1c1b280010016 0x27c051807a800f) (w 0x29c019400b800a 0x104005806b03a2 0x14032806f0086 0x7ac12781ee8017)) (q (w 0x2c00380e7002e 0x7ba006c001011a 0x1400b805b03da 0x4046800b000e) (w 0xd9c08882288023 0x14042828149031a 0x13c427f85070436 0x1c02c800d0022))) (q (q (w 0xc046800b0062 0x1400b800101ce 0x1403f815a8003 0xe11880018002) (w 0x2002c0090001 0x3c0004007845e 0x2e00980008013 0x17140a580390ad5)) (q (w 0xe840ce859306ce 0x6c03181790292 0x8c2ca854906f6 0x162c21483c500ce) (w 0x1c00180010b0e 0x5c002800b0012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576098 : (runProg 5 (evenMask 217) (s2576098,get4 s2576098 0) p2576098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h79 h94 h95 h109 h114 h117 h119 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1441,Z3506,(R (R u1 Z18 1) u2 2)⟩,⟨Z486,(R u98 Z1948 98),Z3864,Z486⟩,⟨Z790,Z2266,(R (R Z3977 u79 79) u120 120),Z790⟩,⟨(R (R Z1151 u31 31) u55 55),(R u117 Z2788 117),(R Z4079 u103 103),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3618,(R u65 Z130 65)⟩,⟨Z542,Z2065,Z3909,Z542⟩,⟨Z823,Z2333,(R Z4009 u120 120),Z823⟩,⟨Z1262,Z2965,(R Z4111 u103 103),Z1262⟩⟩,⟨⟨Z287,(R u98 Z1739 98),Z3760,Z287⟩,⟨Z614,(R u98 Z2161 98),(R Z3934 u115 115),Z614⟩,⟨(R u82 Z910 82),(R (R Z2459 u47 47) u64 64),(R Z4031 u87 87),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),(R (R Z3120 u123 123) u128 128),(R Z4135 u115 115),(R u82 Z1329 82)⟩⟩,⟨⟨Z391,(R u98 Z1840 98),Z3816,Z391⟩,⟨(R Z722 u94 94),Z2233,(R Z3957 u120 120),(R Z722 u94 94)⟩,⟨(R u82 Z1009 82),(R (R Z2616 u55 55) u59 59),Z4054,(R u82 Z1009 82)⟩,⟨Z1404,Z3323,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3539,(R u65 Z27 65)⟩,⟨Z512,Z2011,Z3895,Z512⟩,⟨Z794,Z2271,(R Z3981 u87 87),Z794⟩,⟨Z1187,(R (R Z2883 u55 55) u64 64),Z4086,Z1187⟩⟩,⟨⟨Z174,(R u34 (R u1 Z1669 1) 34),Z3635,Z174⟩,⟨Z554,Z2094,Z3917,Z554⟩,⟨(R u18 (R u1 Z836 1) 18),Z2369,(R Z4017 u87 87),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1273,Z2997,Z4115,Z1273⟩⟩,⟨⟨(R u7 Z306 7),Z1763,Z3764,(R u7 Z306 7)⟩,⟨Z622,(R (R Z2195 u47 47) u59 59),Z3939,Z622⟩,⟨Z935,(R (R Z2482 u111 111) u128 128),Z4037,Z935⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u61 Z3136 61) 63),Z4140,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z402 u71 71),Z1867,Z3828,(R Z402 u71 71)⟩,⟨Z778,Z2250,(R Z3962 u79 79),Z778⟩,⟨Z1023,Z2653,Z4064,Z1023⟩,⟨Z1424,Z3333,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1499 u95 95) u125 125),Z3575,(R u65 Z31 65)⟩,⟨Z519,Z2031,(R Z3900 u87 87),Z519⟩,⟨Z814,(R u61 Z2284 61),Z3987,Z814⟩,⟨Z1200,Z2946,Z4098,Z1200⟩⟩,⟨⟨Z185,(R u98 (R u65 Z1695 65) 98),Z3684,Z185⟩,⟨(R Z564 u79 79),(R u34 Z2131 34),(R Z3922 u87 87),(R Z564 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2375,(R Z4021 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1282,(R Z3017 u114 114),Z4122,Z1282⟩⟩,⟨⟨(R u7 Z314 7),(R u98 Z1826 98),Z3774,(R u7 Z314 7)⟩,⟨(R (R Z670 u79 79) u109 109),(R Z2218 u111 111),Z3944,(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z966 u87 87) u115 115),(R Z2487 u128 128),Z4041,(R (R Z966 u87 87) u115 115)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R Z4157 u115 115),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1917 34),Z3832,(R u65 Z443 65)⟩,⟨Z782,Z2255,(R Z3966 u79 79),Z782⟩,⟨(R u18 Z1083 18),(R u119 (R u117 Z2727 117) 119),(R Z4069 u109 109),(R u18 Z1083 18)⟩,⟨Z1428,Z3434,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1629 u31 31) u64 64),Z3613,(R u65 Z117 65)⟩,⟨Z528,(R (R Z2058 u103 103) u120 120),Z3905,Z528⟩,⟨Z818,Z2329,Z3996,Z818⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R Z2959 u123 123) u125 125),(R (R Z4104 u103 103) u109 109),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1731 98),Z3721,(R u65 Z227 65)⟩,⟨Z605,(R u98 Z2152 98),(R Z3928 u103 103),Z605⟩,⟨(R u18 (R Z900 u2 2) 18),Z2435,(R Z4025 u87 87),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1303 18),(R (R Z3096 u59 59) u64 64),(R Z4130 u109 109),(R u18 Z1303 18)⟩⟩,⟨⟨(R u7 Z319 7),(R u98 Z1836 98),Z3791,(R u7 Z319 7)⟩,⟨Z715,Z2223,Z3950,Z715⟩,⟨(R u82 Z999 82),(R u34 (R u18 Z2551 18) 34),Z4049,(R u82 Z999 82)⟩,⟨Z1398,(R (R Z3228 u94 94) u125 125),Z4166,Z1398⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1938 98),Z3854,(R u65 Z450 65)⟩,⟨Z786,Z2259,(R Z3970 u79 79),Z786⟩,⟨(R u82 Z1109 82),(R (R u117 Z2751 117) u125 125),(R Z4075 u120 120),(R u82 Z1109 82)⟩,⟨Z1436,Z3488,Z1436,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1444,Z3521,(R u65 Z24 65)⟩,⟨Z497,(R u98 Z1949 98),Z3866,Z497⟩,⟨Z791,Z2267,(R Z3978 u79 79),Z791⟩,⟨Z1182,Z2799,(R Z4080 u103 103),Z1182⟩⟩,⟨⟨(R Z139 u71 71),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3619,(R Z139 u71 71)⟩,⟨Z546,Z2076,(R Z3912 u115 115),Z546⟩,⟨(R Z826 u79 79),Z2345,(R Z4010 u120 120),(R Z826 u79 79)⟩,⟨Z1265,Z2990,(R Z4112 u103 103),Z1265⟩⟩,⟨⟨Z288,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3761,Z288⟩,⟨Z615,Z2170,(R Z3936 u120 120),Z615⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2460 u47 47) u64 64),(R Z4032 u87 87),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1341,(R u63 (R u61 Z3125 61) 63),(R Z4137 u120 120),Z1341⟩⟩,⟨⟨Z395,(R u98 Z1841 98),Z3817,Z395⟩,⟨(R Z723 u94 94),Z2235,Z3958,(R Z723 u94 94)⟩,⟨(R u82 Z1010 82),(R (R Z2619 u55 55) u59 59),(R Z4055 u109 109),(R u82 Z1010 82)⟩,⟨Z1413,Z3324,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3543,(R u65 Z28 65)⟩,⟨Z513,Z2016,Z3896,Z513⟩,⟨Z795,Z2273,(R Z3982 u87 87),Z795⟩,⟨Z1190,(R (R Z2884 u55 55) u64 64),(R Z4092 u115 115),Z1190⟩⟩,⟨⟨Z175,(R u98 (R u65 Z1689 65) 98),Z3639,Z175⟩,⟨Z558,Z2106,Z3918,Z558⟩,⟨(R u18 (R u1 Z838 1) 18),Z2370,(R Z4018 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1274,Z2998,(R Z4118 u115 115),Z1274⟩⟩,⟨⟨(R u7 Z308 7),Z1781,Z3765,(R u7 Z308 7)⟩,⟨Z650,Z2198,(R Z3940 u79 79),Z650⟩,⟨Z938,(R (R Z2484 u111 111) u128 128),(R Z4038 u103 103),Z938⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 (R u61 Z3140 61) 63),(R Z4145 u120 120),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z404 u71 71),(R u117 Z1888 117),Z3829,(R Z404 u71 71)⟩,⟨Z779,Z2252,(R (R Z3963 u79 79) u87 87),Z779⟩,⟨(R Z1048 u53 53),Z2655,Z4066,(R Z1048 u53 53)⟩,⟨Z1425,Z3335,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1512,Z3577,(R u65 Z32 65)⟩,⟨Z521,Z2033,Z3901,Z521⟩,⟨Z815,(R u61 Z2286 61),Z3988,Z815⟩,⟨Z1202,Z2947,Z4100,Z1202⟩⟩,⟨⟨(R Z190 u66 66),(R u34 Z1723 34),Z3691,(R Z190 u66 66)⟩,⟨Z588,(R u98 Z2145 98),Z3923,Z588⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2376 u109 109),(R (R Z4022 u87 87) u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1285,(R (R Z3092 u59 59) u64 64),(R Z4124 u109 109),Z1285⟩⟩,⟨⟨(R u7 Z315 7),(R u98 Z1827 98),Z3784,(R u7 Z315 7)⟩,⟨Z701,(R (R Z2219 u111 111) u123 123),Z3946,Z701⟩,⟨(R u18 Z981 18),Z2488,(R Z4044 u115 115),(R u18 Z981 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4162 u120 120),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1922 34),Z3842,(R u65 Z446 65)⟩,⟨Z783,Z2256,(R Z3967 u79 79),Z783⟩,⟨(R u18 Z1087 18),(R u119 (R u117 Z2730 117) 119),Z4070,(R u18 Z1087 18)⟩,⟨Z1429,Z3460,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1631 u31 31) u64 64),Z3614,(R u65 Z118 65)⟩,⟨Z531,(R (R Z2060 u103 103) u120 120),(R Z3906 u103 103),Z531⟩,⟨Z820,Z2330,(R Z3998 u109 109),Z820⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z2960 u123 123) u125 125),(R Z4105 u103 103),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),Z3741,(R u65 Z237 65)⟩,⟨Z607,(R u98 Z2154 98),Z3929,Z607⟩,⟨(R u82 Z903 82),Z2448,(R Z4026 u87 87),(R u82 Z903 82)⟩,⟨(R u82 Z1316 82),Z3117,(R Z4131 u109 109),(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 Z320 7),(R u98 Z1837 98),Z3792,(R u7 Z320 7)⟩,⟨(R Z718 u94 94),Z2226,(R Z3951 u109 109),(R Z718 u94 94)⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),Z4050,(R u82 Z1000 82)⟩,⟨Z1400,Z3317,Z4167,Z1400⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1942 98),Z3858,(R u65 Z452 65)⟩,⟨Z787,Z2261,(R (R Z3971 u79 79) u109 109),Z787⟩,⟨(R u82 Z1114 82),Z2753,Z4076,(R u82 Z1114 82)⟩,⟨Z1437,Z3493,Z1437,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z3524,(R u65 Z25 65)⟩,⟨Z498,Z1959,Z3868,Z498⟩,⟨Z792,Z2268,(R Z3979 u79 79),Z792⟩,⟨Z1184,(R (R Z2880 u55 55) u64 64),Z4082,Z1184⟩⟩,⟨⟨Z172,(R (R Z1657 u95 95) u128 128),Z3620,Z172⟩,⟨Z547,Z2077,(R Z3914 u120 120),Z547⟩,⟨(R Z827 u79 79),Z2367,Z4012,(R Z827 u79 79)⟩,⟨Z1267,Z2992,(R Z4113 u103 103),Z1267⟩⟩,⟨⟨Z293,Z1746,Z3762,Z293⟩,⟨Z616,(R (R Z2191 u47 47) u59 59),Z3937,Z616⟩,⟨Z917,Z2472,(R Z4033 u87 87),Z917⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u61 Z3127 61) 63),Z4138,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z400 u71 71),Z1850,Z3823,(R Z400 u71 71)⟩,⟨(R (R Z747 u31 31) u47 47),Z2240,Z3960,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2647,Z4056,(R u82 Z1011 82)⟩,⟨Z1421,Z3325,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3559,(R u65 Z29 65)⟩,⟨Z517,Z2019,(R Z3897 u79 79),Z517⟩,⟨Z796,Z2275,Z3984,Z796⟩,⟨Z1191,Z2912,(R Z4095 u120 120),Z1191⟩⟩,⟨⟨Z176,(R u98 (R u65 Z1692 65) 98),Z3680,Z176⟩,⟨(R Z559 u79 79),(R Z2112 u109 109),(R Z3919 u79 79),(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2371,(R Z4019 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1277,(R Z3013 u114 114),(R Z4120 u120 120),Z1277⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1795 u103 103) u115 115),Z3769,(R u7 Z309 7)⟩,⟨Z652,Z2200,Z3942,Z652⟩,⟨Z951,(R (R Z2485 u111 111) u128 128),Z4039,Z951⟩,⟨(R Z1388 u95 95),Z3177,(R (R Z4154 u115 115) u120 120),(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1900 u103 103) u109 109),Z3830,(R u1 Z420 1)⟩,⟨Z780,Z2253,(R Z3964 u79 79),Z780⟩,⟨(R u117 Z1058 117),Z2693,(R Z4067 u103 103),(R u117 Z1058 117)⟩,⟨Z1426,Z3339,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1606,Z3578,(R (R u65 Z34 65) u66 66)⟩,⟨Z522,Z2052,Z3902,Z522⟩,⟨Z816,(R u61 Z2295 61),Z3992,Z816⟩,⟨Z1222,Z2948,Z4102,Z1222⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u34 (R Z1729 u2 2) 34),Z3716,(R u7 (R u1 Z206 1) 7)⟩,⟨Z597,(R u98 Z2148 98),Z3925,Z597⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2377 u109 109),(R Z4023 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1293 18),(R (R Z3093 u59 59) u64 64),(R (R Z4127 u109 109) u115 115),(R u18 Z1293 18)⟩⟩,⟨⟨(R u7 Z316 7),(R u98 Z1828 98),Z3787,(R u7 Z316 7)⟩,⟨Z704,(R (R Z2221 u111 111) u123 123),Z3948,Z704⟩,⟨(R u82 Z997 82),(R Z2513 u53 53),(R Z4046 u120 120),(R u82 Z997 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4163 u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1932 98),Z3848,(R u65 Z447 65)⟩,⟨Z784,Z2257,(R Z3968 u79 79),Z784⟩,⟨(R u18 Z1089 18),(R u117 Z2733 117),Z4071,(R u18 Z1089 18)⟩,⟨Z1432,Z3463,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1649,Z3616,(R u65 Z128 65)⟩,⟨Z532,(R (R Z2062 u103 103) u120 120),Z3907,Z532⟩,⟨Z821,Z2331,Z4000,Z821⟩,⟨Z1235,(R (R Z2961 u123 123) u125 125),(R (R Z4108 u103 103) u115 115),Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z3756,(R u65 Z238 65)⟩,⟨Z612,(R u98 Z2157 98),(R Z3930 u109 109),Z612⟩,⟨(R u82 Z906 82),(R (R Z2456 u47 47) u64 64),(R (R Z4028 u87 87) u115 115),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),(R (R Z3118 u123 123) u128 128),(R Z4132 u109 109),(R u82 Z1323 82)⟩⟩,⟨⟨(R u7 Z322 7),(R u98 Z1838 98),Z3810,(R u7 Z322 7)⟩,⟨(R Z720 u94 94),Z2229,Z3952,(R Z720 u94 94)⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2561 18) 34),Z4052,(R u82 Z1007 82)⟩,⟨Z1401,Z3319,Z1401,Z1401⟩⟩,⟨⟨Z455,(R u98 Z1943 98),Z3860,Z455⟩,⟨Z788,Z2262,(R Z3972 u79 79),Z788⟩,⟨(R u82 Z1115 82),(R Z2778 u53 53),Z4077,(R u82 Z1115 82)⟩,⟨Z1438,Z3495,Z1438,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1494 u94 94) u95 95),Z3536,(R u65 Z26 65)⟩,⟨(R Z510 u66 66),(R (R Z1979 u47 47) u55 55),Z3881,(R Z510 u66 66)⟩,⟨Z793,Z2269,(R Z3980 u79 79),Z793⟩,⟨Z1186,(R (R Z2881 u55 55) u64 64),(R Z4084 u109 109),Z1186⟩⟩,⟨⟨Z173,(R u34 (R u1 Z1668 1) 34),Z3632,Z173⟩,⟨Z548,Z2093,Z3916,Z548⟩,⟨(R u18 (R u1 Z833 1) 18),Z2368,Z4016,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1268,Z2995,(R Z4114 u109 109),Z1268⟩⟩,⟨⟨(R u7 Z303 7),Z1754,Z3763,(R u7 Z303 7)⟩,⟨Z618,(R (R Z2193 u47 47) u59 59),Z3938,Z618⟩,⟨Z926,Z2474,Z4035,Z926⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u61 Z3128 61) 63),Z4139,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z401 u71 71),Z1854,Z3826,(R Z401 u71 71)⟩,⟨Z777,Z2242,(R Z3961 u79 79),Z777⟩,⟨(R u82 Z1012 82),Z2652,Z4062,(R u82 Z1012 82)⟩,⟨Z1423,Z3328,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1498 u94 94) u125 125),Z3572,(R u65 Z30 65)⟩,⟨Z518,Z2025,Z3899,Z518⟩,⟨Z797,(R u61 Z2282 61),Z3986,Z797⟩,⟨Z1192,(R u61 Z2919 61),(R Z4096 u120 120),Z1192⟩⟩,⟨⟨Z184,(R u98 (R u65 Z1694 65) 98),Z3683,Z184⟩,⟨(R Z560 u79 79),(R Z2115 u109 109),Z3921,(R Z560 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2374,(R Z4020 u87 87),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1280,(R Z3015 u114 114),Z4121,Z1280⟩⟩,⟨⟨(R u7 Z310 7),Z1799,Z3773,(R u7 Z310 7)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2217 u111 111) u123 123),(R Z3943 u87 87),(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z965 u87 87) u115 115),(R (R Z2486 u111 111) u128 128),(R Z4040 u109 109),(R (R Z965 u87 87) u115 115)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3195,(R Z4155 u115 115),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1905,Z3831,(R u65 Z437 65)⟩,⟨Z781,Z2254,(R Z3965 u79 79),Z781⟩,⟨(R u117 Z1069 117),(R (R (R Z2696 u114 114) u115 115) u120 120),Z4068,(R u117 Z1069 117)⟩,⟨Z1427,Z3384,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1628 u31 31) u64 64),Z3579,(R u7 (R u1 Z99 1) 7)⟩,⟨Z524,Z2055,Z3903,Z524⟩,⟨Z817,(R Z2298 u47 47),(R Z3994 u103 103),Z817⟩,⟨Z1225,Z2958,(R Z4103 u103 103),Z1225⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1730 98),Z3719,(R u65 Z225 65)⟩,⟨Z601,(R u98 Z2151 98),Z3927,Z601⟩,⟨(R u18 Z894 18),(R Z2380 u109 109),(R (R Z4024 u87 87) u109 109),(R u18 Z894 18)⟩,⟨(R u18 Z1297 18),(R (R Z3094 u59 59) u64 64),(R (R Z4129 u109 109) u120 120),(R u18 Z1297 18)⟩⟩,⟨⟨(R u7 Z317 7),(R u98 Z1829 98),Z3789,(R u7 Z317 7)⟩,⟨Z706,(R (R Z2222 u111 111) u123 123),(R Z3949 u103 103),Z706⟩,⟨(R u82 Z998 82),(R (R Z2538 u114 114) u115 115),Z4048,(R u82 Z998 82)⟩,⟨Z1394,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4164 u120 120),Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1936 98),Z3849,(R u65 Z449 65)⟩,⟨Z785,Z2258,(R (R Z3969 u79 79) u103 103),Z785⟩,⟨(R u82 Z1103 82),(R u119 (R u117 Z2739 117) 119),(R Z4073 u115 115),(R u82 Z1103 82)⟩,⟨Z1433,Z3467,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3617,(R u65 Z129 65)⟩,⟨Z541,Z2064,(R Z3908 u109 109),Z541⟩,⟨Z822,Z2332,(R Z4006 u115 115),Z822⟩,⟨Z1260,(R (R Z2964 u123 123) u125 125),(R (R Z4110 u103 103) u120 120),Z1260⟩⟩,⟨⟨Z275,(R u98 Z1736 98),Z3758,Z275⟩,⟨Z613,(R u98 Z2160 98),Z3931,Z613⟩,⟨(R u82 Z907 82),(R (R Z2458 u47 47) u64 64),(R (R Z4030 u87 87) u120 120),(R u82 Z907 82)⟩,⟨(R u82 Z1328 82),(R (R Z3119 u123 123) u128 128),Z4133,(R u82 Z1328 82)⟩⟩,⟨⟨Z353,(R u98 Z1839 98),Z3813,Z353⟩,⟨(R Z721 u94 94),Z2230,(R Z3955 u115 115),(R Z721 u94 94)⟩,⟨(R u82 Z1008 82),(R (R Z2615 u55 55) u59 59),(R Z4053 u103 103),(R u82 Z1008 82)⟩,⟨Z1403,Z3321,Z1403,Z1403⟩⟩,⟨⟨Z459,(R u98 Z1944 98),Z3861,Z459⟩,⟨Z789,Z2265,(R (R Z3975 u79 79) u115 115),Z789⟩,⟨(R u82 Z1121 82),(R u117 Z2787 117),Z4078,(R u82 Z1121 82)⟩,⟨Z1439,Z3496,Z1439,Z1439⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576098 ok2576098)
