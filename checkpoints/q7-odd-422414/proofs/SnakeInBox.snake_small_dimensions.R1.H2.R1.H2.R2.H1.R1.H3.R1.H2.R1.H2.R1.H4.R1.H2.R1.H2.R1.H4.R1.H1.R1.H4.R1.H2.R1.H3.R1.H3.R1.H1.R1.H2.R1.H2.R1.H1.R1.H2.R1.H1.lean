import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 14630469699) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3178761)) (node (lf 47830836387863) (lf 33539064487963) (lf 9298154428528259072156) (lf 3195211)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 1117020815994978472) (lf 9664053264)) (node (lf 12282306727) (lf 123709085524113) (lf 139104933028083) (lf 138549069316126))) (node (node (node (lf 1006739467) (lf 14630559834) (lf 1006739467) (lf 1006739467)) (lf 7852171285) (lf 12765561280206010400794) (lf 3440927)) (node (lf 963870386419859607) (lf 68723570860061) (lf 1585320401054597152) (lf 3539291)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 68727060930637) (lf 85772107743256)) (node (lf 12416524425) (lf 1744981) (lf 1693419987324829752) (lf 14362001454))) (node (node (node (lf 1187983) (lf 15436914790) (lf 1187983) (lf 1187983)) (lf 101717107957911) (lf 1810525) (lf 3309875)) (node (lf 1269787) (lf 851282596235411612) (lf 133056343867619) (lf 3244397)) (node (lf 53330676293657) (lf 14027432139) (lf 7584194665) (lf 86871887822876)) (node (lf 12685025453) (lf 16443482325) (lf 1711436585663037532) (lf 123157516910646))) (node (node (node (lf 7674638256168252850312) (lf 133056611369066) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524816023605) (lf 123709890977949) (lf 3440961)) (node (lf 120409073885339) (lf 1876173) (lf 128108608643271) (lf 3424633)) (node (lf 319523) (lf 122059750981774) (lf 134706483716275) (lf 136349911810076)) (node (lf 35737416622125) (lf 1777753) (lf 17249018081) (lf 12483166266)))) (node (node (node (node (lf 1237135) (lf 16643981379) (lf 1237135) (lf 1237135)) (lf 133603213631667) (lf 123709622493337) (lf 3457297)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 15101321375) (lf 3211601)) (node (lf 1302559) (lf 5436416009) (lf 7181459531) (lf 9664225296)) (node (lf 1384489) (lf 63228026216531) (lf 139104664576181) (lf 524323))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 16443154611) (lf 122610379350227) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 68723839311917) (lf 141302345441441) (lf 3440993)) (node (lf 53328528793625) (lf 15772262603) (lf 139104127639725) (lf 102264782405656)) (node (lf 32438747488267) (lf 5704933397) (lf 141303956185305) (lf 1876014))) (node (node (node (lf 44533509398543) (lf 16241279077) (lf 44533509398543) (lf 44533509398543)) (lf 828762948696850582) (lf 53332555816989) (lf 3424567)) (node (lf 50029859676187) (lf 1441187618913452064) (lf 893029) (lf 3457393)) (node (lf 123705863954589) (lf 14832771277) (lf 7584161841) (lf 102265050841116)) (node (lf 15906349229) (lf 1540279456911474758) (lf 141304224719085) (lf 128655075131446))) (node (node (node (lf 3422740499) (lf 16643981424) (lf 3422740499) (lf 3422740499)) (lf 66524279021593) (lf 121510733389981) (lf 3547567)) (node (lf 1286173) (lf 1468229558448218178) (lf 1044962122311188646) (lf 3187075)) (node (lf 827437) (lf 62128917192781) (lf 134156727894194) (lf 100066161770526)) (node (lf 62125695688721) (lf 66526963769431) (lf 3195139) (lf 14362001472)))) (node (node (node (node (lf 1630359) (lf 14362124374) (lf 1630359) (lf 1630359)) (lf 1482805) (lf 136904298930329) (lf 3424537)) (node (lf 118208171548823) (lf 103366643826842) (lf 1827031) (lf 3408215)) (node (lf 122606352326811) (lf 14564270279) (lf 129207851638955) (lf 9664503824)) (node (lf 3288670217) (lf 120410953392339) (lf 9150688575524852891828) (lf 15435874339))) (node (node (node (lf 112161729937549) (lf 15369764960) (lf 112161729937549) (lf 112161729937549)) (lf 12685058197) (lf 122610245066955) (lf 3309861)) (node (lf 119307817394313) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3162467)) (node (lf 18143888220177) (lf 1679437) (lf 1135037413527748780) (lf 123155503644696)) (node (lf 1417261) (lf 7852433429) (lf 1153058410180968664) (lf 16241279022))) (node (node (node (lf 82209907429036952849055752) (lf 16912449637) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737953558581) (lf 68725987057749) (lf 3391803)) (node (lf 32437673615371) (lf 614467) (lf 1941733) (lf 3424627)) (node (lf 88521223381137) (lf 15906480269) (lf 13577312604388730732592) (lf 119857237147676)) (node (lf 3288719403) (lf 122610110882003) (lf 1153060609204256956) (lf 138550679928886))) (node (node (node (lf 10182981059645553156114) (lf 138555109113976) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136901614297257) (lf 139103322218701) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 127008023060679) (lf 66528037642343) (lf 3416479)) (node (lf 1876137) (lf 62128917192721) (lf 68727597867123) (lf 119857371365406)) (node (lf 62126769446929) (lf 66526963769429) (lf 3293443) (lf 1876032)))) (node (node (node (node (lf 10268844169) (lf 133055269191766) (lf 10268844169) (lf 10268844169)) (lf 4094107701) (lf 9150593986187708924056) (lf 3326235)) (node (lf 12282224791) (lf 35738222026805) (lf 53332555800657) (lf 3359067)) (node (lf 999886538786652302) (lf 14027399305) (lf 1062978719843958954) (lf 9664593936)) (node (lf 89464347826477860678582280) (lf 119861130461395) (lf 66528306077785) (lf 12214255662))) (node (node (node (lf 25840603766799) (lf 133055940280416) (lf 25840603766799) (lf 25840603766799)) (lf 1396146674501828646) (lf 999920078253867162) (lf 3457327)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 1859683) (lf 3178857)) (node (lf 53328528777233) (lf 7315529805) (lf 876647) (lf 10201464856)) (node (lf 7315365933) (lf 14295916693) (lf 1153058409375531192) (lf 12214337590))) (node (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 66524816023607) (lf 68725718491165) (lf 3309885)) (node (lf 50031738707979) (lf 11953940565911115726914) (lf 7047274567) (lf 3309941)) (node (lf 725166411895472272) (lf 14966939847) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 3154468903) (lf 999917878962176198) (lf 2105567) (lf 123157785346106))) (node (node (lf 116560313417877) (lf 833265998702641304) (lf 139103053652125) (lf 3211591)) (node (lf 121506572230797) (lf 15503909063) (lf 136904835915977) (lf 83572547584016)) (node (lf 125356406571176) (lf 15101206729) (lf 68727597867061) (lf 128653464518686)) (node (lf 63225878470707) (lf 136903762043093) (lf 3482023) (lf 16241279040))))) (node (node (node (node (node (lf 1237129) (lf 15033172035) (lf 1237129) (lf 1237129)) (lf 102816619602099) (lf 119311441666201) (lf 3293449)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 15101321435) (lf 3244363)) (node (lf 8117414157133615939724) (lf 4899528713) (lf 1925227) (lf 100065222246416)) (node (lf 127005875314855) (lf 1008921229187940496) (lf 136905641320661) (lf 376867))) (node (node (node (lf 1812045835) (lf 126458467762266) (lf 1812045835) (lf 1812045835)) (lf 12416622771) (lf 1558296054712647706) (lf 3473695)) (node (lf 1253401) (lf 35738221977629) (lf 123710025179297) (lf 3318163)) (node (lf 53328528793629) (lf 1663051) (lf 68727060930605) (lf 86871619387416)) (node (lf 15637881001) (lf 5973385299) (lf 141303956283577) (lf 14630469678))) (node (node (node (lf 10671497359) (lf 15704342629) (lf 10671497359) (lf 10671497359)) (lf 100617327796375) (lf 53332555817045) (lf 3326259)) (node (lf 17044376608787) (lf 1135011022027194524) (lf 133056612303075) (lf 3309933)) (node (lf 53330676293649) (lf 14832738507) (lf 7584194641) (lf 10469269532)) (node (lf 11879686285) (lf 16443416725) (lf 1711436585663037500) (lf 12214640694))) (node (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 35737953443865) (lf 139103053766869) (lf 3473729)) (node (lf 120409073901723) (lf 1876181) (lf 128108608413863) (lf 3449251)) (node (lf 417827) (lf 122059750949006) (lf 134706483585203) (lf 138548935098396)) (node (lf 35737416622121) (lf 53332287348821) (lf 141304157634784) (lf 133053390143546)))) (node (node (node (node (lf 1368207) (lf 16912449603) (lf 1368207) (lf 1368207)) (lf 102266796671155) (lf 136903762026649) (lf 3178773)) (node (lf 47832447049751) (lf 103916399648939) (lf 14967070935) (lf 3293521)) (node (lf 1288047087694594070) (lf 5973286921) (lf 13355929156955920744490) (lf 117657408552976)) (node (lf 3288670247) (lf 50033618214931) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 12685090997) (lf 122610379350171) (lf 3195173)) (node (lf 119307817394327) (lf 68723839311901) (lf 141302345375905) (lf 3490145)) (node (lf 35736342749201) (lf 129207314784459) (lf 130307900154029) (lf 10201071640)) (node (lf 129205167038635) (lf 7852466261) (lf 141303956185273) (lf 15435874350))) (node (node (node (lf 82208726765350394861289480) (lf 16242221170) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 101167352037526) (lf 68725718605909) (lf 3506487)) (node (lf 50029725442059) (lf 1441187618913386528) (lf 958565) (lf 3482023)) (node (lf 88521357598865) (lf 15906513101) (lf 7583965233) (lf 10469507100)) (node (lf 15906218125) (lf 1540279456911474710) (lf 141304224719037) (lf 12214730806))) (node (node (node (lf 3422773267) (lf 16912449648) (lf 3422773267) (lf 3422773267)) (lf 101717107974297) (lf 139103053766813) (lf 3178821)) (node (lf 51131384569883) (lf 14430052551) (lf 127558852591782) (lf 3219847)) (node (lf 10773348927599370633250) (lf 53331750395921) (lf 134156727763122) (lf 102265185058846)) (node (lf 35737416605713) (lf 53332287348761) (lf 3227907) (lf 14630469696)))) (node (node (node (node (lf 1630375) (lf 15369683030) (lf 1630375) (lf 1630375)) (lf 3825639475) (lf 136903761928345) (lf 3490073)) (node (lf 12282175639) (lf 103366643761306) (lf 14967038111) (lf 3424599)) (node (lf 999887088878043286) (lf 15638012103) (lf 129758144512202) (lf 15369109520)) (node (lf 7046832169) (lf 133605092925651) (lf 9298262528114529304756) (lf 917539))) (node (node (node (lf 112161730035853) (lf 126458870415456) (lf 112161730035853) (lf 112161730035853)) (lf 16443220149) (lf 122610245066907) (lf 3326245)) (node (lf 119309428072601) (lf 103916399665309) (lf 9445746397716005126304) (lf 3228003)) (node (lf 35736342732825) (lf 5436448843) (lf 925803) (lf 15369175064)) (node (lf 4094042157) (lf 14564368595) (lf 1153058410180968632) (lf 16643981358))) (node (node (node (lf 114908697059469) (lf 16913309820) (lf 114908697059469) (lf 114908697059469)) (lf 66524279136309) (lf 68725987057741) (lf 3506491)) (node (lf 50029859659787) (lf 680003) (lf 2007269) (lf 3506547)) (node (lf 123705863938201) (lf 14027415751) (lf 1990771) (lf 123155772080156)) (node (lf 26941189316623) (lf 119311441748119) (lf 1153060609204125884) (lf 12482773050))) (node (node (lf 99516339658901) (lf 136901614297241) (lf 123709890863261) (lf 3293509)) (node (lf 88521223397525) (lf 15503909063) (lf 66528037642313) (lf 3506557)) (node (lf 1482925) (lf 12396716465226405969936) (lf 66528306159701) (lf 123155906297886)) (node (lf 11879678096) (lf 66526963769417) (lf 3326211) (lf 15435874368)))) (node (node (node (node (lf 11342651529) (lf 136353804124246) (lf 11342651529) (lf 11342651529)) (lf 7852204085) (lf 1794139) (lf 3391773)) (node (lf 14429708439) (lf 35738222026797) (lf 1585320401323098192) (lf 3391835)) (node (lf 1318945) (lf 15638143177) (lf 129207784521898) (lf 133050571571216)) (node (lf 12416524455) (lf 133055269994707) (lf 1693419988130267224) (lf 12482723886))) (node (node (node (lf 25840603750411) (lf 136354475212896) (lf 25840603750411) (lf 25840603750411)) (lf 1396146674501828630) (lf 999920078253801626) (lf 3522863)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 53330676293661) (lf 7315628109) (lf 876591) (lf 133051108442136)) (node (lf 12684992683) (lf 14832836821) (lf 2072701) (lf 12214362166))) (node (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524279136297) (lf 123709890978005) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 6913024071) (lf 3342709)) (node (lf 1008894837821505688) (lf 122059750981830) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 3154468879) (lf 999917878962176150) (lf 2097374) (lf 12483076154))) (node (node (lf 1237015) (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3293511)) (node (lf 121508719763613) (lf 1646665) (lf 136904835915945) (lf 85771570872336)) (node (lf 1368103) (lf 14027399313) (lf 112434528969722038816768052) (lf 10604118046)) (node (lf 63225610002451) (lf 119311441764505) (lf 3514795) (lf 16643981376))))) (node (node (node (node (node (lf 1368201) (lf 15435874371) (lf 1368201) (lf 1368201)) (lf 133602945179827) (lf 136903762043033) (lf 3244303)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 15101321431) (lf 3342667)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 7315742819) (lf 102264245534736)) (node (lf 15503532199) (lf 1728595) (lf 136905641320629) (lf 12214255651))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 1558296054712582170) (lf 3490079)) (node (lf 48932092911641) (lf 68723839311925) (lf 141302345474209) (lf 3375457)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 110016382146554406048989228) (lf 10200924184)) (node (lf 1400875) (lf 6241820755) (lf 136905641238745) (lf 15033172014))) (node (node (node (lf 1302671) (lf 917605) (lf 1302671) (lf 1302671)) (lf 101167352135846) (lf 53332555817037) (lf 3359031)) (node (lf 17044376608779) (lf 35738222010417) (lf 827491) (lf 3211631)) (node (lf 88521357631641) (lf 15906480331) (lf 7584194609) (lf 10469359644)) (node (lf 15906250925) (lf 1761367) (lf 1711436585662906428) (lf 15369420854))) (node (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 121510733455517) (lf 3506497)) (node (lf 119857371906203) (lf 125358554317000) (lf 127558852821190) (lf 3506553)) (node (lf 811043) (lf 122059348295822) (lf 133605898215603) (lf 10603487262)) (node (lf 35737416622097) (lf 66526426882133) (lf 3162371) (lf 136351925076026)))) (node (node (node (node (lf 1630351) (lf 119861129461846) (lf 1630351) (lf 1630351)) (lf 133053122248883) (lf 136904298930377) (lf 3277077)) (node (lf 10671562903) (lf 102816351084699) (lf 1827035) (lf 3342675)) (node (lf 1288047087694594062) (lf 7047028745) (lf 130307900334283) (lf 119856431841296)) (node (lf 3825541159) (lf 63227757748243) (lf 139104933028021) (lf 14630469667))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 12416622741) (lf 121510733439179) (lf 3227941)) (node (lf 101715631349909) (lf 68723570810909) (lf 9445746397716005191888) (lf 3514795)) (node (lf 53328528793617) (lf 15772377291) (lf 139104127393965) (lf 117657945423896)) (node (lf 12483657899) (lf 7852499029) (lf 141303956054201) (lf 15704342574))) (node (node (node (lf 82209907429036952849072140) (lf 16643981413) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100617260679318) (lf 68725718605901) (lf 3522871)) (node (lf 50031738724379) (lf 1441187618644951072) (lf 1876195) (lf 3359091)) (node (lf 123705863954585) (lf 14027432077) (lf 62129722695729) (lf 10469531676)) (node (lf 8707709976289488486540) (lf 1540279456911376406) (lf 139104664527037) (lf 133053121708086))) (node (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 136901614297269) (lf 139103322218709) (lf 3195205)) (node (lf 33537319477261) (lf 15503794375) (lf 127008761233574) (lf 3375485)) (node (lf 1417385) (lf 62128917192777) (lf 133605831098546) (lf 10603724830)) (node (lf 35737416572945) (lf 66526426882121) (lf 3260675) (lf 15033172032)))) (node (node (node (node (lf 891803995751956616) (lf 128657222615126) (lf 891803995751956616) (lf 891803995751956616)) (lf 4094074931) (lf 9150593986187843240136) (lf 3522841)) (node (lf 14429659287) (lf 102816283967642) (lf 1826975) (lf 3490135)) (node (lf 999887088878043278) (lf 14564335817) (lf 129758144512170) (lf 126453501706256)) (node (lf 3825541129) (lf 133605361361107) (lf 9298276040562678857908) (lf 16643981347))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3309863)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 9445746397715736690848) (lf 3309923)) (node (lf 53328528777241) (lf 7315497035) (lf 925799) (lf 126454038577176)) (node (lf 7315267629) (lf 14832804051) (lf 1153058410180837560) (lf 16912449582))) (node (node (node (lf 114909770817679) (lf 128658296356966) (lf 114909770817679) (lf 114909770817679)) (lf 35737953558569) (lf 68725987057693) (lf 3522875)) (node (lf 50031738740763) (lf 811075) (lf 1892455) (lf 3539315)) (node (lf 123705863938193) (lf 14966989003) (lf 64329148424243) (lf 10469810204)) (node (lf 3288719399) (lf 119311441649815) (lf 1153060608667254972) (lf 117660227125306))) (node (node (lf 117108525703317) (lf 136901614280857) (lf 139103322218653) (lf 3342661)) (node (lf 103914654638235) (lf 1761479) (lf 66528037642281) (lf 3539325)) (node (lf 1876141) (lf 15101206733) (lf 68727329415253) (lf 15369224222)) (node (lf 11879645328) (lf 66526963769369) (lf 3350935) (lf 15704342592)))) (node (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 4094074901) (lf 51133398278171) (lf 3359007)) (node (lf 118209782210711) (lf 35738222026781) (lf 1585320401323098144) (lf 3440987)) (node (lf 18144022470681) (lf 14564270217) (lf 1941613) (lf 136349106503696)) (node (lf 11342766217) (lf 133055538430163) (lf 1693419988130267192) (lf 524334))) (node (node (node (lf 1215997189231337482) (lf 138553498501216) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3162419)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 133606435250403) (lf 3309929)) (node (lf 35736342700049) (lf 6241755149) (lf 843823) (lf 136349643374616)) (node (lf 11611234445) (lf 16443449557) (lf 68727329366077) (lf 117659958689846))) (node (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279136281) (lf 123709890977997) (lf 3375425)) (node (lf 102815008792731) (lf 1745097) (lf 6913024039) (lf 3252619)) (node (lf 1008894837821505680) (lf 999913480043151502) (lf 1666395090623021106) (lf 10469900316)) (node (lf 3154436111) (lf 999917878962077846) (lf 17249050873) (lf 126456320278586))) (node (node (lf 17044108140563) (lf 1531963) (lf 9298167940976811344028) (lf 3342663)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 136904835670185) (lf 86871082516496)) (node (lf 56628540203047) (lf 15101206673) (lf 112434676543674628493180980) (lf 133051511095326)) (node (lf 92484965266054652776169490) (lf 123709622509769) (lf 3547567) (lf 16912449600))))) (node (node (node (node (node (lf 1630345) (lf 917571) (lf 1630345) (lf 1630345)) (lf 133603213615283) (lf 136904298930389) (lf 3375377)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 1843423) (lf 3375437)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 7315742795) (lf 9664200720)) (node (lf 15503646887) (lf 50033618231379) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 14630649946) (lf 5033287691) (lf 5033287691)) (lf 12148170901) (lf 1558295504352788506) (lf 3522847)) (node (lf 84628054252200188107210772) (lf 35738221912093) (lf 141302345441489) (lf 3408225)) (node (lf 35736342749209) (lf 14698520779) (lf 139104127639757) (lf 100065759117336)) (node (lf 32438747504683) (lf 7852433491) (lf 136905641238713) (lf 827438))) (node (node (node (lf 1187857) (lf 1876080) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 68725987057755) (lf 3408183)) (node (lf 32437673631771) (lf 1441187618913452080) (lf 860261) (lf 3285391)) (node (lf 88521357631633) (lf 13758980237) (lf 7584161873) (lf 100066027552796)) (node (lf 12684992653) (lf 48934106587159) (lf 1711436585126035516) (lf 126456051843126))) (node (node (node (lf 1812127763) (lf 16241279088) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 139103053766861) (lf 3522881)) (node (lf 119859250954395) (lf 1630279) (lf 127558852821158) (lf 3539321)) (node (lf 434221) (lf 1712209) (lf 134156727894226) (lf 10603577374)) (node (lf 62126769446959) (lf 53332287348809) (lf 3187075) (lf 548928)))) (node (node (node (node (lf 1368215) (lf 123159664394326) (lf 1368215) (lf 1368215)) (lf 133053390684339) (lf 123709622395033) (lf 3375385)) (node (lf 100615985504407) (lf 103366643826858) (lf 14967070879) (lf 3359063)) (node (lf 1288047087694561294) (lf 14027399367) (lf 130307900334251) (lf 123154966773776)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 136905641074869) (lf 15033172003))) (node (node (node (lf 112710479126669) (lf 15033213024) (lf 112710479126669) (lf 112710479126669)) (lf 16443187381) (lf 121510733439131) (lf 3260709)) (node (lf 119307817394325) (lf 68723570745373) (lf 8302034753247350751392) (lf 3539297)) (node (lf 53330676293663) (lf 128657491853515) (lf 1067481769849749676) (lf 119856968712216)) (node (lf 15704883371) (lf 6241820693) (lf 136904835801273) (lf 917550))) (node (node (node (lf 82209907429036952849072136) (lf 16644874360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515577) (lf 68725718605853) (lf 3359035)) (node (lf 50029859659795) (lf 581699) (lf 1908965) (lf 3391859)) (node (lf 123705863954577) (lf 15906611405) (lf 62129454063665) (lf 117658213859356)) (node (lf 26941189349415) (lf 1540278906820018198) (lf 1153060609204256988) (lf 136351656640566))) (node (node (node (lf 10182981059645284720658) (lf 138554706460786) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107875993) (lf 123709890928797) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 1646791) (lf 1908841) (lf 3391869)) (node (lf 1482921) (lf 53331750363153) (lf 2007157) (lf 117658348077086)) (node (lf 62126769446953) (lf 66526426882073) (lf 3285391) (lf 827456)))) (node (node (node (node (lf 1188989886728962057) (lf 14362214486) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 7852171315) (lf 8265118743802991411352) (lf 3244315)) (node (lf 118209782161559) (lf 1548349) (lf 1843297) (lf 3539287)) (node (lf 999887088878010510) (lf 15638077641) (lf 129758144315562) (lf 128652524994576)) (node (lf 7046897705) (lf 133605361377491) (lf 2039929) (lf 16912449571))) (node (node (node (lf 17043571204107) (lf 15033303136) (lf 17043571204107) (lf 17043571204107)) (lf 1499191) (lf 999920078253867210) (lf 3408169)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 9445746396616225063072) (lf 3342691)) (node (lf 35736342732817) (lf 6241787981) (lf 925743) (lf 128653061865496)) (node (lf 4094009357) (lf 16443416787) (lf 1121530463204868280) (lf 102266795671606))) (node (node (node (lf 114910844559501) (lf 15435956326) (lf 114910844559501) (lf 114910844559501)) (lf 35737953558553) (lf 68725718556701) (lf 3277117)) (node (lf 50031738707987) (lf 630857) (lf 7047274595) (lf 3277173)) (node (lf 123705863905425) (lf 14027415695) (lf 1666395641519816786) (lf 15369207836)) (node (lf 3288719375) (lf 118211661586583) (lf 1139544861982818492) (lf 119859250413626))) (node (node (lf 116560313385109) (lf 136901614182553) (lf 139103053717661) (lf 3162439)) (node (lf 121506840682651) (lf 1892551) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 1876149) (lf 14027432081) (lf 68727597867093) (lf 126454441230366)) (node (lf 1466419) (lf 123709622509781) (lf 3449251) (lf 917568)))) (node (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 7852236853) (lf 1558296054712647754) (lf 3408159)) (node (lf 14429905047) (lf 68723839311931) (lf 1585320401323032608) (lf 3490139)) (node (lf 18144022470673) (lf 15638012041) (lf 68727060930667) (lf 138548129792016)) (node (lf 15637749927) (lf 133055538446547) (lf 1693419988130136120) (lf 548910))) (node (node (node (lf 10671497359) (lf 15435874405) (lf 10671497359) (lf 10671497359)) (lf 1396146124410372118) (lf 999919527894007962) (lf 3277107)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 128658297356515) (lf 3359083)) (node (lf 53328528744465) (lf 100344827939109294114947084) (lf 1648379043383132206) (lf 138548666662936)) (node (lf 15906218155) (lf 14564368533) (lf 68727329235005) (lf 119858981978166))) (node (node (node (lf 7674638247921714299016) (lf 15704391786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953542169) (lf 139103322218715) (lf 3408193)) (node (lf 120407194837147) (lf 1745101) (lf 6912794663) (lf 3375481)) (node (lf 1008894837821472912) (lf 114362766901390) (lf 134706483716307) (lf 133051376877596)) (node (lf 11142049619144025096206) (lf 999917328870719638) (lf 17249050849) (lf 128655343566906))) (node (node (lf 30238650343447) (lf 33539064487979) (lf 9298167940976811278492) (lf 3162443)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 1049465172316979368) (lf 9663963152)) (node (lf 10847144907794660253730) (lf 123709085556881) (lf 112434676557187076642734132) (lf 136350046027806)) (node (lf 92487031301390908245950482) (lf 123709622509721) (lf 3383707) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e72439c39707b1 0x1c1a0f4c1e903e2 0x7a60f4870103ce 0xb9243ac5370f55) (w 0xd8c1948877862a 0xd8243cc5d906ca 0xf7243dc365061e 0xb94175887d812a)) (q (w 0x215a43fc5d90652 0x14f43d7487590ea 0x187243ac8750a6a 0x220632e861d8dee) (w 0x1bdc32e48838216 0x20dc1fa8738910b 0x354085488790d2 0x1dfc3f2812f1113))) (q (q (w 0xddc1b0488b9056 0x199e2fe8666911b 0x17ec332488f859a 0xa42448c625059a) (w 0x1b8c37048938182 0x106244bc661112b 0x157c1ec8899862a 0x17742ec851306b6)) (q (w 0x226e2c385c90bbe 0xf7244ec4bd09c9 0x22861b1889f8012 0x228e2ec83170636) (w 0xf7a452c5351065 0xb92453c5d9012a 0xca443f88a98806 0x134c453855f0a26)))) (q (q (q (w 0x1b7a43fc5870b92 0x1b8c35448a78c3a 0x1284370c6e11157 0x4bc25048ad8b3e) (w 0x22bc29a8776915f 0x13c42cd48b18d52 0x228c272887489e3 0x134c2c3832905ca)) (q (w 0x21e243fc87f1136 0x21e61ec83df0012 0x43c44dc61d0d49 0x1bdc36f48a3915e) (w 0x21fc2af88789167 0x21e62c384d30bb2 0x13c6458889509e1 0x193a43fc6f70d49))) (q (q (w 0x1a8c318464f8dee 0x22c616c816b0ce6 0x22d62cf88970599 0x21e2452c8a5106d) (w 0x2c1b1487985ea 0x13b42728317116f 0x14dc3d048b985da 0x21e643c88bb902e)) (q (w 0x191245cc5d91171 0xcb421b48b39166 0x22fe0cf8500917b 0x13b4272835b062e) (w 0x23062ee85d905e6 0x2304461c53510a9 0x21e442f84d3102a 0x23161a088769183))))) (q (q (q (q (w 0xf7c00488c786c6 0x230a464c5d907b2 0x161c26988c905e6 0x230443c881510be) (w 0xdc427888549187 0xf7438b84ed07c2 0x2402080450016 0xcbc2ec834106c6)) (q (w 0x2304461839705ea 0x1774431885f0ade 0x21e440a85df106a 0x1de40a188a289e3) (w 0x10641bb80910e2e 0xd41b3831505ca 0x1ec464836506b6 0xbcc1ec83df07c2))) (q (q (w 0x205427884bf0abe 0x134c2ec8879106a 0x2462c385df0bba 0xb92278c5370f59) (w 0x217a2afc37706f6 0x4408b44f189e2 0x21e6370859e902b 0x228e0a182591159)) (q (w 0x1c623e3c7150f8e 0x1f1c29a87cb1146 0x14d442d47c787d2 0x93445287c710d2) (w 0xd842b0836706ee 0x3417283290a26 0xbdc17780130022 0x17742b784d30bb2)))) (q (q (q (w 0x17262e485870bbe 0x1402313c5fd0c4d 0x1394276819f1172 0x134c2e48875097a) (w 0x24604884f10bba 0x1d72278c1e70599 0x1f1e41385c98892 0x228e43485370f65)) (q (w 0x22b6166854b0941 0x22e631c86cb0c45 0x2222460c2e706c9 0xa743ae48c38116) (w 0x1f7429a87e09193 0x233603d82469197 0x233e3fb85350fe5 0x23463fb85370f39))) (q (q (w 0x14e442b40918122 0x35408648d38a66 0xd9246bc12f11ab 0x60c3e548c7918e) (w 0x68c122485790ae 0x1c3a46cc18309d6 0xd8a46dc12f0256 0x45a46ec5d906fa)) (q (w 0x18f246fc5d9029e 0x96411c463d8dd2 0x238e14f82c691c3 0xf72472c22f0b29) (w 0x224a473c30f062a 0x88c1054893852e 0x6ec0df85d091d3 0x23b6327865c91d7)))))) (q (q (q (q (q (w 0x15aa462c3b31189 0x220408748ef8b02 0x1bc435348f18596 0xaec14848f38dde) (w 0x23de2ff86ec91eb 0x1aaa47cc26f0169 0x23ee33286ab8d5a 0x8f42fbc5f70c91)) (q (w 0x23f644d849e8c93 0x23fe37786f10cbd 0x1bdc34c49018596 0x194a482c6a51207) (w 0x1bc432849078bf6 0x241e483869e8ca3 0xb92484c9030dd9 0x11c4236890b86f2))) (q (q (w 0x24362ef84b1096a 0x242a487c2f306b5 0xdd4259490b88ba 0x103c20482e508e2) (w 0x24462ef8487121a 0x244e238846d05c9 0x245623383270875 0xb2a454c3fb1151)) (q (w 0x17e431c491791f6 0x24661ba82e48c73 0x167a48dc6f70c89 0x246c32e491d912e) (w 0x192a490c23d123f 0x248e312823d0bf6 0x249626884d30b9d 0x1884493c6e30d25)))) (q (q (q (w 0x1a3a495c3cd1253 0x24be36f892d8dee 0x18ea498c5f70c41 0x119c172463b8bfa) (w 0x1ef41f487ce9267 0x24b435249358f82 0x1bbe37886ee926f 0x1a3a2fdc5fb0c49)) (q (w 0x96441d468f910a 0x18fa442c7c10fda 0x17be31782010bde 0xb62409c81302f1) (w 0x134c2e849398cd6 0x214c0bc493b89a2 0x5ac2fa8632927b 0x18ce2c085b48beb))) (q (q (w 0x145249fc5810ad1 0x121c2ed4941897a 0x2516378869a9287 0xe2421149478d22) (w 0x1dec29987789293 0xa7c14e87629297 0x1f7414e8758929b 0x1d7c14e87e28fbb)) (q (w 0x1d1415587b48fc7 0x2546448810e929f 0x207a113c22700f1 0x159a4a9c7530192) (w 0x217a4aac4cd09a6 0x16ca4abc5390a6a 0xe0a4acc4cf09a6 0x17e4364495b8682))))) (q (q (q (q (w 0x217c29d87ae8bf3 0x14dc29987ac8d93 0xfa43d9495d8d92 0x14ec41a495f8f42) (w 0x113c40f49618f4a 0x14c24b1c753107a 0xe0a4b2c4d10696 0x1afa4b3c2dd05be)) (q (w 0xbdc1b146bf8dee 0x25ae0f282cc92d3 0xcba368c6e30da1 0x1bdc366496d8682) (w 0xb224b8c65d12df 0x191a47fc5c511fe 0x1b324b9c6cf0de2 0xd9c1b146cd91ee))) (q (q (w 0x88c115829091ef 0x25de37485e492eb 0x25e60b580010c52 0x167a2b9c5730b3d) (w 0xa5c148497b87ea 0x1b3e37886ce92fb 0x17962f385e50001 0x179e2ff86450475)) (q (w 0x156a4bfc01106c5 0x22cc2d049818ae2 0x96439e48b3847a 0x23b4143498384ae) (w 0x1e6412c879c91db 0x261e0fc8288930b 0x17122fec5fd0ca9 0x9744bd46558ae2)))) (q (q (q (w 0x130626684c092f7 0x17024c4c045022d 0xcb41b2498b88aa 0x263e12c82cc931b) (w 0x174a4c8c56f0b9d 0x24ca4c9c56f052e 0x24ce21b846388c6 0x2656164891f0475)) (q (w 0x265e220856f0ba5 0x242a33fc6e90cfd 0x13bc2d0490b88b6 0x13a627784e89333) (w 0x1ebc4cdc1e50e31 0x26724cfc1e7133b 0x12ac1b1499d83d2 0x268e12e87fa9343))) (q (q (w 0x2696022800f0231 0xb924d3c2f306c9 0x4c1ef49a988ba 0xeec17249ab801e) (w 0x176c2558116935b 0x231646283dc935f 0xff61fb83fd05c9 0xb924d8c2f507bd)) (q (w 0x5b413d440d881a 0x16e411785929367 0x116c4d449b58b62 0x26de1f7859e9353) (w 0x5b40f949b98ae2 0x68c27f41f383ea 0x24620fac5b10b6a 0x1bb42e3491986f2))))))) (q (q (q (q (q (q (w 0x25dc33545ff8bfe 0x9324bbc2d90002 0xc5425849bb8412 0x95c39249bd8966) (w 0x133425f49bf8f32 0x245e48b849c897f 0x11f623e82df08fd 0x21f223fc3710941)) (q (w 0xf042b3487d9152 0x270e1ca84391383 0x174a4e2c32d06b5 0x68c2da445f88be) (w 0xe438149c78b62 0x17bc0b549c98f32 0x272e49483ca8bdf 0x12724e6c5d9134d))) (q (q (w 0x274608589cf9136 0x15b24e9c0810215 0x1bc430f49d58412 0xc5c18784ea93af) (w 0x276625e8566861f 0x276e11d8931021d 0x173c11581c902f1 0xb224eec5b5138e)) (q (w 0x158c2c849df8556 0x247416445638452 0x107c2ff8698923b 0xf3449b84a08bff) (w 0x275e4eb869a93c3 0x278e1c5838712ed 0x1a6c2ab8509084d 0x187c35686f10da6)))) (q (q (q (w 0x102417249e58c4a 0x101c20649e7881e 0x103644d84a0880f 0xfac49549e9821a) (w 0xf7a4f5c9d30102 0x10924f6c49105e6 0x241424e49ef888e 0xbdc1ad49f18846)) (q (w 0x144c28d81bf12ca 0x21a42b885570972 0x20dc2ef85e110d6 0x257429b88750646) (w 0x1bc4369869b084e 0x1764312861f0d5a 0x1ab436949f38182 0x109c25d869f0aae))) (q (q (w 0xd8435183230d6a 0x41be85710be2 0x211438c886b10d2 0x177c2f08793100e) (w 0x14ec29e88370bb2 0x21c06083890a6e 0x42c01a80390076 0xe244f980c1021a)) (q (w 0xd6c006836093e7 0x146c0df896513eb 0x109c25c83230a26 0x1eb4369869b0aae) (w 0x187c4f286ad0de2 0x189606085d90c4a 0x93c16685490b39 0x1b4c2ad81f7048e))))) (q (q (q (q (w 0x1bdc356865d0dbe 0x2da4b2c6990d3e 0x129c2558075000e 0xd841b287451232) (w 0x109c2118323089e 0x1ec045879912ca 0x274c08580350e4a 0x1ecc2b88625021a)) (q (w 0x177c2f087af0f6a 0x17644f987a90f4a 0x1a12253c0c10712 0x419285f30cb6) (w 0x1a1629385128c4b 0x1764021814b022d 0x2796104856892cb 0x170c152821b0591))) (q (q (w 0x160c28049f3854a 0x27e6097879c93ef 0x1c044fdc1430f39 0x27fe148879a93fb) (w 0x8ea500c1f70475 0x280e08589319262 0x1a4e34988ab0939 0x43a455c4df047d)) (q (w 0x42a502c3cb1252 0x24ac085440d881a 0x1032503c08b1257 0x4a43924a098102) (w 0x283624687a29417 0x1d12507c4870f49 0x11243da8a118576 0x5043ce4a13888e)))) (q (q (q (w 0x604137824a942b 0x19d633a82d8942f 0x139a50cc0b90e49 0x27dc50dc4e50026) (w 0x159c2c3853102da 0x1c924fbc2df097a 0x21fc3224097812e 0x127a322c23b093a)) (q (w 0x23cc2e0487f86ce 0x1a563568694943b 0x287e357866713bd 0xf6a326c6690c99) (w 0xd92510c3d90022 0x288e4d882f50012 0x1d9a512c2a10509 0xa340d64a278116))) (q (q (w 0x28ae17983d89453 0x27da516c64d047d 0x1d9a4fbc8750f52 0x91a517c7010086) (w 0x28ce1228a31801e 0x165451ac4fb1435 0x159c2b6822902f2 0x149c2958875097a)) (q (w 0x27de3d489f705ca 0x42a51bc905093d 0x55c3924a398116 0x1ac4374866a9477) (w 0x1a8c36c466b85b2 0xb642be8673147b 0x1aa449383ca947f 0x139c0cd85b89483)))))) (q (q (q (q (q (w 0x14ac0bc419b89f6 0x290e1db858505ca 0x291625e819b0b6a 0x8162c282050ad1) (w 0xecc1da89dd0ba5 0x2776293858105ca 0x1ea451aca351485 0x291e43a84bd13ee)) (q (w 0xe641a2834b121d 0x21d43d48a4985ca 0x28f433d4a4b93ee 0xdb410f82e90af6) (w 0x1a4424d85c10792 0x1bdc37886a50dda 0x107c2ff86990d36 0x1e840df851b0646))) (q (q (w 0xb7c1d083930a62 0x1e7c20d84471496 0x14742a987a90f4e 0x12f426a89f7070a) (w 0x16ec2cb87af10ea 0x146c514843a8cf7 0xb941a2834f0a56 0x277234dc4bd072a)) (q (w 0x1a6c3d149dd8bba 0x12f4523867b0ad2 0x27dc4ee87b510ea 0x17842ed467b8f52) (w 0x19ec51ec7a51453 0x19be33782d88cf7 0x1e8436e83e707c6 0xac19282f30d06)))) (q (q (q (w 0x1bdc34c841f0846 0x13ec376833109ca 0xedc52185c105ca 0x140c3d3879f0ade) (w 0x21d425e83850a3a 0x27dc4ee87b5088e 0x292443a4a438f52 0x291e4fb87a90836)) (q (w 0x3b408d81070e89 0xb641b4833f093e 0x15ec36b86c70ce2 0x1a9437685c1043e) (w 0x17fc34c86f70d0e 0xf9c28d8323083e 0x1e840df81c90396 0xe4c1dc83b50a62))) (q (q (w 0x111c52382df0742 0x14742a987a70f3e 0x1ebc43a84bd070a 0x27743da867b0b2e) (w 0x3b651e87a913ee 0x1e8c34d8a350ad1 0x12f44fb87a901da 0x12543b340ed90ea)) (q (w 0x1a9424e833f93f2 0xc8c20f86990dee 0xb7c29881bf0a36 0x12f41c284910732) (w 0x111c20d80ed10ea 0x1ea44fb89dd0f6a 0x8ec06e8a268cf7 0x23a43ce8293129e))))) (q (q (q (q (w 0x1c9432582730f32 0x1e8434f83eb0d5a 0xc8c1c9841f0bfe 0x14ac0e4851b05ca) (w 0x88c0fb8179037e 0x66c5228569049e 0x111c33d83e11486 0x21d425e83850a3a)) (q (w 0x27743da80ed0bb2 0x3b450787a913ee 0x286a076c0ed141a 0x12f450d467b8a02) (w 0x1a6617b84ec8d0f 0x1ea433d8687033e 0x3b643a80ed097a 0x19ee27288bf09d9))) (q (q (w 0x173a343c2330521 0x127a34dc5dd0b02 0x282c3b346f78d4a 0x27760cf84fe917f) (w 0x1652339c67305b1 0x16562b3856d0452 0x27de13381330591 0x28ba505c6e10b35)) (q (w 0x45a506c12f0286 0x289e04d8a0f807e 0x4bc0a187670e02 0x28443cd4a2f8236) (w 0x176a508c0d50192 0xb2c3ce4a35891a 0x1a7e356869e947b 0x8ea521c8890f35)))) (q (q (q (w 0x287c24e4a458116 0x26141338096943f 0x173c3da40978f3a 0x12d2523c441088e) (w 0x19ea524c4b30776 0x159c2c18a4b85ee 0xca41724a4d8f52 0x144c3d48a4d149f)) (q (w 0x29360768875097a 0x164a2c8c4d30b21 0x134c472459389a6 0x14be268852e91cb) (w 0x140227fc4cf09fd 0x13442984501899e 0x245624689148a63 0x158a487c491121d))) (q (q (w 0x131c27b456389a6 0x15f6265857c89ef 0x15fa192c2d10649 0x132c2bd457f8996) (w 0x8060b182008af7 0x7f20ffc16303fd 0x132429241fd82c6 0xe3e169838e8a4b)) (q (w 0xba20bfc16102fd 0x59425d42e9859e 0x12ee24889b082cb 0x285a4d2c4951349) (w 0x123445e49b18126 0x2436243890c917b 0x278a312c2d10c49 0x17c400049e385a6)))))))) (q (q (q (q (q (q (q (w 0x17ce2f980008be3 0x22f4c5e90001 0x17b400045eb8bd6 0x17b6314816a8003) (w 0x5aa314c62b02d5 0x18bc0b5462b8c5a 0x5ae318816a8c5b 0xb620ccc6370331)) (q (w 0x19c416c462f8cda 0x14fe362853e85b3 0x184230dc6f10c35 0x1b2c30446118dc6) (w 0x184e35686128c13 0x1ac230ac6690c29 0x1ba433b46318dd2 0x19a637586808c6f))) (q (q (w 0x18a22f4c6eb0bd1 0x1bac31746298dd6 0x19b636e86b28c5f 0x18aa2f5c6dd0bd5) (w 0x1b74337462b8dba 0x636380008cdf 0xb62316c6c70c59 0x1a8c30142d98d8e)) (q (w 0x19c6351868a8c07 0x19ca2f8c6a30be1 0x196c30c46738d46 0x190e32d86428c33) (w 0x5922f9c65b0be5 0x130a0b2c4c505aa 0xedc2b144c3899a 0x117e2ef845e898b)))) (q (q (q (w 0x19ca2b1c12913d5 0xf2432dc3ed07ca 0x1a06173835a8cef 0x1ea417b8a290cf5) (w 0x1a2e2438875097a 0x2892351c5390f59 0x3544e946ad819a 0x54c0a487250ece)) (q (w 0xa7416446b18236 0x1b1613389de8d67 0xb0a363c2670599 0x91c4c246cb8376) (w 0x275c08646dd849e 0x1ba62f886408dc7 0x5aa29cc5390f55 0x37408046eb8cb6))) (q (q (w 0x27ae44a85a08de3 0x270250bc0c91471 0xedc2b649c1876a 0x4343b34a258ad2) (w 0x294e197835a94a3 0x17d252ac9d7084d 0x253c1654a578552 0x1a2c4ae4a5983d2)) (q (w 0x296e173867a8d17 0x13aa52ec3931455 0x297e17984ef116e 0x3fc081823100ed) (w 0x40e0d1850080ef 0x12ca118c5f30d6d 0xc8c48746b782aa 0xb3444b85a094c3))))) (q (q (q (q (w 0x298e1c2856a912f 0x2996277817b09d5 0x2542533c0c913a5 0x3843cd4a698116) (w 0xb243a28a6b853e 0x1b342e04a6d93be 0x23c05c46cd8aae 0x29be33382c8811f)) (q (w 0x20421189470795 0x1e82538c38907de 0x1ec1e74a739456 0x1d9c33d811305ce) (w 0x155c06080c90972 0x44e3d483890846 0x24b4481896f14e6 0x1e744a785c50dda))) (q (q (w 0x1d1422085db094a 0x1a2c3d887b30ae2 0xed41dd84870f6a 0x11b422d87a308de) (w 0x116e43a87a905ca 0x116c252c4871451 0x1e8424285da88b7 0x29ce4eb84229453)) (q (w 0x24b4481896f0225 0x1a3c16641138dda 0xfbc13380810796 0x7a43ce87250ece) (w 0x46c0aa81530292 0x1ad417386768d1f 0x19de25c81650cf6 0x1d9c39280c914e1)))) (q (q (q (w 0x1712538c14f02ae 0x15c422782ab0226 0x14d43d541138f66 0x44e3ce87af0226) (w 0x24b41b282e7079d 0xb344a8865d006a 0x1e743cc89850116 0x1c9403a810094eb)) (q (w 0xb341658267052e 0x12e428e851294ef 0x155c2e0832314f3 0x240c4b786ef083e) (w 0x29da53dc65d0cbe 0x1e6a253c12b094e 0xb2c53b829f01ba 0x374022811494ef))) (q (q (w 0x261253fc5d914fb 0x1e6c471824f011e 0x4f4392807514fe 0x125c253876714ee) (w 0x1c042ef87b50f3a 0x23e2ec84af06fa 0x155c29a867710e9 0x29ec496896f089a)) (q (w 0x44c3a2808f0cba 0x1e9c257837d03d2 0x116c3d482e50f3e 0x17641c485030f5e) (w 0x250c2ef87b50ae2 0x23e3d9868b0f62 0x29c453d81e90595 0x1a3c3a2894f089e)))))) (q (q (q (q (q (w 0x1ed42b8808f0236 0xe244a185df0f3a 0x1ebc34587b10f66 0xaac48085c4811f) (w 0x174a089c571089e 0x23c514444d8576 0x19de09b8112894f 0x146c480c1bf0a61)) (q (w 0xd4c2608a298a26 0x28621a9c3d91456 0x1e74127809704ce 0x1e6c37887669433) (w 0xb1c471812b052e 0xbcc33d46f1859a 0x25bc2ab88750972 0xee450c86f10cba))) (q (q (w 0x19dc3a28353070a 0x12bc1be870103d2 0x1ebc22d87a905ca 0x1e7404787a1090a) (w 0x129c2ef87b50ae2 0xd4e3d9868b0f62 0x55c33386c50e49 0x44c2e281e90dea)) (q (w 0x15c43ce844f0556 0x297c2ce41138236 0xb34330889510ea 0x54c0f4872504ce) (w 0x12ac089874502aa 0x1ed42b883530236 0x121425385df0f3a 0x1ec43d9808f0f42)))) (q (q (q (w 0x23e4ae87af0d16 0x23321a9c0830795 0x4f4166448583ee 0x199c1be870103d2) (w 0x99c2b8859f0dce 0x2c08b44a78f3a 0x7dc3b38799049a 0x156c03d80810106)) (q (w 0x1b7c496896f0796 0x1ed413385710b3e 0x250c2ec85df0f3a 0x102439283e10f66) (w 0x23c1fb87a10712 0x1a2c3d887a905ca 0x12a425185da8cef 0xf2a047c08f0cee))) (q (q (w 0x264c2cf44a38102 0x24b433386df0592 0x19cc36146778d2e 0x1bc60dc86c58a4a) (w 0x2572118c23102c9 0x29e42e148cd917a 0x197c4b786ef0aae 0x2574165832d0cba)) (q (w 0x264e08d85710556 0x21c50cc0370461 0x1664085810d0aae 0x10ec29a85510182) (w 0xcb430e896f0bf2 0x14bc32e86630a06 0xa5c0e4851d0596 0x264c3da845f0b9e))))) (q (q (q (q (w 0x1d144668385076e 0x1e740f487010ece 0x1c940ab814d02a6 0xb943c1879f07de) (w 0x1a2c3d8845b0f52 0xd9c08d87af0906 0x16661c88a208aa3 0x17e624187a905ca)) (q (w 0xb9c086803506c9 0x24b421d83c90182 0x14bc32e832d0c3a 0x173c14b81c90596) (w 0x1d9c4c987b508be 0x120c0a6879d03d2 0x1a3c3a2837d0236 0x198e3d788cd070a))) (q (q (w 0x10ec52fc32d12b9 0x189c4e980c114e3 0x29de04083cb0d2e 0xf2429782e71319) (w 0x117c2e786770392 0x7a413389930f6a 0x29dc3b380450f3a 0x1a3c3a286630e4a)) (q (w 0xdf44668385076e 0x46c2fc87a10aa2 0x1ea417284b1095a 0x120c34587b108b6) (w 0x24c05c445f8f5e 0x155c0348a188a5f 0x25bc085810d0ab6 0x93c166865d0c3a)))) (q (q (q (w 0x1e0c3cf8a750a5e 0x304380879d0f62 0x26bc008836480d3 0x14be21a8483008a) (w 0x14d4034c53300d1 0x10d429787670256 0x177c3da85710f3a 0x7a4380868b0f62)) (q (w 0x120c22d84af06fa 0x1ea417283b9070a 0x1c922a8c3ef0e4a 0x129c09584d500d2) (w 0x14bc2a8876710ea 0xe141dc8a5f0876 0xdf438081e9119a 0x1e743d787a905ca))) (q (q (w 0x117c2ef87b50ae2 0x12bc3d9868b0f62 0x23c3d1848308b6 0x129e21a89f480d3) (w 0x12ac297c8cd14e2 0x117c2cc87a100d2 0x1ecc22d87a905ca 0x1a604787a30906)) (q (w 0x233222fc12513a5 0x23c3d180690766 0x1a622d87a905ca 0x23e29185211161) (w 0x14a422dc22b02f1 0x271c2da85cf0ba6 0x42a291c7a90b16 0x129403445518182))))))) (q (q (q (q (q (q (w 0x16661968a2880d3 0x16d22fcc0c11471 0x113c21146638ade 0x1b1c39248cd8192) (w 0x46c0a9879d03d2 0x264e11985908d8f 0xf7a363c1550d8d 0x112c33949af801a)) (q (w 0x264c2ea444b8d6a 0x1ea40bc49938b9e 0x28a609d89169433 0x297e2208a130ba9) (w 0xb92538c19709ed 0x157253ac47708f2 0x107a53bc5130972 0xc8c20f4a7b870a))) (q (q (w 0x12f41c285131503 0xe741ec4a83949a 0x1b06360852487b3 0x1392335c66b02c9) (w 0xb343ce42f185e2 0x1764517879c950b 0x165625e8594950f 0x15f2544c4bd0a25)) (q (w 0x159a2bec5a10436 0x166a2c3c5870726 0x16242b4457d8afa 0x2a2e0c1824a8b13) (w 0x1ea417283951499 0x166c538859e951b 0xfe01f811494e3 0xb2a547c2bd1431)))) (q (q (q (w 0x2a4615485c3036a 0x22fa549c34700b9 0x288245fc09b012a 0x127254ac48b072e) (w 0x2a5e2e288f391e6 0xb2454cc8fb0939 0x165416e8a4c9537 0x8a450c4a9d8f52)) (q (w 0x2a861148590953f 0x14c2551c63502fd 0x146c07681bf05b6 0x139a552c4bd1512) (w 0x2a8a189c4ed0626 0x290424e4aa38be2 0x28a614e8a289483 0x83217cc2f907b9))) (q (q (w 0x2a9e14a8293044a 0x8ea47ec8fd0215 0x7dc104879904ba 0x2a741918a7a9553) (w 0xe141e44a7b954a 0x296652c879c9557 0x27de3a2894f13ed 0x2962556c2970b89)) (q (w 0x1c043a2879d026e 0x29644fb8a3a94b3 0x7bc16349f78f3a 0x15e42bb808f04ca) (w 0x14c20f7c5c70b8a 0x1b1c4fb42c78356 0x2a94216859493ef 0x24b45554a3b8f52))))) (q (q (q (q (w 0x146c163851294b3 0x2aae0d58292858f 0x912557c4b90aad 0x1e405f4ab18412) (w 0x2ad615c8a189567 0xb9255bc9850599 0x2402232c46908ca 0x11a6289851b069e)) (q (w 0xfa480c5dd0bb5 0x88c107403f828e 0x61c55cc24d0496 0xf842504abb8132) (w 0x2afe1f085b4957b 0x29ae1658a6b129d 0x2b0620083f905c9 0x144c28d852b0359))) (q (q (w 0x2b0e27c84e48a57 0xb92178c4f905e1 0x164a562c4130816 0x93c5424ac78452) (w 0xeec1a48876950b 0x2b261cd843690ef 0xb22565c52705c9 0xa7c1654acd853e)) (q (w 0x1a161958684959f 0x2b4629482b90ba9 0x17742c682b50ba5 0xb7418b89b495a7) (w 0x1e740f48ace936b 0x2b5e13685b495ab 0x2b6629482bf0ba9 0x155c50c84b90335)))) (q (q (q (w 0x2b6e2ee856f0b1a 0x17742e989c7151d 0x13ec13885b8951f 0x7600e80bc95bb) (w 0x1a256fc58d1431 0x2862570c2dd05be 0x27fa571c2bd057e 0x28624ffc2970502)) (q (w 0x92c12381830406 0x1d12572c1ab013e 0x2b9e220844915b2 0x2b5a574c9050849) (w 0x2b8c3a24ad78b0a 0x2bae22084490ba6 0x2bb61a78345086d 0x2b02233c4670d35))) (q (q (w 0x122e1cb848b15da 0xa42576c34905c9 0x81c2b54aef8412 0x122c2334af18b0a) (w 0xb402d44679582 0x174415d847a8917 0x2bce2c085dd0d36 0x159a55ac22b1569)) (q (w 0x12f41784af58732 0x1a06191868085e3 0x3343b3803f0e89 0x107a01fc0c101aa) (w 0x24b448183c90d02 0x11a416f8ac88d03 0xcb44fa4af78b32 0x22f41d98ac895f3)))))) (q (q (q (q (q (w 0xbcc2724afb90ee 0x2bfe1d988bc95fb 0x294601a804514a1 0xb343cd8ae5137d) (w 0xd2c0f48ad50a2e 0xca4333835b06ee 0x21d44ae86af05e6 0x2b042028a2f093a)) (q (w 0x1e743d783e10f52 0x104c2058a4e95ab 0x504506872506c2 0x1ea434086a5093a) (w 0xb5c1744ae587c2 0x19c2f986250cfa 0x107c211802b00cf 0x240c16bc3cb0792))) (q (q (w 0xd9c24d86a5125a 0x14cc29a895d15ca 0x1e7c56a87a10712 0x1e743d783e10f06) (w 0x2c2754ad58f62 0xc9c43a82f3139a 0x2b962d487a91582 0x25741968afb13e9)) (q (w 0x1ed456a87a315ca 0x1ea42ed85dd0b5a 0x6fc0d645ad8f4a 0x228617a88a095ab) (w 0x148a572c58b03e9 0xb745724afb88ee 0x107c45f8a3695cb 0x259c02083650646)))) (q (q (q (w 0xbcc1c283d907ba 0xd9c20d87a51456 0x24e433f8324917f 0x157410b857e8cff) (w 0x162c1724a378aae 0x19bc2ba86cc9603 0x14fc0b2854306da 0xc9434186690cda)) (q (w 0x107c21183330056 0x16d2192c79f0f4e 0x152c2e0856f150a 0x59451b453f8a86) (w 0xb6433986d70d6a 0xf2403383ca8aeb 0xb407e40678056 0x1e744a7807502a2))) (q (q (w 0x16d44e382751432 0x17042e3856f052e 0xcc419a82e50706 0xf8c1f5867f0e4a) (w 0x304015806707ce 0x240c377841f0846 0x1ea435286a7125a 0x1e943c1879f0f4e)) (q (w 0x3f63da84d50712 0x228219ac3eb06a5 0x16b443a87a3117e 0xf8c015867e86a7) (w 0x1a0420f842307ce 0x61c12246699206 0x15743cc81f70cdb 0x18c42fa816504aa))))) (q (q (q (q (w 0x24e433a82cd0552 0xda42a585ff13e6 0x127424f83e70a86 0x13543c1879f0f4e) (w 0x1a7436886a10cce 0x240c37689450d4e 0x25a22ffc389083e 0xe842ff8683941a)) (q (w 0x27d4191832905ca 0x1e743d484f90b56 0x1ebc2ee87b50a06 0xb3412785b68743) (w 0x17042a5856f0bff 0x1a94376849f0d9b 0x14c419886690cba 0x144c28d851d037e))) (q (q (w 0x7dc4ff46d78a06 0x157429085c70182 0x25bc33486ef0846 0x1e9c35286a71206) (w 0x1c02334c3890f3e 0x19a424f83710082 0xd8450686d70972 0x140c1c4879f0f4e)) (q (w 0x1b32334c7af0f6a 0x1a9c376849f0a86 0x1a844a289030cce 0x19a4191841f0d06) (w 0x1ed43ce87af0742 0xe864ae83890bba 0x2834334c2f706c9 0x7dc2988a768d9b)))) (q (q (q (w 0x1e6c14982910356 0x14842e38297053e 0xf9c1f1867f0662 0x108c06080670056) (w 0x240c4b786ef083e 0x127c35286a7125a 0x1e0c3cf87a70d9a 0x13541c487b50f5e)) (q (w 0x2344b245218a06 0x1c943b387010daf 0x127c0a0812f0286 0xc8c20f89450d4e) (w 0x25741b383890a42 0x21d42ee879d0742 0x1e943d183530f42 0xd4e3d885db0b5a))) (q (q (w 0xd4022810f0ecd 0x189c4ae832d139a 0xd9c03d849f0d5e 0x21d417988a107ba) (w 0x2bda1d0c79d145e 0x29ac3da4521865a 0x151416285c6917f 0x22fe3da8a6d117e)) (q (w 0xdec27c81e90bfd 0xd242ab82e50ade 0x10fc21d8385076a 0x199c4b786ef117e) (w 0x127c35786a50d4e 0x13043668af906ce 0x257419685210972 0x1ebc3ce83530742))))))))) (q (q (q (q (q (q (q (q (w 0x1e943d485db0bba 0x29421a9c5ad0f62 0x241ef43a18182 0x1a94481841f070a) (w 0x22a43928a15093a 0x243c1b183230652 0x16b61f087a905e6 0x17022ffc2e90791)) (q (w 0x15062b8859b0a82 0x22fe17285271325 0xf6216bc38905ad 0x2bfa4b2c2dd05d6) (w 0xbb41ad49938776 0x1bbc44a854093e7 0x27fe24d86a70d52 0x259a2d6c5ad1141))) (q (q (w 0x28be17983d90082 0x91c1ef84c50bad 0x93c04b8985052e 0x7a429382cd122e) (w 0x2a1c3ce80410706 0x27fc35787b50cce 0xf8443b83150936 0xd4c3d987a9145e)) (q (w 0xd9c17987af0bb6 0x1e943d187b10b5a 0xf7404a8724898b 0xb32517c3e107ea) (w 0x25c2a4c5a10a92 0x107c3ce838513da 0x199c4818895150e 0x126c35786a50d52)))) (q (q (q (w 0x13144e68323145e 0x1e9417985ad06ce 0x1e8c2ed83530f66 0x27fa04bc8750f5e) (w 0x1ecc3d887a5145e 0x243c1b382f306a6 0x13163d78097065a 0x28de19683a10875)) (q (w 0x28dc231800911cd 0x2a1c24f86af0c4e 0x243c1b389cd0f52 0x13143da48e7865a) (w 0x25c2ed87a511ce 0x1a0c3ce409790ea 0x1a04352849d098b 0x129c21d46838712))) (q (q (w 0x2a5a253c32d117a 0x15c43ce8a0d129e 0x129c23184650f6a 0xcb41ad836105da) (w 0x1ec43d486830f46 0x294446046838f42 0x10ec1c280c10792 0x2612460c32d117a)) (q (w 0xc3c0f482cd030e 0x1b34460846306f6 0x1ea44ff87b50f3a 0xcb435786270cce) (w 0x24b448182d70f46 0x13541b3849b0d4a 0x1ebc3cf87830a06 0x21d43d087b10d06))))) (q (q (q (q (w 0x1ecc3d2809712be 0xbcc45b409786a6 0x1a0e18d867a86a7 0x1272366c3170cf5) (w 0x25c4ae46e18dc2 0x239e3178678812f 0x27363b380c10219 0x1a024ffc08b021d)) (q (w 0x3b454146818712 0x13e4176889c941b 0x1e8c20f8385149a 0x29465528323065a) (w 0x1a94481809710ea 0x29b6020836294d7 0x1c0443a8a7785ee 0x126c1b387af06e2))) (q (q (w 0x1c92535c7a514d6 0x2a1650a88a1080a 0x2a1e33986d90af5 0x29ae3d98a6b12b9) (w 0x3b417283291511 0x12f43d482f10b0e 0x101452e82e485e3 0x1c04392837706f6)) (q (w 0x1ea44fd8a15150a 0x26b61a189ac93f7 0x28563d9890114d5 0x12f444e86cd0b59) (w 0x16b64ae82f30f52 0x1e9404b8a150b2e 0xe5c54e895c8d9b 0x165c04b86cd0f46)))) (q (q (q (w 0x15bc57a46cd942a 0x19ec2a182dd0b82 0x1a9c37682f70936 0x29ec25e89451206) (w 0x1ed420d87af0f52 0xcb45524a5d92ba 0x2a163d1895d14d7 0x28542cb86cd14ba)) (q (w 0x1b3643a87a5012e 0x19ec18b831b1141 0xbcc3d484bd113a 0x28542cb895d14bb) (w 0x296c1e44a97812e 0x159c57a838505ba 0x22741768a0c94b7 0x28362b7859b09de))) (q (q (w 0x24b4481889514b6 0x1e843d486a50d52 0x296e25e841b0b2e 0x12f43d482dd1495) (w 0x126c1b384c49497 0x126e4ae8a5b093a 0xbb444e831706b5 0x12f41968685151a)) (q (w 0x1a1653285a0898b 0x1e8c262c4c512b9 0x28543d28a970936 0x126e43a80970d9a) (w 0x22741c284f91499 0x29444ae46cd883e 0x28563d986a51206 0x22841b389fb093d)))))) (q (q (q (q (q (w 0x2ec127823893f7 0x61c00780050f32 0x289435081f70c9a 0x3b41728a830772) (w 0x13b427c817b149a 0xca43d182f7113a 0x257425e8aa514d6 0x27ec3d083eb0e4a)) (q (w 0x1ecc1f087a9142a 0x87c1d58a8693f7 0xeae2c18566843f 0x87c2e043938726) (w 0x27ec43a421f8b8e 0x240424d80970f4a 0x16b43d149fb8f66 0x257c1f082f310e6))) (q (q (w 0x25c24d88750b2e 0x223204bc9fb0f4a 0x15bc556449b8652 0x21ce194835a8b5b) (w 0x8f2446c88f0d5d 0x2743cc825d0d0a 0x27b403d88890ece 0xb9c1e6409d85e6)) (q (w 0x24b448182d68d0b 0x127a16bc49d0d4a 0x1a9c376853f8a7e 0x1a844a289030cce) (w 0x6fc54f488f883e 0x138c28d8513048a 0x29e42e044e189c2 0x1a9c4b786ef0aae)))) (q (q (q (w 0x1b8c21144e38d4a 0x127c1b4867f0056 0x13841af803509c6 0x9cc2da85b90ade) (w 0x12543b387a715ba 0x223c19183e307ce 0xf844af83eb0e4a 0x1e0c28184d505ae)) (q (w 0x12443d083890f3e 0xae2ec848d0f46 0x199c37786a90a7d 0x138634b8691124e) (w 0x25143528325093d 0xd4087861f0c3a 0x13841e782e706be 0xc8c01587990116))) (q (q (w 0xb5c1f0895f111e 0x17643c1879f09aa 0x1e8c1c484950ece 0x140c24887a1091a) (w 0xc96069867e8057 0x257c24f89b501f9 0xac16b836707c2 0x1e7c3d488750a6a)) (q (w 0x1e8c2ec87a50f06 0x1e843d887b5091a 0x140c3d780970922 0x1d9c3d289f912ba) (w 0x1b32015c097092a 0x21d4552832306b2 0x1e8c24e86a51206 0xe1452640fd891a))))) (q (q (q (q (w 0x286c19184f9111e 0x1ebc3da84bd154a 0x176407e83e110ea 0x3f64ae848d0f46) (w 0xd6643a890314f5 0x257c24e86a512ba 0x12343d1849101fa 0x108c199832481fb)) (q (w 0x16b42b54325883e 0x3f43d244e18522 0x1e944fc802b012e 0xae04b84950ece) (w 0x16c207ec53505ad 0x6ac1728adb09f2 0x1d14198829315f6 0x35406485750f36))) (q (q (w 0x21d429a80c11422 0x1ea4481896f0846 0x1ebc2dd879f0f4e 0x15d2271c5030b2e) (w 0xc9434e86d10a6a 0x138c352849f06d2 0x3f41f083e707c6 0x1e0c3cf87a70a06)) (q (w 0x165c3d783890b76 0xc944af80fc864b 0x1e7c3d7895d0a06 0x157207ec7a10f06) (w 0x19cc36c432583ee 0x176407e87b089c7 0x1e8c24a87670922 0x19c20f40fd891a)))) (q (q (q (w 0x12f42b3838513e2 0x24b428188750a6a 0x19e24e86a51206 0x1ebc3c1879f0b02) (w 0x19c50688748a7f 0x240c3d787830f3e 0x127435488950d4a 0x1e8c3d0853f0f66)) (q (w 0x19e248848d01fa 0x2b8c1948ae508f5 0x174434d85171282 0x9d450c852911d6) (w 0x160439285b5138e 0x19c1f0895f07d6 0x1e8424685d90f52 0x25c01580fd0922))) (q (q (w 0x290a015c95d0f4a 0xaa033c0811552 0x25c24a876713f2 0xfa4250402b8f4a) (w 0xd943138a36812f 0xd9c25082f50d5e 0x123422084a7065a 0x1e9401584470f46)) (q (w 0x14ac2cc40fd92ba 0xd9400482f90982 0xcb421d80e105ea 0x3f41f0895d091a) (w 0x1e8c22a87450882 0x1e9401587b5088e 0x259c020866881fb 0xcb42908ac90982))))))) (q (q (q (q (q (q (w 0x3f44ae848d094e 0xac22387a30882 0x230207ec7b50f4a 0x1abc3528627125a) (w 0x129c1b387a50942 0x1486246802b0882 0x14ae14f81f91329 0x1a6229fc8f70819)) (q (w 0xbdc27545ad830e 0x14843514669830e 0x1ed42238a848d33 0x3f443a802b0f4a) (w 0x1a8e1d9839c81fb 0x22841b1800913da 0x2402366c2f30922 0x284c3cd46e38922))) (q (q (w 0xef4286809d0bae 0xc54463867b0766 0x193431384410f52 0x1ecc35488950d5e) (w 0x276179849106ca 0x14340858a110bad 0xf6433d807b076e 0x2744b283dd1442)) (q (w 0xd94194887d0e4a 0x189c37186cd0f52 0xac22082f30d5e 0x3f43d287a30922) (w 0x259c1ce8a22813b 0x1b3404e804106ae 0xecc44c409d8922 0x26c43e89ed05f2)))) (q (q (q (w 0x1d9c02283650652 0x1ea436686e3013a 0x1e8407e849105e6 0x12841b386cc813b) (w 0x25743d287a1013a 0x17741fc8afa813b 0x1b360d6851486af 0x1eca04ec09d10e9)) (q (w 0xbcc1ec8357145e 0x21d41f084910f4a 0x1e943d184490e8a 0x3c1ee43578056) (w 0x124417984ed0dc7 0x1eb4261853907c2 0x3f43d0809d06ae 0x13ec2d28aea813b))) (q (q (w 0x29bc36a43578bba 0x60c3ce8557137e 0x291c14b8ae30ade 0x13ac25c850d0baa) (w 0x1ea4562835709ca 0x177422487450882 0x28640ce84ea86af 0xb942c684f90642)) (q (w 0x2b9c1ab8afb151e 0x1d1422087a90bba 0x1a0c272419d8892 0x7f401f87008643) (w 0x11fc130825900d6 0x1aa445684270aba 0x249c33389450d9e 0x5942ff86970d22))))) (q (q (q (q (w 0x24e432186310c6e 0xe243cf87a70cea 0x1ec0fb86dc807f 0x22541e5855d0b42) (w 0x1a94354892d12de 0x13cc33d84a10972 0x1e7401f82fb06da 0x140c22184450f52)) (q (w 0x1ecc19187af09aa 0xe241ad8329033a 0x3f43d887a3013a 0x12820cec7a50056) (w 0x7f61b684f31416 0x145a01fc03f0f39 0x6b65738a5f035a 0x148c1df89cd01fd))) (q (q (w 0xb9402a80530086 0xd40d685270706 0x1d1422087a906ca 0x1562ee87a50892) (w 0xd041ab8afb05c9 0x17742ba82fb00aa 0x1e7c3d387a90b2e 0x110c22280fd0b76)) (q (w 0x1e9401584490e8a 0x17fa02ac4d50a06 0x91a0d6c9390c6e 0x19ec4c284b9064a) (w 0xbec27985a1049e 0x1ec02a87b3035a 0x24b44b788950796 0x1abc35286a90c4e)))) (q (q (q (w 0x1ea40ce83670942 0x110c222879f0f4e 0x2741c487a50056 0x1ebc26a87a30f62) (w 0x67614b8a3c80ab 0x1041b08323007d 0xd9c1b687010aea 0x1b3c35484a108fe)) (q (w 0xb9c1e48691124e 0x16ec3cf87a700aa 0x1e940158443088a 0x1e8c3d8809d0712) (w 0x1ebc26a80fd0a06 0x15634a86d2807f 0x156a192c575035a 0x7dc57583578ade))) (q (q (w 0x9cc12582470306 0x20404587250f32 0x24b44b783cb00f6 0xc941b684a10d4a) (w 0x16ec3cf87a70b2e 0x140c1c48443088a 0x2a2c575432589aa 0x1e642d0856f049e)) (q (w 0x1ec045830103fa 0x22541e583c9035a 0x1e9c35286a9125a 0x135422184450f3e) (w 0x15bc0ce85d28a73 0x199c36785570a96 0x18c434b869102ca 0x12841b68939035a)))))) (q (q (q (q (q (w 0x1d9c19287b30a72 0x1ebc01f85d9092a 0x1114220879f0f4e 0xe243d2802b0886) (w 0x140c3d187b1013a 0x257443a84d501fa 0x13ec13b85b8807f 0x2b9c56f8aea833b)) (q (w 0xac0ce895d0bba 0x1c9443a85dd0f4a 0xfc1f0895f07d6 0x1e943d1809d078a) (w 0x2af417c403f81fa 0x28dc30e80090d4a 0x129c196836706ca 0x123401584410f4a))) (q (q (w 0x12344d5409d85e6 0x24541d08364864b 0xc941c882e5064e 0xc96179848d0f52) (w 0x1a9425083e10dc5 0xd9c18b83250c3a 0x130c57e84ed06a6 0x12343d282f3013a)) (q (w 0x148a04ec0fd007e 0x2b241f0895f0bba 0x11043d2832d0a42 0x3f401f848d0056) (w 0x2b0a01fc09d0f42 0xfc4ae409d85da 0xbc452e403f90ea 0x13940cf8a1885e3)))) (q (q (q (w 0x159c17683130452 0xc4e25e8a4d0ada 0x12f434d809d01d9 0x15f42a384a0864b) (w 0x24b436c86a90dbe 0x6b60d68673124e 0xbec0fe80ed1321 0xe1419287b3035a)) (q (w 0x1ebc17887a10626 0x11043cf87a709aa 0x110c22285530b76 0x1e943d1802b15ce) (w 0x7f643a80fd007e 0x14e4250836d0359 0xc4c19283850f66 0x11043cf87a709aa))) (q (q (w 0x110c22285530b76 0x3f401f87af15ce 0x1d9c43a87a50056 0x7f424884950f42) (w 0x257a0d6c95d0f46 0x6b44ae832505e2 0xac22080fd007e 0x271c57541fd8f4a)) (q (w 0x12440fe43138b02 0x1e8c1f0831312be 0x6b401580fd007e 0x25720d6c8750f4a) (w 0x6b42ec803f05e2 0x292c57a41fd81fa 0x177428184bd0122 0x6b401f81fd12ba))))) (q (q (q (q (w 0x1d9a0d6c87501fa 0x1ec04d80090a7e 0x7f606082f313da 0x1e6408588a712f5) (w 0x26c03d809f0ece 0x10642b782eb07be 0x7f425f85870ace 0xc9c06088a90e4a)) (q (w 0x10dc21c88bd0f66 0x2a541cb83e108ce 0xac22087a50f52 0x6b424680fd007e) (w 0xfc26280fc83fb 0x6b2178c1ad091a 0x1e8417887ab0d32 0x72416041ad83fa))) (q (q (w 0x174c5718275156a 0x17744e385b50e4a 0x257c1f585810d36 0x7f40d687a107c2) (w 0x11043d280fd007e 0xe241e5402b8056 0xac19f85da807f 0x1b5c3b340fd8f4a)) (q (w 0x1e740a0812f0e4a 0x27f43d2802b01fa 0xf22015c7a50056 0x250c01540fd8712) (w 0x7f6194895c835b 0x23741b0831100d2 0x1ea45708919090e 0x15c448e42c18056)))) (q (q (q (w 0x6b402082c085e3 0x1ea45708919095e 0xb06015848702aa 0xc4e1ad82e701f9) (w 0x2374192c2ed10e9 0x1a40d680410056 0xb0601582c108e6 0xc9e04083891409)) (q (w 0xcfe20f8947079d 0x24641fe81fd121d 0xd4e01587a915c2 0x19ec1ad83290985) (w 0x19b44c2436d85b6 0xe463ce82cd049e 0x15040b284f30895 0x1b7c2ab85330b36))) (q (q (w 0x1a4449686cf0dde 0xcc41b682e701fa 0xe2426a85710aa6 0x4f413388b481fb) (w 0x1e8407e89e70e4a 0x1e9c1f0887506a6 0x2b8448c84870f3e 0x15c43d7879d0f52)) (q (w 0x3f601585e10f66 0x156c43a81f70721 0x1a8434e86670da2 0x121c1ad8323083e) (w 0x1ea40158ae11232 0x15c43d1879d133a 0x1e6c14f81ee86db 0x240c53f86670dda)))))))) (q (q (q (q (q (q (q (w 0x4ac20f87670d42 0xbb41ad836d0646 0x25943d0838910ea 0x1104239806905f6) (w 0x1e9c2a980fd095e 0x246424387830f3e 0x1ebc38087a915c2 0x17843d9879d133a)) (q (w 0x21d207ec7a30056 0xc6c1888a53113a 0x1ea45708919090e 0xdb6015868b05b6) (w 0x2409589bb156d 0x1e6c0228767116e 0x197437681ef053e 0x1e9c529836306b2))) (q (q (w 0x1ecc3d787830f3e 0x12bc22082fb05b6 0x1e744ce87a306da 0x3f43d8868b0e02) (w 0x2b8448c82c10f6a 0x6b42f084870f52 0x1ec434583250056 0xac0d682c101fa)) (q (w 0x22843d040fd8f6a 0x121c2b8859f07de 0x99c3d48ae11232 0xac3ce85e10f66) (w 0x30420e84e083df 0x117c03383850f36 0x22843d0868f0d62 0x1bbc44a81ef0f62)))) (q (q (q (w 0x197c330861d1236 0x1b1c3b387250cba 0x46c254814902a6 0x246424387a301fa) (w 0x1c043da87a915c2 0x17843d987af0582 0x14ba033c02b035a 0x2464243806708c2)) (q (w 0x19e3d4802b15c2 0x1e8207ec907050d 0x121c1f083530d02 0x21d43d48ae11232) (w 0x2abc23441ef8056 0x12043d083430712 0x25bc0f784af1142 0x44c2e2895d0dda))) (q (q (w 0x246424387a3089e 0x1ebc3a287a915c2 0x15c4033879d129e 0xac0d685e10f66) (w 0xbb426041138f6a 0x11741ad846900d2 0x44c4ae84a7065a 0x2b8448c84870aa6)) (q (w 0x21d2034c7a90056 0x22744ae41139476 0x1a2c18d831110ea 0x7be01580690f62) (w 0x171c28f83590f59 0x27dc32e865f0dde 0x1e8c240844f095e 0x1ea45708919090e))))) (q (q (q (q (w 0x1a2c16d87450f6a 0x1ecc3d780690f62 0x6b43ce894f0bc2 0x19e0f780670056) (w 0x24642438113094d 0x19c2f087a915c2 0x1a43d8802b035a 0x177c4a1406792ba)) (q (w 0xae015806700d3 0x19e2ef8913117d 0x276a089c58d0ba5 0x29cc51c41ad80fe) (w 0xef42c941ef8712 0xbee1a380308583 0x19ea066c0cd0845 0xbd41ee4325897a))) (q (q (w 0x1f2429987ca868f 0xd6629b87ca86a7 0xffc1ee436d8f32 0x115450f43918bb2) (w 0xaac22a89168743 0x10e613387ce886f 0x1f2a225c1e70f95 0x12f428d445d83e2)) (q (w 0x119e15085c688bf 0xbd41ee83b3118d 0x182c03744698976 0x1aac23f406f8bca) (w 0x13cc27a808e8903 0x98415282c8894f 0xb2410d85c48953 0x78c2f6421b854a)))) (q (q (q (w 0x23b456744c583c2 0x34c2f844e1853e 0x11bc17244f3819e 0x147e25684f588e6) (w 0xb22290c4491451 0x5aa12fc29904be 0x1efa0f0c1e103c6 0xecc2b341e3891a)) (q (w 0x12344e243bd877a 0x14be25e83bc8a47 0x14e61c489cb1111 0x176a29fc3b30731) (w 0xa7c17845418922 0x161e482841e8aeb 0x169621389470791 0x5e2271c4e30af9))) (q (q (w 0xdf4259457d8f8a 0x19b6352849c8c87 0x3fc08081c70061 0x19ee064810c8203) (w 0xd7617a804106b9 0x22ca340c2f514d9 0x139427684ef02f6 0x1a2e47682ca8d07)) (q (w 0x1a3e0e082250585 0xf7234cc9210599 0xed457646a38d46 0x82a358c43f0876) (w 0x1b1e2b685670452 0xd8a36bc96d06c5 0x95c34c46dd918a 0xa7409b82ca8d33)))))) (q (q (q (q (q (w 0x12ec1d983dc8e4b 0xee405c478385ea 0x146c56a85128f33 0x1e8617984ec8f37) (w 0x17441a7c34f08f5 0x256442747a38ba6 0x8e60fc82388f4f 0x13342678afd1081)) (q (w 0x269c36e89ec8f53 0x72429846dd85e6 0x2c00684ec8f57 0x1ebe00884ec8f5b) (w 0x24623d9c3b50735 0x95c3f547c588de 0x223e02289688f93 0x82a44cc2a91161))) (q (q (w 0xd0c11285190516 0x89629385cf0ba2 0x1744216828b0a31 0x10c42ed442d8b9e) (w 0x176c21485d28863 0x23a4218851b0516 0x2b0418d8af50b66 0x15a42b3822505ca)) (q (w 0x14661de85dd0b02 0x2bd457983ff04f1 0x13443d3820b085a 0xef428c817702e2) (w 0x15a42b382250b2e 0x1742112c5dd0b02 0x133c0bc85290572 0x271c2d888e90446)))) (q (q (q (w 0x15a411285dd0b6a 0xd1428d42258b02 0x22c1e543458a2a 0x1db40968706885b) (w 0x123457a412d8fda 0xef42b385db07a2 0x205c51c877a87a3 0x197430e85370f96)) (q (w 0x1fda268c99d059a 0x93c26885198a6e 0x14083805f0236 0x125427680e501da) (w 0x3043d6835505ee 0x72c0e4851b0526 0xe4c0fa8515038a 0xb941dc83951382))) (q (q (w 0x88c0bc81ab068a 0x15a42da88e9138e 0x159c1e885b1099e 0x22c4ed405f8bb6) (w 0x159c2188af481db 0x146c02f82dd0a82 0x88c0bc88e90356 0x16c426789c70b6a)) (q (w 0xa4a02fc56907a2 0x7161a285150f56 0x27c20e5c84b02f1 0x12544c441f58712) (w 0xe4e3ba817886ab 0xf462e883c10b21 0x1fc40bc44318baa 0x15a451288e489a3))))) (q (q (q (q (w 0x1646370859e8a37 0x6ee14a81bb0521 0x13b2370c2f70029 0x8ac14747ab897a) (w 0x14a41e88ad08457 0xed41cc43d18572 0x14a62948514914f 0x1d8a115c2230455)) (q (w 0x20b2456c4470892 0x22b6456875108aa 0x22ce38f85710e35 0xfa45ac5810ba1) (w 0x15bc53146938d26 0x23062b587f8917f 0x229a462c8ad12c5 0xe04172442f885e))) (q (q (w 0x14f43b3437f86fe 0x23b60c388e58eee 0x23de2c682b50ba1 0x16bc0d1831b0a01) (w 0x127422387708b5f 0xc6c188889c920b 0x248629b877a922b 0x16ac12547678ece)) (q (w 0x253e1c4833e928f 0x14024afc95f0f49 0xfbc3984317862e 0xfac41d496387d2) (w 0x1cb24b1c9630e7a 0x258c40d880f07ea 0x25b6107824492c7 0x41c2ea83510061)))) (q (q (q (w 0xfc02a855c86a3 0x50c3b940558712 0x168246dc8db0dfa 0x163c172425b84b6) (w 0x9d403980be8b1f 0xb7c20b40bf958a 0x133c4ee498585b6 0x4b646d812c9323)) (q (w 0x23da447c495111d 0x177445a48db8bba 0x23de2488a2a916b 0xd72340c4910d01) (w 0x12443c1435d8922 0x228624888a08f07 0x299a4b2c49112c9 0x5cc1e84995823a))) (q (q (w 0x269e1718ae487a3 0x19fa4d5c4cb150d 0x124436e467f85a2 0x10de09d84368dbb) (w 0x23a05fc177017d 0x131c253408f8992 0x25962008964894f 0x11a24d3c5dd134d)) (q (w 0x244d744698922 0x4d609a874a935f 0xd1628a83450a61 0x203a4dac84f02f1) (w 0x17124dfc81f007e 0x146a484c8cd1212 0x6fc14749c58412 0x276e2668178939b))))))) (q (q (q (q (q (w 0x219a4eec20302f1 0x195a4fbc86b0ae2 0x394149462d8c5a 0x27e6040803e8caf) (w 0x31606280c30be5 0x27724fdc0e10875 0x27f614a8293056e 0x92a502c209051d)) (q (w 0x28c45584a0b8022 0xfbc01f4a0d8412 0x13a617384e89423 0x92a509c0930175) (w 0x164a50ac00b0012 0x27722c9c2090406 0x2866123824b0306 0x22fe21188bf0b89))) (q (q (w 0x23c25383ed0b35 0x129e0fc823a811f 0x9b6136827113b5 0x65418583e31161) (w 0x22bc24f833d036e 0x13402782cb059a 0x1874304865d0d4a 0x14ec42a404f8c46)) (q (w 0x31c3a841958a7a 0x16ca185c10d11aa 0x1fc3964a218b02 0x2043de472d8116) (w 0x5e2396c72d0e4e 0x22c11e47bd9062 0x162610385889447 0x2792294c1ab0a51)))) (q (q (q (w 0x28124e2c9c50b46 0x79c16549e58356 0x187441b865d1453 0x95c09382c89457) (w 0x28c62998836945f 0x1e9451bc537106d 0x8a41178a329477 0xa1c0ec823c845f)) (q (w 0x187c31086510bee 0x79401c8950947b 0x291e24a87729487 0x1274525c56f157d) (w 0x133c2d84a4d8b8a 0x7a43fb44d389a6 0x49c3bb41e9933e 0x113c48445b18e6a))) (q (q (w 0x8242b547358556 0x24260b989b28eef 0x43207ec0fd0849 0x19ca4cfc0d50072) (w 0xa9452b49b388a2 0x114c228867494a3 0x26ce22989b294a7 0x92a52bc537102d)) (q (w 0x127a52dc1870126 0x6d43624a5d888e 0x171c1d18333060a 0x1bb4211849f093a) (w 0x194c327869f0d56 0x354270828701fa 0x3f6097829f088e 0x1b021d1c4110b69))))) (q (q (q (q (w 0xca428b462b8c56 0x12c4237837e8ca7 0x28941cc446f896a 0x251445f456d8ada) (w 0xdc452e469f8dde 0x22fe12b823a8d83 0x15b252ec37513cd 0xe9c2bf4a5f897a)) (q (w 0x2360468354874f 0x12c4259840906fd 0x298e2c085d28aff 0x12cc25a8473080d) (w 0x17b4318816488e7 0x15641d3855c94cb 0x17d431886db02ca 0xe9e12a82510bda))) (q (q (w 0x17c2112c4bd0449 0x1cb43b74a678076 0x29b648984b094d7 0x1ad428284d702c9) (w 0x29be196879a8d6b 0x193c44484850509 0x354165865d0c3a 0x298c18d8a74890b)) (q (w 0x1ada53cc6331442 0x55c2bf46b788c2 0x111c4e7899e8aff 0x1d7c2b8876294f7) (w 0x234c4ab885494ff 0x234e12c82c890ab 0x8024abc49502b9 0x9406786e98dd2)))) (q (w 0x27fc129823f007e 0x1ee4511808b1472 0x1e243f3876d0fd6 0x24b4357864d0c4e) (w 0x111c41542538d4a 0x1405d4a8390e2 0xb340f8877a950b 0x1f184b2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(14,65288783422205408773849233),(21,46),(31,12618090910408166268950),(39,214768032062890090241803503869556212477074084810858510),(42,34760233285634986286137366),(47,77380440032896890051510454),(51,626472622208501129055070486728),(52,2072801),(55,207993875794582046813108453386),(59,66498742218954119836795020),(70,10738720921),(71,4192710258614144095408718211193115768867061794),(72,1157564208898793578),(75,12987052816778589241376),(78,136904701657289),(95,75263159357832243644145800),(98,15089733908563597959195),(102,12765561280206010277917),(118,26296202859679909463449614),(126,170159794802593255868650828357602610855967),(128,66498447071048940483936400),(129,136355079848121),(137,9445872513348978311349),(150,123155906691105),(154,702614872478982169),(178,194620672491619),(181,14905419600110310195234),(191,1324114368627277863),(202,15705358383),(204,125732122414916735919767560),(205,9445854489055267061929),(206,9445854489054595588249),(214,16926990841650492131713038),(221,102816283992218),(226,9298217483319410770074),(229,1089970077414260850),(240,122105197422654854925770786),(241,122607761047606),(244,9664077871),(247,284754017687187864519253942298),(248,792329382176922983840048463889),(249,1450128),(250,284755528881373903497283764250),(254,1679563),(255,11289920813158069854226),(256,11289920815357093109778),(258,1121529913046130869),(269,114859759342597481028821024),(271,517249969341432039186687935647780430217282),(274,9335174031210683621558),(275,116560246309013),(277,102816753819818),(279,16443170997),(280,32040297801471359153487882),(284,11437499272096421175334),(297,480514927247040022858092833909178473168928),(301,13872496536165005320233),(303,11806208973589042167833),(310,1121521114201645228),(352,1135041812513890484),(355,9298217483320551882939),(363,156547503123621811077211596800598703620128),(364,14794739153262386675778),(372,179227241021511),(376,309521584070535900715876286496),(380,1040453574210543766),(381,111611974123661),(389,86446239585456102966550542),(391,127007620407462),(393,846818089928944044966125699159),(395,136355079921832),(400,9150625517433354133702),(402,74962366992199753001402566),(403,284753715345052483775252078606),(410,12618009843415447429145),(415,27808651550416138681237526),(418,1135036313881641130),(419,122060287959190),(423,8744765618765524795548),(424,5192923322692562860233022061576336),(425,15704965174),(426,10738720918),(427,1666466560019677234),(428,12214255663),(430,118211460284561),(438,1490998),(447,1026944424327389329),(455,12470512453668838203410),(456,9482639882013656686742),(457,810742502202261534),(464,37782510927659966457446429),(465,9445854496202025271449),(467,33798608172834084806772845579824859166915435003938),(469,1121529913046376658),(478,133605831155925),(488,77380587624863328481271981),(492,73148203422957272563351750),(510,1026944424662982860),(515,1121521666642092236),(518,29319698112917294823981078),(534,12617969311018801094687),(535,121510397894811),(536,77380587624863328548389044),(539,4612122915974116933661),(540,9150404751430072582169),(549,819690869933613103),(550,9445872510600199233693),(557,1026924631305846952),(558,819690869933613073),(559,1094503917571096746),(561,1139536064883155144),(562,1026942225773822109),(563,14020088505352482938909),(564,125358755201166),(567,633894217187867485655878836369),(569,633900564159114441001941598365),(574,1135030266232520860),(575,12987016787981636993041),(576,15827815375332907941905),(578,3732416480631746550397719739105311),(581,53199119357155448965939336),(589,1058467971981254798),(593,12617969311018800898073),(594,2040033),(595,11437499272096421175318),(596,11806479223652350337056),(605,14430126230),(607,15705358563),(608,16242229475),(609,16242262243),(610,117269494144196338226946082),(616,98967590600768),(617,140754200338648),(624,37781330205425513064038426),(625,511805285337479959051515661745160391819330),(628,1040455769877454919),(632,11806425149669892284448),(633,14942272563556993196059),(634,1026944424931295389),(635,13282160193960348811304),(639,128108541313192),(640,136355079848104),(652,524335),(653,9298276039463032791218),(655,633894217187867485659100414109),(656,29319808829428677921341469),(657,129207314809030),(658,13429734148749316948012),(660,1139539913509134509),(661,309519768837001462063827255318),(663,1094503917571219669),(664,138554371571884),(668,284753715345052498618726211606),(671,119861331804371),(672,2097367),(676,931027628072796158036596424736),(680,1288114707726852118),(687,125358554357905),(689,3579060201952221806617),(694,1094498968896454834),(697,13872496542212319518776),(698,309521584070535900715809177632),(701,13724918087124272185396),(702,819754099772031030),(703,77379665184065855450980497),(707,1589821252104241226),(708,1139544311555645621),(711,9187582055974079889589),(712,36574286124867380446691360),(713,9298262511619103187123),(714,623996742166823858302160109778),(716,1135036313882026188),(722,27506309415048039130251290),(726,15503999159),(727,15638143161),(728,8486213926217247629345),(740,702623121031274587),(754,1751936541212688394),(755,1860017436120989718),(756,1769950939722170378),(757,1787965338231652362),(758,14315123789751604543522),(759,2312442300355490579888528234397714),(760,1823994135250616330),(761,1842008533760098314),(762,15089887040847405711394),(763,3449143),(764,10552235715936553009183),(765,3514655),(766,3547451),(767,103375185313602399407587400),(769,3318025),(772,3481873),(776,3449113),(777,3514649),(778,3547417),(780,3350811),(781,3416349),(782,3383583),(786,3911052058432072990730),(787,3547423),(788,14499591230488700059682),(789,2271899778577775211286597128749090),(790,11695686131284848214050),(791,14499591248083033849922),(792,3187043),(793,9445872513350522044600),(795,3187015),(796,3481903),(797,3547439),(798,3186995),(801,9445746397716004733073),(802,240188176162094098593387642902),(804,1896046233139855382),(806,3547447),(807,3383611),(808,3416379),(809,129758144340138),(810,14020088512500852293692),(811,8043627195683057156252),(813,122408203798455938494070850),(817,1153058408301527157),(819,3547457),(820,15571148983),(821,262474119626695508612178575426),(822,1855536378965327904),(823,14647165200672710262850),(824,3318097),(825,14942313105852063088706),(826,15052993570294320398402),(827,6957500395825312273116320831569952),(829,10551947455322220896270),(831,32040223946946570214768650),(832,14430109841),(833,571996609764109550677930729494),(834,1540340479873966102),(835,1103484725191131290),(837,19647258443765338347929626),(839,1135011021960126620),(841,284755528881373903497283764246),(842,3514711),(844,19647073926779507122053142),(845,1139547611231781084),(847,1032515441575152628765896966170),(849,73148203422956722538987670),(853,3514721),(854,11585118278274758623261),(856,68916963058805820916039834),(857,11806208973589243494429),(858,222108664537187),(859,77379554490088964238844049),(863,3383659),(864,106390084321065885076029457),(866,2271899778577775247328590166507564),(867,1094498968359354550),(868,1917040),(869,1135011022027186332),(870,1062978719843827884),(871,3416435),(872,3449203),(875,8634076145473738555534),(878,1040456872677785742),(880,1040422783455182984),(881,999917878962077863),(884,282270278373146871829142585354),(885,20106601897586841678289148997976522786),(887,3416445),(888,2271899778577775247328590166507581),(891,1855536378965262368),(914,11806208973588706598929),(918,963870386016215063),(922,37783211917454912755327005),(947,1294366),(955,1099011913835569335),(961,14430150806),(972,65289853522526062886723734),(973,129207784521914),(976,127008761372838),(977,633901773675225360191439995036),(979,140752857792632),(980,15369691238),(981,1094503917571063974),(982,15503999119),(983,127008760971415),(985,133055739773139),(990,1008905284121591904),(994,1026944424931369117),(995,981870488190722141),(996,981834200615673881),(1006,8486340029205837258813),(1009,8929061886975671803965),(1033,963869287847886934),(1034,999908529421934734),(1066,1917158),(1067,761200153763561526),(1081,1058467972183072966),(1082,230),(1083,125359158403281),(1084,1589837196700614712),(1085,122059348320398),(1086,8412715214940023603353),(1087,1585381974309830688),(1088,2629919),(1089,1445673074652561430),(1090,1117015865104793657),(1091,1117015863091658841),(1092,10551947470165694996502),(1093,5801383230797183359292692140400662),(1094,1589806406348177440),(1095,15503851679),(1096,1292568830941724704),(1097,102816283074587),(1098,3449209),(1099,36573843362462369216593952),(1100,170157800514327138535910310766060564185122),(1101,2892063),(1102,1094503917638443206),(1103,999917878962077839),(1104,14497276112),(1105,2031736),(1106,15436873824),(1107,121510666354899),(1108,1026940026482163865),(1109,11437445235497895346198),(1110,1135026963334570077),(1111,12986944725439260139551),(1112,2028448957264014187371642338213922),(1113,9298248963432396005392),(1114,1139547611231781052),(1115,122059750949031),(1116,2482463),(1117,1753174),(1118,129207382008018),(1119,11437274089915626496022),(1120,1098993769745629248),(1121,86441553801713007995387935),(1122,1135030266030686301),(1123,8412715216040072102030),(1124,702623118883528763),(1125,15436562490),(1126,12765709898993713274909),(1127,1884224),(1128,64),(1129,11806461178467179749408),(1130,10551947470165694996494),(1131,86441775180659589822799886),(1132,1040440377856114857),(1133,1139547610761617589),(1134,1157548812581085326),(1135,9482639851224109817998),(1136,11437526296992653131814),(1137,11806479192865622130736),(1138,15436333086),(1139,12064621030353373036610),(1140,102266998014131),(1141,1153060609203740843),(1142,100616522416158),(1143,1139547611231568050),(1144,19647258394216945615552526),(1145,1715924790516842528),(1146,1139513522008596634),(1147,127008090284242),(1148,55314591967526261657600136),(1149,2892097),(1150,29319845686869884500394006),(1151,37783211921949166198521888),(1152,16980582622),(1153,3383643),(1154,871575679943810841396864352286),(1155,2842939),(1156,136351858401432),(1157,1026944424931451089),(1158,1139536065151565984),(1159,127008023118026),(1160,1139536065151107225),(1161,1139536065151606984),(1162,1094503917571219657),(1163,29319845722916825407553568),(1164,125359426797777),(1165,3383607),(1166,36574286084320138514333728),(1167,2629943),(1168,10603585566),(1169,1292563883072208918),(1170,140754468774108),(1171,3449175),(1172,2810143),(1173,26599578080260235488083990),(1174,3383639),(1175,3088727),(1176,1292563883072307222),(1177,76472970805842434749710536),(1178,9150593984536427307062),(1179,2892119),(1180,14315123807345938333762),(1181,140754468774076),(1182,1135006073687965820),(1183,1139547611231699122),(1184,1094504467595583658),(1185,2097377),(1186,3416411),(1187,9482747978299311702166),(1188,12765664863547799822362),(1189,15704768542),(1190,1134992872366907451),(1191,34760011924705551143452694),(1192,19647110820264355939139598),(1193,8265123215508995563547),(1194,16309330130),(1195,1008928922883293328),(1196,140754200338616),(1197,1008921229120831632),(1198,234),(1199,1117015867252219950),(1200,15705309280),(1201,1117015867252736089),(1202,1121529362753708233),(1203,123159598211216),(1204,127008492880014),(1205,11806208971939372072977),(1206,8929061902373466046630),(1207,3383667),(1208,3039553),(1209,3039543),(1210,102816753819802),(1211,247613398103517356855681761290),(1212,247607957051759260403119570954),(1213,13872496542762679066649),(1214,102816283836477),(1215,122059750563982),(1216,13651153631026661179442),(1217,1116976274834137143),(1218,1008925627905581208),(1219,11585073224686030372890),(1220,122056529404054),(1221,14020088509751603503133),(1222,1058467972921213070),(1223,11806461178466844147744),(1224,128108541313191),(1225,129207314882773),(1226,10551947485558790660121),(1227,1153060605445185629),(1228,1693481561116835896),(1229,648579923354984495),(1230,9664208945),(1231,86441553675605619815735313),(1232,9482639885861947449486),(1233,1116927895785627673),(1234,11208482970),(1235,1139547610359202005),(1236,1026944424931451080),(1237,297140974714950986839901093940),(1238,1026942225639629000),(1239,122060220809359),(1240,12282306713),(1241,122408351372412926619615298),(1242,1116991675178483832),(1243,13872496542762007986201),(1244,113643639274792352479641625),(1245,1094477526070509718),(1246,9445746397716005068960),(1247,846818694760842776950768074774),(1248,133605831188693),(1249,8966135555399117086874),(1250,77682782163752040904728759),(1251,1153058410180837545),(1252,819734300642762767),(1253,1292581477406097430),(1254,1067456478330634413),(1255,1292586425544015904),(1256,29319845722898681519357974),(1257,10551929440923711389721),(1258,1094498968359362743),(1259,2842911),(1260,1099011915513651410),(1261,124806650757288),(1262,8412557571359201657000),(1263,11806479192865420607517),(1264,29319698144468883111936022),(1265,247615514129579597174357114890),(1266,8966176069101918019757),(1267,1026944424662892697),(1268,29319698112917294823981070),(1269,1896081970556502072),(1270,127008023134358),(1271,12765709902292852490266),(1272,29319845736440270149648410),(1273,1040453573673566409),(1274,14899871946),(1275,1135040155125457008),(1276,103367400738063698075312153),(1277,8191345281055143190685),(1278,68915671624569631903293594),(1279,10551929453568162258958),(1280,1396214294534086678),(1281,16926990841650492131721238),(1282,1094478076094898346),(1283,26599578080272879938953242),(1284,240186967199489069562191888409),(1285,109413756493990),(1286,133603213639863),(1287,999887088878010513),(1288,103367622207080622914215958),(1289,7969822202789545279624),(1290,12349530255),(1291,86441553801710807428620317),(1292,69823878640316744065187990),(1293,15571149026),(1294,1589839395724034140),(1295,309514329667067985549920043037),(1296,9445872513350522175672),(1297,11437373169657520111647),(1298,133605831123122),(1299,999917325514956945),(1300,11806425149670160719904),(1301,86748692131075967546679328),(1302,1950088878576943126),(1303,11806208974138932191257),(1304,15033262176),(1305,12349530290),(1306,2097371),(1307,15033172015),(1308,10551929453568162258970),(1309,1835104),(1310,710595718614070529746301829142),(1311,2515308503280075497729613917339700),(1312,29319845722928921511723030),(1313,19647110815760756311769105),(1314,11437373169657520209951),(1315,123160268374046),(1316,9445746397715535364256),(1317,1153058406153494617),(1318,63145469841864551886270598621270868000),(1319,1058471270986375368),(1320,123617277192009961460531234),(1321,123315045737123898500644930),(1322,1292583126337929242),(1323,14362001455),(1324,1860102650487038022),(1325,127005942538393),(1326,1026944424662933657),(1327,8966176092743498645682),(1328,127008023117899),(1329,9445872513350522077372),(1330,262474119626695491017844785186),(1331,122406174417886809864421391),(1332,215421213946507966181938552846),(1333,7896026205551489368087),(1334,633901773084934055631653503136),(1335,129207784661178),(1336,931039717331005828323848421448),(1337,1292583676697788442),(1338,1139536064882999453),(1339,127008492880017),(1340,633901773859778374817403043997),(1341,2535541388330389455694742132350993),(1342,999901932352168093),(1343,9298248970029465772060),(1344,1558357077675171922),(1345,9298276025712023183453),(1346,7969822193993452273812),(1348,1094504467595583690),(1352,114859759342610675168288800),(1353,62871706699349633019265160),(1356,1445708812874612768),(1357,29319845722916825407619104),(1360,1117027414004367539),(1361,252559716987521837669936152586),(1363,1089973926376063130),(1365,1058449279075852442),(1368,1094477526137757862),(1369,534854176828936409132123234440),(1372,1089973376687325334),(1373,1089998115900416159),(1376,1121521666105204940),(1378,1121521666105114777),(1379,1135041812513849523),(1380,73148203431966121018425546),(1381,9335119983616638746824),(1382,11806479192865622130720),(1384,9445872505652396908717),(1385,1139547609687875765),(1387,9445854495651665469621),(1388,9445872505652396794013),(1390,9445854489054595702953),(1396,1589821252104175642),(1399,1094478076094898330),(1400,1121529911972421813),(1402,9003105606939157643476),(1404,129207516225744),(1408,9335174032309725266120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c543c48d1055 0x27fc30e86a5093a 0x2a2e43887cf0efe 0x27fc546c447139d) (w 0x20ac3608868951f 0x9540f5816a952b 0x2a5e16482cb04a2 0xa942fa81ed009d)) (q (w 0x294c4d98a970552 0x1874352865d093e 0x27fc4824a9d93fe 0x1974332861d0d56) (w 0x263e0f2898e920b 0x263c3b68a8f0fd5 0xe41ac8a8f920a 0x263a54fc48d0ed2))) (q (q (w 0x1dc43b684471532 0x2a3e2468a8f0072 0xe45344a99953e 0x1e04534c1e504b2) (w 0x2a6654c87fd0fa2 0x2a643bf80391515 0x94412a88989517 0x2a744a888f106d6)) (q (w 0x79401c88998116 0x1e543fd88710efe 0xf8c49a8809109a 0xac54583e907ce) (w 0x51454cc11b078a 0xe242ad4a9d92ae 0x186403680da953f 0x19d401b8a39085a)))) (q (q (q (w 0x111c1b788010ee2 0x128426383ad08a6 0x1aac2d0859f093a 0x241430e892d112a) (w 0xb3432e86610cca 0x13bc12d43ad84b2 0x1fcc31a84eb02fe 0x33c17384df0be2)) (q (w 0x27fc51c83cd006e 0x189c496889502f6 0x1abc35286a904a6 0x1fac0458447093a) (w 0xeb43c487e70eda 0x34c067897882ff 0xeb651c825504b7 0x127423f8447104d))) (q (q (w 0x6940bd81de8c6b 0x30403d82930496 0xb2c086810f052e 0x18ee333863b0c4e) (w 0x79431d86af0c69 0xe401549058056 0x12343b38905154b 0xb5c10487f8920b)) (q (w 0x1ec29d853d048e 0x1f9c3c4810f0056 0x111c24e86af0c4e 0xe43ce4aa98fd6) (w 0x12343b68aa90f3b 0x79431d4905920a 0x11fe23f886a9553 0xe40f2863b0d5e))))) (q (q (q (q (w 0x24143fe87810056 0x18d62468634920b 0x2a5635783e91529 0x79401c863b091a) (w 0x2ab61f4877f0056 0x24141f487fb10e2 0x46c4ab8145153a 0xb242df849c953b)) (q (w 0x19743528aaf8b3e 0x2ad6310861d112a 0x1aac32e86df155d 0x287a557c64b1236) (w 0x51424786fb118a 0x80250fc71f0236 0x18fc178891d0af2 0x1ac1488001052e))) (q (q (w 0x8ec060802503ee 0x1bf404589ff1472 0x96455a8aaf143e 0x1c2408d827d0e06) (w 0xfa4383871f0dfe 0x1c6c1048a5e956f 0x14f438b871505ae 0xf1438684470a76)) (q (w 0x123452fc6ff0e12 0x2afe08d8abd8e02 0x1c7c38e83e9156e 0x2a2c0154a9d953a) (w 0x257e01c895e9517 0x1c7254cc4951531 0x2a6654c8ab7956e 0x2b0e2ec8a35104d)))) (q (q (q (w 0xb3433286ab0c69 0x93c08d802b03ca 0x21ac24086648c6b 0x18d401581e5059a) (w 0x1206127811b07d2 0x27f431ac1bd0209 0x187408680c1159f 0x79401c82cd0cba)) (q (w 0x1dfc4da82b70056 0x93c08d8481109e 0xadc567484f82ba 0x43454687ea959f) (w 0xe456780c101c2 0x1fec26883e90056 0x213c3f8876d0ffa 0x2b424a811b02ba))) (q (q (w 0x2a7454c826b04de 0x38452f8700909f 0xfa450f815d159e 0x1c7c38e870702f2) (w 0x9bc135884f0e26 0x2a7412780ad1532 0x3ac16447018236 0x1aac32e8a39093a)) (q (w 0x3ae325891b0bf6 0x1b2e14886cb0529 0x1684166854f10d5 0x188430e88950cba) (w 0x20b22a7c10b081a 0x153c064884f891a 0x1d8c3c082590116 0x285c5434a1f8fa2)))))) (q (q (q (q (q (w 0x2a1e24687ea94bf 0x12743578627142e 0x1d2c3dc83e908aa 0x2a663b687fd0ff6) (w 0xfa43a3844b086d 0x17ac30b80da953b 0x288c0ee810e95ab 0x9640458ab5155e)) (q (w 0xe8254ec3e9153a 0x2a743b4874104b2 0xfa450f8a9d87d2 0x28e40618a66943f) (w 0x1abc0f0862713fe 0x10dc1d0849d04a2 0xce42e34aaf88aa 0x2b6e12881e10ce6))) (q (q (w 0x1a94165849f13be 0x187c30e86ef0cba 0x2abc1f383e314be 0x1f3c3bf84550556) (w 0x21343ca88710ec2 0x2a640158a1f1012 0x1c040a581510236 0x154603d8550943f)) (q (w 0xac48b81e70eb9 0x1704282875a94bf 0x1d7c53f81ab0ab2 0xa440fb820913ba) (w 0x1bbc52f82970526 0x127435286a712de 0x12344624a5f8eae 0x297e4d88a5f155f)))) (q (q (q (w 0x8243a881f50ebd 0x42c03d8247091a 0x2abc24e86af0c4e 0x1d0452f83e90182) (w 0x8244334a5f87d2 0x2b86049824695bf 0x17c40f04adf95be 0x1bbc32a8ade83c3)) (q (w 0x10dc24e81e70d4e 0xac52f84550556 0xe143bb443787d2 0x1ec11783cb14bf) (w 0x8be10482470d96 0x245c01d80c303c1 0x84414b810f0216 0x91c365829100f6))) (q (q (w 0x2b7e0df829283c3 0x13040e24ae38392 0x92c4ee81870356 0x14ec43280931362) (w 0x189c496822f03c2 0xac24e86af0d4a 0x1e5c42988511016 0xfa455787810ec6)) (q (w 0x7d443741c5886e 0x91c2468209105a 0x1abc313810b00f6 0x7140608aaf093a) (w 0x7161f484370f02 0x216a0f0c53b10c5 0x24c12581870a7a 0x5440a581c50056))))) (q (q (q (q (w 0x75c08641c58236 0x19541c288c083eb 0x1ec11982970796 0x1ff412386cb0522) (w 0x65c26b8a64845f 0x166c15782ad0a0a 0x19544c5859f0ab2 0x7dc10487f90ae2)) (q (w 0x1a944b787890fde 0x1aa444a86a70dde 0x8ba0cbc455093a 0x189c0cb82470aa2) (w 0x1bbc352892d0d5e 0x11541f4849d0d4e 0x8be3fd87fd0e96 0x46c50f81c50eda))) (q (q (w 0x10de380814b02a2 0xfa41d08a9d0e89 0x6ac4ae4551849e 0xbc414b82930e8b) (w 0xe8436582090ebe 0x694013850a9183 0x28143ad85f10972 0x27940b582090a36)) (q (w 0xa5c2de819314fe 0xb3425485a10b3e 0x199c35f88950592 0x93c35786a50d52) (w 0x6c43a187550e9a 0x142e557849c804f 0x42c0868087004e 0x9ac0bc88c10182)))) (q (q (q (w 0x1d5c3a0855104de 0xfa412783a1156a 0x10cc46687ea804f 0x15c43fc8777070a) (w 0x240c44a859f0ade 0x127436586a50d52 0x2a6422a819704d6 0x93c013876d0e96)) (q (w 0x25d4365402787d2 0x8ec06081f7032f 0x93c04580eb0a9e 0x10ce3b187fd07d2) (w 0xac28dc53b10c9 0xa5c14985518356 0x142c35786670592 0x299c3da45bd8ffa))) (q (q (w 0x1684151819302d6 0x225416482cd021a 0x1abc35486670c4e 0x6c43cb88511016) (w 0x3042a780870a16 0x9bc13581790b7a 0x1d8c3c084330fa2 0xfa401387fd10a6)) (q (w 0x150c4344027849e 0x1bbc355849f0b8e 0xaac0c9c65f0cca 0x21c43b089df08aa) (w 0x10dc12780270ff6 0x46c38081510296 0x15ac1c2842c8547 0x20e432e856f125a))))))) (q (q (q (q (q (q (w 0xa5c17882c9123a 0x25e2219c7730522 0x12a403682a903da 0x28e421682c9059a) (w 0xdc2fd86950cba 0x8ec076864b1236 0x1e3c417843303ee 0x10de3b9808b1006)) (q (w 0x197430e895f13fd 0xf1414882970592 0x7b412d881e8a17 0xb34254848d0552) (w 0x17ec32e8a390592 0x20bc11d864b1236 0x1dcc04588030f1e 0x1dcc285843684b7))) (q (q (w 0x20ec41e825b03ee 0x19744c7802a84b7 0x96c0608a390c3a 0x1dcc41d87c1110a) (w 0x26c43de425b8fda 0x10de14882b3056e 0x156c1c4848d103d 0x5a2a7c96f0a17)) (q (w 0x8c025804d0612 0x43408780870be2 0xb140b58aa50c06 0x1bb432a80238552) (w 0x20bc051854f0c0e 0x15c40fb88030f1e 0x98421b82091072 0x153c36f404d84ca)))) (q (q (q (w 0xb2c2a688368b7b 0x1bb432e87ed0b86 0x153c30380230a9b 0x200c3c7882f0146) (w 0x82441c857103ee 0x9843878773086e 0x8e41d87ed04ca 0x17b43188a3102c9)) (q (w 0x15342ac82a909ae 0x8c30f861d0d9e 0x167c2cd826104ca 0x7dc3c7882f0b7a) (w 0x10dc10488390ae2 0x1baa011c83b0fda 0x170c165833b036a 0xcee32e84a90dda))) (q (q (w 0xcdc19e801700a1 0xb140b586030cb6 0x994026833b0552 0x200c3c7882f0146) (w 0x1974254860707da 0x82441c85710a9e 0xaa026c43703ee 0x153c32e804d12d6)) (q (w 0x82441c857103ee 0x1b3c285404d886e 0x15c4011804d0c3e 0x10dc0fb82091072) (w 0x1dcc387883b0236 0x1b52011c7ed028a 0xe4026c55b0c76 0x1e942b8838903ca))))) (q (q (q (q (w 0x91c50681f71072 0x220408640518126 0x1e9401c896b0677 0x38440f8051049e) (w 0x1dcc12d80230182 0x20ec3f6811b028a 0x255c151870f107a 0x19d422c86548047)) (q (w 0x8441f283ed0402 0x436584330c7e 0x30406180c503ee 0x27fc51c823b004a) (w 0x197c30e891b0dde 0x221404589df0cba 0x1e3c417827d0f82 0xaac3b9883b1006))) (q (q (w 0x641e87ed0ea6 0x99422b808f106d 0x277c25485c50b86 0x153c32e86df0dda) (w 0x7dc10488390ae2 0xaac401878f15c2 0x20f43f680518ea6 0x167432d86b4811f)) (q (w 0xbc422c85590b86 0x225441c86550ae2 0x7dc104896f0dde 0x1b2c32e865f0cc2) (w 0x23c127826b13be 0x1d4c1558803105e 0x20f2047c83d0fda 0x84037405180a2)))) (q (q (q (w 0x3c407785790aee 0x197c30d82ab11fe 0x1e3c0518aaf13be 0x1d4c41e80c11006) (w 0x1874085810d010e 0x14412789df0cba 0x1dcc000808f0182 0x8c0a8814b0ea6)) (q (w 0xa8c3f6883b107a 0x75c01540018236 0x245c011c9ff0043 0x17642da83e106da) (w 0x152c01187ca80a3 0x199c35582cb093e 0x15bc2e286f50de6 0x1864346405180a2))) (q (q (w 0x1be036838f01b6 0x36c174806b1155 0x19d449c86190c6e 0x197c37785c30992) (w 0xb3c4d580210596 0x1bc21683cf07ce 0x9444ff8a39004a 0x114422381e30116)) (q (w 0x246c496805108a6 0x1234386406f8b2e 0x78c4ff8049011f 0x117438140498942) (w 0x8e32e82cb0046 0x1764526406f80de 0x1874352861f0dde 0x26cc3c9816a8187)))))) (q (q (q (q (q (w 0x170c26481b5018b 0xb4c17e89ab01e3 0x128421683cd0a96 0x96e045845108a6) (w 0xa8e16782d3079d 0x13240da8545018a 0xf9c2da856f0b86 0x22c128825b07c2)) (q (w 0x63c061844703c6 0x249c32e86a50596 0x187c310861d0dde 0x1be2cb85d900de) (w 0x17ac0b18161047d 0x941c680db0c2e 0x27fc51c842d0546 0x246c49681e30116))) (q (q (w 0x1a9402482ca818b 0x156a024c0c50cba 0x185c06d838d00d6 0x1bbc2e184c90cde) (w 0x9401082cb0cbe 0x22c4ff8a390546 0x8c496896f03c6 0xf841f385b50ade)) (q (w 0x114c22884470092 0x8e03785d900a2 0x8fc31b84df05d1 0x3c426585551272) (w 0x10b41e6854b05fa 0xa8c22884530942 0x58c2ac40498116 0x294c36285f50a0a)))) (q (q (q (w 0x170c26481b50a8a 0xf841f385b50ade 0x22c12882a30092 0x111c16581e3031e) (w 0x1974352845308a2 0x1b3c37785f7124e 0x187c310861d0186 0x8e2ec806f0046)) (q (w 0x940b0806b15a9 0x28e4511823b0546 0x111c0f1808b13fe 0x187448d892d00a2) (w 0x8e01182c90cba 0x1ba2024c1d30055 0x23a037c16300d6 0x79401540c58072))) (q (q (w 0xa4414b802281b7 0x10f2078c0e904fa 0x16d417d840b0736 0x81c11481051052) (w 0x17640b982b300e6 0x6d6062802a831f 0x3a4011c27d0045 0xd7a0e9c11b02a2)) (q (w 0x74c00041e38d0a 0x17640ce887483a7 0x19e4410862884b7 0xe1417d82e9087a) (w 0x128408282fd09be 0xf8405783cd0796 0x1a9411f816104b6 0x188430e85f7124e))))) (q (q (q (q (w 0x22c0a8811b13fe 0x14cc41342f18312 0x5440da82f0867b 0x17644ac817903ee) (w 0x18741f0866c836b 0x78a178c9ff04b6 0xbec018892d069a 0x2bc24e81050d4a)) (q (w 0xbc401a825b07c2 0x46c0bc81b5088e 0x42ec895902a2 0x208444c41b58116) (w 0xbf422884470e1a 0xf3424e84a102c2 0x249c352823f0546 0x27fc310861d0bee))) (q (q (w 0xe342ad41e38116 0x16fc0c7880115aa 0x12740128161088e 0x1b3c3528a39047e) (w 0x1a4449686270c9a 0xd7c17383cd0d2e 0x10f44ce81e3006a 0xf84205834d0736)) (q (w 0x4142da82fb0062 0x6d403982070452 0x176408d827d078a 0x7dc0a880e90002) (w 0x22c14b82a50552 0x40a880f10e8a 0x74c14b82930236 0x63e0d5835281e3)))) (q (q (q (w 0x19d2078c0f106d9 0x6d61f383e306d6 0x1274250836f14a5 0x96c2fa83e103a7) (w 0x20843c681790312 0x3842ec89590e1a 0x72c4ed856c871b 0x108c1f0838904b6)) (q (w 0xf141c68447093a 0xa943a280e10182 0x3a414780230552 0x1874352861f128a) (w 0x28e431089270546 0xaa011c08b0182 0xd144ae438d83aa 0xd162ec85b50ac2))) (q (q (w 0x19d424f83390b81 0xe3e1f383e314a6 0x1b6c0e983e30af6 0xe6e38688210bea) (w 0x26ac2e084c91161 0x127c19983e707c6 0xe6c22389ef093a 0x9441c682cb0552)) (q (w 0x8ec2a98161031a 0x8c0fb820d047e 0x1bbc4a280e10b2e 0x1a9432e85f70c3e) (w 0x188449382a30c3a 0x8e04580c11472 0x78c17380350029 0xf8405580b1079a)))))))) (q (q (q (q (q (q (q (w 0x8fc2da817b071a 0x5442ec81f70452 0x249c2fb808b01c2 0x46c0608a390c42) (w 0x9540f682cc8163 0x17d41c781d283c7 0x1c34410878d03c6 0x141c2a186c483a7)) (q (w 0xf9c1f184c903db 0x127424f85c10666 0x2a440e9844713de 0x2c411a856f03a7) (w 0x3d407980e102a2 0x197430f86ef128a 0x249c151861d0d4a 0x46c0608a390c42))) (q (q (w 0x46c01182110116 0x1b12011c0f502a2 0x108c2e083870a0e 0xdc44a286ef13de) (w 0x23f430f836b06de 0x30a058c4470216 0x111c08580b10552 0x3c4011836c8163)) (q (w 0x6ac4a540238002 0x84629d802a81e3 0x8e0a280230ecd 0xe6e04589311471) (w 0xf9621183c70939 0x187448186ab0216 0x36c166865d0cca 0xe6c38187bf088e)))) (q (q (q (w 0x74a1f6c0c103ee 0xa8c10d83891356 0x249c32e86a50846 0x18741b589450dde) (w 0x28e447e861f0c42 0x111c1f183e70116 0x63e0c7857c83a7 0x1974511838d0599)) (q (w 0x28e4310861d0bee 0xfb4147821b831e 0x46c07080f50182 0x197404585e687db) (w 0xa5c15b82c90afa 0x5e417080308867 0x10cc1498105037a 0x132c33a443783ee))) (q (q (w 0x23fc1f383e306d6 0x111c01e849d093e 0x17cc2f58ad50c0a 0x86c035802503ba) (w 0x1994355816304fa 0x27fc51182a30592 0x22c30e891b125a 0x10cc164857d0cba)) (q (w 0xa541488297056e 0x3a408d83ed086e 0x1aac1f2823a807b 0x1974332891b1206) (w 0xa3c06d81f7059a 0x3843b8844701e2 0xa4a035c2b70182 0xe4c15b806b0c6a))))) (q (q (q (q (w 0x2b401e86fd0ed2 0x8c127827504ee 0x5440a280010236 0xf631682b08047) (w 0x137c035c8e705d1 0xf34198836f0886 0xf84562840d093a 0x8a41a2820c8437)) (q (w 0x6c42ec821b0b6a 0x36c12882cb007a 0x7dc146839b047e 0x214c428880b04fa) (w 0x249c2fb808b0f2e 0x19740f186a50c42 0x1f440608a390c3a 0x19cc320820081b7))) (q (q (w 0xdbc221838b04a2 0x10b41988a23047e 0x86c01f840d093a 0x5e412d83e1158a) (w 0x2144405827d0aa2 0x249c2fb808b10a6 0x28e430e86a50c42 0x136c284866a851b)) (q (w 0xf3c1f383e3088a 0xfc21184270aae 0x15bc2c2886f0712 0x36c147828d046a) (w 0x251404588511016 0x1884493861f0d9e 0x36e3e880c11472 0xb240f582150079)))) (q (q (q (w 0x36c127839b059a 0x20b430e865d03c6 0x38407980f51472 0x3a408d827d0182) (w 0x54438f879710a2 0xf63e881450f02 0x197411f838d0595 0x36e310861d0bee)) (q (w 0x27fa07ac0390f69 0xa4c14b80f501b6 0x86a06dc1f70116 0x8fc216849d083a) (w 0x18742fb89270d4a 0x3d61f0808b0c42 0xb9c4f0837110d5 0x3d44ff803506be))) (q (q (w 0x41417d8031069a 0x5e412d83e1015e 0x2144405811b0aa2 0x22c0a8871f10a6) (w 0xa2c0fb81450f02 0x54438f811b01b6 0x11fa018c1450f02 0xf84216892d0d4a)) (q (w 0x8a443785b50712 0x176408d8031040e 0x5143c081510e3e 0xbf41b586728063) (w 0xf3454b84a1070e 0x249c32e86a5085a 0x36e04586210c3a 0x1aac216841d0939)))))) (q (q (q (q (q (w 0x2a5c32e8665125a 0x36e06d8a3909e6 0x36c07ac3e104b5 0xa5c15982b7127a) (w 0x46c41680310522 0x1c7c3cb88511016 0x1f440a2878102a2 0x12340008023007a)) (q (w 0x24f415b82908063 0x9d413b80ad086e 0x1e0401e8031049e 0x544000811b0046) (w 0x14f44114023828a 0x24c125802b030e 0x21244d580b08063 0xe241e383e706d6))) (q (q (w 0x127424f82d1070e 0x1a9415289ef0846 0x187c30e80c3128a 0x43201ec4470b2e) (w 0xc2056c0c1154a 0x8240608273007a 0x2a141254031815a 0xc455f809307c2)) (q (w 0x3cc57082730236 0xc6139815101c2 0x92c0cf8acf13b9 0x16d42d980ab015e) (w 0xf62ec827312b2 0x2be4d88acf02f1 0x2ba058c4470b89 0xf601e859300ea)))) (q (q (q (w 0x9cc2ec89590406 0x4139803115c2 0x23b412540318046 0x9cc0a280310126) (w 0x2172018c0010046 0x92c01581870a7a 0x23c2057c2730126 0xc405740db8072)) (q (w 0x392011c0010046 0x4440118031891a 0x1cd452589f0815f 0x1d1c3e687bf0712) (w 0x3ce2ec80c31472 0x1d1c3af81ef0ea1 0x142079c0f30556 0x14dc3da40518186))) (q (q (w 0xccc317868906e6 0x416428880b084a 0x23320f5c94910dd 0x1874481810b078e) (w 0x1efc1d089df0cba 0x141c31541ef8e8e 0x1d0c10f818b0a96 0x27bc1998a230546)) (q (w 0x1d4415482a507ce 0xb34164849d0eaa 0x249c32e86a513be 0x18744a286ef0bee) (w 0x28e447e861f0c42 0x86e46281ef0116 0x19744ef89490ea1 0x28e430f861d128a))))) (q (q (q (q (w 0x86e46281ef0436 0xaa426485f5071d 0x187c37780c30b82 0x12741f085b50ade) (w 0x8d62ec861d0d4a 0x1b2c0fb823f02c2 0x12741f085b50b0a 0x17dc49386a50546)) (q (w 0x188430e825504a2 0x176451c80f30436 0x3ce462808b0b2e 0x14ec3ac89410eb5) (w 0xb0c0e4802b0a7a 0x1d344bc421b8526 0x1d6a146c7430eaa 0xa32161c1ab0422))) (q (q (w 0x1440c482a9054a 0xb0c2ec895902f2 0x290210dc2070436 0x2bc42da838507c2) (w 0x86a146c5d90b0a 0x1b2c3a880d3019e 0x14210dc08b051a 0x231410d82fb8556)) (q (w 0x14dc3ae40f381e6 0xe3c12a8a508437 0x1aac376823b0b8a 0x1b54369896f0c9a) (w 0x1a1c36543458ab6 0x16d42b7834503ee 0x1d441c4869307c2 0x1d343aa87430ebe)))) (q (q (q (w 0x3cc04582fb0bb2 0x46c24680f3918a 0xdb40008023015e 0x5e4161829285f7) (w 0x277c1648757052e 0x22c11d891b0cba 0x150c3e5438f83ee 0x1bbc355849f0b8e)) (q (w 0xaac4ef865f0cca 0x1b2c1c7874708aa 0xbec127827504ee 0x2bc01180010236) (w 0x255c0a5876685f7 0xb9427e85b8871f 0xbec011838e87cb 0x24f407a849c85f7))) (q (q (w 0x285c30e85510d4a 0x81c4a281ea87db 0x32450b83ed0c3e 0xa4c148848d105a) (w 0xf9c08241eb852e 0x3bc211849d0752 0x187430d89450d4a 0x32450b88fd0c3e)) (q (w 0x7ac045848d105a 0x46c084815d008e 0x12543c040ef8ec6 0x27fa077caaf01de) (w 0x3bc3e84105939e 0x8c00080af05f6 0x16d43688356815f 0x27c421183e10d3a))))))) (q (q (q (q (q (q (w 0x44401840ef8712 0x277407a82d683d7 0x2564161853d0a76 0x1d7c3a1874d0bb2) (w 0x1d44139802b0412 0xa5c15582930522 0x91c0558ad681eb 0x9cc2ec82090d96)) (q (w 0xbee10d802a8587 0x164c1e180191425 0xd5e13985d90b6a 0x75c33d81871045) (w 0xf8405589170496 0x14f4139811b06ae 0x30c24a815d0056 0x46c139848d118a))) (q (q (w 0x8cc05585b48753 0x17643658291048e 0xea4490423384e6 0xbec24a82330056) (w 0x46c24688c501ea 0x14dc43540f583d6 0x16cc0c3899083d7 0x24c20982c10496)) (q (w 0x1764104820306ae 0x9cc57042c184e6 0x4440ae82c105f7 0x176406480ee8223) (w 0x7dc3b1884f01df 0x52c3c08aaf0583 0x8cc139811b12ae 0x3d408882c310de)))) (q (q (q (w 0x8e0008023015e 0x187435286c10fed 0x304070810b0fd6 0x1fd429987f6815f) (w 0x5e40d587f48223 0xac01c82f10a76 0xa4c3dc87070fe2 0x22c1468707015e)) (q (w 0x1e744ff428d8f72 0x1c1c14682970186 0x8a4106428d8f72 0x1fe434983e10b6a) (w 0x1ff42ec87eb051a 0xa363dc876d0116 0x1ee4127879d01d9 0xb0c246828c8587))) (q (q (w 0xa363b6870703ee 0xa34161c447150d 0x1e74178428d8ffa 0xadc26882c30f72) (w 0x2bc14682910566 0x1db438387b90116 0x46c0a281510ffa 0x22c2146c957015f)) (q (w 0xe1c199818d07ce 0x8fc24e82af055a 0x1a9406188cd084a 0x187412789450bee) (w 0x23f41cd861f0c42 0x22c22a80c9142e 0x1fbc08d81f7150e 0x1ff43a587e70f12))))) (q (q (q (q (w 0x1a7c0dc81ec831b 0xccc1f387f9043e 0x109424e83870712 0x251437786a5119a) (w 0x285c47e861f0c3a 0x11543f387ef0192 0x46c0c68a870116 0x1db43fe874b0b2e)) (q (w 0x1ee4057828d0296 0x2b2057c0230002 0xe2401e80c114e6 0x46c10482030ff2) (w 0xbec3fe84470fe2 0x1fac070803c815b 0xbec10187f1015a 0x2bc000815d0eda))) (q (q (w 0xf624a80230e0e 0x8243fc80ef150d 0x1db4139811b03ee 0x5443a584550296) (w 0x2b61398ae10ffa 0x401180af007a 0x8e0f280da8003 0x285a000c0011475)) (q (w 0x21a43ae83e9139e 0x27fc01c86fa807b 0x226c33d40af942e 0x1d1c4e487bf093a) (w 0xfa438e40db926a 0x1d740778866831b 0x7b606489d081df 0xab601c82f106d9)))) (q (q (q (w 0x256410381790056 0xace3a282af8bb2 0x4161f0810506d9 0xab40bc82290b6a) (w 0x8a62ec89590072 0x1b40b084df1545 0x10b415183cd006e 0x78c4ff8a39047e)) (q (w 0x199c313864d125a 0x127404586af0d4a 0x2b1a01bc3e106da 0xdc036c5b50782) (w 0x7dc2ec82b30452 0x31201bc4410e8a 0x8d451c802b09e6 0xbc415482a502d6))) (q (q (w 0x81c0bc80510312 0x1bfc38485d912b2 0x14638187450e22 0xe241f086630689) (w 0x1c6c04785d90d26 0x1bfc38481f700a2 0x1104381808b0e22 0x15441574037806e)) (q (w 0x1a4c1f0806c80a3 0x14422085d910de 0x1c7c045848d105a 0x46c14680370fa2) (w 0x3ec07b82930882 0x21a201bc00102ba 0x1b612c80518a6e 0x7dc015803901da)))))) (q (q (q (q (q (w 0x27fa047c11b006e 0x1abc12986270092 0x123424e8a8f02fe 0x9f404787fb07d2) (w 0x3a400084410236 0x2a2a024c03702ba 0x46c1e28049126a 0xdac4bb4049806e)) (q (w 0xfa412c8644811f 0x1ff43e888710116 0x11040fb80370092 0xdc55b811b0002) (w 0x126246847c806f 0x401b817f82a2 0x123c23e40378ece 0x3dc1484207828a))) (q (q (w 0xdc024822981f6 0xb3201bc001040e 0x8ec48d865d133a 0xa4c0c781f70116) (w 0x57414680fb01ee 0x93c00082070236 0x5fc01b827704ea 0x10ac23e417f8002)) (q (w 0x9d40bf82290d96 0x6320bfc0370002 0x1aac015849d0072 0x22c076823b0c96) (w 0x199c22e82cc831b 0x1c0c49a849d0d5e 0xf140a8818d0f72 0x93c00084410236)))) (q (q (q (w 0x12401b817f03ee 0x10ac0cb40498002 0x7c20bfc22908fa 0xfa424e86af0cce) (w 0x3c41c982770efe 0x54407b82930dfa 0x1db4220811b01f6 0x88c0248769071e)) (q (w 0x4103803702fe 0x1261e08592806f 0x14ec01c8aa90fe9 0x146c24e86af157a) (w 0x67c4ee81ab0056 0x16cc1f080ab0496 0x165c13987a70b6a 0x12422085d90236))) (q (q (w 0x3ec1498151006e 0x2412024c00101ee 0x2ab438e40f187d2 0x241455f418d87d2) (w 0xdc00082070236 0x6343fd418f82a2 0xdc0a8818f07d2 0x63608d8001040e)) (q (w 0x63438f80f110e1 0x401b82070236 0x78401540f182a2 0x80c4da81ab031b) (w 0x12744598878831f 0x46c0c783e90902 0x3ec14981510882 0x9bc127800101ee))))) (q (q (q (q (w 0xdc024820901e2 0x65e29d87f4831f 0x63c26881ab0221 0x3dc07d82930406) (w 0x124078826f0002 0x3d40564049806e 0x4103815d006e 0x2b4160886e815b)) (q (w 0x9cc10484410236 0x2b60008049006e 0x46c078c1c5045d 0x81c024815d006e) (w 0x277a07ac0ad0002 0x21c43b082ab0326 0x3d412780270ff6 0x81c02484410236))) (q (q (w 0x3c2024c0ad0002 0x11f40ae842b0466 0x46c024822902fe 0xde01b8001040e) (w 0xdc00082070ecd 0x13ec43a40019476 0xeec18d8416806f 0x1a4a024c5b50b66)) (q (w 0x14dc56140ad888e 0x1ce207ac02b01e3 0x10e439340fb8a6e 0x268c39541119306) (w 0x20c391417f9306 0xaa0c7c3c50e5a 0x75c16640fb81f6 0x716531820c8327)))) (q (q (q (w 0x3de15d80f715a6 0x7863a2825b02f1 0x23ac0d5858110c1 0x9d42da41f18bb2) (w 0x88e2ec82078b1a 0x12342ec80f701c9 0x78207bc001092a 0x17640e241e18446)) (q (w 0x24ec0f08292838b 0x8320f0c5d90576 0x88c2ec82770c66 0x8ce3a28178845f) (w 0x176449d82538526 0xab62ec84d2851b 0x5e415c80f70519 0xab40008223045e))) (q (q (w 0x160457a428d87c2 0xace53a81c4855f 0x104c1598a7515a5 0xaec49d81e10567) (w 0x8bc0bc41e18bb2 0xd3c45a422f8446 0xd3c46d42c194c6 0x1d1411742c395a6)) (q (w 0x3ba178c5d91276 0xb0c10640ef8a6e 0xa4c178840b0582 0xb0e000848d0bb2) (w 0x194a117c2ad045d 0x13ec25f8ac50a4e 0x12442c08a2115ea 0x17644ac840b091a))))))))) (q (q (q (q (q (q (q (q (w 0xd160f3886685f7 0xbec07784490435 0x8bc059895902f2 0xb0c15c82b50516) (w 0x46c2ec81e101ea 0xac07b81f70002 0x16e427e82328167 0x1abc333896b049e)) (q (w 0x7142208a75093a 0xa4c01585d90446 0x54437e82b30576 0x12543ba811b0576) (w 0x224065862481df 0x1a4c29d89f1083e 0xb04198877d0712 0xa4c178840b158a))) (q (q (w 0x1d943b4802b0bb2 0x127435289030eea 0x32e3b887410892 0x71648b81e70ef5) (w 0x1d0422480cb052e 0x3dc059877101de 0x1254015848d0236 0x298a059c28d0002)) (q (w 0xfc24e87f90882 0x188430e89270d4a 0x544383803913fe 0x32e045811b0576) (w 0x3be50b8449139d 0x1ee43f580cb0e96 0x2cc065c11b0eda 0xac24685d9051a)))) (q (q (q (w 0xac51b8001092a 0x9dc2ec83e48167 0x6bc0bc8527158a 0x17542e981bf0b16) (w 0x8a4147893b15a6 0xa4207bc5d90576 0x78624a848d01ca 0x160449f89c713b5)) (q (w 0x125401842338bb2 0xa2e52785128063 0x173426084fd035e 0x271c0ce85b90b16) (w 0xc414a817904ee 0x17640f082b90466 0xf84018c2ad0446 0x1d0422481c4833b))) (q (q (w 0x3dc01841c58ee2 0xb2a018c0010166 0x249c32e803f068a 0x22c51c86210c3a) (w 0x160429f856a8467 0x112a13bc48d0922 0x112406489170466 0xac07a82770436)) (q (w 0x176406581c5052e 0x1254015848d0236 0x28ac50b40cb852e 0x1fb440f87c10ea6) (w 0xa5c01880cb0ee6 0x674015848d03c2 0x405980f7092a 0x2b444ae40318236))))) (q (q (q (q (w 0xdc441340b38bb2 0x46c0598441093e 0xdc4ee40b38e1a 0x79431d86af0166) (w 0x46c3f5870d018a 0x16e44ac802b091a 0xe2402640b38bb2 0x14dc38c88670072)) (q (w 0x7dc015811b03d2 0x17642da856f0412 0x544059802b0a32 0xf84490804d84e6) (w 0xac51b84950056 0x2b62059c0310002 0x1abc24e895d0882 0x3de01c87188197))) (q (q (w 0x146408d85370c76 0x46c2ec81e90196 0x286443a41c58056 0x256402680ab038a) (w 0x28dc0a882730bb2 0xc400080b30056 0x28cc24a802b1242 0x195a026c03104e6)) (q (w 0x2ce24a848d0356 0x2b2c14541c592ba 0x2b7427e895d0982 0x162c2dc820912b2) (w 0x7862ec82730b6a 0x27740e2c2b90389 0x1764139895903c2 0xa2c2938ac483c3)))) (q (q (q (w 0x256450c84c112ba 0x102c20982090bb2 0x2ac0e2827303c2 0xc4026800103c2) (w 0xc601882731466 0xac026c49114ad 0x1d42018c03103c3 0x8ec06280eb02a2)) (q (w 0xfa412c808b01da 0x1dc441587bf0fd6 0x96443440eb8236 0x79401c89510467) (w 0x9de04585370e32 0xac08d828d86b2 0xdac1b7806a8567 0xf34250817d070e))) (q (q (w 0x249c352823f0796 0x27fc310861d0bee 0x1ee41f480390116 0x1fbc3f387fb0e0e) (w 0x7dc015811b0566 0x167c4cb849c80d7 0x199444a86ab02fb 0x9644c782b38cc2)) (q (w 0x1da43bf86fd07d2 0x54415d806b0eda 0x3ac000811b0bb2 0x1254015803103ee) (w 0x9643b0406b891a 0x17ec32e8a17059a 0x77411f864b1236 0x3b2160c08b03ae)))))) (q (q (q (q (q (w 0x7dc29b82c10466 0x984153816a81db 0xd62130c2cb04ca 0xfa407740ed81da) (w 0x1fec3a587b90583 0x13c43bd40ed81da 0x112424e86af0cce 0x1dfc3a083e904b2)) (q (w 0x1ac076876d0ed2 0xac246811b01d6 0x1ae0fb8031092a 0x199c31d824f12d5) (w 0xb4c2ff40eb83ca 0x1ae435d86370c5e 0x15bc2cd8a71098e 0x1114221836f0ba6))) (q (q (w 0x1b9c24e88af0882 0xe407586970d5e 0x176429b853d0e32 0x3d402880ed87d2) (w 0x146449082bb0056 0xb0e015811b02a2 0x1e4c403844905ad 0x21a41f4875d10ce)) (q (w 0x82429b853d0a76 0xb0c015811b01ea 0x1254018800100d6 0x96417b868280d7) (w 0x1f2c434808b07d2 0x14dc28c892110ea 0x6fc0d7850f092a 0x8a415d85d5051e)))) (q (q (q (w 0xf2114c02b0bb2 0x1dec3ae87cb0892 0x3c424a802b0a6e 0xa9c2fa403d8056) (w 0xb2c12a82510cea 0x79e0f384f106d2 0xc408d82290079 0x5e2114c06b0002)) (q (w 0x2732161c26f04d6 0xae405942f18572 0x3b607689208167 0x54415d851900a2) (w 0x91a17dc02b0236 0x11240f642c38586 0x1d5c04982c283db 0xb0c4aa884a8663))) (q (q (w 0x27c403d83850712 0xcc422480c903da 0x1642059c95d0166 0x17442ea856f0882) (w 0xfa405942c38bb2 0x125408d88a31242 0x8a407a82fb0056 0x4018849500d6)) (q (w 0x288c0ea82cc8003 0x188430e85f70cba 0x1c3c0a88753142e 0x1f04442808b1486) (w 0x28da018c7ed0236 0x23a000c02b0002 0x127c06983f107e6 0x1874355810d093a))))) (q (q (q (q (w 0x290c32e8665010a 0x295a035c039131e 0x6248802b0002 0x2aaa042c1730419) (w 0xae456f408f8572 0xa440bc82090862 0x2492059c5d91276 0x176417082e308f6)) (q (w 0x5b415c80b28453 0xa4615580c28167 0xb863ae82ab10d5 0xb8e3ae80c9104d) (w 0x5e2035c25900d5 0x3f438f42fb8356 0x76c38487110e0a 0x14ec29b8039018a))) (q (q (w 0xa7c0458022818b 0x1efc386882d0663 0x74c53d43458fae 0x1c643e5886b01aa) (w 0xd1629b83450fc2 0x1b3c1a7c29b074d 0x12342cb834486af 0xcc43ec43458056)) (q (w 0xd1441e87c10e1e 0xcc6000802b0236 0x187c38d8651130d 0x1c5c44480d5044a) (w 0x76c04587050e2a 0x14ec29e89c90072 0x21d4112895c868b 0xb340fc834e86d3)))) (q (q (q (w 0x1f2c3c988450596 0xa221a7c1e910ce 0x22c0fc823f03b2 0x19741b4834e83b3) (w 0x235430f861d0d9e 0x14ec07883450fc2 0x165c01585370a7a 0xcc408d88bb0b76)) (q (w 0x2482144c0011176 0xac1448331892a 0xa1c0e882ca8513 0x187c30e86510cba) (w 0x1f440ed80fc83a3 0x28e408687c30f76 0x1f844a680d503a2 0xac29b853b01ea))) (q (q (w 0x3f645d802b146e 0x7643ad82250fc5 0x19442fb829d0fba 0x230c30f862103a2) (w 0x1f2c06a853b0a7a 0xac29b87e101e2 0x54449088bb01fa 0xac08d84950512)) (q (w 0x96452140fd8002 0x1f94534870483b3 0x1c32144c7b70ed6 0x24820ecc82b03b2) (w 0x22c213bc49504ee 0x994222844306de 0x127445782990536 0x197435282cb12d6))))))) (q (q (q (q (q (q (w 0x24d40f2899f0c3a 0x1efc3b487030f9e 0x9dc3e187850f76 0x207a13bc495091a) (w 0xa2413b87730062 0xac08d848d092a 0xc600088bb01fa 0x254c461829d1479)) (q (w 0x22143ec8753103e 0x1234015808b007a 0x7d60e881f4807b 0x1efc06a8521053a) (w 0x1f043db89350e8e 0x123445d802b007a 0xfa412c8a9a807b 0x1dac3b8829d0892))) (q (q (w 0x1d043bf87730ed2 0x52c45d848d007a 0x46c07e803102a2 0x1f82018c8d10002) (w 0x3f6015803d8a6e 0x74446a42778002 0x21ac14f80f101aa 0xac08d80c50a6e)) (q (w 0x9fc54f8866818b 0x188c367863903be 0x2354242817b0c3e 0x88c078856f12da) (w 0x9cc2ec85b50c66 0x1104089427f8a6e 0x1a94065849d02f2 0x121430e8627052e)))) (q (q (q (w 0x8dc078885711aa 0x14f429b85d912b2 0x9fc1f080ab0496 0x31438c81e50072) (w 0x9cc015811b0a6e 0x17644ac8a788157 0x22ec055815c818b 0x42413b80310002)) (q (w 0x2ae0e8810c8003 0x35446481f50909 0x32e015853701e2 0x9cc08d800102a2) (w 0xac19882770062 0x110c45840019476 0xdac4b5849d04ca 0x13c32e86a506de))) (q (q (w 0xfa401c88d50c3a 0x1c643c98845100e 0x121414d829910d2 0x1c62089c02b0a6e) (w 0xb3432e861d133e 0xac29b8113049e 0xc408d80f1133a 0xac45d800104ee)) (q (w 0x1d741f485208063 0x76c143411390d2 0x44c078415d8c9e 0x742089c02b0a6e) (w 0xc2c07880d51192 0xc40a8811303ae 0x123413b811b0a6e 0x601588bb0002))))) (q (q (q (q (w 0x23540eb81db09c1 0xc614f80d503a2 0x166a000c0011475 0xaa089c4cb098e) (w 0x234400081f58662 0x7dc4be40018922 0x17dc32e823f0596 0x3da13bc6210c3a)) (q (w 0x8d207bc02b0a6e 0x12642114235888e 0x8944338389007e 0x22c027823510d6) (w 0x25743c98845100e 0x251429b881710ea 0x79431089270c3e 0x78c015896b049e))) (q (q (w 0x4bc086861d0cba 0x12740e9886a84ff 0x43430e86a50b2e 0x9fc3e541d3825e) (w 0xac29b896b0432 0x4bc086861d0cba 0x3d401585370e32 0x266c165427f81ee)) (q (w 0x43430e865d04fe 0x3dc0158537025e 0x12c1b7801684ff 0xac40b481b7009e) (w 0x179411a86590c02 0x18240b082a309e6 0x18843118277124e 0x30413e808b13fe)))) (q (q (q (w 0x78c0f280cf01a6 0x4bc4b58219049e 0x5e0158537102e 0x197430e89ff102d) (w 0x14dc09780a3002e 0x22c40b40178056 0x14dc097801711e2 0xdb438c802b03ca)) (q (w 0x14dc07480f704fe 0x21d200bc0f50056 0x28e139804b94b6 0x22c3df4017802e) (w 0x4bc3df81d9101a 0x205c097828c81ef 0x2a5424e41618a6e 0xe407586af088e))) (q (q (w 0x3d4435812f0056 0x21a20b4c02b0a6e 0x5a415d80f101da 0xac29b848d0212) (w 0x58429b8817025e 0x14dc38c802b002e 0x30407940178056 0x22b4435836d03a6)) (q (w 0x3240f740ed825e 0x290c04587470fa2 0xe409780ed049e 0x1e405c40ed8a6e) (w 0x16d42c58ab30006 0x1d72079c5d90446 0x5861f0836d01de 0x19743a3861d0cf5)))))) (q (q (q (q (q (w 0x4bc521896b0116 0x58407941698072 0x3d40768169049e 0x123409780010a6e) (w 0x1c62076c0170056 0xf9c1f1865d03ce 0x1124077861d11fa 0x1bec04580af0192)) (q (w 0x1c2437f87110e06 0x4bc01580ed0e1a 0x3b60f0848d002e 0x36e3a3844901b5) (w 0x13c07785f50369 0x21343ca8761054e 0x95412880231012 0x5a404580af04b2))) (q (q (w 0x8e01c81e5025e 0x206c3a7844900d5 0x8c3ff88110f16 0xb0437d4023825e) (w 0x36c011870b0e3a 0xac24680ed01ee 0x1b12011c017025e 0x13240dc82ab0e9a)) (q (w 0x21ac2b785c10b8a 0xf9c1f1836b0b6a 0x22b424e849f07c2 0x172424e404f8bb2) (w 0x14ec02780f307c2 0x9cc097802b0a6e 0x1bd4357848d01ea 0x4bc015803901d6)))) (q (q (q (w 0xf84079881c809f 0x112433d849d0522 0x9cc027880d0e9e 0xe407586af091a) (w 0x2752027c12f0056 0x21b442d8863097a 0x12741c2838907d2 0x86c06484490846)) (q (w 0x1abc350853d0a76 0xac097803901d6 0x9844b5406b81ea 0xfc41b5865d0ce6) (w 0x127424f861d07e6 0x206c3a784490cf6 0x1ffc408878b101a 0x3ac357804f00d6))) (q (q (w 0x4bc01581e50072 0x14dc38c404f891a 0x5c011802b009e 0x19c436140178002) (w 0x170419c852506e6 0x187c06186ef0552 0x171419c86f08047 0xa94037404f8b82)) (q (w 0xccc165823f129e 0x19d4333864d05d2 0x13c2f986f50cfa 0xb44169833e80d7) (w 0x58c51640af859e 0x2bc027806b0dea 0x22c51c80cf108a 0x21ac2b780230f96))))) (q (q (q (q (w 0xf8424f85d90b6a 0x4bc24e83e307ce 0x246c51187ca80d7 0x30e12782cd0cba) (w 0x14dc023812f00d6 0x75c01d853b0a7a 0xeb2035c02b03ba 0x170405781630992)) (q (w 0x15bc154808b047e 0x17642da886b0f96 0x2be10c824f025e 0x8fc169838900dd) (w 0xdb4216808b1472 0x86405780c987c2 0x24b437782cb059a 0x1a9c33386270c9a))) (q (q (w 0x4bc03586af0d4a 0x7740eb803b0a6e 0xccc4f1406b8056 0x8fc211842502c6) (w 0x9dc4a285f70182 0x210a057c61f0c42 0x834057828f05f6 0x22c12980c11472)) (q (w 0x14dc09786330f96 0x7740eb803b0a76 0x176415d893b0056 0xf9c12d82230186) (w 0x4bc24e849f07c2 0xac0ee81d70a6e 0x94c2fc87ca8187 0x24ec29b825b0446)))) (q (q (q (w 0xb3410c80c90bb2 0x189c326892d0596 0x30c35786a50cce 0x9f4097806b0576) (w 0xac0ee81d70076 0x30e178817880d7 0x24ec061808502f1 0x104c56540858bb2)) (q (w 0x162c042825b12ba 0x2b4c53185d50ba6 0x111c43582bb1276 0x1bda042c5d90882) (w 0x15bc4ff861d0046 0x4bc2ec85b50f96 0x7542fb8a228047 0x3264ff89510c42))) (q (q (w 0x1f2c06dc12f0116 0x72a075c537049e 0x8341c4828f03e2 0x18cc12980c10846) (w 0x8c43582bb0446 0x1a944a2849d07ce 0x1f2c4ff861f0c3a 0x414156825b01d6)) (q (w 0x14ec078808500d6 0x4bc01585d90a6e 0x247c511406b808e 0xac0358a56810b) (w 0x23f41f380ae80d7 0x21142248a1701de 0x22c097875d05c6 0x14dc0eb81dd01ea)))))))) (q (q (q (w 0x2be015803b091a 0x3ae1f0822f0339 0x8a057c0af06d9 0x21ac082849d07ce) (w 0x1234023812f115a 0x8e015853b0a6e 0x1d7407781c501d5 0x14dc06d824f0046)) (q (w 0x27fc30e86a50056 0x1ac05780f5025e 0xac52b836d002e 0x4bc04282cc8047) (w 0x75c0ee8233008f 0x36a035c02b0a6e 0xd64015806b00da 0x1922011c0230056))) (q (q (w 0x43c4a8862103aa 0xac0118a5680d7 0x123408480e48047 0x2be0518022810b) (w 0xadc0c389e50329 0x9ac0498179049a 0x15b450684cd04de 0xfa416b40eb8412)) (w 0x216c42c8791100a 0x1db 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160268906649),(11,4543811937159926575362931851534367),(14,65288783422205408773849233),(16,401423),(17,4543811937159926705972268847603743),(19,23021416385296395543789635793212015863045710077984),(21,46),(24,37782289463144991374442527),(27,16712016041),(30,12482723887),(31,12618090910408166268950),(35,240186664156269352916145717279),(36,633900564749405747211666915480),(37,12349530265),(38,14965981231),(39,517249969260297448407461202620828797698114),(40,16643981359),(42,34760233285634986286137366),(47,77380440032896890051510454),(51,626472622208501129055070486728),(52,2072801),(53,160949132097927575430135726094),(54,1116928445541441583),(55,34456821090472030252523530),(59,66498742218954119836795020),(66,122606016749599),(70,10738720921),(71,1139539910891774106),(72,1157564208898793578),(75,12987052816778589241376),(78,136904701657289),(81,16711606425),(85,160950341171321142648986877966),(86,309519770017737215563647942678),(87,5050874655852376278162394023731231),(88,14020088509750865256508),(89,626472621507308656729961898138),(95,75263159357832243644145800),(97,76473302874239765086355624),(98,76473745663671320272371869),(100,1764730584649793254458840997609486),(101,552176874861192803804699164703),(102,12765561280206010277917),(109,240186664156269352916078551054),(117,601704753445912548184853520431),(118,41210976781940934133328019014474719264),(119,240187873930778806523334483997),(120,14966013999),(122,1826906),(125,1245208),(126,1523770),(128,66498447071048940483936400),(129,136355079848121),(136,1116992773347090489),(137,206716307021912),(150,123155906691105),(154,702614872478982169),(174,15237280853300479213583),(178,194620672491619),(181,14905419600110310195234),(190,62480855843973303023194247911203864608),(191,136349642858551),(198,16644915320),(199,6715326495140123959319),(201,11806208971939372072975),(202,15705358383),(203,15703998511),(204,125732122414916735919767560),(205,9445854489055267061929),(214,16926990841650492131713038),(221,102816283992218),(232,86742825904327641916506138),(244,9664077871),(245,16912449583),(246,29319808829410534100279318),(249,1450128),(250,1826846),(254,1679563),(255,11289920813158069854226),(256,11289920815357093109778),(258,1121529913046130869),(259,9445872513348709818521),(264,107),(271,517249969341432039186687935647780430217282),(273,9335174020214291865753),(274,9335174031210683621558),(275,116560246309013),(276,9335083948771970334876),(277,102816753819818),(280,32040297801471359153487882),(281,1116954284601581623),(284,11437499272096421175334),(303,11806208973589042167833),(310,1121521114201645228),(325,8707921674062834335944),(343,76473745663672971553325268),(345,6511287384543794932173713237803040),(353,5132034004826966281024585375088672),(355,9298217483320551882939),(363,156547503123621811077211596800598703620128),(364,14794739153262386675778),(368,1134992875521056829),(369,981870488190181403),(372,179227241021511),(380,1040453574210543766),(391,127007620407462),(393,846818089928944044966125699159),(395,136355079921832),(400,9150625517433354133702),(402,74962366992199753001402566),(403,284753715345052483775252078606),(410,12618009843415447429145),(413,1445673074652561422),(414,14630608986),(419,122060287959190),(424,5192923322692562860233022061576336),(425,15704965174),(426,10738720918),(427,312047773552587670560736622804410028472342441481355298),(428,12214255663),(430,118211460284561),(436,139104933011638),(438,1490998),(447,1026944424327389329),(454,401447),(456,9482639882013656686742),(461,26296202859679909463449626),(464,37782510927659966457446429),(465,9445854496202025271449),(469,1121529913046376658),(478,133605831155925),(488,77380587624863328481271981),(492,73148203422957272563351750),(510,1026944424662982860),(515,1121521666642092236),(518,29319698112917294823981078),(534,12617969311018801094687),(535,121510397894811),(550,9445872510600199233693),(557,1026924631305846952),(559,1094503917571096746),(561,1139536064883155144),(562,1026942225773822109),(563,14020088505352482938909),(564,125358755201166),(567,633894217187867485655878836369),(569,633900564159114441001941598365),(581,53199119357155448965939336),(589,1058467971981254798),(593,12617969311018800898073),(594,2040033),(595,11437499272096421175318),(605,14430126230),(607,15705358563),(608,16242229475),(609,16242262243),(610,117269494144196338226946082),(616,98967590600768),(617,140754200338648),(625,511805285337479959051515661745160391819330),(628,1040455769877454919),(632,11806425149669892284448),(634,1026944424931295389),(635,13282160193960348811304),(639,128108541313192),(640,136355079848104),(652,524335),(655,633894217187867485659100414109),(657,129207314809030),(658,13429734148749316948012),(660,1139539913509134509),(661,309519768837001462063827255318),(663,1094503917571219669),(664,138554371571884),(668,284753715345052498618726211606),(671,119861331804371),(672,2097367),(676,931027628072796158036596424736),(687,125358554357905),(689,3579060201952221806617),(694,1094498968896454834),(697,13872496542212319518776),(698,309521584070535900715809177632),(701,13724918087124272185396),(703,77379665184065855450980497),(707,1589821252104241226),(708,1139544311555645621),(711,9187582055974079889589),(712,36574286124867380446691360),(714,623996742166823858302160109778),(716,1135036313882026188),(722,27506309415048039130251290),(726,15503999159),(727,15638143161),(728,8486213926217247629345),(754,1751936541212688394),(756,1769950939722170378),(758,14315123789751604543522),(759,2312442300355490579888528234397714),(760,1823994135250616330),(762,15089887040847405711394),(763,3449143),(765,3514655),(766,3547451),(776,3449113),(777,3514649),(778,3547417),(782,3383583),(786,3911052058432072990730),(787,3547423),(792,3187043),(793,9445872513350522044600),(798,3186995),(801,9445746397716004733073),(806,3547447),(807,3383611),(808,3416379),(811,8043627195683057156252),(819,3547457),(820,15571148983),(825,14942313105852063088706),(826,15052993570294320398402),(827,6957500395825312273116320831569952),(831,32040223946946570214768650),(832,14430109841),(833,571996609764109550677930729494),(837,19647258443765338347929626),(839,1135011021960126620),(841,284755528881373903497283764246),(842,3514711),(844,19647073926779507122053142),(845,1139547611231781084),(849,73148203422956722538987670),(853,3514721),(854,11585118278274758623261),(856,68916963058805820916039834),(857,11806208973589243494429),(859,77379554490088964238844049),(867,1094498968359354550),(868,1917040),(869,9298001285247925452954),(870,1062978719843827884),(871,3416435),(875,8634076145473738555534),(878,1040456872677785742),(880,1040422783455182984),(881,999917878962077863),(887,3416445),(914,11806208973588706598929),(918,963870386016215063),(930,12550774955),(947,1294366),(955,1099011913835569335),(961,14430150806),(972,65289853522526062886723734),(973,129207784521914),(976,127008761372838),(977,633901773675225360191439995036),(980,15369691238),(981,1094503917571063974),(982,15503999119),(983,127008760971415),(985,133055739773139),(994,1026944424931369117),(995,981870488190722141),(996,981834200615673881),(1033,963869287847886934),(1034,999908529421934734),(1066,1917158),(1081,1058467972183072966),(1082,230),(1083,125359158403281),(1085,122059348320398),(1086,8412715214940023603353),(1087,1585381974309830688),(1089,1445673074652561430),(1091,1117015863091658841),(1092,10551947470165694996502),(1093,5801383230797183359292692140400662),(1094,1589806406348177440),(1095,15503851679),(1096,1292568830941724704),(1097,102816283074587),(1098,3449209),(1099,36573843362462369216593952),(1102,1094503917638443206),(1103,999917878962077839),(1104,14497276112),(1105,2031736),(1106,15436873824),(1107,121510666354899),(1108,1026940026482163865),(1110,1135026963334570077),(1112,2028448957264014187371642338213922),(1115,122059750949031),(1116,2482463),(1117,1753174),(1118,129207382008018),(1119,11437274089915626496022),(1121,86441553801713007995387935),(1122,1135030266030686301),(1123,8412715216040072102030),(1125,15436562490),(1126,12765709898993713274909),(1127,1884224),(1128,64),(1129,11806461178467179749408),(1130,10551947470165694996494),(1131,86441775180659589822799886),(1132,1040440377856114857),(1134,1157548812581085326),(1135,9482639851224109817998),(1136,11437526296992653131814),(1137,11806479192865622130736),(1138,15436333086),(1140,102266998014131),(1143,1139547611231568050),(1145,1715924790516842528),(1146,1139513522008596634),(1147,127008090284242),(1148,55314591967526261657600136),(1149,2892097),(1150,29319845686869884500394006),(1152,16980582622),(1153,3383643),(1155,2842939),(1156,136351858401432),(1157,1026944424931451089),(1158,1139536065151565984),(1159,127008023118026),(1160,1139536065151107225),(1161,1139536065151606984),(1162,1094503917571219657),(1163,29319845722916825407553568),(1164,125359426797777),(1165,3383607),(1168,10603585566),(1169,1292563883072208918),(1171,3449175),(1172,2810143),(1173,26599578080260235488083990),(1174,3383639),(1175,3088727),(1177,76472970805842434749710536),(1179,2892119),(1180,14315123807345938333762),(1181,140754468774076),(1185,2097377),(1186,3416411),(1187,9482747978299311702166),(1192,19647110820264355939139598),(1196,140754200338616),(1197,1008921229120831632),(1198,234),(1200,15705309280),(1201,1117015867252736089),(1202,1121529362753708233),(1203,123159598211216),(1204,127008492880014),(1205,11806208971939372072977),(1206,8929061902373466046630),(1207,3383667),(1208,3039553),(1209,3039543),(1211,247613398103517356855681761290),(1212,247607957051759260403119570954),(1213,13872496542762679066649),(1215,122059750563982),(1216,13651153631026661179442),(1218,1008925627905581208),(1220,122056529404054),(1222,1058467972921213070),(1225,129207314882773),(1226,10551947485558790660121),(1228,1693481561116835896),(1230,9664208945),(1232,9482639885861947449486),(1234,11208482970),(1235,1139547610359202005),(1236,1026944424931451080),(1238,1026942225639629000),(1239,122060220809359),(1240,12282306713),(1242,1116991675178483832),(1243,13872496542762007986201),(1244,113643639274792352479641625),(1245,1094477526070509718),(1246,9445746397716005068960),(1247,846818694760842776950768074774),(1248,133605831188693),(1249,8966135555399117086874),(1250,77682782163752040904728759),(1251,1153058410180837545),(1253,1292581477406097430),(1257,10551929440923711389721),(1258,1094498968359362743),(1259,2842911),(1260,1099011915513651410),(1261,124806650757288),(1262,8412557571359201657000),(1264,29319698144468883111936022),(1266,8966176069101918019757),(1267,1026944424662892697),(1268,29319698112917294823981070),(1269,1896081970556502072),(1270,127008023134358),(1271,12765709902292852490266),(1272,29319845736440270149648410),(1273,1040453573673566409),(1274,14899871946),(1275,1135040155125457008),(1276,103367400738063698075312153),(1277,8191345281055143190685),(1278,68915671624569631903293594),(1279,10551929453568162258958),(1280,1396214294534086678),(1281,16926990841650492131721238),(1282,1094478076094898346),(1283,26599578080272879938953242),(1284,240186967199489069562191888409),(1285,109413756493990),(1286,133603213639863),(1287,999887088878010513),(1288,103367622207080622914215958),(1290,12349530255),(1292,69823878640316744065187990),(1293,15571149026),(1294,1589839395724034140),(1297,11437373169657520111647),(1298,133605831123122),(1299,999917325514956945),(1300,11806425149670160719904),(1303,11806208974138932191257),(1305,12349530290),(1306,2097371),(1307,15033172015),(1308,10551929453568162258970),(1309,1835104),(1311,2515308503280075497729613917339700),(1313,19647110815760756311769105),(1314,11437373169657520209951),(1315,123160268374046),(1316,9445746397715535364256),(1322,1292583126337929242),(1324,1860102650487038022),(1326,1026944424662933657),(1327,1099011912292032595),(1328,127008023117899),(1329,9445872513350522077372),(1331,122406174417886809864421391),(1333,7896026205551489368087),(1334,633901773084934055631653503136),(1335,129207784661178),(1337,1292583676697788442),(1338,1139536064882999453),(1339,127008492880017),(1342,999901932352168093),(1344,1558357077675171922),(1345,9298276025712023183453),(1348,1094504467595583690),(1350,10588994101595125514272),(1353,62871706699349633019265160),(1359,13651113095329869389874),(1360,1117027414004367539),(1363,1089973926376063130),(1368,1094477526137757862),(1372,1089973376687325334),(1373,1089998115900416159),(1376,1121521666105204940),(1377,14966194266),(1378,1121521666105114777),(1380,73148203431966121018425546),(1382,11806479192865622130720),(1384,9445872505652396908717),(1386,222849156487367541195838472202),(1389,2329486767356351424437063343924869841002446768916767563810),(1393,130304678666394),(1396,1589821252104175642),(1399,1094478076094898330),(1400,1121529911972421813),(1402,9003105606939157643476),(1404,129207516225744),(1408,9335174032309725266120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c02081870dc1 0x3b607680f38032 0x3b422380f310b9 0x3b629d853d01e2) (w 0x3de42089dd1465 0x205c24680eb01d9 0xf444ae40ed8a6e 0x9ac16180c313ba)) (q (w 0x3ac025824f04de 0xfa42ec82bb1276 0x14dc076804d10d2 0x12e097802b091a) (w 0x5c01180af010a 0xb2427882e0809b 0x30e5068022810b 0x1302075c0f30329))) (q (q (w 0x6ac28a40ed81e6 0x3cc07b410595c6 0x3ac07681051362 0xac29e804d002e) (w 0x26d2061c0c30046 0x412013c813004e 0x82401380eb01da 0x30c137826b0d96)) (q (w 0x12c097802b0212 0x13400b8023015e 0x2d41df8226804f 0x640498a33017a) (w 0x2cc0bc40c38096 0x8a4061826f04d6 0x2bc025804d004e 0x8c00b8001091a)))) (q (q (q (w 0x21d425e895c802f 0x1f84018886a8047 0xac29b812f01e2 0x16d2025c017004f) (w 0x2fc562801f0b1e 0xd5c1cd401f8bb2 0x230c0fc861f03a2 0x1f2c422879310ce)) (q (w 0x16ec2cb812f06d2 0x35429d853d0a6e 0x14dc45d87e101e2 0x13602580170056) (w 0xaf400f84790ba5 0x7e2ec82750b1a 0x9cc4ac84fd02f1 0x1cc05a40af8bb2))) (q (q (w 0x28cc12180bc8167 0x16d42c582e5063e 0x9cc4ac8ac50b72 0x14b42ea40b58bb2) (w 0x2fe15f85d908f2 0x2fc06280b512d9 0x2d61398173057e 0x16e42da80af1601)) (q (w 0x9cc4ac8ac50446 0xaf41a840af8bb2 0x5e2039c5d900e6 0x176413989591362) (w 0x2bc23c8073017f 0x7c05f4073816a 0x2d42ec827312b2 0x5c000804b00e6))))) (q (q (q (q (w 0x32c01e4001809a 0x134139812f0056 0x36a000c0170002 0x187432e806d0326) (w 0x3c43e5812f1186 0xac45d803d0a6e 0x12e09780aa803f 0xbf413284451161)) (q (w 0xf34166849d074a 0x1a9414d82990796 0x18740e889270cba 0x4bc444840d0c42) (w 0x1e4c42280d507d2 0xb32026c537100e 0x77a036c5d90566 0x299c0d488d71172))) (q (q (w 0x17b40b5817b0bca 0x1b412782650496 0x4bc14b829b0532 0x12c0ae865c80db) (w 0x1b2039c12f0596 0x201c026807b010e 0xfa429b88450f26 0xac07880d500e6)) (q (w 0x14dc01387e11146 0x22ec000801f0056 0xfa40be401f802e 0xb1444a86a500a2) (w 0x12c310861d052e 0x75c07880d511ae 0x14dc01387e1003e 0x22ec097802b0bb2)))) (q (q (q (w 0x624880170002 0x28ea00bc26f0039 0x12543b840018002 0x43b3401d891a) (w 0x50c37d4001892a 0xfa42d0401f8276 0x21dc07f402784b2 0x102c03a80b88097)) (q (w 0x7e41c4855c809b 0x211440388b080db 0x82c2b440738f26 0x35c06c85f08157) (w 0x2d629e87f2815f 0x1d2a000c00111a1 0x48c07740b98246 0x30e0a087f6817f))) (q (q (w 0x31609781290e55 0x32e09781410e45 0x5e206bc84702f1 0x15bc54f40d98e26) (w 0x117c0df8a8881b7 0x3b600489ba81d7 0x1392077c2df0831 0xbcc46340f7899e)) (q (w 0x4163ab817881ff 0x57639c83eb102d 0x298a0b0c099141d 0x177431941698bba) (w 0x63e11b818e82fb 0xe8a0cec48d1319 0x124407f41a98bc2 0x6d62f0847281ff)))))) (q (q (q (q (q (w 0x138a0dbc12b1485 0x48c0f641bf8226 0x71609d83a08247 0x21a440b89f7136d) (w 0x3435141cb8e72 0x2641aa41d1935e 0x1f541f487d883a7 0x205c1f4883683b3)) (q (w 0x13644f541df90d2 0x32c3b641e18c42 0x4fc38340cb818a 0x1f4c0a08728827f) (w 0x111c47980b083c7 0x79622486928163 0x152205cc0b90ed9 0x1abc3548667112a))) (q (q (w 0x152c2a3889683cf 0x1d020f3c1e70942 0x2e605c813b025e 0x2c209dc53b0e6d) (w 0x295446a41ed853e 0x1ff422a874a83df 0x50c0a086f883e3 0x1d2c09c87068287)) (q (w 0x4bc3f8401f803e 0x1ac4291420d8eea 0xbdc2604219865a 0x86e196819d0f36) (w 0x12ea0d7c1af0455 0x2602111c783073a 0x16bc124422992e2 0x8be3d0856509d6)))) (q (q (q (w 0xc8211ac3b9016d 0x63c53540f781ee 0x94e09b86f8831f 0x96e099813d0df5) (w 0x1ce2129c2530e41 0xca130c719027a 0x9be02e80610386 0xb9213ac14d0961)) (q (w 0x8b403c4277908e 0x144a03cc0b7017a 0xb54118422d8696 0x9fe19e88248463) (w 0x1ee2129c25b04a5 0x3444f417f82fe 0x4ac09086fa801b 0x275c06a842284b7))) (q (q (w 0x4bc3fa42899112 0x1db2146c779106a 0x4763a5872b023a 0x1c3a148c1270e41) (w 0x50e0a18731027a 0x12d2148c1210521 0x286a14ec38102ae 0x1dca151c4cd099e)) (q (w 0x2e43f687530242 0xa9e491810a8173 0xab629b853b10bd 0x1d02158c1110599) (w 0x47414887230266 0xed41e08776823b 0xe040a784b48567 0x1d0409b86fc857b))))) (q (q (q (q (w 0xb0615c89e4857f 0x1da212dc25b057d 0x1d2a0c7c72d031e 0x4c50542bf8292) (w 0xb3e49483ce8587 0x742066c9070199 0x177410341d18012 0x98e13185f4840f)) (q (w 0x31e063833b0e49 0xb46248809f068d 0xb4e1d7806312ed 0x42a16ac49105f1) (w 0x18e03e80a700c6 0x1ec203ec53710cd 0x15c08342f18a6e 0xbc6178886680af))) (q (q (w 0x17542eb85dd1541 0xaae1558a2885f7 0xc2e18a83110a45 0x46c09c81610e0d) (w 0xc564d089428273 0xd9218fc03f0fd5 0x24bc4db43218dae 0xafa198ca110ae2)) (q (w 0xafe22387ed089e 0x109a19cc56f14bd 0x20c3dc433b8712 0x4440bf433d8e56) (w 0x53c15e8a6c82ff 0x11d40a484b0867f 0x7be06a81ee868b 0xd1e24a881506c9)))) (q (q (q (w 0x1a621a7c0991571 0xcfa1a8c07f024e 0xfbc251433f8912 0xda609389d286af) (w 0x199c31382c91126 0x121c000436b824e 0x12d43e284b086df 0x6c04988f886e3)) (q (w 0xdce223849c8037 0x12a086c8910219 0x28741b9404b80a6 0xe06000841680a7) (w 0x24421c7cac502f9 0x103c14e4393829a 0x27ea14ec57f1226 0x12541b143a1891a))) (q (q (w 0x2644dd43a38086 0xcb421287ea874b 0x4c4dd43a78646 0x45c07383150753) (w 0x125419680990232 0xd842558346862b 0xc5618a84950bb6 0x12541a3c0990231)) (q (w 0x14740d28516875b 0x6961508467050e 0x1bbc0d283a90fa5 0x127c35786a70bfa) (w 0xd9c04c81170236 0x30424a836106ca 0x4e443f8362834b 0x1a9424a83a50026))))))) (q (q (q (q (q (q (w 0x1d2c0d283a71206 0x1fb40f883ad0182 0xcb407387fd062a 0x1fb40f883ad034a) (w 0x39e3fe874b062a 0xe9c1b282f7119d 0xfac24e86a51206 0x51415f87ed0e56)) (q (w 0x45c3f4811b0292 0x37c3f5809908d2 0xd1c24a87f10182 0x39e3fe849501ce) (w 0xfac2508937007d 0x696574849e8273 0x6440d9821d12f1 0x2a41668063014e))) (q (q (w 0xd8c18889ac83e3 0x4bc3fb428786c2 0x35a15fc8370543 0xb2218ac2b50572) (w 0x220c16441f183e2 0x7f60fe89e6868f 0xbbc0e184f50065 0x10400c836300ba)) (q (w 0x12bc1a1837d090e 0xce1be848703fa 0xcc1be848713e9 0x209c06a87e08067) (w 0x31606287ec8387 0x2a4a0fec5370055 0xcb443d43438682 0xe960a489bc86c3)))) (q (q (q (w 0xe9e12b807f12a1 0x19a14ec5df0539 0xcd2033c409081e 0x16402b43a9925a) (w 0x16624f881e80af 0xb3e04582cf13fd 0x90c18d84eb10e9 0x13e443a431b8022)) (q (w 0x1764120831b0b72 0x1dcc09380c48637 0x392062c0cb0e62 0x2b44047846314ea) (w 0x15440f408f8bb2 0x42a1d6c839101e 0xebe3b7881d151a 0x1f61d7805500f9))) (q (q (w 0x71c48b805b1339 0x22b4347815b052e 0x1f406089fd0526 0x8240fb83ad0a32) (w 0x1f629b815c80b7 0x1ec078805b146e 0x314001809f142a 0x24c01585d912b2)) (q (w 0x3c202dc0990482 0xac047805b0836 0x12e426189db0356 0x21d427684eb09f6) (w 0x17644ac831b090e 0x90c12082030412 0x176c02dc0110132 0x28544c6895c811f))))) (q (q (q (q (w 0x56e02d80110482 0x1ce441383670271 0x21d429b896910ce 0x22ec0158a370196) (w 0x24c1208a1500f6 0x8240ad805b013e 0x1784047405b8132 0xc7c3f4405b80b6)) (q (w 0x32e0ae8836811f 0x20c20adc3b70739 0x265440b415d841a 0x3c43bd875d0e72) (w 0xb3432e861d0a6e 0x121c05c849103d2 0x9062ec8540841b 0x27042b3842915e9))) (q (q (w 0x1cbc040810e8487 0x1234248801d101a 0x121c1be81b4803b 0x10442dc41b582aa) (w 0xf3218dc2730bc2 0xd8a18fc3eb0106 0x22da1cec3650682 0x16c12543af8026)) (q (w 0x4c00889ba80b7 0xc3c2d585008027 0x2bba1e2c8d909d6 0x15a44e284350b96) (w 0x82419784bf13aa 0x9b42f143cd941a 0xa5407282bb056e 0x6742b68511140a)))) (q (q (q (w 0xe741b283c5079a 0x27c04c800906c6 0x4c5068209001e 0x1aac21080588577) (w 0xe1432e86651206 0x39c3bb811b010a 0x39446285a306aa 0x276c16082b70bc6)) (q (w 0x281414a822b0182 0x604506824f0a22 0x2c0ce83230056 0x1660098209049a) (w 0x1642b480911389 0xd941e683670a06 0x2c0c383af073a 0x283410482bb049a))) (q (q (w 0x12f443a40598026 0xf340c383c48123 0xd8c1ce83650122 0x177c4e280130412) (w 0x3b2009ca0d00b2 0x1fd2009c0130016 0x4c2ed40598a66 0x16e02d82448027)) (q (w 0x16a048c0450231 0xaa073c18104e2 0x47c38340ed89e2 0x46612d874b0eda) (w 0xaf208fc2410485 0x177c1a2422b8912 0x90e24483a48483 0xca048c4950121)))))) (q (q (q (q (q (w 0x49c1d3403382ae 0x31e09080c6852b 0x27b2033c41100cd 0xb1456d422f845e) (w 0x90624482408577 0xcfa10cc48d0431 0xbcc11742bd8bbe 0xb0633b83ca845f)) (q (w 0x276a162c3e90b21 0x174c15ac2b9056a 0xbcc07f86e28573 0x1f6219fc7a10f5a) (w 0x84c03741e383c6 0xafe15f877a8427 0x8ce3e582330fed 0x7260b481c90d35))) (q (q (w 0x10fa1a2c2591599 0x19fa1aac43b0f66 0x176425b43a58666 0x1fb409b870e874f) (w 0x17a00fc01f0ea6 0x1dfa02fc585040a 0x6a2102c72304ce 0x1fc448941a984e6)) (q (w 0xf364948356878b 0x271a1e8ca730215 0x1f2439743e58b02 0x2ac40d184ea87db) (w 0xfbc39141838306 0x6f450243f18efe 0x134c22d41bd838e 0x17740b4817d07ca)))) (q (q (q (w 0xfce0998752838f 0xc2e4c9830b05c9 0x71a204c30905a5 0x101c02441c78392) (w 0x16042ee838f02fa 0x1c64095877a871f 0x3da20cc7f7082f 0xb9207bc4e50b52)) (q (w 0x312210c52f122a 0x652211c11b03a6 0x123400984c30b5a 0x251c08144258056) (w 0xc3c0ce8009142a 0x61c17b8669146a 0x40e246832d13ea 0x9ea212c42510ea))) (q (q (w 0x92c00c81a10406 0x16da0d0c015049a 0x6413980bb0786 0xecc05b42038126) (w 0x20641b4873a8497 0x3e417d427b8efa 0xb7432b8293039a 0x68c4ee8501056a)) (q (w 0x2450a8511049a 0x61c4b4888f13ea 0x130c4808669099e 0xe7207cc0130b5a) (w 0xc5c1c181a3142a 0x19a417b8187061e 0x27d428680f8839b 0x240403481f3039a))))) (q (q (q (q (w 0x3e600985ad0986 0x1520e6c5ab00b5 0x209c434807b07de 0x286439c81f710ce) (w 0x68c4d888d90a6e 0x734267831702da 0xe24114416d830e 0x209c434841712d6)) (q (w 0x14dc38c886b10ce 0x2854126824f03ee 0x5b44b4888f0012 0xac45d80f9039a) (w 0x19a42d684b90bb6 0x4c468818705ee 0x210207cc875084a 0x74c096416d8a7a))) (q (q (w 0xe43bd41f38236 0xadc08342298e32 0xe6421783b901ca 0x1ddc10481bd0376) (w 0x16c2d384c304da 0x21540c386690b5a 0x1254212800102be 0x5e2083c0f9090e)) (q (w 0x28340c18909035e 0x19a42d684cf0986 0x57e243800105ee 0x41c07c802b032a) (w 0x219c193877a820f 0x14dc1148739102e 0x44b1802b01e2 0x3e424381f3092a)))) (q (q (q (w 0x41c0c382f70f56 0x15741c480f0832b 0x30413d88bb03ee 0x27f430e896f051e) (w 0xb34106865d056e 0x9b4127899d0356 0x12e40ca80e700b6 0x19a43d585ad099e)) (q (w 0x1254468818705ee 0x41c000802b03e6 0x3e643a80f9090e 0x20ac39e89f90efd) (w 0x209a083c81b10da 0x219c39c88170272 0x9140fb8537075a 0x108c4b181a30306))) (q (q (w 0x10941b3837d062e 0x12e407986690056 0x61c0d0807b0b5a 0x3e443a82f70082) (w 0x7dc1b586968307 0x1dec02a82671422 0x21a439c8817104e 0x258c3d5853710ce)) (q (w 0x60c4b4848702be 0x68425c807b0132 0x61c17b80f30b5a 0x1094468802b10ea) (w 0x80a0afc0f90082 0xebc1ce855f158a 0x60e020831b0002 0x54411382dd09fd)))))))) (q (q (q (q (q (q (q (w 0x231a05dc0bd0176 0x1044209840b0702 0x39c02081830176 0x16c07c801901e6) (w 0x9cc1618093048e 0x3cc015816d02be 0x1d1414740bb81f2 0x2640dd80e5056e)) (q (w 0x20402a4099849a 0x219c40b877b0196 0x82429b8ac30e72 0x121c04c849503ee) (w 0x73425c826d0bb6 0x61c33485ad00b6 0x2ec0af842510ea 0xda439c405b8056))) (q (q (w 0x1ce204cc77b0386 0x2ee3bd88371412 0x130a072c0230b59 0x39e2d680e50206) (w 0x27c17c822f0445 0x2ea079c1870922 0x2ee3bd80cb0386 0x1dec018806910d5)) (q (w 0xac29b87e1104e 0x3e429b841881f3 0xd3c468837d0056 0x3cc02d80e5030e) (w 0x2ec45d40f981ce 0x28c062802b0a6e 0x61c1a7836701f2 0x39c079805b01ca)))) (q (q (q (w 0xe2404089ca8177 0x209c3bd87390132 0x28c0fe80cb10ce 0x3940c3834f11a2) (w 0x39c079805b1176 0xf040d481588147 0x101c52484ad0a3e 0x17844398a7705ca)) (q (w 0xd3c05d80a3090e 0x3cc02d80e50986 0x16b427c84cf01ce 0x28e0c382f70cd2) (w 0x21d205dc00912fd 0xd0c1ae40a38146 0xbd4248887d0abe 0x5840ae80190082))) (q (q (w 0x24c3c184910236 0x2ce13580b281cb 0x1d405b83bb00ad 0xb40e0805d0abe) (w 0xbbc20a402d8916 0x6c00b801500ea 0x2cc01681790302 0x3940e980b902ba)) (q (w 0x46c0f980410032 0x92a00ac0930146 0x5421140178772 0x6e2468af8802b) (w 0x182016c2090ad9 0xdf402080190066 0x15e243829c8067 0x96c08d87570065))))) (q (q (q (q (w 0x1863a080b90522 0x2602059c00f0f5d 0x14ac32e83c712de 0x12cc52e84b081cb) (w 0x3ce02186dc81cf 0xb9207cc8fb1599 0x11407f4103873a 0x1ea408140ff899a)) (q (w 0x122408a410385e6 0xfd40f341598292 0x57e17b819c82bb 0x58624382870969) (w 0xbc20b6c37510e5 0x111449c41818f56 0xbac1d141838886 0xa0a0cac55f05ca))) (q (q (w 0x6860fc8239039e 0x6a639c80830f95 0xbc20d5c91b0c1d 0x48403041af91de) (w 0x9e2030c76711a2 0x1744296838f0002 0x17644ed82b50572 0x4862438491099a)) (q (w 0x3120ddc08301f5 0x49c37c41bd892a 0x4ac39141c18dfa 0x26da095c1c1027a) (w 0x1a5c37383570672 0x4f6178820906d6 0xbc202fc4bd00bd 0x154c10741c1872e)))) (q (q (q (w 0x73e2c282f0839b 0xbc20e9c56b05e1 0x154c26141f3897a 0x8262c082f08407) (w 0xe7a106c39505e1 0x160c178420f8aa6 0x8be4e182f0844f 0xf62122c59505e1)) (q (w 0x227417842478aa6 0x9364e082f08497 0xbc212dca2505e1 0x154c55d426b9512) (w 0x9ce2a98ac884db 0xbc213ccaf505e1 0xef4178427b864a 0xa3e2a98964850f))) (q (q (w 0xbc2148c55313ed 0x1b1c178429395e2 0xad62c482f0853b 0xbc20b4c16905e1) (w 0x15b4178417d82fa 0x89611282f0856f 0xbc2011c02305e1 0x3ac17840ab8156)) (q (w 0x72e2a981ca81d7 0x74215cc9d905e1 0x154c11141d18aa6 0x86e2a9821a8447) (w 0xbc2159c2b305e1 0x4c17842af855e 0x47e08f82f08027 0x19a161c553154d)))))) (q (q (q (q (q (w 0x154c0ad40678aa6 0xbae1d582f082b7 0xbc2177c55306a9 0xf9417841c98392) (w 0xbe621082f085eb 0xbc2083c553020d 0xb417841c7838e 0x48609082f0805b)) (q (w 0x9d202fc05f05e1 0xe9c25742758912 0x4fe0a0813e85e3 0x129a066c0cd0d59) (w 0xf3217dc65d1236 0x3ba18dc9d30712 0xd3403b40ef85b6 0x12c080407785ca))) (q (q (w 0x56403b82df077e 0x37c23082430966 0x11ba025c1490912 0xcac4fd407782aa) (w 0x40623882e481bf 0x1f640ec80bf0ed5 0x2fe45d87490fae 0x13743f984f909cd)) (q (w 0x1fc402a82e50972 0xfb40bf80a502f6 0x8dc253823f04ae 0x5044df405583f2) (w 0x274419408f811e 0x1b41e784b909b6 0x20c440f82e50712 0x1b3c04783eb12c6)))) (q (q (q (w 0x15432586470d2a 0xdb202ac8bb0376 0x3ec0f18055002a 0x11d423b846b08f2) (w 0x5424a8a7c802b 0x5623a811b018a 0x4fc02ac493144d 0x46c06280fb0fda)) (q (w 0x652047c01508ea 0x23c0a181411062 0x11e400a80c501f6 0xfca00ac47508ee) (w 0x4d43f6408f8282 0xe8a047c0fb011e 0x1c1c115837f0622 0x1d2c39583c50262))) (q (q (w 0x11b42ef811d0fe2 0x1d5a052c015011e 0x9ba099c7330266 0xc741bf811b0086) (w 0x23c08e8133057a 0x294099891304a6 0x54047846d08e2 0x36409b8104802b)) (q (w 0x103c486408f89a2 0x46c04781710202 0x23e00f846d002a 0x23c0bb811b1221) (w 0x2442047c015003e 0x5408d808f02ea 0x25cc036401f803e 0x1104160408f8472))))) (q (q (q (q (w 0x2a0c41d40a58d26 0x40629a884681b3 0x40608082a31081 0x15a082c09f0445) (w 0x120c35b40578202 0x24c05183f08267 0xf2c49785a0826b 0x19a43bf820509de)) (q (w 0xe1403d81350146 0x24c472876f0eda 0x4de1e982d0826b 0x8140ae4135826a) (w 0x161c24f413f8efe 0x50e0ce88548283 0x20943ef80d50819 0xd9c108896112c6))) (q (q (w 0xcbc1b2835f090e 0xe6410782df0302 0xb920a4c05b0146 0xe74101830f041a) (w 0x13b4246819d0176 0x5240aac1010012 0x1ec43a80090126 0x4d60078137026a)) (q (w 0x1dc1be81330a7d 0x4ac004848711ba 0x24c08080c5023a 0x1de09b88d1026a) (w 0x24e1be815705e1 0x1da08ec99d0595 0x440a140778022 0x4400781550012)))) (q (q (q (w 0xd9424389668267 0x60443a413586be 0x2409a832f026f 0x83c007839905be) (w 0x1fea09ac0110266 0xc8c0a041439116 0x4405d836506ce 0x3c09b41418012)) (q (w 0xe6416f832f026f 0x83c004801106ca 0x4d404980010266 0x284099853f114e) (w 0x4ce04a80a180ee 0x4da09ac4470281 0x228209bc0a107ae 0xf5c09b824712ce))) (q (q (w 0x506050849107a6 0x4d40a4c1fd10d5 0x7f441341359476 0x12441c2813502af) (w 0x14342e741358142 0x5664d385dd0f42 0x34c12e81f10fed 0x201c3c9873910d2)) (q (w 0x7f43bd87cb108a 0x189c30a8903084e 0x128435786a50cce 0x7f4443415d80f6) (w 0x12441b2832302ba 0x56451d800902ae 0x241b38365026a 0x1dc1c281330d02))))))) (q (q (q (q (q (q (w 0x4dc12383b502b6 0x28424883d307ae 0x31209ac00f0282 0x672099c1350266) (w 0x2841eb81330012 0x3c3d088548267 0x28409981c10406 0x12440048320826b)) (q (w 0x28409a813307ae 0x1c640db87f68267 0x93c09ac5370ef6 0x5fc09a413786fa) (w 0x4dc2da813586fa 0x4dc2f08134826f 0x24641db80950056 0x1dc03d800906c6))) (q (q (w 0x2841eb83d30922 0x250a004c1010266 0xf3c45d40778956 0xe1403d82e707ae) (w 0x83c0f9832e8143 0x26c007815509da 0x114008839d06ca 0x2643a8009092a)) (q (w 0x12441ea83fb118d 0xcac13940118202 0x404172413385be 0x4de08088a8826b) (w 0xff20a0c1011231 0x40446341558202 0x56e080824482b3 0x2b020aec10102f1)))) (q (q (q (w 0x40423241718202 0x5de0808ac482eb 0x29d20bcc10104f5 0x40423441958202) (w 0x6ee08086dc836f 0x24ca0e0c1010d61 0x4041bf41d98202 0x816080890a83c7)) (q (w 0x862106c1010515 0x4044d4420f8202 0x8ae08084f48433 0x157a11cc1010725) (w 0x4040da42438202 0x916080833e836b 0x582033c10100cd 0x40417c41618202))) (q (q (w 0x3ce08080f2848f 0xca073c10101cd 0x40418540338202 0x12e080804a84df) (w 0x2a2080c10106e1 0x9ee19b80a70812 0xa2e47b800905a9 0xa04522417182e2)) (q (w 0xa0612b8a2f06d2 0x4d20c9c2570325 0x6140c042a3844e 0xa2c1438244830b) (w 0x1e7a15ec49103e6 0x552168c8070a6e 0x124402d415582da 0x27c0dd40138026))))) (q (q (q (q (w 0x9ac1a582c682db 0xe640ad426b83e6 0x3dc0bc86e305ba 0x6040f985d90bc2) (w 0x3de17b80691286 0x1664196822d0035 0x8b60f182f082b7 0x8fc51180250425)) (q (w 0x189c3268a3913fe 0x4943b6421385a2 0x496095872b0e0e 0x4ae1b784870379) (w 0x8c2488287055d 0x21d211fc5d905ea 0x12444c2895d048e 0x16e2143c36f090e))) (q (q (w 0x17641438271006e 0x1fdc0f687e0806f 0x5240fe80cb106e 0x111c02941ed8922) (w 0x271c2b781ec80a7 0x7cc0cd41ed8bb2 0x9c611f81488337 0x8ec1c581630bdd)) (q (w 0xa940418257066a 0x58c0cd88ce82c7 0x1934496836d12ba 0x13240dc86af0d4a) (w 0xfac02983730162 0x17644e3856f0312 0x3ec13e84911176 0x8fc143803703da)))) (q (q (q (w 0x9c4095836f090e 0xde2438a3b01ea 0xb442228443147d 0x21a41a287e080a7) (w 0x2c643587f70f96 0x8f445d807b0375 0xb3432e891b1446 0x3d601a81dd03ae)) (q (w 0x90c25081e91119 0xfec439883706ce 0xbcc1f083ff026e 0x1ce445d836f05aa) (w 0x1f2c03d807f0116 0x1f2c4ae80f500d6 0x322095c8750466 0x13a064c08b01ea))) (q (q (w 0xdcc18283e30af6 0x187437786a5093e 0x58e16884470c3e 0x1dea0c4c2bd0d91) (w 0xbec359419b8542 0x257407b88748373 0x39c207822a83db 0x1ce4073c1530202)) (q (w 0x2674114810c8203 0x190a086c77b0056 0xe140d74153890e 0x1f84142842d03ee) (w 0x71c226829707c2 0x21ac2ee820902d2 0x209c22087c7088e 0x1884493861f0ca2)))))) (q (q (q (q (q (w 0xe1414485ee838f 0xb340d782150316 0x1fdc0d881f70592 0x93c06b8a230736) (w 0x177417a817d040e 0x17dc04588450f26 0x28e430e865d0c42 0x14940b3816281af)) (q (w 0x19cc28386c30db2 0x21ac4f78333043e 0x32c1f383e301ae 0x71c24e88fd07c2) (w 0x18744a286ef0d4a 0x209c4228a390c3e 0x165c40b808b106e 0x85c02940d785a2))) (q (q (w 0x1a942cf849d06e6 0x188430e82fd112a 0x28e4503840d0736 0x1fdc119812f0116) (w 0x58e43487cb108a 0xdcc10b830700a5 0x1a942cf85a1093a 0x280c310861d112a)) (q (w 0x17c20b3c10b081a 0xb4416c417d85a2 0x6be16886728317 0x19d20d8c2d11271) (w 0xb442f241c785a2 0x85616885e8840f 0x6fa10fc2d105ad 0xb4415d41bf85a2)))) (q (q (q (w 0x9c61688ad48467 0x1ba027c2d1009d 0xb44057406f85a2 0xa1e16882d2815f) (w 0x60a0f8c2d103e1 0xb4413d418385a2 0xc5411f85da84f7 0x4842ed423f8bba)) (q (w 0x93415982f50526 0x125c3d183bb076a 0x8fc0b482090bba 0x100414588748243) (w 0x93401182ae849b 0x5a40908477032a 0x48620d886b047e 0xb7c1c28a81058d))) (q (q (w 0x5a620d82790572 0x89c2e0851d0419 0x8c04e81690ade 0x111c2dd887512ba) (w 0x1a9c37786a51206 0x2572090c12106e6 0x48443a8169857a 0x6260c488748243)) (q (w 0x9120cac48d06c1 0x4140c4420d8922 0x68c0e68248844f 0x1c620d1c31702de) (w 0x1fdc3f0875d018e 0x73624682ee818f 0x15cc0fd82070361 0xa414241fb8476))))) (q (q (q (q (w 0x18c13840298506 0x11141434063804a 0x29c24e84a10612 0x192c30986ab0152) (w 0x6b411d8a03004a 0x9ea0d6c07f0252 0x42c24e84a101a6 0x4a430985fb0d56)) (q (w 0x15544f8423b80fe 0x62c10080d3088a 0x182c306863d040e 0xc3403283b100e2) (w 0x85c09480a9014e 0xc1c0fd806e80cb 0x127425080d3088a 0x185430e86af0216))) (q (q (w 0x168410b80650c1e 0x8ec372864b12f6 0xfd4094807f035a 0x43c01082cc80cb) (w 0x183c309861d0cca 0x4e2010c7f70252 0x89c40b869304f6 0x4a40108793108a)) (q (w 0x1dec20d80d307ea 0x624011802c80df 0x106c3bd81c300de 0x11142218072805b) (w 0xb3424e81b30322 0x187410e865d0d4a 0x103408583470612 0x8405480a7005a)))) (q (q (q (w 0x1fdc1fa877b0252 0xac29b80c28043 0x1be08d808c805b 0x3ea039c1f30539) (w 0x66a016c02d00de 0x9ba037c02d03fa 0xaf2061c28b01de 0x286a077c49103a2)) (q (w 0x8d41ed410b83e6 0xa2a03cc49100f2 0x2622008c1bb0022 0x4a604d811b0922) (w 0x94c38381310e95 0x4e634081248263 0x4dc017804100b9 0x4b400c80b90236))) (q (q (w 0x4e409488a107fe 0x8ac258402f8252 0x4b408c83ff0722 0x4a408d8491024a) (w 0xbc18c8003000e 0x78c1fb83dc80bb 0xc02e8019018a 0xbc0948491000e)) (q (w 0x4a41be81248007 0x1d40a04007805e 0x46c1ff8095016e 0x1e4003802f0006) (w 0x46c003809507fe 0x1d412140078006 0xc017811b016e 0x31404a812d0172))))))))) (q (q (q (q (q (q (q (q (w 0x90a001c129000e 0x314096800307f6 0xe094802f000e 0x152003c5330519) (w 0x28040e9402f828e 0xb14357856f0c9a 0x124403e4055893a 0x176243802b146e)) (q (w 0x1fa413381e7102d 0x124440d8491101e 0x11340fb80da80eb 0x110406c876111ea) (w 0x1a4c0f281430182 0x20431389d30d9e 0x41c3bf86970d22 0x176441d882b092a))) (q (q (w 0x1e602e80750922 0x1f62ec83890149 0x199c313861503e1 0x79c03e8826812b) (w 0x296468807d84ce 0x2de133833110d5 0x2dc3eb85751059 0x234402e826703ce)) (q (w 0x1dea052c05d014a 0x366040876d027e 0x17403a8079014a 0x17403e40a5892a) (w 0x1e402e807511a2 0x7403189d280fb 0x71437386270c2a 0x1e343b8882d1372)))) (q (q (q (w 0x17413381e7016e 0x1fac05687fc803b 0x17403a807d003a 0x364052827d00f2) (w 0x7624a805d00ea 0xf2c06980950d2d 0xe24040831b04ce 0x207c24a87730fda)) (q (w 0x1e400e878f105e 0x76246805d00ea 0x18e3cb885100c9 0xdca00ec1bd0039) (w 0x98c053407581f2 0x183414280710536 0x18f40c581c703fe 0x60c1c3838b066e))) (q (q (w 0xbf41e5825f093a 0x1844493865d0d4a 0x18742b1840d0ca2 0x50c06a861f0c42) (w 0x1e5442682370fca 0x20ac04081230ff6 0x124440d805b0efe 0x2040104071892a)) (q (w 0x99c0f388bb0ef6 0x17400e807111a2 0x99c0f388270922 0x7402e807111a2) (w 0x1c6133813c8043 0x8624684950041 0xb9c44a89990495 0x354444892b0c42))))) (q (q (q (q (w 0x12444078a470102 0x207c3f6883b04ce 0x22240f0892a80f3 0x12543b9808101aa) (w 0x1f6248880f1066 0x1f6403e807912c1 0x20ec133801d00ba 0x1e6010881f0fda)) (q (w 0x7403c8071148d 0x1fb441d8491101e 0x860de848d0042 0x216a038c1f30d05) (w 0xb9c0bd84df0302 0x1e606a8a07054e 0x20ac03c84950efd 0x1f3c3f28083031a))) (q (q (w 0x124445d801d00ba 0x19203cc0210222 0x1f6c05f876b01d2 0x58a03ec7b70f0e) (w 0x124445d877b0386 0x1e40f3801d104e 0x1254010811100ba 0x1a941c283a880f3)) (q (w 0x13da02ac49d00aa 0x6fc35e854709b2 0xdcc1c38445035e 0x1a9417e83cb093a) (w 0x158c2068895124e 0x222406a86210c3a 0x1f0c3df87b70ed2 0x44a04ac25d04d2)))) (q (q (q (w 0x3543108167112a 0xc2402940a59112 0xdcc08989b70442 0x1b7c05380a9093a) (w 0x1a5c49686150d4a 0x14e041831f13c2 0x1ee403e80a50ed9 0x1fac24888bb012a)) (q (w 0x7402e818f0ff6 0x125403c84910042 0xac41c6823c80f3 0x1dfc11d86650c96) (w 0x20ac42687950f9e 0x79c3e5407d8222 0x20fc3c880648107 0xac3b3853d0246))) (q (q (w 0x22ec02982e700e2 0x20c413827d0922 0x1740c7807d03ce 0x44403c8491003a) (w 0xd4c029c4950042 0x58c3b340658042 0x79c2ec82c1083a 0x1c624888bb0882)) (q (w 0x112403880630f01 0x22ec02a827d088e 0x634032827f0922 0x124400e805d031e) (w 0x14c010811100f2 0xaa00ec8d1092a 0x229424888bb0192 0x12543f687c10ee6)))))) (q (q (q (q (q (w 0x7441d87c104ba 0x1254062848d0042 0x26200ec0fb090e 0x424333862701da) (w 0x20cc0f989608043 0x93c01086af093a 0x7242208049023e 0x17424885d90412)) (q (w 0x28c00e4021803a 0x274c06981f08093 0x199c313861504ae 0x1edc3e987870fb6) (w 0x20401f85390d2e 0x17ec32e81f080a7 0x192c48d80d10c26 0x95c0fc84a71406))) (q (q (w 0x20843f587bf0fae 0x14e04080530f1a 0x14c2ec805f12b9 0x7402e88bb0092) (w 0x22fc1b640558922 0xf2c1c281d303ee 0x73c02e85f7124e 0x2224465405f803a)) (q (w 0x18e24888bb0102 0xfb414081ab03e1 0x1e3441087bf0fae 0x20408789d3004a) (w 0x17c330862100c6 0x14c0408055119e 0x17424888bb0092 0x841b98864804b)))) (q (q (q (w 0x35c29987f5106a 0x249c35283cb0716 0x222406a86210c3a 0x7402e827f06a6) (w 0xa8a010c4911176 0x3ac055809d0652 0x135407e802103e6 0x21d400e803702ba)) (q (w 0x12402980250102 0x121c02e84911176 0xc9c12b80f48043 0x22ec07887cb0fee) (w 0x17401585370922 0x20da012c8750092 0xac29b80f10242 0x74012802100ba))) (q (q (w 0x6f40fa848d090e 0x27a200ec0fb090e 0x400e40218182 0x249c1894001890e) (w 0x27a4310832306ce 0xe2406a88d503de 0xc4015401d8002 0xde01a89e8804b)) (q (w 0x20dc45d81df0039 0x740778010803b 0x43401c82670e72 0x42438c802b12ba) (w 0x90c530404981aa 0x25141c283b3084e 0x187c14582f307be 0xd446a801d013e))))) (q (q (q (q (w 0x662029c00101aa 0xc0c180894504ca 0xa6419d85a502d6 0x5f410381b10536) (w 0x1114043868b0c4a 0x76c0ee803b0886 0xe2410f853903ae 0x5b445d81df003a)) (q (w 0x124015821100a6 0x135441b8793108a 0xa2c45d401d81aa 0x72024c3e107d2) (w 0x55c07e88a303fa 0x99c08080c6803b 0xac086899d0072 0x21a406a81090e32))) (q (q (w 0x4012886b0bbe 0x941be8a76804b 0x7407e81fd0002 0x4ac015401d82ae) (w 0x760fe801d004b 0x414582f302a9 0x740978a3a8073 0x1064019873880a7)) (q (w 0x4240fe80338236 0x14c00e8055824e 0x441f08036803b 0x7446840118516) (w 0xde0f985ac803b 0x7f4012801d12ba 0x1c41b402591a2 0x28ea003c12f0212)))) (q (q (q (w 0x94097801d01ee 0x14c0f6800680a7 0x1fb2003c01d004a 0x1c00e80f700de) (w 0x1c3fb8059004a 0xd41b38020800f 0xf84201820f003b 0xa2c179816d121e)) (q (w 0x86a010c32d0186 0xcb4177801b003a 0x8445d83e90002 0xac51b80071146) (w 0x8629b812a803b 0x7600e80258056 0x74029c1f314dd 0x4200ec8d1000e))) (q (q (w 0x100c10783670182 0xcb414582f3121e 0x86410289f28023 0x68c00d40598002) (w 0x61c33488bd0012 0xac010832d00b2 0x6c1bc82f702f2 0x764688007003a)) (q (w 0x4176837b06b5 0x2400c801680b3 0x1640ba88bd04e6 0xc08d8007065a) (w 0x7409680b9018a 0x1c02980010212 0x1e468801d00aa 0x42ed401792ba))))))) (q (q (q (q (q (q (w 0x5e00b88748033 0xd400683e113d1 0xd9c00d400d8002 0x4480401d812e) (w 0xa2c1fc810280a7 0x20da02ac00109aa 0x166015853703da 0xd24060800d0265)) (q (w 0x259c18782770382 0x6c020800b06ce 0x14dc19688370436 0x36000802b12ba) (w 0x2c02681590179 0x4276800f000a 0x2e22780cc800b 0x45a007c23100d9))) (q (q (w 0x6e00080b30f5a 0x12ca02ac28f00a9 0x41b2405d8002 0x18e000811480bf) (w 0x21ca032c001045d 0x40ec40718002 0x1f6000849a80f3 0x2ea040c0010739)) (q (w 0x406f40838002 0x600080e6810f 0x7ca04ac0031175 0x5aa036c4b900da) (w 0xb9c52c4097815e 0x6540ce86a500f2 0x1141f4832d003a 0x1e604d81b6803b)))) (q (q (q (w 0x237c1be816100b9 0xc441340438086 0x95c03a405d8a6e 0xe9203ac0cb0e72) (w 0x19c120409981a6 0x15c00f8274813f 0x15d200fc5df00ce 0xd9c447405781ca)) (q (w 0x199402486ab0942 0x12641b81e9059a 0x1d740dc807b01e5 0x1c4908049005e) (w 0x3f429b825910ea 0x13a2017c02b11a2 0xf24036802702f6 0x24b44b7889511c2))) (q (q (w 0x9e32e86611236 0x18c40b281d5011d 0x234c1668299098a 0x13542818389004e) (w 0x209a013c25903f2 0x15d44358027003a 0x20dc01788bb03be 0x96429b8793108a)) (q (w 0x21d4003802b1242 0xac02888d101fa 0x19dc5088826803b 0xf8402587390352) (w 0x177c23a8241013e 0x6e411c81a8804f 0x96411b80270eba 0x15c05840278a6e))))) (q (q (q (q (w 0xe445d802710d6 0x248411b82590a6e 0x7e443a80070056 0x144468801d01fa) (w 0x27c00f401d8056 0x9e0168a36803f 0x21d4003802b1242 0x540a9402d803a)) (q (w 0x46c2ef801f04c2 0x7e19681cc802b 0x19342fe81a111c5 0x29ba017c29f0cce) (w 0x2a7c2ac88270972 0x21ac148802f0daa 0x3f40fc8537002a 0xac4908259005a))) (q (q (w 0x7404a8875000e 0x1e015805111a2 0x3a00ac0450435 0x22436a864f0052) (w 0x2b34295802f0cba 0x127a007c29f03f2 0x1404085401d8466 0xe6410582dd02de)) (q (w 0x7cc5378073056e 0x8dc43a8007057a 0x1bb400e82ca800f 0x25a00ec65d0d4a) (w 0x193c1418285034e 0x1cc47487988053 0xa2a016c1f304b6 0x14c003402f880a)))) (q (q (q (w 0x209c018877a8093 0xf429b87f710d6 0xa400e40318092 0x3c1f3825104aa) (w 0xa7c0fc821f07c6 0x11402a400f888e 0x21ac413800f1176 0x14dc3c988450fee)) (q (w 0x140c51b8031007a 0x124003887509aa 0xa629b82be801f 0x3e0078027804e) (w 0x3643a802b001a 0x3c00680151241 0xac51b806f0056 0x7aa006c007094a))) (q (q (w 0x3f401588d100ba 0x1c0f9822502b6 0x21d40068767046e 0xb40a2875c801f) (w 0xe6429f81f70016 0x1cc15b83850012 0x14dc435882700ea 0xaf451b803d0a32)) (q (w 0x7cc112815b0056 0x3411b8875000e 0x2600384a5001e 0x5cc16f85310d99) (w 0x1cc15b820b0732 0xc0f9822502b6 0x1c11b8875001a 0x178400040038012)))))) (q (q (q (q (q (w 0xbcc04081708003 0xb7c07f820c800f 0x2572004c1710516 0x5c3b340038006) (w 0xe001836c8017 0xc005826d10e9 0x2c01b88748017 0xa005c95d0006)) (q (w 0x1e2001c00b0146 0x4c4395400b808a 0x9f4001400d84a6 0x560708002801f) (w 0xa00bc0e30005 0xad4001402d81ba 0xde1d080028063 0xa009c0130005))) (q (q (w 0xb0c001403d8a52 0x12e02d80028093 0xa028c0870005 0x3c109400384d6) (w 0xa540ea823c801f 0x9202ac07f04ae 0x96468876700a6 0x1c414a837703d1)) (q (w 0xbcc01781710e72 0x472017c7f70056 0xbdc170805f0082 0x7e196801f002a) (w 0xf4420f8099093d 0x20da020c44707c6 0x1d7417f80410002 0xe2401f88cd059e)))) (q (q (q (w 0x15439c801f104e 0x17dc493865d0d4a 0x187c310861d128a 0xbc45d808b13fe) (w 0x14dc42287f70256 0xab40a4802b0a06 0x24b400e40018056 0x17b417482a9079e)) (q (w 0x95412883e707c6 0x19e42238047043e 0x6d41038215106e 0xac01d82e3019e) (w 0xe240458793108a 0x24c41b401d904e 0x741e88441088e 0x22c0af88270712))) (q (q (w 0x1ce400381771176 0x8a41a8812b00fa 0x14dc0ee81d70fee 0x52426a802b0a06) (w 0x21d40128001006a 0x30a000c02b055a 0x43b340078022 0x46051800186da)) (q (w 0xe441b80070209 0x415685370022 0x4025802b10ea 0xa401540018ece) (w 0xca008c001000f 0xac29b87f7024e 0x63b380110002 0x13b410185110091))))) (q (q (q (q (w 0xbdc4d2804500be 0x1ce415587208023 0x7604282570e7e 0x12a00fc09b0445) (w 0x440004025820a 0x44005804a8023 0xc8c0d2400b8002 0xbdc447805f06ce)) (q (w 0xb441387c7008a 0x20dc00580c1002e 0x4015853710ea 0x1fea005c02b004e) (w 0x1ff419e87eb0662 0xdb2008c17f0e56 0x1294005401d803a 0x18c03b8082804f))) (q (q (w 0x2c00080450122 0xbe034800a8053 0x53c1be80830085 0x198444a81ca8067) (w 0x22ec008801d0a6e 0x3400b817f003e 0xac0128033005a 0x401480170016)) (q (w 0x232006c027005e 0x2c0068011829a 0x91c11640018002 0x54230805100ca) (w 0x7cc08d8061024a 0x16c2005c00101ee 0xbdc0c2400d8a7a 0x7cc018803d02ba)))) (q (q (q (w 0x257400ac8750002 0x760008168802f 0xab400fc1f302b5 0x5e00080170056) (w 0x8ec03586650325 0x1e4c065882704ae 0x14dc02c8739108a 0x1d9c07b88d106b2)) (q (w 0x7400b818f0056 0xac15680010026 0x2c0cb401790ea 0x2d400b80c50056) (w 0x2c09d401d8056 0x7409380c50056 0x5c015800d002e 0xe0a005c767003a))) (q (q (w 0x1d740018341028e 0x95c0e2888f0036 0x32c41b886b013a 0xab401187f70e72) (w 0x242ee84a50a6e 0x2c00c836d0056 0xc5a004c0010026 0xbdc1258181033e)) (q (w 0xab4006c001111e 0x21d4005802b0012 0x400f88748013 0x415e400b802a) (w 0xe142b782b8802b 0xf9c1f18041009e 0x1bbc3528373093e 0x140c30f861d128a)))))))) (q (q (q (w 0x2841754017888e 0x93c09a8005009a 0x11c03e81510d2e 0x77411482e3001e) (w 0x27fc51c803503ae 0x209c4358845002e 0x24015808b0a6e 0x5404e88bb0ece)) (q (w 0xdb400081f30bba 0x4015851900b2 0x1643a80190016 0x14015802111a1) (w 0x1600080130ece 0xcb401b4007800e 0x14030800708c2 0x2574000800703da))) (q (q (w 0x40f9801a800b 0x2e0068004800f 0x274447895b0005 0x14c0f980070296) (w 0xab400280090002 0x2c15640018056 0x4443a802b0002 0x9000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h67 h87 h95 h96 h97 h103 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4083,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1260,Z2257,Z3351⟩,⟨Z519,Z1453,Z2380,Z3663⟩,⟨Z720,(R u34 Z1802 34),(R Z2699 u120 120),(R Z3900 u87 87)⟩,⟨(R u67 Z951 67),Z2055,Z2992,Z3980⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4125,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1308 18),(R Z2298 u47 47),Z3463⟩,⟨(R Z561 u73 73),Z1510,(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z780,Z1850,Z2767,Z3918⟩,⟨(R u82 Z1010 82),Z2117,(R (R Z3096 u59 59) u64 64),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u103 (R u67 Z333 67) 103),Z4142,(R u103 (R u67 Z333 67) 103),(R u103 (R u67 Z333 67) 103)⟩,Z1370,Z2329,Z3560⟩,⟨Z618,(R Z1547 u96 96),(R (R Z2538 u81 81) u97 97),Z3813⟩,⟨Z796,(R u98 Z1932 98),(R u55 Z2860 55),Z3940⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64),Z4041⟩⟩,⟨⟨⟨Z404,Z4159,Z404,Z404⟩,Z1407,Z2359,Z3616⟩,⟨Z654,(R u98 Z1740 98),Z2623,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u103 Z2008 103) u119 119),Z2947,Z3959⟩,⟨Z1184,Z2223,(R u127 Z3296 127),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4099,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1274,Z2262,Z3395⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R u127 Z2418 127),Z3690⟩,⟨Z724,(R u34 Z1812 34),(R u55 Z2712 55),Z3904⟩,⟨Z970,Z2076,Z2998,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1323 82),Z2303,Z3488⟩,⟨Z590,Z1515,Z2480,Z3760⟩,⟨Z784,(R u103 Z1881 103),Z2788,Z3924⟩,⟨Z1037,(R u34 Z2126 34),Z3114,(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z363,Z4147,Z363,Z363⟩,(R Z1391 u123 123),Z2333,Z3575⟩,⟨Z622,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z807,(R u98 Z1942 98),(R u55 Z2866 55),Z3945⟩,⟨(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3214,Z4045⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4163 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1414,Z2364,Z3620⟩,⟨Z671,(R (R Z1769 u3 3) u39 39),(R Z2643 u119 119),Z3866⟩,⟨(R u18 Z896 18),Z2025,(R (R Z2960 u123 123) u125 125),Z3964⟩,⟨Z1192,Z2229,Z3319,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4116,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1288,Z2268,Z3434⟩,⟨Z545,(R (R Z1496 u95 95) u125 125),(R u127 (R u103 Z2425 103) 127),Z3718⟩,⟨Z754,(R u98 Z1827 98),Z2745,Z3910⟩,⟨(R u18 Z982 18),Z2091,Z3015,Z4005⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4134,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1331 82),Z2313,Z3495⟩,⟨Z609,Z1525,Z2484,Z3765⟩,⟨Z788,Z1905,(R Z2805 u120 120),Z3931⟩,⟨Z1076,(R u34 Z2137 34),(R Z3118 u123 123),(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z379,Z4151,Z379,Z379⟩,Z1395,Z2341,Z3591⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨Z814,(R u98 Z1950 98),(R Z2885 u64 64),Z3951⟩,⟨(R u55 Z1133 55),Z2197,(R Z3225 u125 125),Z4049⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4167,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1429,Z2369,Z3637⟩,⟨Z695,Z1780,Z2652,Z3875⟩,⟨(R u82 Z909 82),Z2031,Z2966,Z3971⟩,⟨Z1202,Z2235,Z3325,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4121,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1299 18),Z2275,Z3449⟩,⟨(R u67 Z555 67),Z1501,Z2446,Z3733⟩,⟨(R Z776 u95 95),(R u98 Z1838 98),(R Z2751 u125 125),(R Z3914 u120 120)⟩,⟨Z995,(R (R Z2112 u73 73) u97 97),Z3085,(R Z4017 u87 87)⟩⟩,⟨⟨⟨Z308,Z4138,Z308,Z308⟩,(R (R Z1363 u31 31) u59 59),(R Z2325 u125 125),Z3540⟩,⟨Z614,Z1535,Z2488,Z3793⟩,⟨Z792,(R u34 Z1917 34),(R u63 (R u55 Z2817 55) 63),(R Z3936 u120 120)⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),(R Z3122 u123 123),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z399,Z4155,Z399,Z399⟩,Z1401,Z2349,Z3603⟩,⟨Z638,(R u34 (R Z1729 u2 2) 34),(R u55 Z2600 55),Z3848⟩,⟨(R Z824 u96 96),(R u103 Z1995 103),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R u55 Z1142 55),(R Z2217 u123 123),(R u127 Z3251 127),Z4056⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1441 u96 96),Z2375,Z3644⟩,⟨Z706,(R u67 Z1792 67),Z2681,Z3895⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u103 Z2042 103),Z2978,Z3976⟩,⟨Z1248,Z2252,Z3335,(R Z4076 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4085,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1262,Z2258,Z3357⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u127 Z2411 127),Z3665⟩,⟨Z721,(R u34 Z1803 34),Z2700,Z3901⟩,⟨Z952,(R Z2063 u120 120),Z2994,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4127,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3464⟩,⟨Z565,Z1512,Z2468,Z3756⟩,⟨Z781,Z1852,Z2768,Z3919⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3110,(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4143,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1381,Z2330,Z3561⟩,⟨Z619,(R Z1552 u96 96),(R (R Z2539 u81 81) u97 97),Z3816⟩,⟨Z797,(R u98 Z1936 98),(R u55 Z2862 55),Z3941⟩,⟨(R u82 Z1114 82),(R u98 Z2163 98),(R (R Z3199 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1411,Z2361,Z3617⟩,⟨Z660,(R u98 Z1742 98),Z2630,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u103 Z2009 103) u119 119),Z2948,Z3960⟩,⟨Z1187,Z2224,(R (R Z3316 u96 96) u120 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4101,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1282 u73 73) u81 81),Z2265,Z3412⟩,⟨Z531,Z1478,(R u127 Z2420 127),Z3694⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1814 34),(R Z2725 u61 61),Z3907⟩,⟨(R u18 Z971 18),Z2077,Z3003,Z3995⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1325 82),Z2306,Z3489⟩,⟨Z598,Z1516,Z2481,Z3762⟩,⟨Z785,Z1886,Z2789,(R Z3925 u96 96)⟩,⟨Z1058,(R u34 Z2131 34),Z3115,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z374,Z4148,Z374,Z374⟩,(R (R Z1392 u95 95) u123 123),Z2335,Z3578⟩,⟨Z627,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z808,(R u98 Z1943 98),(R u55 Z2869 55),(R Z3946 u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3216,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4164 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1423,Z2365,Z3632⟩,⟨Z681,(R u103 Z1777 103),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z2026,(R (R Z2961 u123 123) u125 125),Z3965⟩,⟨Z1196,Z2230,Z3321,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4117,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1290 18),Z2269,Z3437⟩,⟨(R u67 Z546 67),(R (R Z1497 u95 95) u125 125),(R u127 Z2427 127),Z3719⟩,⟨(R Z773 u95 95),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3911⟩,⟨(R u18 Z983 18),Z2093,Z3016,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4135,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1332 82),Z2315,Z3496⟩,⟨Z610,Z1532,Z2485,Z3769⟩,⟨Z789,(R u34 Z1906 34),(R u63 (R u55 Z2808 55) 63),Z3933⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),(R Z3119 u123 123),(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z383,Z4152,Z383,Z383⟩,Z1398,Z2343,Z3595⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3840⟩,⟨Z816,(R u103 Z1985 103),Z2912,Z3952⟩,⟨Z1135,Z2200,(R Z3226 u125 125),(R Z4050 u96 96)⟩⟩,⟨⟨Z497,Z1430,Z2370,Z3639⟩,⟨Z698,(R u103 Z1789 103),Z2664,Z3878⟩,⟨(R u82 Z910 82),(R Z2034 u39 39),Z2968,Z3972⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z2240,Z3327,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4122,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1303 18),Z2276,Z3452⟩,⟨(R u67 Z556 67),Z1502,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z777,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R u82 Z998 82),(R (R Z2114 u73 73) u97 97),(R (R Z3092 u59 59) u64 64),(R Z4018 u87 87)⟩⟩,⟨⟨⟨Z314,Z4139,Z314,Z314⟩,(R (R Z1364 u31 31) u59 59),(R Z2326 u125 125),Z3543⟩,⟨Z615,Z1536,Z2511,Z3794⟩,⟨Z793,(R u34 Z1922 34),(R u63 (R u55 Z2821 55) 63),Z3937⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3177,Z4036⟩⟩,⟨⟨⟨Z400,Z4156,Z400,Z400⟩,Z1403,Z2356,Z3613⟩,⟨Z643,(R u98 Z1735 98),(R u55 Z2606 55),Z3849⟩,⟨(R Z826 u96 96),(R (R u103 Z2005 103) u119 119),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨(R u55 Z1145 55),(R Z2219 u123 123),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4057⟩⟩,⟨⟨Z512,(R Z1446 u96 96),Z2377,Z3649⟩,⟨Z713,Z1799,Z2682,Z3896⟩,⟨Z917,(R u103 Z2044 103),Z2989,(R Z3977 u120 120)⟩,⟨Z1251,Z2253,Z3337,(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4091,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1265,Z2259,Z3385⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R u127 Z2414 127),Z3670⟩,⟨Z722,(R u34 Z1810 34),(R u55 Z2701 55),Z3902⟩,⟨(R u67 Z953 67),Z2064,Z2995,Z3983⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨Z584,Z1513,Z2477,Z3758⟩,⟨Z782,(R Z1875 u39 39),Z2776,(R Z3922 u87 87)⟩,⟨Z1023,(R u34 Z2122 34),Z3111,(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u103 (R u67 Z344 67) 103),(R Z4145 u120 120),(R u103 (R u67 Z344 67) 103),(R u103 (R u67 Z344 67) 103)⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3572⟩,⟨Z620,Z1617,(R u34 (R u18 Z2551 18) 34),Z3820⟩,⟨Z804,(R u98 Z1937 98),(R u55 Z2863 55),(R Z3943 u87 87)⟩,⟨(R u82 Z1115 82),Z2170,(R (R Z3200 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1412,Z2362,Z3618⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u103 Z2010 103) u119 119),Z2958,Z3961⟩,⟨Z1190,Z2226,Z3317,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4114,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1285 u73 73) u81 81),Z2266,Z3417⟩,⟨(R u67 Z543 67),Z1490,(R u127 (R u103 Z2422 103) 127),Z3706⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1815 34),Z2732,Z3908⟩,⟨(R u18 Z972 18),Z2080,Z3004,Z3997⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,(R u82 Z1328 82),Z2307,Z3491⟩,⟨Z603,Z1519,Z2482,Z3763⟩,⟨Z786,(R u103 Z1892 103),Z2799,Z3929⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R u34 Z2134 34),Z3116,(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z377,Z4149,Z377,Z377⟩,(R (R Z1393 u95 95) u123 123),Z2337,Z3579⟩,⟨Z628,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨Z810,(R u98 Z1944 98),Z2872,Z3947⟩,⟨Z1126,(R (R Z2195 u47 47) u59 59),Z3221,Z4047⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1424,Z2367,Z3633⟩,⟨Z685,(R u103 Z1778 103),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R u82 Z906 82),Z2028,(R (R Z2964 u123 123) u125 125),(R Z3966 u96 96)⟩,⟨Z1199,Z2231,Z3323,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4119,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1293 18),Z2270,Z3439⟩,⟨(R u67 Z547 67),(R (R Z1499 u95 95) u125 125),(R u127 (R u103 Z2428 103) 127),Z3722⟩,⟨(R Z774 u95 95),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u18 Z984 18),Z2096,Z3017,Z4013⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1337,Z2320,Z3505⟩,⟨Z612,Z1533,Z2486,Z3773⟩,⟨Z790,(R u34 Z1911 34),(R u63 (R u55 Z2811 55) 63),Z3934⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),(R Z3120 u123 123),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z388,Z4153,Z388,Z388⟩,Z1399,Z2345,Z3596⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z2594,Z3841⟩,⟨Z818,(R u103 Z1986 103),Z2922,Z3953⟩,⟨(R u55 Z1136 55),Z2205,(R Z3227 u125 125),Z4054⟩⟩,⟨⟨Z498,Z1436,Z2371,Z3641⟩,⟨Z700,(R u103 (R u67 Z1790 67) 103),Z2665,Z3879⟩,⟨(R u82 Z912 82),(R u103 Z2039 103),Z2971,Z3974⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z2242,Z3328,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R u18 Z1305 18),Z2283,Z3460⟩,⟨Z557,Z1503,(R (R Z2458 u47 47) u64 64),Z3737⟩,⟨Z778,(R u98 Z1840 98),Z2753,Z3916⟩,⟨(R u82 Z999 82),(R (R Z2115 u73 73) u97 97),(R (R Z3093 u59 59) u64 64),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z4140,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3553⟩,⟨Z616,Z1545,Z2525,Z3799⟩,⟨Z794,(R u34 Z1923 34),(R u63 (R u55 Z2824 55) 63),Z3938⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3195,Z4039⟩⟩,⟨⟨⟨Z401,Z4157,Z401,Z401⟩,Z1404,Z2357,Z3614⟩,⟨Z647,(R u98 Z1736 98),(R u55 Z2607 55),Z3854⟩,⟨(R Z827 u96 96),(R u103 Z2006 103),(R (R Z2938 u59 59) u61 61),(R Z3957 u120 120)⟩,⟨(R u55 Z1148 55),(R Z2221 u123 123),(R u127 Z3291 127),Z4059⟩⟩,⟨⟨Z513,Z1447,Z2378,Z3651⟩,⟨Z718,(R u34 Z1800 34),Z2693,Z3897⟩,⟨Z935,(R u103 Z2046 103),Z2990,Z3978⟩,⟨Z1256,Z2254,Z3339,(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4095 u120 120),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1268,Z2261,Z3392⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R u127 (R u103 Z2416 103) 127),Z3671⟩,⟨Z723,(R u34 Z1811 34),(R u55 Z2703 55),(R Z3903 u96 96)⟩,⟨(R u67 Z963 67),Z2065,Z2997,Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4129 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨Z588,Z1514,Z2478,Z3759⟩,⟨Z783,(R u103 Z1880 103),Z2787,Z3923⟩,⟨Z1025,(R u34 Z2125 34),Z3112,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z353,(R Z4146 u120 120),Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3574⟩,⟨Z621,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z805,(R u98 Z1938 98),(R u55 Z2865 55),Z3944⟩,⟨(R u82 Z1119 82),Z2174,(R (R Z3201 u61 61) u64 64),Z4044⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4162 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1413,Z2363,Z3619⟩,⟨(R (R Z669 u69 69) u73 73),Z1746,(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨(R u18 Z894 18),Z2011,(R (R Z2959 u123 123) u125 125),(R Z3963 u87 87)⟩,⟨Z1191,Z2228,Z3318,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4115,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1286 u73 73) u81 81),Z2267,Z3432⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),(R u127 Z2424 127),Z3716⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z2733,Z3909⟩,⟨(R u18 Z981 18),Z2089,Z3007,Z3999⟩⟩,⟨⟨⟨Z288,Z4133,Z288,Z288⟩,(R u82 Z1329 82),Z2309,Z3493⟩,⟨Z604,Z1520,Z2483,Z3764⟩,⟨Z787,(R (R Z1903 u69 69) u97 97),(R Z2802 u120 120),Z3930⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R u34 Z2135 34),Z3117,(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨⟨Z378,Z4150,Z378,Z378⟩,Z1394,Z2339,Z3589⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z812,(R u98 Z1948 98),Z2878,Z3950⟩,⟨Z1130,(R (R Z2196 u47 47) u59 59),(R Z3224 u125 125),Z4048⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4166,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1428,Z2368,Z3635⟩,⟨Z694,(R u103 (R u67 Z1779 67) 103),Z2647,Z3874⟩,⟨(R u82 Z907 82),Z2029,Z2965,Z3970⟩,⟨Z1200,Z2233,Z3324,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z4120 u120 120),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u18 Z1297 18),Z2271,Z3445⟩,⟨Z548,Z1500,Z2435,Z3724⟩,⟨(R Z775 u95 95),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u18 Z985 18),Z2102,Z3071,Z4015⟩⟩,⟨⟨⟨Z302,(R Z4137 u120 120),Z302,Z302⟩,Z1341,(R Z2323 u125 125),Z3509⟩,⟨Z613,Z1534,Z2487,Z3774⟩,⟨Z791,(R u34 Z1916 34),(R u63 (R u55 Z2815 55) 63),Z3935⟩,⟨(R u18 Z1093 18),(R u98 Z2151 98),(R Z3121 u123 123),Z4034⟩⟩,⟨⟨⟨Z395,(R Z4154 u120 120),Z395,Z395⟩,Z1400,Z2348,Z3602⟩,⟨Z637,(R u34 Z1719 34),(R u55 Z2595 55),Z3847⟩,⟨Z821,(R u103 Z1988 103),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨(R u55 Z1139 55),Z2211,(R Z3228 u125 125),Z4055⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1440,Z2374,Z3642⟩,⟨Z701,(R u103 (R u67 Z1791 67) 103),Z2670,Z3881⟩,⟨(R u82 Z914 82),(R u103 Z2041 103),Z2977,Z3975⟩,⟨Z1235,Z2250,Z3333,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4124,Z185,Z185⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3462⟩,⟨(R u67 Z558 67),Z1504,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z779,(R u98 Z1841 98),Z2755,Z3917⟩,⟨(R u82 Z1000 82),(R (R Z2116 u73 73) u97 97),(R (R Z3094 u59 59) u64 64),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4141,(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R Z1367 u31 31) u59 59),(R Z2328 u125 125),Z3559⟩,⟨Z617,Z1546,(R (R Z2537 u81 81) u97 97),Z3801⟩,⟨Z795,Z1929,(R u55 (R Z2829 u39 39) 55),Z3939⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3196,Z4040⟩⟩,⟨⟨⟨Z402,(R Z4158 u120 120),Z402,Z402⟩,Z1406,Z2358,Z3615⟩,⟨Z648,(R u98 Z1739 98),(R u55 Z2613 55),Z3858⟩,⟨(R Z828 u96 96),(R (R u103 Z2007 103) u119 119),Z2946,Z3958⟩,⟨(R Z1150 u31 31),(R Z2222 u123 123),(R u127 Z3293 127),Z4060⟩⟩,⟨⟨Z518,Z1452,Z2379,Z3661⟩,⟨Z719,(R u34 Z1801 34),(R Z2696 u120 120),Z3898⟩,⟨(R Z940 u3 3),Z2052,Z2991,Z3979⟩,⟨Z1259,Z2256,Z3341,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
