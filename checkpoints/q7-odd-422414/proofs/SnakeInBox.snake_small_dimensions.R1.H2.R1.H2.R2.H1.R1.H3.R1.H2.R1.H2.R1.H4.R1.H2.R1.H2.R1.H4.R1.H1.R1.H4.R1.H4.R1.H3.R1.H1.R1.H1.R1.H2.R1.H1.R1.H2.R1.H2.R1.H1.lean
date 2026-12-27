import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 1138823) (lf 12416622741) (lf 14832803997) (lf 12482723875)) (node (lf 7674638247921714299016) (lf 139101174472885) (lf 9150634525732254580904) (lf 15436636262)) (node (lf 990895282651873428) (lf 15638143177) (lf 8121147495) (lf 990895282651873428)) (node (lf 837764100167843978) (lf 14564368595) (lf 8657969249) (lf 837764100167843978))) (node (node (lf 11208417415) (lf 12953526453) (lf 53332555800657) (lf 102266258800686)) (node (lf 1237015) (lf 4722659250934043246624) (lf 1974479) (lf 133054732320846)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 136905641238713) (lf 53330676293661)) (node (lf 11879702699) (lf 118761685926086) (lf 95667175669776) (lf 11879702699))) (node (node (lf 13624500363) (lf 9150449853405299277976) (lf 827491) (lf 12482797626)) (node (lf 119307280507029) (lf 1859779) (lf 16174948529) (lf 133055940280416)) (node (lf 1482921) (lf 53331750412361) (lf 68727732084797) (lf 1482921)) (node (lf 62126769446929) (lf 136903762043081) (lf 10939990040) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 68723570860085) (lf 15504007367) (lf 123158187999296)) (node (lf 10537361547) (lf 127008023060679) (lf 2007157) (lf 16241279082)) (node (lf 11342766217) (lf 132505178546321) (lf 1056863) (lf 11342766217)) (node (lf 11289920812058490978322) (lf 14832722075) (lf 10940022812) (lf 11289920812058490978322)))) (node (node (node (lf 1204363) (lf 12416606375) (lf 139103322218709) (lf 1597603)) (node (lf 10134659219) (lf 139100905971869) (lf 549498535348551754) (lf 16107724912)) (node (lf 10403111055) (lf 13893214411) (lf 7986798679) (lf 10403111055)) (node (lf 12685025453) (lf 14832836821) (lf 3178789) (lf 12685025453))) (node (node (lf 92919001325703) (lf 12953526425) (lf 4722803383716721328160) (lf 113261375242286)) (node (lf 1253527) (lf 12953551032) (lf 1695919) (lf 14362124374)) (node (lf 53330676293649) (lf 423382350740111374) (lf 136905574121656) (lf 53330676293649)) (node (lf 96218744414351) (lf 118211594469526) (lf 13087408144) (lf 96218744414351))) (node (node (lf 95118293049483) (lf 4501284810151336165402) (lf 1941733) (lf 123157785346106)) (node (lf 972878684850667668) (lf 1745091) (lf 1990771) (lf 868453)) (node (lf 1876149) (lf 62128917192781) (lf 4722929499900524331068) (lf 1876149)) (node (lf 97318524493969) (lf 123709622493337) (lf 10201096216) (lf 97318524493969))) (node (node (lf 11745222795) (lf 35738221912093) (lf 1044962122311188646) (lf 131954281152576)) (node (lf 12550627467) (lf 127008023044231) (lf 139104933028083) (lf 136355548954736)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 1007679) (lf 15637815465)) (node (lf 12550824083) (lf 14765670554) (lf 13087506460) (lf 12550824083)))) (node (node (node (lf 1597587) (lf 101167016493206) (lf 139103322218653) (lf 1876131)) (node (lf 12013723795) (lf 9298023808193998979228) (lf 68727060930667) (lf 16912449603)) (node (lf 1261710) (lf 14027432139) (lf 66528440295513) (lf 1261710)) (node (lf 15906349229) (lf 14832803989) (lf 3342661) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 16711622809) (lf 15101296856) (lf 15369355310)) (node (lf 1237139) (lf 1597507) (lf 576522881959002160) (lf 131955757547606)) (node (lf 1400995) (lf 14027448519) (lf 1121530463204868280) (lf 1400995)) (node (lf 792729753094504590) (lf 66526426882073) (lf 15369109520) (lf 792729753094504590))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 531481937547378758) (lf 12483117114)) (node (lf 1269787) (lf 1745101) (lf 134706483716275) (lf 16644874360)) (node (lf 11342766215) (lf 123709085573321) (lf 139104127525053) (lf 11342766215)) (node (lf 132504104607917) (lf 136904298930329) (lf 123155503644696) (lf 132504104607917))) (node (node (lf 13892968591) (lf 106115557187741) (lf 136905372803303) (lf 13825065027)) (node (lf 12550627467) (lf 5973352521) (lf 139104664576181) (lf 138555109113976)) (node (lf 1400875) (lf 16309199059) (lf 576527830432333886) (lf 1400875)) (node (lf 8929061900174174208146) (lf 53332555767837) (lf 15369207836) (lf 8929061900174174208146)))) (node (node (node (lf 13355786375) (lf 12349390998) (lf 6510338135) (lf 16107462768)) (node (lf 14161436819) (lf 1581121) (lf 139104127393965) (lf 15369617486)) (node (lf 35736342732825) (lf 15906513101) (lf 4722911483303528562744) (lf 35736342732825)) (node (lf 279249568330498086) (lf 4353854988144777773078) (lf 3187075) (lf 279249568330498086))) (node (node (lf 11476787339) (lf 106115288604825) (lf 63229100089443) (lf 133052584837166)) (node (lf 14429642887) (lf 811075) (lf 16175177937) (lf 15369764960)) (node (lf 1384611) (lf 13893197967) (lf 8255332459) (lf 1384611)) (node (lf 62125695688745) (lf 119311441764505) (lf 133050571571216) (lf 62125695688745))) (node (node (lf 9731956875) (lf 102816283967642) (lf 128108608643239) (lf 138550948364346)) (node (lf 1286299) (lf 1630279) (lf 134156727894194) (lf 133056342933606)) (node (lf 15503515783) (lf 123709085556881) (lf 139104060407996) (lf 15503515783)) (node (lf 132503030800529) (lf 9150562459341049888920) (lf 131951596797976) (lf 132503030800529))) (node (node (lf 97316511015049) (lf 103916399599773) (lf 136905372803241) (lf 15033172035)) (node (lf 121508719730837) (lf 13490512009) (lf 9150688575524852891828) (lf 121508719730837)) (node (lf 102815948431499) (lf 133605092909203) (lf 8658067521) (lf 102815948431499)) (node (lf 12685058227) (lf 15101305037) (lf 133051376877596) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 16980353229) (lf 12483584058)) (node (lf 936845489248256140) (lf 106115557073053) (lf 9150666052578913616040) (lf 868419)) (node (lf 990895282651873420) (lf 14564270217) (lf 8121147479) (lf 990895282651873420)) (node (lf 11879686315) (lf 14832804051) (lf 8657969217) (lf 11879686315))) (node (node (lf 13355901063) (lf 12416622745) (lf 4722803383716721393744) (lf 105564793733166)) (node (lf 10268893331) (lf 106115557171377) (lf 1974447) (lf 136353267253326)) (node (lf 35736342700049) (lf 1695823) (lf 136905641107641) (lf 35736342700049)) (node (lf 97318524477583) (lf 972895731106496662) (lf 102264245534736) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 958565) (lf 13087752250)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 132507057856721) (lf 136354475212896)) (node (lf 1876137) (lf 62128917192783) (lf 4722929499901061333084) (lf 1876137)) (node (lf 106114751783085) (lf 119311441666201) (lf 95667712540696) (lf 106114751783085))) (node (node (lf 113809185431687) (lf 68723570860077) (lf 15504007335) (lf 15369502784)) (node (lf 12550643867) (lf 118210990497927) (lf 68727597867123) (lf 16643981418)) (node (lf 15637749927) (lf 132506252353681) (lf 1056831) (lf 15637749927)) (node (lf 12550840499) (lf 14161633435) (lf 95667980976156) (lf 12550840499)))) (node (node (node (lf 1335435) (lf 12416606359) (lf 123709890928797) (lf 13825761358)) (node (lf 10403094675) (lf 139100905906333) (lf 549498535348551722) (lf 16241942642)) (node (lf 10335993998) (lf 13758980235) (lf 2039929) (lf 10335993998)) (node (lf 11879686285) (lf 16443449557) (lf 3326245) (lf 11879686285))) (node (node (lf 92919001391241) (lf 16711688377) (lf 4722803383716452892704) (lf 117659421818926)) (node (lf 14429659287) (lf 12953551024) (lf 131956832059566) (lf 15369683030)) (node (lf 417827) (lf 423381800648753166) (lf 136905573990584) (lf 417827)) (node (lf 11745452199) (lf 1777753) (lf 113259361976336) (lf 11745452199))) (node (node (lf 112711552835723) (lf 103916399648923) (lf 2007269) (lf 12483076154)) (node (lf 7969822186296669536392) (lf 1679561) (lf 4501537042520553046098) (lf 1876074)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 139104664527069) (lf 1026919682631073954)) (node (lf 106114751783057) (lf 136903762026649) (lf 13087473688) (lf 106114751783057))) (node (node (lf 13892706443) (lf 68723839311901) (lf 1908841) (lf 133053792796736)) (node (lf 1269899) (lf 7896134315035445444742) (lf 136905641320661) (lf 138554572243056)) (node (lf 12416524425) (lf 1728595) (lf 974943) (lf 12416524425)) (node (lf 16308986035) (lf 14765605018) (lf 113260167282716) (lf 16308986035)))) (node (node (node (lf 873787397950750854) (lf 12349489318) (lf 139103053717661) (lf 15435874339)) (node (lf 14161207443) (lf 4362592315) (lf 139104396091597) (lf 16913031292)) (node (lf 1228942) (lf 14832738507) (lf 66528440295481) (lf 1228942)) (node (lf 15906218125) (lf 1761367) (lf 3318163) (lf 15906218125))) (node (node (lf 9597722763) (lf 106115288703129) (lf 15101296848) (lf 126455514972206)) (node (lf 14429642899) (lf 581699) (lf 576522881958805552) (lf 133055269191766)) (node (lf 1466531) (lf 14027448463) (lf 8389615731) (lf 1466531)) (node (lf 1450033) (lf 66526963769369) (lf 126453501706256) (lf 1450033))) (node (node (lf 918828892453707914) (lf 103366643826858) (lf 531481937547378726) (lf 131953878499386)) (node (lf 10537361555) (lf 1876173) (lf 134706483585203) (lf 16913309820)) (node (lf 15503532199) (lf 132506252353743) (lf 139104597410012) (lf 15503532199)) (node (lf 132503030833297) (lf 136903761928345) (lf 15369175064) (lf 132503030833297))) (node (node (lf 7600842263877932630150) (lf 139101174472891) (lf 136904835915977) (lf 13826023502)) (node (lf 1286173) (lf 14027399367) (lf 139104933028053) (lf 1286173)) (node (lf 58827831894059) (lf 14295916691) (lf 8658067577) (lf 58827831894059)) (node (lf 3825639475) (lf 53332555702301) (lf 126454307012636) (lf 3825639475)))) (node (node (node (lf 10134610055) (lf 11946737814) (lf 6510338127) (lf 16241680498)) (node (lf 7748434236364146507923) (lf 4722659250934311747632) (lf 1080994217999302828) (lf 126457662455886)) (node (lf 53328528777241) (lf 14027432077) (lf 4722911483303528431672) (lf 53328528777241)) (node (lf 279249568330498062) (lf 4353854988144777674774) (lf 83572547584016) (lf 279249568330498062))) (node (node (lf 13624270987) (lf 136902151184553) (lf 106994141352965631956762658) (lf 136351119769646)) (node (lf 1761431) (lf 1630403) (lf 16175177905) (lf 126458870415456)) (node (lf 1417379) (lf 13893165199) (lf 8255332411) (lf 1417379)) (node (lf 35737416622097) (lf 123709622509769) (lf 136349106503696) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 1548349) (lf 15638257863) (lf 13087801408)) (node (lf 102814874558611) (lf 56630687948871) (lf 134156727763122) (lf 136354877866086)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 1139544861982818492) (lf 8486285992611741450374)) (node (lf 132504104607889) (lf 9150593986187708924056) (lf 133051108442136) (lf 132504104607889))) (node (node (lf 114908697059465) (lf 139100906021037) (lf 132506789159081) (lf 15033983072)) (node (lf 121508719730829) (lf 14564335817) (lf 9298262528114529304756) (lf 121508719730829)) (node (lf 102816082649227) (lf 16309182611) (lf 8658034801) (lf 102816082649227)) (node (lf 12148170901) (lf 16980386013) (lf 136349911810076) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 12685058197) (lf 14832738461) (lf 12886237248)) (node (lf 936845489248239752) (lf 139101174472877) (lf 67627280851043) (lf 1597546)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 7986896999) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 16443416787) (lf 8657838145) (lf 12684992683))) (node (node (lf 13356032135) (lf 16711622837) (lf 3579091739248066953248) (lf 11677491246)) (node (lf 10268893331) (lf 106115490054320) (lf 1892559) (lf 138552290541646)) (node (lf 53328528744465) (lf 423382350740144198) (lf 136904835801273) (lf 53328528744465)) (node (lf 11879702695) (lf 118761685926038) (lf 105562780467216) (lf 11879702695))) (node (node (lf 95117487743115) (lf 4501284810151336230954) (lf 1876195) (lf 113262180548666)) (node (lf 828746454143238280) (lf 1646787) (lf 132507057660081) (lf 138553498501216)) (node (lf 1482925) (lf 53331750412305) (lf 4722929499901061333052) (lf 1482925)) (node (lf 97318524526737) (lf 136903762043033) (lf 102264782405656) (lf 97318524526737))) (node (node (lf 11745239183) (lf 68723570860061) (lf 127008828350631) (lf 126456722931776)) (node (lf 12550627475) (lf 127008023109831) (lf 68727597867061) (lf 16912449642)) (node (lf 12416589993) (lf 8855446076609906966728) (lf 1007735) (lf 12416589993)) (node (lf 12148170899) (lf 14765670602) (lf 102265050841116) (lf 12148170899)))) (node (node (node (lf 1597579) (lf 12416508055) (lf 139103322218701) (lf 14362632278)) (node (lf 12013707411) (lf 7084401006900703232156) (lf 549497984988561450) (lf 16643981379)) (node (lf 10335993998) (lf 13893197963) (lf 66528440393833) (lf 10335993998)) (node (lf 15906250925) (lf 14564368533) (lf 3162419) (lf 15906250925))) (node (node (lf 110512261243017) (lf 12416524441) (lf 123709890961617) (lf 123156980039726)) (node (lf 10268893319) (lf 12953518256) (lf 1974385) (lf 126458199326806)) (node (lf 811043) (lf 14027448523) (lf 1121530463204868280) (lf 811043)) (node (lf 11745452175) (lf 66526963769431) (lf 117657408552976) (lf 11745452175))) (node (node (lf 95118293082253) (lf 103916399583387) (lf 1892455) (lf 15369453626)) (node (lf 972878684850667656) (lf 1745097) (lf 4501537042520553046066) (lf 16108003440)) (node (lf 1368103) (lf 123709085573325) (lf 139104664527037) (lf 1368103)) (node (lf 132504104607919) (lf 136904298930377) (lf 113259898847256) (lf 132504104607919))) (node (node (lf 11745222791) (lf 106115557187765) (lf 66528037642343) (lf 136352327729216)) (node (lf 1532059) (lf 8486430125394151096454) (lf 136905641320629) (lf 136355683172466)) (node (lf 15637881001) (lf 14430150867) (lf 974911) (lf 15637881001)) (node (lf 16308920467) (lf 14094516378) (lf 117658213859356) (lf 16308920467)))) (node (node (node (lf 9597689991) (lf 12349489302) (lf 139103053652125) (lf 15436374118)) (node (lf 12013756563) (lf 4362592303) (lf 139104396091565) (lf 117661569302606)) (node (lf 10335993998) (lf 15906480331) (lf 66527500640313) (lf 10335993998)) (node (lf 8707709976289488486540) (lf 65426915254343) (lf 3342691) (lf 8707709976289488486540))) (node (node (lf 10403029131) (lf 136902151184565) (lf 15101264080) (lf 11677810734)) (node (lf 14429642899) (lf 614467) (lf 576522881690370096) (lf 136353804124246)) (node (lf 1859747) (lf 13893198023) (lf 8389615723) (lf 1859747)) (node (lf 35737416622125) (lf 123709622509781) (lf 9664544784) (lf 35737416622125))) (node (node (lf 1171471) (lf 103366643826842) (lf 531481387455791142) (lf 133053390143546)) (node (lf 10537361547) (lf 1876181) (lf 133605898215603) (lf 15435907174)) (node (lf 11745419399) (lf 123709085573265) (lf 139104597409980) (lf 11745419399)) (node (lf 106114751733905) (lf 9150593986187843240136) (lf 126454038577176) (lf 106114751733905))) (node (node (lf 1187857) (lf 103916399665309) (lf 136904835915945) (lf 14362001475)) (node (lf 103914386186389) (lf 14564270279) (lf 139104933028021) (lf 103914386186389)) (node (lf 102816082665643) (lf 16309215443) (lf 8658067569) (lf 102816082665643)) (node (lf 7852236853) (lf 68725987057693) (lf 10469851164) (lf 7852236853)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 6376054863) (lf 16644333688)) (node (lf 954862087250813074) (lf 4722659250934311747616) (lf 1135037413527748780) (lf 13825294414)) (node (lf 35736342732817) (lf 15906611405) (lf 4722911483302723125304) (lf 35736342732817)) (node (lf 279249568330465294) (lf 119311441748119) (lf 85771570872336) (lf 279249568330465294))) (node (node (lf 11476885643) (lf 136902151184537) (lf 1035953273856082082) (lf 138550143057966)) (node (lf 14429642887) (lf 1663171) (lf 16175145169) (lf 15033253984)) (node (lf 1482915) (lf 936862535504150670) (lf 8255266875) (lf 1482915)) (node (lf 62126769446959) (lf 136904298930391) (lf 138548129792016) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 35738222026781) (lf 15638257831) (lf 113262583201856)) (node (lf 10537361555) (lf 118211393167559) (lf 1099011914909499570) (lf 138553901154406)) (node (lf 11879653543) (lf 132506252353737) (lf 1056891) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 14832787659) (lf 136349643374616) (lf 8855234388183685070992))) (node (node (lf 792713258540826760) (lf 139100906021021) (lf 136904835670185) (lf 1876163)) (node (lf 846763051944411276) (lf 15638077641) (lf 9298276040562678857908) (lf 846763051944411276)) (node (lf 837765199746654370) (lf 8929188018558074372242) (lf 8658034785) (lf 837765199746654370)) (node (lf 16443154611) (lf 15101304989) (lf 138548935098396) (lf 16443154611))))) (node (node (node (node (lf 1597575) (lf 16443220149) (lf 16980353181) (lf 1335363)) (node (lf 3422773267) (lf 139101174472861) (lf 67627146371115) (lf 16107044931)) (node (lf 990895282651824268) (lf 1663051) (lf 7986896983) (lf 990895282651824268)) (node (lf 15906218155) (lf 14295916693) (lf 3350935) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 12953526441) (lf 4722803383716721393696) (lf 13087653934)) (node (lf 10268893319) (lf 106115490054320) (lf 1892527) (lf 123159664394326)) (node (lf 53330676293657) (lf 423382350740144142) (lf 136905574121688) (lf 53330676293657)) (node (lf 11879702671) (lf 118761685827734) (lf 9664225296) (lf 11879702671))) (node (node (lf 112709673787531) (lf 4501284810151336230938) (lf 1908965) (lf 117660227125306)) (node (lf 972861642219094152) (lf 1679555) (lf 1085497268139327664) (lf 15436914790)) (node (lf 1876141) (lf 62127843434513) (lf 4722929499901061201980) (lf 1876141)) (node (lf 106114751783081) (lf 136904298930389) (lf 105563317338136) (lf 106114751783081))) (node (node (lf 13892722831) (lf 35738221977629) (lf 15503777959) (lf 12885770304)) (node (lf 1269907) (lf 118211393151111) (lf 112434528969722038816768052) (lf 133057014022256)) (node (lf 11879653513) (lf 8265082710607389065360) (lf 1007711) (lf 11879653513)) (node (lf 16308936883) (lf 120960373571738) (lf 105563585773596) (lf 16308936883)))) (node (node (node (lf 1335443) (lf 12013854871) (lf 123709890863261) (lf 15033720928)) (node (lf 10403111059) (lf 9298010295745849426076) (lf 1941613) (lf 16644595832)) (node (lf 1261718) (lf 927853687049044106) (lf 66528440393785) (lf 1261718)) (node (lf 12684992653) (lf 16443482325) (lf 3293509) (lf 12684992653))) (node (node (lf 900812294115631238) (lf 16711622825) (lf 123709823844560) (lf 11677769774)) (node (lf 14429659287) (lf 106115490054320) (lf 576522881959002192) (lf 14362165334)) (node (lf 1368227) (lf 114912858300559) (lf 136904768684216) (lf 1368227)) (node (lf 11745419407) (lf 53332287348761) (lf 123154966773776) (lf 11745419407))) (node (node (lf 112711552966797) (lf 102816351084699) (lf 65427989127267) (lf 126456320278586)) (node (lf 972878684850651272) (lf 1876169) (lf 4501537041969656250418) (lf 16242221170)) (node (lf 11745435815) (lf 132505178595533) (lf 139104664395965) (lf 11745435815)) (node (lf 106114751766673) (lf 123709622395033) (lf 117657945423896) (lf 106114751766673))) (node (node (lf 13892706439) (lf 106115557187757) (lf 66528037642281) (lf 138551351017536)) (node (lf 12550627475) (lf 8486466154191170060422) (lf 139104664576213) (lf 138554706460786)) (node (lf 15637749897) (lf 133605092925651) (lf 778303) (lf 15637749897)) (node (lf 133603213598867) (lf 1810525) (lf 123155772080156) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 101167016493206) (lf 9298167940976408625308) (lf 1335402)) (node (lf 14161240211) (lf 4228341807) (lf 132507057627309) (lf 123159127523406)) (node (lf 18143888220177) (lf 14832771277) (lf 4722911483303528562776) (lf 18143888220177)) (node (lf 1433647) (lf 4353854988144777773126) (lf 3309941) (lf 1433647))) (node (node (lf 10403045515) (lf 136901614280857) (lf 1859683) (lf 131953073193006)) (node (lf 1237127) (lf 680003) (lf 16175177961) (lf 138552827412566)) (node (lf 10773348927599370633250) (lf 113813078204559) (lf 8389615675) (lf 10773348927599370633250)) (node (lf 35737416622121) (lf 136903762043093) (lf 131951059927056) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 103366643761306) (lf 15638257891) (lf 136351925076026)) (node (lf 12550643867) (lf 1026937276964864194) (lf 134156727894226) (lf 131956831289446)) (node (lf 15503581351) (lf 132506252353741) (lf 139104597278908) (lf 15503581351)) (node (lf 132504104607913) (lf 8265118743802991411352) (lf 10201415704) (lf 132504104607913))) (node (node (lf 97316511015053) (lf 139100906021045) (lf 136905372803273) (lf 14362894422)) (node (lf 121506572230805) (lf 15638012103) (lf 9298276040563618513076) (lf 121506572230805)) (node (lf 96218878664843) (lf 14430134419) (lf 8658067553) (lf 96218878664843)) (node (lf 12416622771) (lf 15101305045) (lf 131951865233436) (lf 12416622771)))) (node (node (node (lf 13355835527) (lf 66524816023577) (lf 1843297) (lf 16912769148)) (node (lf 954862087519248530) (lf 4722659250934311682080) (lf 1974503) (lf 131955220676686)) (node (lf 53328528777233) (lf 14832738445) (lf 136905641238745) (lf 53328528777233)) (node (lf 97318524510375) (lf 119311441649815) (lf 10939924496) (lf 97318524510375))) (node (node (lf 13624369291) (lf 136901614182553) (lf 1089996469384528034) (lf 105565599039546)) (node (lf 1253401) (lf 1728707) (lf 16175145137) (lf 131956428636256)) (node (lf 1417385) (lf 1712209) (lf 2072701) (lf 1417385)) (node (lf 62125695688721) (lf 123709622509721) (lf 85772107743256) (lf 62125695688721))) (node (node (lf 9731956871) (lf 68723839311931) (lf 128108608413863) (lf 117660629778496)) (node (lf 102814874558603) (lf 113812943986823) (lf 133605831098546) (lf 16107044970)) (node (lf 12416524455) (lf 123709085524113) (lf 1056887) (lf 12416524455)) (node (lf 1466419) (lf 14832787611) (lf 138548666662936) (lf 1466419))) (node (node (lf 936828446616682632) (lf 106115557138589) (lf 8855486620552901755048) (lf 15435874371)) (node (lf 990878240020267148) (lf 14027399305) (lf 8121147507) (lf 990878240020267148)) (node (lf 783720904639398026) (lf 7852466261) (lf 8658034753) (lf 783720904639398026)) (node (lf 12685090997) (lf 16980353237) (lf 11678277678) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b2379c3750741 0x188a37ac5af037e 0x169237bc1bf0382 0x1bde37b85a1037a) (w 0xc961a1841b0649 0x114237cc2fb05ad 0x1bdc25a46fb8a02 0x1bfe0dd82a08dfb)) (q (w 0x1c0635d846d0d85 0x1b6c35d83b30ba9 0x1c161e182d68e07 0x1c1e23685010a2d) (w 0x852384c1c10969 0x14042b8470b82be 0x114e0a684528e1b 0x1be2387c21d0429))) (q (q (w 0x7b410a47118622 0x1c5616c83968e27 0x44238bc1bd0541 0x10aa38cc113011e) (w 0x188a38dc34b024a 0x140c356471d852e 0x142435a471f8a02 0x18aa390c71f0db6)) (q (w 0x66a391c63b0a06 0xa4c310472582e6 0x7bc0094727852a 0x16642c647298266) (w 0x78609b81e10b12 0xa6a2c4c0bb0229 0x80c27e458d84be 0x1cae0de81988b33)))) (q (q (q (w 0x15cc27282610a89 0x6e423784b084c3 0x11be00b80308373 0x139617982fb074d) (w 0x14042b9846d0a39 0x6140c385548e5b 0x1cc612f829c8e5f 0x1cce33083fb0cdd)) (q (w 0x10c421983810e21 0x136a39ac3eb07d2 0x8cc0a5473789d2 0x1cee1e784348e73) (w 0x18ac39ec0ab021d 0x1d06054810e8e7f 0x1d0e33b860d0025 0x8b4062474580d2))) (q (q (w 0x1d26149829e8e8f 0x1b4411e83d10a61 0xab23a5c4470896 0xd7421a474d83ae) (w 0x18fc2c286488e9f 0x1d4e2bc86c48ea3 0x1d5630f86930025 0x1d5e32d86050025)) (q (w 0x183e307867b0025 0x180e32186030025 0xab43acc189051d 0xd4416b475b8552) (w 0x10d420684090ebb 0xfe43ae475f8862 0x1d861a684328ebb 0xf3c1e482d7081a))))) (q (q (q (q (w 0x102416b47638ebe 0x6341554765881a 0x1ce23b3c2850ab2 0xc3432e47398472) (w 0x100c18483ea8ed3 0xee61dc87048ed7 0x1c16307806b0d2d 0x183434a806b0025)) (q (w 0x1db638284190cee 0x1dbe20d841d0d4d 0x106432f476d8eda 0x12a431147718cc2) (w 0xd3416b47738cba 0x1dde331865d0eeb 0xb5c3bcc6110025 0x39c07580128ef7))) (q (q (w 0x107433b860d0efb 0xaf415f83e48eff 0x1e0e0ef82468f03 0x1e16224844b0aa5) (w 0xfec21983e50e22 0x1adc28186f08f0f 0x13e418c85528f13 0x2a4062478b85ae)) (q (w 0x70c155478d8452 0xb5a3c8c2850f1f 0x1c408a47938806 0x1a9c28186c28f2b) (w 0x1e661fb82d68f2f 0x193432287630cb1 0x1ac088479b8c86 0x1b4c30f87388f3b)))) (q (q (q (w 0x52a3cfc26f04e6 0x187c31e87a18386 0x14cc2a347a38da6 0x1e8c0e3863c8f4b) (w 0x1aac306814a8f47 0x4c409982528f4f 0x112422585548f53 0x1ea63d487390f57)) (q (w 0x187e369861f0295 0x1ea611982390f52 0x1eb632385030cad 0x4de09b85870b15) (w 0xfa22c3c30d07d5 0x1a4088458b8126 0x1ec6051810e8f5f 0x13a429547b381ca))) (q (q (w 0x1e860e387a08f6b 0x9bc153818304a5 0x1ee622584d88f6f 0xf412947bb888a) (w 0x1efe07681148f7b 0x1d5a3e0c3770749 0x19741bb87c380d6 0x1ac03486288f8b)) (q (w 0x4bc099821a8f8f 0x1f2e03481148f93 0x1f0c32e47cd81d2 0xaec15f83a88f87) (w 0x19b427f866a8f9f 0x1f4e27484d88fa3 0x19b23eac0e7021d 0x10ba3ebc5790ae6)))))) (q (q (q (q (q (w 0x11dc3b282d706ae 0x1f66295852f09e6 0x19b23edc4e90a4d 0x10ca3eec57b0b06) (w 0x19a416b876506ae 0x1f7e32d86630cde 0x1f862bb85730d85 0x1f8e2bd85810d85)) (q (w 0x1f96330857d0cd9 0x1f942c2857f0d85 0x81c0b4814a8fcb 0x1f9e0c4852b0a5e) (w 0xa143f4c1d10555 0x4bc09982128fd7 0xf443a587e70fdb 0x8a415482ad0a16))) (q (q (w 0xe4407c809e8e97 0xaec17740f9840a 0x1fbe0fc821285df 0x1fc63f687a1034a) (w 0x10c43f9c08901f1 0x1e823fac0cf019a 0x1e863f681570fde 0x1fb604580f5013d)) (q (w 0x1fd4087838d040a 0x8a415480a90f1a 0x1fd618683e48fdf 0x1fde12f825d0bf9) (w 0x1fe6327825d0be5 0x1fee2fc825d0ca9 0x1ff62f1826b0c79 0x1ffe2ff86270025)))) (q (q (q (w 0x20063bf80e70f85 0x1f263e787c90025 0x22c1c880f7013d 0x19cc305801281ef) (w 0x200e21c86bc8c17 0x135a402c1fb013d 0x412403c4450896 0x56a404c4150516)) (q (w 0x1414359480b825e 0x15f4374480d8a12 0x94a3f1c7e30d7e 0x14a2407c26d03c6) (w 0x852408c4470896 0x18ea409c0a503d2 0x146a40ac62b075a 0x36408a481789c6))) (q (q (w 0x206e135829c9033 0x146a40ec1730491 0x3b412a481f8762 0x208e076810e9043) (w 0x2096248846d095d 0x952413c0390221 0x2cc087482983d2 0x20b61b584ca9057)) (q (w 0xb5a417c4910a85 0x77c266483186da 0x20d60ff828e9067 0x20de05c80b30025) (w 0x209241cc4490939 0x99412448258ac2 0x7dc0ff82549077 0x20fe0768110907b))))) (q (q (q (q (w 0x5fa420c0b30fa9 0x210e12a8259030a 0x1c12422c0ed04b1 0xc0c017470580de) (w 0x15bc0dd819a908f 0x212e058810e9093 0x2c4009484d81ce 0x364088484f816e)) (q (w 0x214e248854890a3 0x45242ac25b0551 0x183a2c5c0e70b16 0x84089485781ce) (w 0x216e14782a690b3 0x4fc0a0885d83ae 0x218607683e890bf 0x151a431c3f50a8d))) (q (q (w 0x1bc089486584ca 0x21a61fa854290cf 0x21ae34b84190d29 0x15bc2b0825d0539) (w 0x11b41a584b490db 0x21c60df819a90df 0xf94439c3ff0f25 0x1dbe3b7886a90eb)) (q (w 0x39c1f68093021d 0x21de1c584f890d7 0xfa243cc1fd0aad 0xb74439487b81de) (w 0x154c10384f890fb 0x106c305487f8ab2 0xe141be48818c1e 0x221611382a69107)))) (q (q (q (w 0x132a262c4c50935 0x15bc43848878ace 0x222612d829e90e3 0xfb2445c38f0ab1) (w 0x1d72446c2bd057e 0x10c421a875d87ee 0x22461a9842e911f 0x224e03780710ffd)) (q (w 0x210a44ac0e70c05 0x225e12c88438262 0x155a44cc3030109 0x6ec2db489b84e6) (w 0xec428e489d8c6e 0x65c0de889c913f 0x227637b889c9143 0xfac04b80eb0ead))) (q (q (w 0x24c38548a387ca 0x12941f6880b0132 0xcf403888010f86 0xfdc1fc82d706a2) (w 0x1dc4331865b1146 0x1c2e32f841d0cba 0x1bdc31f81730331 0xd5408a866901da)) (q (w 0xcf425084a90ee6 0x15bc385806f0042 0x107432e8771029a 0x1362385c6670cbe) (w 0xd4421a480189fa 0xfdc1fc82d705ea 0x1dc4012877d07d6 0x1c2c32f841d0cba))))))) (q (q (q (q (q (q (w 0x1c2e33186050cb6 0x196c42c877d0221 0x107432e83390c0a 0xb5a385c70b0cbe) (w 0xea41d282dd076a 0x2ec3be810e914b 0x1c2e38586050cb6 0x229e1dd82dd074d)) (q (w 0xfb242cc01d10b1 0x124425948a986ea 0x1c2e42c870a9157 0x1df408a87c507d9) (w 0x196c1a887768f8b 0xfe416b47778cba 0x22b613285e690b3 0x1462457c3f707c9))) (q (q (w 0x941d4451988da 0xe2416b48b18042 0x197403787c29167 0x22d607381148f87) (w 0x138427185270cd9 0x15bc2b3883a916f 0x22e61c582d69077 0x22ee1da83bb05ad)) (q (w 0xb5a45ec2e70751 0x23061c088bf879a 0xcbc21983e1021d 0xddc3e148c38226) (w 0x230c3b888c58752 0x230e0898323066e 0x19a423583470df9 0x1c2c2b0849f08d2)))) (q (q (q (w 0x4fc12046fd8b4a 0x138c2a9866e918f 0x199421c888709c2 0x1b4333843f0dfa) (w 0x1d5c18a866d00be 0xf7445d83bd0cd6 0xe9c1b5837506ee 0x198c32d856b0752)) (q (w 0x1984089803b0c0a 0x197420e865f0836 0xc4c1f4456b9186 0xddc1d288bb0dfb) (w 0x15ac00f877d0026 0xec30286630cb6 0x197c20d86610226 0x15ae461865d083a))) (q (q (w 0x10c2443c3110865 0x230e331865b1176 0x1bdc0cd81730ccd 0x3b4036863f0c46) (w 0x15ac2b783eb1146 0xd5c1ac866900aa 0x230e46181130866 0x107432e88671145)) (q (w 0x230e2b588c30cbe 0x106c1bb87c30225 0x230c3b886610752 0x13941c182d69193) (w 0x198c32d83170752 0x231419e48cb9192 0x23162b5865d1196 0x232e26584390ccd))))) (q (q (q (q (w 0x19841fc88bb074d 0x198c32d88c50836 0x26410d48c59192 0xcf43e180e707da) (w 0x107432e83f70eee 0x2324462865f0ee2 0x13ea385c56b0e16 0x2316293852f0406)) (q (w 0x7c04c80390025 0xfb408a825504ae 0x96c132863f01da 0x1f0a464c6050cb6) (w 0xdec08a865f083a 0x1972466c3df06ea 0x1df432f82df083a 0x181432d83ed074a))) (q (q (w 0xb7e38582f50ad6 0x233433588b70a8d 0xbd417b88c905be 0xfdc1fc85e705ae) (w 0x15841f7873307fa 0x15ac331865b0ace 0x20ea16fc41f0e16 0x7e4146483b82e6)) (q (w 0xb7e16f8432916f 0x188a464c3f710b1 0xc5c3cc48cd9076 0x196c16f82f31186) (w 0x1f1216fc70b0cc6 0x15ac32d860505ce 0x1c2c330841b0cba 0x1e7216fc2df0ee2)))) (q (q (q (w 0x2ec16f456b81d6 0x1f1646686668e17 0x11fa461c46d0961 0x2336293852b02da) (w 0x213a467c1690a5d 0xb7c32d8605061a 0x1c2c32f841d0cba 0x159c2b08548909f)) (q (w 0x10c41c0877691a3 0xf94011801b067a 0x1cce32e87331146 0x12a431f87c50bcd) (w 0xfac06880ed01b2 0x106442787330cba 0x1c2c3b8865f083a 0xbd421a473385be))) (q (q (w 0xb7c04987c3067a 0x198c32d83f905ae 0x1dc439983f70eee 0x1c2c32f841d0cba) (w 0x8c19e47c5909e 0xfb2451c77d0212 0xfdc3bb88a30f8a 0xb7c302865b0e66)) (q (w 0x197c20e865d0ee2 0x12ba16fc84f0e16 0x20ec31846058922 0x1c2e36986cb0c9a) (w 0xd4425482d70be2 0xfb406880ed1146 0xf941fe83fb07f2 0xcf41a8877a8e67)))))) (q (q (q (q (q (w 0xfb41f2810907f2 0x1dd61a887748ee3 0xfe43bd82f50ee1 0x18443ba8433086a) (w 0x1ccc002800b001e 0x1dc641d86848e67 0x17a434984a90c4e 0x3b406c83fb0c86)) (q (w 0x1dde1f683e501a2 0x1cce3bb88af0e65 0xa3c15584a103b9 0x4ec09e83e507f6) (w 0x364076877d0272 0x20ee2b787248f8b 0xf941fd87710d25 0x1ffc3e286430bd2))) (q (q (w 0x34407380ed01b2 0x1bc038806b00ce 0x1cce3998113021e 0x1dc61aa80670679) (w 0x8543e2c15f1015 0x254451c21b109f 0x4a457c0b1021e 0xe822e0c5cb0b82)) (q (w 0x146a198c4350662 0x235626d88d389c2 0x235e15681ff0555 0x23660a0814503ba) (w 0x20c0ea803100fd 0x129c21e48db80b2 0x4e609c801291bb 0x1cc14781a70555)))) (q (q (q (w 0xef41ac878b0226 0x22ec17d8775073a 0x4f430884330862 0x3643be83df0276) (w 0xdd415f80eb01da 0xd7416b48df86da 0x238e0a488d911c3 0x237c472c0bb021d)) (q (w 0x239e02c811091bf 0x1dec24f80eb06d2 0xcc405982f305da 0xfdc1d284350742) (w 0xec41b433187f2 0x1df41f6810f0222 0xfe419888bb0c22 0xcc405d87ce8663))) (q (q (w 0xed43bd433191be 0xc4401f80e705f6 0xf941f484330862 0xcc646f83310f02) (w 0x238c3bec1f10435 0xd5c46c877c91bf 0xdd41ef843311be 0x1df61c0810f01da)) (q (w 0xe9a46fc1eb0435 0x17c00f83a90efa 0x2e4089806d003a 0xcc40018005000e) (w 0x10d418b84308663 0xb2c16883d90efb 0x1aac20e869891c7 0x10cc388843091d3))))) (q (q (q (q (w 0x23b616682c511d7 0x23be305841d0e85 0x23b41f0810f0036 0xcc4474884d0076) (w 0x23c60f5825891db 0xa3c479c2270551 0x56c10948f58296 0x1a720adc1410442)) (q (w 0x19140d988f79076 0x23ee0df88f691f3 0x20d40c884c70d3e 0x191447c82ad0556) (w 0x20d617d830111e2 0x107447888f70c89 0x9bc12b48f7837e 0xd7447b869e91f3))) (q (q (w 0x1f1c2d58835086a 0x107430580590072 0xff4087801b00aa 0xdf4474873507f6) (w 0x213416688ed07da 0x1aba41ac331058a 0x1f9c154483b9076 0xb14460822b055a)) (q (w 0x62415447e78596 0x6fc41d48c1855a 0x1ac424f843c9077 0x230410584d91076) (w 0xb3416288f509fa 0x56a41dc6470c1a 0x20ec0f388d9093e 0x18ac2d688f10fce)))) (q (q (q (w 0x1d0c03480590072 0xfec1be88350c1a 0x1cd41f6801b07fa 0x23a402a884d021e) (w 0x23b416682c50662 0x6fc1a384b282b7 0x127c35786b10922 0x207435747e78ac2)) (q (w 0x994315856f0ace 0x17b435b864700da 0x34442683310e86 0x56c06c80ed01d6) (w 0x191402a88fa906b 0x16ac036862901da 0x3ac426860b00be 0x207434e483b883a))) (q (q (w 0x191403682650c52 0x107430585eb0d4a 0x21342b78567106a 0x36407680eb01a2) (w 0xbec218415b82b6 0x20d61fd881d8866 0x96c2ac415b82b6 0x107441d869e91db)) (q (w 0xcc447487351077 0x154a47ac3fb0f02 0x12e416b88f78716 0x1ce406248fb86ae) (w 0x154c1be84e911c6 0xb4418c8787013e 0x17c00a88d906d2 0x23d4306874300da)))))))) (q (q (q (q (q (q (q (w 0x3ac08480d911f6 0x1e0421984310e6a 0x23a442683fb0ece 0x77204fc15b0662) (w 0xab429488c102d2 0x16b43f384aa8c1b 0x1ce634a86b70c56 0xb5c187838107c9)) (q (w 0x1ce23f3c78106ae 0x21343a1806d00be 0x1cd407587e7013e 0x56c21984310f02) (w 0x1f9c41d833111d2 0x10cc218873501d6 0x56c19888e90f02 0x19dc20e8672813f))) (q (q (w 0x27c1fb83f905ae 0x27e19888e902b6 0x4d430883cd1001 0xfe4009877b0266) (w 0xafc1c0837d07f6 0x23643998433086a 0xce4199806b00de 0x27c25484a100ce)) (q (w 0x1cca04fc84d0662 0x1c2a0adc3e107be 0xe043ba85f10f0a 0x10cc218832d0e66) (w 0x344254815b0f02 0x27c08880d901da 0x1a7420e86ae82b7 0x16b420e85aa8667)))) (q (q (q (w 0x1c2e05b877e8c23 0x1cce314841d0c55 0x1ce6358841d0d3d 0x1c2c3bfc0b70c15) (w 0x27c08880eb0226 0x27e198815b109a 0x1cca0adc4e90aa5 0x227425086110376)) (q (w 0x6ec314433185be 0x1f9e44e84a10b56 0x1dde15e82bf0eed 0x20062a782070521) (w 0x19ba21ec4450879 0xbaa41dc5770b0a 0xd2c21542eb85ea 0x23d61ba83a491b3))) (q (q (w 0x1d2247ec38f09ad 0x14e431a48ff84ba 0x15741d784269203 0xfec2ab49038ace) (w 0x149c0b6852a920b 0x1bf637e83ec920f 0x852484c1eb09bd 0xd6421941e583ca)) (q (w 0x243627f85709217 0xfa41f2803f061d 0x206e2bc881a921f 0x24460fe84d309f1) (w 0x1272489c57f0539 0x160c2b8449d863a 0x14d42488488922b 0x6417c8030922f))))) (q (q (q (q (w 0xf2416b401982d6 0xf1c45f42f9879e 0x23861ab88e0917f 0x24660fe820704a5) (w 0x246e23683b30a39 0x21404180150061 0x247e17283a8923b 0x18ca490c21f0a39)) (q (w 0x19c08949238e1a 0x249e0f584d8924b 0x42a494c343095d 0x2841cd492b80b2) (w 0x24be1a28326925b 0x178a498c25b04ad 0x109a499c11b01aa 0x11ac22849358766))) (q (q (w 0x24e61a2842a926f 0x202a49dc3ef084d 0xa1c154493d82ba 0x250616d839a927f) (w 0x8624a1c3f5084d 0x251e0a88945845a 0x15c22c8c5910585 0x1c1c31b49498a6e)) (q (w 0x1bee23686fa9297 0x4524a6c6330c6e 0x49c14e494f80d6 0x254e310825f12a3) (w 0x4424a5c94b0c65 0x8c1d249558076 0xbb41d049578742 0x13842a1495992ae)))) (q (q (q (w 0x257603385a092b7 0x108a259c3430965 0x14242b8495f8756 0x258e23584ae92c3) (w 0x10ba4b2c3bd1199 0x844054967877a 0xf924b4c213042a 0x170a4b5c31d062a)) (q (w 0x1604494496d8462 0x25be16d83969253 0xc6421749718c52 0x3b43104973863a) (w 0x25de113821292eb 0x8524bcc3430845 0x254c2e1497b8126 0x8ac11881eb0c46))) (q (q (w 0x79c26c4953843a 0xebc4b6497d89da 0x25fe1c2852692db 0x10aa4c0c34312bd) (w 0x26163118983824e 0x261e31385ff106d 0x18f4316876502b5 0x189c31885750b02)) (q (w 0x262e439815a9313 0x14bc4c6c16308fd 0xea405783da931f 0x163c16149918742) (w 0x137c0fe84fc8587 0x46414e458f89ae 0x145a4cac21f1327 0x265e23685010af6)))))) (q (q (q (q (q (w 0x25624ccc9610c55 0x4a44ae499b877a 0x34c02f801292bb 0x168406a88370226) (w 0x484094873f0bc6 0x17fe1c986270bfe 0x149a41bc0f107d9 0xb6c2284937926e)) (q (w 0x267608c886c88a3 0x1c9a4cfc1eb0e4d 0x10242a949a181da 0x10a24d2c4ef1347) (w 0xe2421a49a787de 0x1d942a949a98866 0x26b617283a09357 0x43c4d7c0370225))) (q (q (w 0x8ac4d086229363 0x26d610f89129367 0x18ea4a5c94b0c75 0x14aa4c4c9890af6) (w 0x58423749b78456 0x2016046880488df 0x7c221ec1350879 0x112c27c41f18266)) (q (w 0x13ee22584fa89f3 0x5f221fc135087d 0x4c40c0417d8262 0x5fe098817e8303) (w 0xbb21bec2bf06f9 0x112c27b42ed8576 0x1666225859889ef 0x126a27ec44b09f9)))) (q (q (q (w 0xaf4187449b8892 0x1c4615e8710861f 0x120a23fc44708fd 0x111c2404483888e) (w 0x227614c889c8903 0x220a449c06b1125 0x112c43b4883857e 0x237609a88dc90ef)) (q (w 0x2442175c2bb05d5 0x14dc13049118896 0x110e22184e684c3 0x2022096c12d0875) (w 0x1124262404f809e 0x131614c87e68877 0x1c6a273c0ad128d 0x15ec0dc471b8b02))) (q (q (w 0x1636149858c8373 0x23623cfc79f0f51 0xaf447547a98b02 0x4ae09581e08fcf) (w 0x1e820f0c57f0e0d 0x1f3c45247078546 0xe6e20c839a8f43 0x109a404c42d11f5)) (q (w 0x106c21548a58b0a 0x23ee2c084ae91d7 0x246a3ecc8110fb1 0x1e143c5491b8afa) (w 0xb0e2c982c28f17 0x4a097c12f0025 0x4d4009413d827a 0x4c60988012826b))))) (q (q (q (q (w 0x4a099c1330025 0x181c009413b8276 0x181e30a80128b27 0x4a30ac61b0025) (w 0x178400946198c32 0x186e30e80128bc3 0x4a30bc6170025 0x140a540138b3e)) (q (w 0x2e005814a800b 0x52a007c00f0295 0xae4096414b8c12 0x19f43bc412d8882) (w 0x1826160843c8b3f 0x237221fc445087d 0xe14488461d888a 0x4d616081348ef3))) (q (q (w 0x52a158c2b10b25 0xc6421d414b8cfa 0x164e34086068877 0x1862303c68b0c29) (w 0x17a42f046158d12 0x1866347861a8bc3 0x4a30bc6850c2d 0x15e42c640138b52)) (q (w 0x16a615187f08b1b 0x246a30dc35d1011 0x8ac31147f18a02 0x2376196842e9013) (w 0x135c1f2890f0716 0x18c416b837107ee 0x86a488c627087a 0x14099491b803a)))) (q (q (q (w 0xd3425549478016 0xaa431149b986ae 0x148415349bb8e4e 0x26f601e817e8a43) (w 0x26fe00180931145 0x225a4e0c18502fd 0x1d224e1c009012e 0x26e421749c584be)) (q (w 0xfe444383e49373 0x271e18583ea910f 0xfe44dc49c981da 0x14241a689709373) (w 0xc24449833c92e3 0xe5c16c82db0c52 0x1cca4b8c9710a12 0x26e41d589710ec2))) (q (q (w 0xdac1ba837b0c56 0x24441fc8633110e 0xd5c4c486368ec3 0xc2c4e048878632) (w 0x1c9c1f5825904aa 0x23f2488c9a1133e 0xe1426f48fd8706 0x1c8c2b8497189b2)) (q (w 0xfdc191890e9313 0x267e313863105ae 0x18a24dcc21f0539 0x1d844cf89c1894a) (w 0x155c0c8849a933f 0x267a4d1c9a31397 0x189c31882d706e2 0x44401980fe933f))))))) (q (q (q (q (q (q (w 0xa0c15549cd81aa 0x224102809c939f 0x274608780ff0206 0x2dc4e9c1590431) (w 0x1c9c3ff86230456 0x274406b80d501a6 0x103c48549d587a2 0x2766135854893af)) (q (w 0x2c00780050ffd 0x2776058821493b7 0x50414749df83da 0xc6c1ab89d503ba) (w 0x6241688359062e 0x27860ef870e93ab 0x1ffc054822913a5 0xdec1f580eb11c6))) (q (q (w 0x278e1fc83e506ea 0x3c410981590ffd 0x275415649e583d6 0x8ac4f289bb0efa) (w 0xfac1bd89e302b6 0xfe4188831907ca 0xc9e18383269377 0x244431189bb0865)) (q (w 0x1562488c3f90ec2 0x14f42b849bb84e6 0x244431a80ed0c42 0xfac1ba8723133e) (w 0x267c1fc831107ca 0x244629a85708e47 0x267c4eac3f90865 0x84a391c72313c7)))) (q (q (q (w 0x77426989e582ba 0x8ac15688c10c1a 0xc441ab83e50c1b 0xfe421983f91216) (w 0x18dc44e88aa93cf 0x18d419f835906ae 0x210c478489d8c7a 0x22744ea484383d6)) (q (w 0xf9244ec9e70c46 0xfe44b383750622 0x56c18c843293cf 0xfe4391889d13d3) (w 0x12943994723933e 0x2e417483a8913b 0xc2c07387ff13d7 0x22741ba86fd07ca))) (q (q (w 0x1d844cf872307f2 0x1d861a984328e47 0x1c8c4cf888713c5 0x221e21c84ca8e47) (w 0x276a44ec82f0c69 0x267e31882350476 0x1e62404c7271011 0x12ba4f1c6270c62)) (q (w 0x2c43ff49ed891e 0xe142ab49ef816e 0x27ce4f6855293e3 0x243a4fac9e30861) (w 0x27de1f2832d0c4e 0x10ca4fcc05f0225 0xb5c4fa838113ee 0x278e4f186270c62))))) (q (q (q (q (w 0xe5a4fac4e3132d 0x14e42b849f786d6 0x13fc4fec63513f7 0xdac1cc49ff8c72) (w 0x280e10e82a09403 0xfa4047803f0ffd 0x28161d2895707ca 0x1512503c53b0ae1)) (q (w 0x2dc0894a098922 0xaa40c481dc9417 0x21542a24a0d855a 0x3ac07387fe90ab) (w 0x74413782aa941f 0x284e25e897e9423 0x15c250ac5070ae1 0x28663198a178a0a))) (q (q (w 0x13cc50dc9cb0aa5 0x287e2798552943b 0x26fa510c22703b9 0x81c27c49bf8132) (w 0x289611482a89447 0x289e08780c101fd 0xab40c4816703b9 0x28a63f782290552)) (q (w 0x1562515c01f0751 0x276a511c5531446 0x25e431b49db8c62 0x28be05583a4945b) (w 0x104e209841505ad 0x288c20ac38911ed 0x28c609385c291ef 0xaaa2ffc5ff0b85)))) (q (q (q (w 0x178c1438a3383b6 0x49408d86230b42 0x49c2ff4a35824e 0x28de11989da8bff) (w 0x135a51cc0ab074d 0x136251dc4ef06de 0xe145114a3d89e2 0x3641f44a3f8aa6)) (q (w 0x290e4f58a0e9483 0x18cc31c837507d2 0x18ec2b8850109fe 0x2812522c98907de) (w 0x127c3194a0586ea 0x15c45228a2d0a02 0x138c4174a458c76 0x291e05788f4905f))) (q (q (w 0x170c2b884ff0c72 0x29141d588150766 0x20140654a458c76 0xfac02a8326900b) (w 0x240431c4327822a 0xd0c2154a49948a 0x14f443086209497 0x9ec0bf4a4d8c6a)) (q (w 0x29345224a4f84b2 0x15642698a4e949b 0xc3c1f183150aa6 0x294607683ea87c7) (w 0x188429a863d07c6 0x95a1f1c6350a7a 0x25541f54a5384e6 0x18841f180f114ab)))))) (q (q (q (q (q (w 0x291419186350a7a 0x28b21f1ca49149a 0xf8c1f78a2d893e 0x14f431a4a4d902a) (w 0x296629a863494af 0x24b40874a5b8c7a 0x188407682db0aca 0x2054526863314ae)) (q (w 0xe9a526ca450c56 0x2e43ff4a5d85d2 0x170c51a842694bf 0xf0e1f783a10786) (w 0x3c4454804104ad 0x137c26b87290a9e 0xdd417182e1087a 0xe841d583c29153))) (q (q (w 0x189c52d88731152 0xe821e1c3750c62 0x22a61a183ef12be 0x253425784850c69) (w 0xb64170863308da 0xd0c52d88731152 0x29241ba83c30c6e 0x189c1f18a570c42)) (q (w 0x2934522863b0c62 0xfac04b837c85b3 0xf8e04a82148787 0x1e0a242c8e10865) (w 0x2644e144af81a2 0x2622454c37d0f07 0x257e31e894d94b2 0xaa406687f3019d)))) (q (q (q (w 0x12141da8430819f 0xd741ab89e28fe7 0x14cc4864989885e 0x270e31d863d0c72) (w 0xeec21a82f30de5 0x18b44af89c30e46 0x27fc31d495f85b2 0x27fe18783ea9387)) (q (w 0x243c1be8009012e 0x29160f58212946b 0x257a524c21d0a39 0x18b44e18723106a) (w 0x9ec4ed42d985b2 0x270e1fa842892bf 0x1006202840105ad 0x2312202c0b914b9))) (q (q (w 0xf7c5214a4d85ee 0x295e1a184289487 0x170c02c81250b41 0x43c39f8111130e) (w 0xb8c1d3473f8c56 0x298611582a694b7 0x2862531c4930aa5 0x29961a18637093e)) (q (w 0x86c10c81f703e1 0x29a605b815914cf 0xc9c0768a0f01ce 0x15c4283862b0176) (w 0x18e45328a190c72 0x127c31b43278c5a 0x1cfa535c34314cb 0x141c31589a71486))))) (q (q (q (q (w 0x269e50c8a6b0ae2 0x286617083c1074d 0x18b431c89a7064d 0xb5a193c6391202) (w 0xb5a1dbc3c1076e 0xab24d3c3d30796 0xe3c4624a43847a 0xe2418b86f894d7)) (q (w 0xb3423b88c48df3 0x29be23988c494db 0x276a1e1c3c307c9 0x8f42974a7183fe) (w 0x11ac28f89f294e7 0x13d4112852893e7 0xb3417e88c494eb 0xb444b188c494ef))) (q (q (w 0xcfc3188a7713c6 0x18d424882d9085e 0xc9c4c486370c7a 0x18cc50b86389313) (w 0xfdc1fc89e314de 0x18c416c83271312 0x29be1fd84309313 0x18e448083271312)) (q (w 0x18ac28389fc9203 0xb641938901077a 0x7a410d43278c72 0x2626112852a9203) (w 0x276a53cc20709f5 0x8bc2974a7b845e 0x28c6518862294fb 0x29fe16682d113c5)))) (q (q (q (w 0x2a0623f814109f5 0x11c431b83430c09 0xa2414589da9507 0x2a1e17b83a0950b) (w 0x137a4c4c4ed1311 0x124447d4a8986f6 0x49c45248fb8686 0x125c0e984c69517)) (q (w 0x2a360c88556892f 0x178c14281210c45 0x2a3e0ff8a8513b6 0x10f24f6c9ed0aa9) (w 0x23ec26b863708e2 0x18d4313846b0a3e 0x135c24f843c91f7 0x76424b89da9523))) (q (q (w 0xcfc1a284c70b42 0x18dc54884ed0846 0x25ac1d588fb12f2 0x189c31882d9076e) (w 0x56a47dc32706ea 0x23ec31e89798806 0x189c1ba83b712d6 0x23ee19382d90c62)) (q (w 0x1424319898114c9 0x23ee31688fb0c56 0x258a4c0c3751481 0x18d4248862d0686) (w 0x14a44a984da92c7 0x274a4a9c2d9064e 0x3741eb87ff015a 0x243c1f482cb01c2))))))))) (q (q (q (q (q (q (q (q (w 0x254c29184eb0c4e 0x18ac28486330646 0xfbc1fa85e31302 0x18b416c832711f6) (w 0x26142e1495392c6 0xb641d582310456 0x3fa4c2c62d0686 0xc2c16b83d3013a)) (q (w 0x1ffc070804907d6 0x84c0a9815913b6 0x261429484ed09a6 0x189c4a9838106f6) (w 0x18ac28486330c62 0xfbc1fa85e31302 0x18b416c832711f6 0x14243198a6512c6))) (q (q (w 0xfd42f189810c56 0xfbc31683270c7a 0x25ac1db495391f6 0xd0c4f9496386ea) (w 0x14a24b5c4710c6e 0x18cc4b58a7514f6 0x6444b1862b0a12 0x254c274815b0aae)) (q (w 0x18c431388fb07de 0x23ee193862d05b2 0x11ac17b8a8312b1 0x18f431a83230c4e) (w 0x256c29349538742 0x18f42488a0507de 0x261610584de92b7 0x18dc297849f087a)))) (q (q (q (w 0xdd41d2895312b6 0x254e31a85650c4e 0x170c31183af1305 0x2a0a4adc2310456) (w 0x260e31982d908d6 0xb624e9c1eb04a9 0x260c1a1852f12b6 0xc9c4a9862b0a12)) (q (w 0x299431a863d05b2 0x254c31585090c66 0x21ca4a9c2d9064e 0x189c5028375150e) (w 0x2a340ad495b8c62 0x262423989db10e6 0x256c31585090c66 0x254c2748527120e))) (q (q (w 0xc9c318862711f6 0x18d247dc62d05b2 0x254e31e89119222 0x258c4bc498391f6) (w 0x28b43164963876e 0x25442e149798756 0x267c4ed8623047e 0x25ac294821d03fe)) (q (w 0x56c2ab825b0322 0x13a4316897907de 0x25ae16c83271306 0x10f416d89f709ad) (w 0x258c315896b0c66 0x189c1d5898309d2 0x23ec16c83270c62 0x267c11b8a3091f7))))) (q (q (q (q (w 0x38c088496b93b6 0x262609085e312f3 0x87412d8a8f0539 0x170c11e862313da) (w 0x256c3158423075e 0x14ac483862d0686 0x23ec274852708d6 0x256e16c8983064e)) (q (w 0x257a4f6c4950aa9 0x124c0ad495f83fe 0x27ce1b8887305ae 0x11c423b843d09ae) (w 0x18c4313895b0c6e 0x23ec4c184e90a4e 0x29c24adc2d9064e 0xfbc0ad85570322))) (q (q (w 0x13a4483852b12b6 0xb6419388fb1306 0xf34379899891f7 0x1c8c239863305ee) (w 0x256e16c832711f6 0x25a24c1c26f054d 0x29644ad49f783d6 0x227431e495b8c7a)) (q (w 0xf344ad852709c2 0x23ec16c83270e46 0xe9244ec63d14b2 0x1c8c1e68375130a) (w 0x266416c88fb064e 0x127c29a8633087a 0x18dc23b852f0c6a 0x1c8c1e68627113a)))) (q (q (q (w 0x18f416c88fb064e 0x22741f78430913b 0x23ec1938723079a 0xfec217489d85b2) (w 0xf34274852705fa 0x23ec16c83270e46 0x19c08842d9913a 0x22760b4847e864f)) (q (w 0x24cc03389870225 0x1cfe092873f0b42 0x178c2d080d9064d 0x170a47dc11b024a) (w 0xe4c39f4933824a 0x256e18483c28e7f 0x261616684f31199 0x176031805d0ffd))) (q (q (w 0x18ca4c3c4f305ad 0x18a42828a2d894a 0xb644e04a3185b2 0x287650e82d69483) (w 0xb5a52cc2d112b5 0x10a250fc873143e 0x27f2538c34b023e 0x26224fec6391462)) (q (w 0x81c12a495d92ba 0x100620083ea9313 0x276a3d2c4e30f49 0x94a518c2850502) (w 0x7cc0954a7b84e6 0x7ce11582a88257 0xb0e16185970885 0x334173802b1015)))))) (q (q (q (q (q (w 0x8c405783a70432 0xae39f85c3078a 0x110e16c8629094a 0x18ac25289610c65) (w 0x108c1a585a10886 0x18f431a8535084e 0x18dc31682d90c52 0x64c03f44438c76)) (q (w 0xc141bc855500ba 0x233426b896b151e 0x10f42958527120e 0x170c25285a1078a) (w 0x108c39f833f0696 0x18a43188627084e 0x110c274863705b2 0x165e31689fd0c76))) (q (q (w 0x56a189c3131165 0x13a418483dd1396 0x258438a833c92c3 0x13641b5809900ba) (w 0x18cc21e850909ae 0xcfc1a585a11482 0x13a42cb862b0846 0x18a4313863b0886)) (q (w 0x18dc4fe862d05b2 0xdd405d891e80bb 0x253416c862913fa 0x110e02e863d0a16) (w 0x110c31985011221 0x1e7a221c05d0c7a 0x9cc15482ab039e 0x14f4310895d0c46)))) (q (q (q (w 0xd2c2e185a11246 0x18d4213842311f6 0x174221853f1482 0x18dc31682d90c52) (w 0x7d41bf82c280bb 0xde405a83a483eb 0xdfe27584d68587 0x188c057860d0749)) (q (w 0x1cfc2ff802b0b86 0x15240fa85428057 0xac21482f10692 0x142431586350922) (w 0x1324312862f0aca 0x18cc31d83ab0c6e 0x18a431e8a411222 0x1744fe862d05b2))) (q (q (w 0x136410583a68057 0x2904466843d05ee 0x18c4313896d0c56 0x13a4293852b0c5a) (w 0x1741d589fd0056 0xb9451c402b8c76 0x170c4a985010c66 0xeac28588150766)) (q (w 0x18b402e82d90c52 0x21f450241f58056 0x7d431886270de6 0xeac015850b102a) (w 0x18b416c862900ba 0x1284314402b93fa 0x962015c02b05b2 0x73c51b405d83de))))) (q (q (q (q (w 0x7d62998a1683df 0x28b2178c079005d 0x18e416c862903ea 0xfbc4c041f58c7a) (w 0x18f40fa83f50bc6 0x24421a4c62d0056 0x18ac52086330a12 0x247a1a4c63d0692)) (q (w 0x288a221c097011e 0x14a22a1c2d10926 0x252a2cbc475045e 0x126a2ffc4e109d2) (w 0x110c52f460d85a2 0x2e41d4462f923e 0xf6c04a82dd0ffe 0x18bc21e8a3b09be))) (q (q (w 0x1fd41f483090772 0x28141ba896307ca 0xac1f786310c4e 0xb64314834913fa) (w 0x257c0c8828c8c5f 0x155c5428237047a 0x56c483852b0b86 0xeac40a83af09d2)) (q (w 0x14f412342378c56 0x1dac068824b0c42 0x96c0c881df0936 0x18a42a9855709b2) (w 0x12842ff863505b2 0x18bc5208237087a 0x18a4313834913fa 0xac1f7862d05b2)))) (q (q (q (w 0x7be0f785c28057 0x10ca086c0d30219 0x1c842b8423787fa 0x10f61fc895a8693) (w 0x22fc1de83f90785 0xf34491863a8bff 0x18a431a8535094a 0x7d4391863d05b2)) (q (w 0xb741d0462f8056 0x1c8c317899906ea 0x18d4319853503ea 0x18a4015863d094a) (w 0xfec21941f585b2 0x29fc3ba81f50c5f 0x18a401586270c62 0x28c4154402b85b2))) (q (q (w 0x28c418e855483eb 0xc0423c851f05ae 0xb661c486310c4e 0x15642ab8493130d) (w 0x189c23b84791462 0xe3c16b47158c62 0x28c418b85550e7f 0xbf426184790e2a)) (q (w 0xa9a261c6310c4e 0x14842aa454d8a9a 0x11e425b84bf1462 0x276c27a85288a43) (w 0x1e7e0e881d7133e 0x12544cf854d0a51 0xf343b2454d8f3e 0x131a43ec4350866))))))) (q (q (q (q (q (q (w 0x1c542a6c79f0a9a 0x1e7c16c854c8f3f 0x15f431d85850c46 0x15dc31e85810c6e) (w 0x1e7e1c0890e85b3 0x221a47dc49305ae 0xf94319863506d6 0xc4424f863909c2)) (q (w 0x23ec50f815b0aa6 0x18f416c82fb0df2 0x16042bb863b0c6e 0x157431886270afa) (w 0x121216cc02b0abe 0x18ec45f83c707f2 0x189c2ba85730c6e 0x23ec47b49118c62))) (q (q (w 0xfec31886270e46 0x2444317863c91f7 0x247e01582d90c5a 0xef41e383110785) (w 0x15ec31b4923917e 0x1c8c491863b11f6 0x18f41fd891f05f6 0x189c16c862d1222)) (q (w 0x22fa16cc02b0c62 0x189c2bb862d13aa 0x128431b48fb8c62 0x1c8c4ad49118b02) (w 0x22fc1de83c707f6 0x18f4488862d079a 0xac318862711f6 0xd3445f48fb85b2)))) (q (q (q (w 0xe2c4cf85289223 0x1c5450f82d7092a 0x188c31b863d069e 0x18b42c285810aee) (w 0x23ec17d86f91222 0xb6401586310c4e 0x1c561fd8760869f 0x15ec316863d0c6e)) (q (w 0xd3c31d857d0ae6 0x153216cc02b05b2 0x18ec31b863d0a42 0x15f42c085770c46) (w 0x10d4316434f8b0a 0xd3e16c802b069e 0x2384290c3f70861 0x15dc2ba862d0c6e))) (q (q (w 0xac31886270c7a 0x14ba2a6c34f05b2 0x156451887618476 0x12544cf852e91f7) (w 0xe8247dc4c311f6 0x247e31c82f3105a 0x247c31583af0849 0x18cc31a86390872)) (q (w 0x170c24f84e109d2 0x157c2ae8a730a4e 0x47c1f784c3067e 0xd842d084070bc6) (w 0x161431188fb10e6 0x189c318854d05b2 0xac2c08637069e 0x29bc2a6434f8c5a))))) (q (q (q (q (w 0x18f21a7c34f05b2 0x18b416c857314de 0xac1a7863b0afa 0xb661fd88908057) (w 0x4421a7c18d0aa9 0x130e02c842581d6 0x12d22a6c34b1385 0xe2c27d48fb8686)) (q (w 0x14a2491c529123f 0x2c40f8494b840e 0x178a4a6c2130432 0x44a4a9c7a9023e) (w 0x24cc3d4495b8152 0x8642d089338152 0x9fc4ed815d03aa 0xfd42a4495d8312))) (q (q (w 0x18d4248895d0bc6 0xac2b48563055a 0x18b4154825b0756 0x257e429863492bb) (w 0x41a4aec95d0c6d 0x108c2e183ef0186 0x62c2d0834b0e36 0x205a4b0c9db039e)) (q (w 0x258240bc56d0ac6 0x5941d585630442 0x16824b0c02b0556 0x109c08f811b03de) (w 0x5944b085e307ea 0xeac01585630556 0xa0c11389da83df 0x158c3d2496183fe)))) (q (q (q (w 0x178c1fa895e92d7 0x158c0f7825b12c2 0x18dc4ae802b0ad2 0x170a0f7c62d0c7a) (w 0x178c033811b12b6 0x16840ea89db04fe 0x108c1a1834b0c52 0xab40c48563084e)) (q (w 0xf9a4aec02b0552 0x273401d809d070e 0x212c054801b0ffe 0x9fc42880d9021e) (w 0xe1e1f783f50bc6 0x14ac10388cf13b5 0x257e15482ad0312 0x44c0b380791419))) (q (q (w 0x170c055896d819a 0x257c31d88150766 0xab4154838712ba 0x158c21340ab8c6e) (w 0x18b4055863c92bb 0x8844ed40ab83de 0xd2c2d081cf03df 0x158c15581650846)) (q (w 0x9bc4cf495f8056 0x63c04149819012 0x18a411c806713b6 0xcfc1a185a10b86) (w 0x109c211811f0236 0xa8c0ff89610bc6 0x257e015856312be 0x267c4d9818b0205)))))) (q (q (q (q (q (w 0x62c03b81dc92c3 0x59406c88510206 0xfd41c385e30556 0xe1e31b895f07de) (w 0x16841a581250851 0x267c11e81cf0b86 0x170a4afc02b0ac6 0x261e31d83b30452)) (q (w 0xfbc1fa89610bc5 0x261c4c082ab12be 0x2ac31b802b070e 0x4ba055c62d0c7a) (w 0x4521c3c0210126 0xb9c1d3495f8172 0x260649d83ea92c3 0x22924c3c17b04ad))) (q (q (w 0xcdc1f6499987ea 0x163219bc3770752 0xecc3d4499f843e 0xebc20c842a9367) (w 0x27560e0829e9397 0xa7a429c53510a5 0x102c16b49fd837a 0x14145034a05881e)) (q (w 0x28b607683ec942f 0x135a51bc0e304ad 0x45251cc38b0702 0x155a520c0e70146) (w 0xe2442c4a5f83f2 0xfac04b83e490b3 0x1bf418783ec94e7 0x9fc11982a89507)))) (q (q (q (w 0x273e0e789ce950b 0x15c2543c27f0551 0xc1448e4a8f8b0a 0x94a0b7c08502de) (w 0x142182c257012a 0x14607f8101031e 0xcf2080c1730915 0xfa2031c2e700c6)) (q (w 0x5340ce4a9190e6 0x29ae53585269527 0x23364628a811199 0x2a06048801b0265) (w 0x212254ac1730919 0xc441b3484982e6 0x22d605988b4952f 0x62454cc1f90521))) (q (q (w 0x2a7610782589537 0x115254fc0910265 0x3ac4404aa18872 0x22d408981110172) (w 0x210444048b58ede 0x1dbc45a806900da 0x2a8e17a82ec9083 0xddc552c3a9074a)) (q (w 0x2aa61ba84de954f 0xdd426b81fd09bd 0x210625488409557 0x2ab607580e71101) (w 0x862557c1c11389 0x47447f4ab182ae 0xe9a559c1bb11ff 0xb9e17388bd0702))))) (q (q (q (q (w 0x215a55ac3070919 0x1c14088485781d6 0x282a382c3231096 0x1c1442b8ab780de) (w 0x15bc2b0829e8e0b 0x17c55985ae9573 0x36455686490bde 0x2104316856101da)) (q (w 0x1c143b788b511ca 0x2aee472876e9567 0xab40ff81f10435 0x3b407381b30556) (w 0x7c1d48375003a 0x22d455d8109155a 0x66c3b78ab30cc2 0x2104316856f02e6))) (q (q (w 0x2aec076864900aa 0x8840f8476f916a 0x1af245ac21b0432 0x1db2382c7050ede) (w 0x6c1f680930176 0x2cc440476f821e 0x1dbc19c803b0d2a 0x106c20c810f0036)) (q (w 0xdd445a476f8e0a 0x2ab400e801f0752 0x1c1420d84190d2a 0x1dbc08480e701da) (w 0x18540b988709103 0x128400986030c2e 0x2204449806700de 0x1dbc07680eb01ce)))) (q (q (q (w 0x1c94301487180aa 0x1db430b88e501da 0x1ac02a856f1126 0xce4262886b00de) (w 0x1c1420d884100ce 0xa7a19cc87105be 0x17c090825d098a 0x36455686450bd6)) (q (w 0xb7c19c876f01da 0x21042b7856110e2 0x44c19cc7050836 0x109405b87428edb) (w 0x1db419c87050832 0x1dbe20381028e0b 0x1c643b680bb0e09 0x7c410a43398672))) (q (q (w 0x299c405814102be 0x1db60de87488e0b 0x1b42420c1bf0b45 0x7444c1486b9022) (w 0xc0417b83a690e3 0x2ab602b819c9103 0x91253cc54f14f1 0x7c5514ab382e6)) (q (w 0x299a551c3a9074a 0x154a55dc705003a 0xfac18a8a230a3e 0x11a444082d710e6) (w 0x7c00e87cf087e 0xdf41f64abd94ba 0x2dc0588742957f 0x293e52782549583)))))))) (q (q (q (q (q (q (q (w 0x20dc1be838307d5 0x452561c30d106f 0x15843a44ac59582 0x2b260a68198958f) (w 0x86410980b7153d 0x2b361c1837c9597 0xb341ff89f11521 0x57442d49f1911a)) (q (w 0x202c0a0885b827e 0x2b3e10a8213016e 0x1562568c1df0489 0x244443e4ad38932) (w 0x21b608e886c95ab 0xce421889110865 0xbbe17a82ee95af 0x133256cc0d50221))) (q (q (w 0x13a44934adb8872 0x160c1a3870895bb 0x2b7e2ba89488e13 0x16aa570c2db0651) (w 0x16045254ae38686 0x2b9e06b810e95cb 0x1baa574c1650a51 0xdd426b4aeb8b06)) (q (w 0x19243a5865695db 0x19aa577c5c50c7e 0x181a578c5b90396 0x2bce367800b000a) (w 0x2bd60e381c30009 0x2bde0e381c3128d 0x180a57cc1850301 0x2bee326800b000a)))) (q (q (q (w 0x29c57ec06d0225 0x2c0607387b095ff 0x95a57dc00f15f5 0x2c160c18b0381da) (w 0x13e2583c0e904ad 0x2c262ac8555071e 0x1462585c00f0ead 0x2c2a28cc56d0ac6)) (q (w 0x2c2e33180050016 0x2c3626c89710b31 0x25aa587c06d0ead 0x39408a496b87ea) (w 0x138c56d4b118146 0x1a45874adb8cd6 0x2c4e054821a961f 0xa5c31f88df15b5))) (q (q (w 0x15b42b48b0f0c46 0x2c0458981df0226 0x199411880a90cda 0x25c5874adb8452) (w 0x202a589c10f0226 0x2c56089886700e2 0x1d5c14b81550c45 0x45407680eb0c7e)) (q (w 0x2c3a58bc0a91482 0x2c5c00e880b1602 0x2b6e56d815f0452 0x2c5e07280e90ead) (w 0x2c6612c818504a9 0x2c2c31182970c7e 0x8a4111820902ae 0xa5c31f4b1b82be))))) (q (q (q (q (w 0x55c0ac8623162e 0x2b6e56d82291636 0x18fa38ec71d0c7d 0x212a58dc2291046) (w 0x2c3c58ec21b012a 0x2c6c14b8623163f 0x256c054822915b6 0x199416d865e95b7)) (q (w 0x8a456d86669637 0x1bf4038830e95b7 0x222c27c4b2187da 0x2c2c39781871117) (w 0x19bc12b8231045a 0x126a591c22915b6 0x15540bf831d0946 0x2c8a397c72f0aae))) (q (q (w 0x3a43974b2381da 0x7dc101825504a6 0x8a456d866f1646 0x45405387569647) (w 0x2c460d6817b1622 0x7fc13d822d1615 0x8a456d866f1646 0x210c01c811495b7)) (q (w 0x8a44788b110152 0x154a56dc0ed15b6 0x25410d4a8d951a 0x44c3ab81af1623) (w 0xa5c31189b115fe 0x8a456d863f0152 0x146256dc0a9021e 0x1b408a451989c6)))) (q (q (q (w 0x5940af81b09647 0x13de44584f6964b 0x222e1a2834b0d3d 0x3ac07380ed0c05) (w 0x3a4072860e964f 0x21bc2d14b298c92 0x158c32b86530c9e 0x2bfc593486f8526)) (q (w 0x2c9e3a08adb0526 0x2682595c9eb1545 0x26863a08adb164e 0x2b6e072864d001d) (w 0x44a593c06d0f91 0x1fc43344b2d803a 0x1ea4571842a965f 0x1ea2571c56f0ac6))) (q (q (w 0x39c3e44b318ade 0x187426c4b338176 0x17ec1d985be966b 0x1c76393871c966f) (w 0x1202599c0eb1665 0x158c49c4b399102 0x1fc431b49398ade 0x2ec599810e9677)) (q (w 0x5540fb821a967b 0x2cfe4d0871d0482 0x1c7403681810361 0x4fc113816502be) (w 0x2cec3164b418002 0x2cee31d85c30c66 0x2caa5a1c7f10ca5 0x22d4433811306ea)))))) (q (q (q (q (q (w 0x2cf45a08b3f0006 0x2cf405d8b2d0176 0xe9429184d6916b 0x299c30e83751657) (w 0x22d4115871d02aa 0x2ec3e78b3d0006 0x2cb61d9871a916b 0x4b25a2c4a71549)) (q (w 0x20aa096c1370b2a 0x3ac301459581a6 0x2d261bc8aa4968f 0x4a415c0e51055) (w 0x2d2e036806500d2 0x1f225a6c0b91645 0x55410d4b4f8176 0x2ec593811296a3))) (q (q (w 0x20fe41f88b4964f 0x20ac41f8069164d 0x3a4087483f916a 0x20ac05d8b2716a7) (w 0x2c2c14a89da964f 0x16402f87c896ab 0x3b42c44b578176 0x2e400f811496b3)) (q (w 0x24d61fa893496b7 0x2d762de84e30b71 0x2d7e2b685630a35 0x208a40bc3b3102d) (w 0xe412b4b618172 0x18225b1c0e90222 0x2d8445a4b65893e 0x2d3c07488e496c3)))) (q (q (q (w 0x2d8645a882b16c2 0x2a060888a8104a9 0xca25b3c4e90aa9 0x15bc4ae4b6980ae) (w 0x2a065b18a8092bb 0xaa25b5c5630969 0xc7424d4b6d84da 0x52a5b7c5570aaa)) (q (w 0x4cc12c4b71838e 0x2dd611d82ac96e7 0x12442b485630a89 0x15bc2b1893496ef) (w 0xd641af82d696f3 0x2df6439855896f7 0x14a429583011319 0xe2c166898e96ff))) (q (q (w 0xd9a4c7cb7f09f6 0x9f451b4b8185a2 0x2e0e13982a6946f 0x1202157c15d055d) (w 0x1552240c4c7093e 0x2a2a5c2c4f504ee 0x2a2e1d7841f0672 0x25425c3c8e1085d)) (q (w 0xd8416b49518b0a 0x2e2607183e886c3 0x155a302c5750c09 0xc042414b8b8512) (w 0x1496292816d171b 0x1bc25c7c3ef0ab1 0x1f863f086c50afa 0x1d4e41d87530cc1))))) (q (q (q (q (w 0x20ee209828b0ab5 0x18b25c8c22b0425 0x26840644815902a 0x195c1d885c49727) (w 0x120e17e8482972b 0x44c10c81a30559 0x6c245ac0bb116a 0xda25cbc2ad041a)) (q (w 0xf45cb81cd0396 0x1aac33b87989733 0xab23ccc243116a 0xec430c822b0b52) (w 0x12a45cc85c10b3e 0x44c08880b1016e 0x2e661d5877d086a 0x2e6e2e083b10c31))) (q (q (w 0x1c403284a306d1 0xeac3be84351732 0x72c25483689733 0x1e645cc82ab039a) (w 0xeac218877d086a 0x2e5e0bb8b968f33 0x8845ccc5a90551 0x8ac2974b9d859e)) (q (w 0x1e9c0078b9a973f 0x6245ce8af50016 0x2e8616782a9055a 0x1b405b8155004d) (w 0x44c0e18b96804f 0x1d0a5cbc0690016 0x9c4268b971736 0x22d45cf8ba10442)))) (q (q (q (w 0xb3c17e82f305fe 0x90c1d584350f32 0x1e660978aca804f 0x2bd40a5800b001e) (w 0xaa415682070312 0x2e6e11588110a56 0x2e861d683b10ba1 0x2e842ee83af0d85)) (q (w 0x2e8e45a86b49743 0x2e9635383b30b9d 0x2e6c5d08ba3116a 0x9e12183ab004e) (w 0x71c5cdc2270559 0xb5a013c0271747 0x29f4275847d0efa 0xebc33686610a56))) (q (q (w 0x2ec0f8865f0762 0xeac10c82130162 0x2e9e0a0865b0cc6 0x8bc32f83b10cd9) (w 0x2e9e0a78ba7107e 0x2ea63ab8b0f0849 0x2ea258ec0b11639 0x2c745878113016e)) (q (w 0x154570865c9753 0x8343328113162a 0x10d419f8ba902ae 0x20fc32f83af0cc2) (w 0x1cfa41fc56f0756 0x10d43be843105fa 0x2ec58983a48e7f 0x14ac39f852e9627))))))) (q (q (q (q (q (q (w 0xec41d7866d0cc2 0x2e9c41f8b130cbe 0x9c331865b0b8e 0x9e14982430756) (w 0x7f4269809903e1 0xb341688368907f 0x29ac462842f1627 0x39c075812e918b)) (q (w 0x2e845d286b4974f 0x17341d78694974b 0x2eae0fe82129753 0x2eb61d2883f0429) (w 0x6c25d7c7c90e85 0xa9a5d8c14f038e 0xbdc4ac4bb3834a 0xebc3604bb58742))) (q (q (w 0xd1c3024bb78bb6 0x2ee630484de8c0b 0x2eee0e18285054d 0xb44204849b0ab5) (w 0x18ac05d84e4977b 0xbf45cf863b0762 0x29fc3be843505ae 0x1df631886270756)) (q (w 0x20244db80bb1759 0xecc1d7863b0c56 0x1c742e1877d0c5a 0xa5c12183ab004e) (w 0x8140b389da804f 0x33415482ad0312 0xeac38e80a91726 0xb14017477d9342)))) (q (q (q (w 0x2340348065025e 0x26845c980cd0226 0x86410a814f02aa 0x1df44d083ab0152) (w 0x9e01382970486 0x1df616582f90e9d 0x3a4404c0e5175d 0x1b7a5c9c0bb0b12)) (q (w 0x9625d6c5b50f52 0x2c40f481150352 0xe6e16d839a977f 0x2f061d5852f1749) (w 0x149a5e1c2db1541 0x112c16a844707ae 0x160425a4bc5859e 0x2f261fe8734978f))) (q (q (w 0x7725e5c8bb0869 0x1dba5e6c8e116f6 0xeec42c476f81b2 0x2f461468558979f) (w 0x2f4e16582d107ad 0x187221fc2c1087d 0x63421d461d8582 0x27e04f83388877)) (q (w 0x29e21c3c2bf070d 0x1ddc19c4a79871e 0x1276224849c8eef 0x2b024c6c4471319) (w 0xaf41894ac18176 0x27162bc89c48627 0x22aa24bc35b092d 0x3c4a348ab8aea))))) (q (q (q (q (w 0x1e962b987a4928f 0x27e2429c57510a5 0x2f45a84bd5814e 0x29b61678a6c96a3) (w 0x2b12055c3390155 0x160452b4ac58b12 0x40629e810094af 0x163a487c781121d)) (q (w 0x14e4417458f900e 0x261616a898497af 0x27ca534c00314d1 0x160c55749f3857e) (w 0x27c616a89f0955f 0x2dfa39fc4470e7d 0x4844cc4b7f9022 0x20ee0a3883a9333))) (q (q (w 0x243246dc00111b5 0x15e42a3490d8ae6 0x2f6e2be89b897b3 0xe5a5eec2950335) (w 0x15f42154bdf883a 0x28d63c08a3497c3 0x1c5a2ffc3c70bfd 0x6c55e4be3852a)) (q (w 0x251e0a58946957b 0x295a5a2c4a91689 0x15ec5eb4a578836 0x106e20d8ae497af) (w 0x270a486c5331219 0x49c5ed4ae58aee 0x2f8e2c18be297b7 0x126a4fdc50713f5)))) (q (q (q (w 0xd145b44be5830e 0x2bea5b4c41905b6 0x13f426c4afb8c9a 0x6c5154be792e2) (w 0x2fa60aa8a669457 0x6c25ecc26b17b1 0xd143164af995f2 0x5bc18085a1086a)) (q (w 0x63c0c884c70902 0x128c25089db0c52 0x235c4d082270456 0xcfc14b82ad0556) (w 0x8ac28e863a8903 0x2fae2b68563043a 0x2fb61108281054d 0x26da5f7c221054d))) (q (q (w 0x443ab4bf1917e 0x128c38e4bf3801a 0x12062408bf58486 0x108a0f2c0b103c9) (w 0x4525fbc56f0ac6 0x2b9435b4b219642 0x7ba5fcc5ed0d4e 0x2540f841ef844e)) (q (w 0x44c05b8a0e97f7 0x283e14b81110946 0x2ff60f880031015 0xab25efc2db17bd) (w 0xb6c36e4bff8456 0x7e410a4c018d4a 0x2fd61568bf49807 0x2fd45b08ae10c55)))))) (q (q (q (q (q (w 0x128c25086330c52 0x15bc5078055093e 0x862240c481052e 0x158c4314a0f8036) (w 0x34c42548638ad2 0x30160ab8b7e97eb 0x301e05881ed0435 0x45410a81fd17f5)) (q (w 0x2c0a5812e97f7 0x4545f98ba69813 0x2c82605c1af02aa 0x301410c4b21812a) (w 0x1a404c8b20981b 0xd0c4754b21961e 0x86c590811291d7 0xa4c5ff82430e3a))) (q (q (w 0x2ffc121871d1816 0x250432f4b218526 0x199459080a10176 0x2ffc38e8773094e) (w 0xa5c121856f0ada 0x2cfa590c293004e 0x55405b8acb1682 0x3ac0738757000e)) (q (w 0x2cfe121871d0526 0x9c2b7856d1259 0x1c74253866505b6 0xa4c14b87730486) (w 0x4540d78b1e925b 0x90c38e8b3f125a 0x2cfc08a4b1f8526 0x2d8405d8219035e)))) (q (q (q (w 0x90c38e8b1f0cbe 0x292410841af8526 0x2c7e08d85e69493 0x4c259fcb21035d) (w 0x7e41524b418162 0x303e49c85ba9817 0x26c4608c06d0c29 0xf40d84c138226)) (q (w 0x250260ac0690222 0x164c4a0c56f0ada 0x28405b8ac10c16 0x166426b4c17804e) (w 0x251c15f82c9050a 0x44c036859f0266 0x305460b821b14ce 0xaac46b8b1d044e))) (q (q (w 0x2cfc5908243055a 0x305630e84a9094e 0x3a60bc56d0735 0xf8c42541e583ca) (w 0x1a456c4c198162 0x30761568b3e9837 0x164c30c87f10b81 0x43c08980370c2a)) (q (w 0xda41ec8434983f 0x4bc47182c50592 0x44c01b80650c1e 0x1f5458a8c1f021e) (w 0x55c10e89a116c2 0x1204590814f02aa 0x2c5660a8c1d041a 0xb441c18369085d))))) (q (q (q (q (w 0x3643a04c15859a 0x12040558b3e983b 0x307e58a82970a7e 0xfbc610c8530c69) (w 0x96c47189e3103a 0xab415589a116c2 0x120431b8b3f183e 0x120614b8b21162a)) (q (w 0xab4155828503dd 0x2c5459f84810c7a 0x9c5fb4481852e 0x2c860f782a8962b) (w 0x2cfe0ea81cf1462 0xd2c2d08bf78156 0x2fda60fc41f095a 0x24cc10c4bf7883e))) (q (q (w 0x15bc0f781dd02ba 0xa4c31184ad004e 0x24ce14b85a10902 0x6240c68b8f0155) (w 0x307c58a8bf71266 0xa4c3118481083e 0x22aa499c4ad052e 0x270258ac4810366)) (q (w 0xa5c31a8b15068e 0x27041fd863c9383 0x2d8447189e3103a 0xaa42d089a10456) (w 0x188c2408189039e 0xa5c499862d0526 0x253441a87229383 0x1204518828102ba)))) (q (q (q (w 0xa4c31182430552 0x118c26c4a31852e 0xaa412d8c20962b 0x188c0f78a310c7a) (w 0x2532518c2970526 0xb1c5e6814102ba 0x10cc40e872313c6 0x27040f78a3107de)) (q (w 0x1204499862d14fe 0x18c414986230486 0x24ce14b8a65052e 0x2faa4e0c03511b5) (w 0xa5c1498623004e 0xaa40fc8ace9463 0x2a1c49981f583ea 0x7440f781d713b6))) (w 0x90c14986230902 0x2a1c0fa41ef852e 0x28c20fac1410442 0x28c6115863b08da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(12,109413823348873),(19,5973205051),(21,95663820357678),(39,9334975834338937225364),(40,66498447057536491931697290),(46,1094477525197996179),(49,7933036814230610911367),(79,1581151),(85,9298240000218438680622),(103,8154433764214355206280),(123,121508115734677),(124,121508719665298),(128,486447590205251631),(134,86321730314382),(149,34458075464564892649193490),(150,282281160255261575416230772770),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(155,15089887040847405711394),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(165,107214464712872),(173,1139547611231781084),(183,8597119583838369095820),(190,102266259734699),(191,95669055742090),(192,102266125508746),(215,136352327262267),(220,544997684566941737),(240,4464634545523806371905),(242,1026921881654329491),(247,132502828605499),(248,1089973376486105234),(249,16711688380),(250,8486371570901205762094),(283,15101198493),(304,563016481123033141),(343,869298094524932263),(344,80273610948675),(353,133605160050835),(364,1139543211977146575),(367,12885680192),(371,968391031765778567),(373,977398780709625990),(374,1035941177416278150),(375,1035947225669755014),(376,7379494858986439647366),(380,8412728726838417309849),(386,103366643761299),(391,113263389532298),(393,1026942225639629000),(402,508960089509019718),(403,13892796561),(408,7896071250343319298097),(409,117661569466463),(411,7933032281490435760271),(412,1835103),(420,74961887282221612415041598),(423,1139544858761240749),(432,72846193301957052991029393),(446,1089988771796639890),(447,1121529913046376658),(451,116009685147786),(461,35667112144808293027143702),(475,9187505488733838868674),(476,8412692696941886718105),(481,1089992070465749194),(497,101165472858259),(512,8412625134700467560602),(514,127008090284167),(521,9335079443521531822237),(522,139104060383445),(525,508960090113040416),(530,1163403),(541,15906513073),(542,8929237559253554290893),(543,1982691),(545,1040449725315375251),(552,4353900032388126924879),(553,752166015937077346),(567,109962371203209),(575,1080992019110232232),(576,11811676219),(577,1117024664621293736),(578,8892357587952868163778),(587,1085495067303846033),(589,131957301805228),(590,138554371711148),(599,6604632503404632440891),(601,4722875449007676186672),(609,1187979),(610,783705505234690097),(626,118211527385238),(627,11342651527),(635,9150688575525389566132),(636,1117027414004367540),(637,1135041812513849524),(638,1135043461982617780),(652,37783396492999085888364600),(656,15101264085),(658,131957033476281),(673,9335169527061703000269),(678,316950433158321369037293199377),(693,1695883),(707,120960171851915),(708,14429667470),(709,14765154446),(710,562985691509096496),(711,9298276039463033012434),(712,15052993570294320398402),(713,1035908187906162790),(714,14429692051),(715,136905574113449),(716,1135043461982617785),(719,125903880405126),(724,1026926830597578927),(736,684627416971264024),(752,702641815480746012),(767,75264561522086766211317954),(769,837749804301860922),(770,4612194984016132825105),(771,1089951383434608754),(772,1884387),(773,927821796849270862),(774,131957301878956),(775,1008886590141939808),(776,963883579619401744),(778,1080944184179867760),(779,80273610948714),(780,1116972981198831736),(781,76473450448213247966978242),(782,1859759),(783,1135006073687965820),(791,16980386000),(889,133605160050886),(890,8264925050529462878257),(891,864786795631353905),(892,1026942225639678146),(893,544997684231815238),(894,14094540954),(895,38688024583651682209234961),(896,9150621011627119288416),(897,9150621011629736509529),(898,73148498426724169733521542),(899,8523422688884410425519),(900,508963937799643153),(901,963855542542655567),(902,4722915988551550877758),(903,11946606649),(904,1026940026280878283),(905,133603012034707),(906,139104395993295),(907,38689795484596856347287584),(908,1204366),(909,4169401061505165893649),(910,105565599940671),(911,126458199482487),(912,136354878636151),(913,1094498417932353582),(914,3947882487389555646478),(915,102266258858047),(916,8965991420966902775942),(917,4169256928722152669222),(918,4612231016111619637304),(919,1139544858761191562),(920,38690238206454625577926688),(921,963883581632667694),(922,1026944424864137370),(923,1139547611231568050),(924,1080981572138434655),(925,123709018415257),(926,14429667481),(927,1103510016911671490),(928,1261721),(929,963850593868234838),(930,7895994673756424421462),(931,761192459732680840),(932,4722659249834732945440),(933,136904298733721),(934,132504104665257),(935,132506252411081),(936,1008911882130563130),(937,138553499058305),(938,1134987379708313724),(939,864771402066083904),(940,9298010295745849467036),(941,9298028310144627409052),(942,8412728729037776216258),(943,9335079445721628926146),(944,1121523865061171369),(945,9335079445721024839833),(946,9335079445721964413122),(947,139102986444973),(948,914336286801248320),(949,139102114128026),(950,38689795484595757036986400),(951,139100838666380),(952,1013423729169449105),(953,105558351282222),(954,8412728724089973891266),(955,13893132383),(956,136355885244595),(957,64080595611984007657504902),(958,8892357587951592947865),(959,927824546165243982),(960,1802435),(961,116011027513491),(962,16980418780),(963,9335065930524431892674),(964,1135043459901522039),(965,5132063721131487774830535204421812),(966,106113140949128),(967,106115489980589),(968,139101174358189),(969,9335079443522337177794),(970,113811198787734),(971,1117015867252465760),(972,873799492578656390),(973,8301872586820950802490),(974,13892796555),(975,8117544790663156564162),(976,68917073721256414755258518),(977,9298028306845622304814),(978,563016481593065532),(979,963869287847886934),(980,4169401061505165950993),(981,16980418748),(982,1117010367815278650),(983,11745312907),(984,10336018579),(985,12550611091),(986,1139547611231617208),(987,869297544769192109),(988,133606032556210),(989,16309330098),(990,846779546229497995),(991,12550586510),(992,118761685434515),(993,864771402401169472),(994,1035929630799093894),(995,78624410157102),(996,968356393055764614),(997,96217603424395),(998,102816082477195),(999,14430003350),(1000,1117025761380720704),(1001,1139547611231699122),(1002,1228947),(1003,136352327803005),(1004,76473745654665222408388792),(1005,1139547611231748312),(1006,136352327802993),(1007,68009899673635630839889984),(1008,138555109933185),(1009,136355549806721),(1010,136354475802753),(1011,1026944424864284875),(1012,132504104698029),(1013,139104395731117),(1014,954867036932235413),(1015,123708011389064),(1016,4464621029226963206169),(1017,8892357587952868188354),(1018,120960373612683),(1019,1134992872366907451),(1020,8486340029205837258813),(1021,8929061886975671803965),(1022,9297942725251046023214),(1023,783706608773414958),(1024,9039899997201130422428),(1025,1008869545362612320),(1026,534854176828931903333271257224),(1027,16309330130),(1028,6899780423982248935510),(1029,1035923583082487942),(1030,133055269232743),(1031,106115422920874),(1032,16711983288),(1033,102816686481555),(1034,9150593984535890436142),(1035,37783396492990287110930457),(1036,10537320590),(1037,4611978786491785805853),(1038,15101296841),(1039,38690090871222504845148185),(1040,12617998514),(1041,1532054),(1042,37783396483988588099002448),(1043,11476877451),(1044,103366643630227),(1045,14429937811),(1046,7785075503138941591650),(1047,316950433490470860305430569052),(1048,8412683687543608770754),(1049,6604483882421530288226),(1050,16980385993),(1051,73147908202978552159813771),(1052,138554371571884),(1053,76473561164692741804105885),(1054,102816753819802),(1055,134704335896755),(1056,6862837375892594237487),(1057,1094477525466431626),(1058,12550815914),(1059,977373487780929670),(1060,32342270848831749764554766),(1061,1261715),(1062,147),(1063,8486304010308785717382),(1064,1286286),(1065,563012083009683516),(1066,58337459774754462762958956),(1067,123155705282656),(1068,8412728729038313029826),(1069,623980117333645621125616820380),(1070,5111763965556690314089785361506460),(1071,76171218835662161023672476),(1072,14765670587),(1073,4612208489314705178653),(1074,38690238463189493366611997),(1075,13892763783),(1076,38690238463189494440665117),(1077,15369437304),(1078,3505174140419945242641),(1079,5030631862444568712879144415256624),(1080,1085473625619234989),(1081,1139536064882999490),(1082,9335079437474352136386),(1083,1117027414004408500),(1084,1139531664621740211),(1085,120960373448851),(1086,9335174022963675136194),(1087,76473708765686722736128212),(1088,128107534688406),(1089,1103514963975757970),(1090,106115489988777),(1091,36876591452328371157786706),(1092,6973445756352802979872),(1093,1080977166776803345),(1094,1597594),(1095,1026944424595808450),(1096,1085491220020134095),(1097,113809252540462),(1098,837754752104185914),(1099,842270998531358858),(1100,8006823787225169404044),(1101,1139544860908855483),(1102,1080992019110232241),(1103,38690090871215907775381529),(1104,1080943079768596527),(1105,1035925782508257414),(1106,3579091739248066830368),(1107,1013428127551529110),(1108,8929188018558074314926),(1109,563012083009585200),(1110,7084252354570109820987),(1111,126455515340934),(1112,118211594215559),(1113,8412710712439907877058),(1114,968380035240419391),(1115,7084401006900636123292),(1116,9039931536143424225474),(1117,8412728726839155589314),(1118,968389382498336903),(1119,9187505493132019597506),(1120,12953518253),(1121,4722911480554212614192),(1122,41875732786451682386022610691887317136),(1123,9150449853405299318936),(1124,1026944424931295426),(1125,475405851677038353932152881216),(1126,5111783787408652626005325860470984),(1127,1121515066820534441),(1128,563009333425307708),(1129,9039481123398356762680),(1130,601702334265841999153923293240),(1131,12953493680),(1132,38689795628729638756548625),(1133,62871522186868501603516555),(1134,1013430876934627531),(1135,133603213492374),(1136,8892357587952331268290),(1137,1117016417008984216),(1138,1761434),(1139,10335953035),(1140,125908444364895),(1141,4722875442959758254112),(1142,139104060407869),(1143,7896134285344537362527),(1144,133603213525146),(1145,12953551017),(1146,133605160050838),(1147,9335169527061367455961),(1148,869297544030929050),(1149,4722875446808652931120),(1150,133605831188693),(1151,4722659249284238778385),(1152,102815478497427),(1153,4538335941879778246681),(1154,139104597319868),(1155,136905573990569),(1156,133605831098555),(1157,123709823754385),(1158,563016481593081918),(1159,120960373604556),(1160,75264044999737504878420162),(1161,4464404833902378024992),(1162,4501537040869876047934),(1163,563012083009732682),(1164,134702725243050),(1165,97866602373255),(1166,62871522110316104501043340),(1167,1135041812513890484),(1168,38690090871215907842564121),(1169,76171514204269013099806900),(1170,13892763793),(1171,134156727894203),(1172,508966138500882511),(1173,84672462856331),(1174,864774147422019643),(1175,3579091732100301332494),(1176,102815746965565),(1177,127005270466619),(1178,316950433453469274216646025241),(1179,75264635254961033997729862),(1180,3579064710501799034897),(1181,8154037394664548139040),(1182,1035925232752582790),(1183,139101174431901),(1184,3800425643785434161174),(1185,38690238350587407785787421),(1186,92919873872022),(1187,1026919683100868776),(1188,4722929497700561305659),(1189,1121523863249158325),(1190,1089973376754548902),(1191,113809789468811),(1192,3578961118364319547417),(1193,430850285947678367707874836497),(1194,13624361099),(1195,118761685926023),(1196,69521204589670402503540930),(1197,1253518),(1198,436899747295911968),(1199,118207835914375),(1200,972895730904776839),(1201,76473745663674070997852354),(1202,616567892894588977933727752392),(1203,1121520017039089872),(1204,1035929081311772840),(1205,37783396492990287110963229),(1206,594276507972513694028794110102),(1207,35667112131297494145056847),(1208,133605831123122),(1209,130307229155533),(1210,95667913965614),(1211,106114818842790),(1212,12550643854),(1213,116010826219667),(1214,136905506963637),(1215,1121523865061335251),(1216,61056436064227560790884384),(1217,869297544769175725),(1218,9335174029561080512725),(1219,846779546028163211),(1220,1103484725191131290),(1221,76473745663678469782438082),(1222,1080992019110232231),(1223,5111783787408652626005323712725159),(1224,74961665925842512922607814),(1225,38688024583653881836445721),(1226,38690090632502035968401433),(1227,544999334170386520),(1228,4612122919274195460125),(1229,616563661100750440629039333570),(1230,3505174140419945242649),(1231,4612230989720387452953),(1232,12416393279),(1233,76473561182720885954093260),(1234,1139544312227045589),(1235,9187505488733100589209),(1236,15101239504),(1237,76473561164708137047490754),(1238,1040450275608510671),(1239,10403102859),(1240,1228939),(1241,36574175444404033942659089),(1242,4464404833902377828377),(1243,136905573990593),(1244,38690090632502035968426009),(1245,1139540462862344379),(1246,95669055742107),(1247,126457998590099),(1248,62871522186870151340761227),(1249,38690238350587407248916509),(1250,562985691509030944),(1251,120960037634187),(1252,120960037904523),(1253,4722803379867624931353),(1254,120956816359563),(1255,106114483200145),(1256,8117522241875204046988),(1257,133603280773274),(1258,38689795484596856615600145),(1259,123708816728209),(1260,38690238463185095320150045),(1261,810743601982406702),(1262,12349489299),(1263,16308961427),(1264,10066796595),(1265,1013422079767593006),(1266,101167016583337),(1267,1121529912979284173),(1268,9335174031210012442829),(1269,127008023134343),(1270,1139544862318100653),(1271,95667646185518),(1272,139102516641946),(1273,76473745663681218561597640),(1274,4612231017211802476632),(1275,8966153550553823953064),(1276,10067517575),(1277,4722884455656973852734),(1278,38689795484596856615723040),(1279,990905181410640010),(1280,7785057475544413298710),(1281,6825871803763126566944),(1282,8412728729037172129949),(1283,4722897970853902270523),(1284,38690238463189494776291388),(1285,1163399),(1286,8855306451275415355536),(1287,101166210998407),(1288,132504104689837),(1289,9187564034979104710865),(1290,4722915985252411957310),(1291,4722884453457950392379),(1292,1121523315238314134),(1293,1139544862251253964),(1294,626472924366137526820678467778),(1295,76473745632148872733720770),(1296,72542670453353451890245776),(1297,9335169527061367455956),(1298,12953551001),(1299,8117544759873340907660),(1300,8855450571411293413520),(1301,118211594018951),(1302,14094516411),(1303,118761685926041),(1304,477900774403289863748286111790),(1305,132504104698001),(1306,8929215041255417430220),(1307,139100771664029),(1308,133605831155925),(1309,1139544311555875029),(1310,1139544311555596466),(1311,9335169527061367455955),(1312,10268860558),(1313,136902151110809),(1314,133603213639846),(1315,133605160050841),(1316,440756829941709134368380616792),(1317,38689795628729638756933664),(1318,623997044361353740367232049351),(1319,9334894772295564476554),(1320,14765605051),(1321,1139516821147566234),(1322,14765211787),(1323,508960090381475872),(1324,1089992070465708237),(1325,972895730502123655),(1326,1040450275608019079),(1327,1139544860908757171),(1328,136902151209136),(1329,1139544862318362829),(1331,1089973375546343570),(1332,133056410632327),(1333,76171514204269013838307544),(1334,9298280542513911234761),(1335,16980386008),(1336,38689795628729639024959505),(1337,14765605011),(1338,139104932921525),(1339,76171514204266814009647305),(1340,134706416558269),(1341,1139516821147631786),(1342,136904768684201),(1343,123709353738286),(1344,873801694353506455),(1345,115462546604170),(1346,106115020071065),(1347,106115221594269),(1348,133605830836371),(1349,436899747228819481),(1350,139104597278893),(1351,4501537032073783025726),(1352,9335079437474217869466),(1353,752135225852944398),(1354,4501487493026295537711),(1355,8265082710607321956496),(1356,9298023808193931870364),(1357,9298023808193931911324),(1358,842266600015085719),(1359,873796744135131270),(1360,4353949574183386660902),(1361,8486470663288824971407),(1362,8486470663288824971398),(1363,8486470661086043594886),(1364,133605831139506),(1365,133605831139509),(1366,2914864813214439620625),(1367,4612194960923368357905),(1368,127005942472854),(1369,36876185380734129878220847),(1370,914297801746956330),(1371,1695879),(1372,427877702755024928),(1373,73148498426724169733521551),(1374,5132048862526765507744630599442567),(1375,8929188018557470064786),(1376,10134569046),(1377,73147908225496550296666251),(1378,84671925928022),(1379,3505174140969902538784),(1380,752135225852944426),(1381,106664977285258),(1382,1089992620221554834),(1383,623991300155740482876298608796),(1384,6604483851631446155306),(1385,1139531665762648237),(1386,76473745596118427319787714),(1387,9187505490382569357407),(1388,10537255051),(1389,6641602578040726118458),(1390,1139547611231699131),(1391,4612217505312133333051),(1392,3800452665383265624078),(1393,62264992881406720961142816),(1394,4612122919273658318877),(1395,12550643862),(1396,1121530463204548777),(1397,1135039056150757441),(1398,134156727894231),(1399,6862729280156091236376),(1400,8929021365024385925136),(1401,8929034874177625145458),(1402,8412584591307564245127),(1403,564559297937638673671957897362),(1404,57128607958316401283940490),(1405,837768498281513018),(1406,11745280135),(1407,11745304711),(1408,1253523),(1409,12617998506),(1410,103366643818669),(1411,103366643761291),(1412,9335169527061367193780),(1413,864790096045736000),(1414,9298276039463032791218),(1415,864787345521631296),(1416,91269868208275),(1417,1080981022584717456),(1418,1099011915244781735),(1419,864793943195304000),(1420,102816283992218),(1421,8486466149785069477952),(1422,1360019),(1423,7084252339176946802713),(1424,869298093853868078),(1425,96217603424391),(1426,833262149740863630),(1427,14429937839),(1428,1008891537675518010),(1429,75264598406562216347639958),(1430,4464621025928226742289),(1431,594269251760900024081905549337),(1432,4169401058204953346065),(1433,14429675654),(1434,1099011912761753775),(1435,9150287705671201398812),(1436,9150634525731381903510),(1437,614090803521236669991085342766),(1438,1761414),(1439,9334921793343572811822),(1440,873792346088620166),(1441,594267438372170602137740836889),(1442,968389380350853254),(1443,837754752641056826),(1444,73450730012249808406995078),(1445,96217066496016),(1446,118209245298823),(1447,118207299010694),(1448,118209446797447),(1449,12550586507),(1450,7084360467906450227263),(1451,118207299068047),(1452,14429937806),(1453,118210855911559),(1454,9298248963432396005392),(1455,544999332492337208),(1456,14429921343),(1457,12617998475),(1458,1974499),(1459,1139547611231781052),(1460,3800466176182080364561),(1461,508963937866735664),(1462,106115422945461),(1463,1139544862250991788),(1464,7195099482442733838508),(1465,58639802099289691192901766),(1466,136902151110825),(1467,4612208498113751015484),(1468,37783396411906800039993369),(1469,8412728724089973784721),(1470,9335115476166841483452),(1471,9187577558973266985127),(1472,8265100726655300206736),(1473,1139516821147680944),(1474,1139547610761617589),(1475,72846193360509896266252482),(1476,120960373448861),(1477,1139544860908757149),(1478,1117024664621359272),(1480,136902151127206),(1481,968376733752410198),(1482,9150422813659485626426),(1483,8412584591307429970059),(1484,1026926830262034607),(1485,12953452713),(1486,905329640121704623),(1487,136904768684225),(1488,1117015863091470423),(1489,12953444521),(1490,1117015867252736089),(1491,106663836344454),(1492,7896134288640320413774),(1493,134702523916454),(1494,72540862316605871957409824),(1495,675620217716523094),(1496,869290946759827598),(1497,869298094524981415),(1498,70428415467721786926940354),(1499,8929233021562488823895),(1500,133606099534002),(1501,1139516820946280621),(1502,76473561182720885484126380),(1503,842269348794155155),(1504,8560298174177856389209),(1505,35667554911710304667295782),(1506,1121522216330772632),(1507,508963939007725616),(1508,1026944423119003802),(1509,8412728725739174199490),(1510,4624946526731039330177480918401192),(1511,8412728729038313152706),(1512,626468994619191868047584755868),(1513,1008925627905581208),(1514,10268844167),(1515,4612231017211802509404),(1516,4612235521359776063517),(1517,4464548950739855573017),(1518,292760367212609550),(1519,4353895520541424107599),(1520,4464548966684519170080),(1521,508942495779250208),(1522,131957301805227),(1523,9298276039463032750258),(1524,8929061897423448850567),(1526,139101174407344),(1527,106115490029744),(1528,75264635309063060177043649),(1529,107215269707840),(1530,1286291),(1532,623989487541639154555318566944),(1533,9039994569494434594958),(1534,599232499111751435999570624679),(1535,16711688368),(1536,9298194954321929101383),(1537,103916198338710),(1538,9187577558970179903655),(1539,16308813971),(1540,68915413320611904489668742),(1541,869295895300432048),(1542,9187577558970179903638),(1543,614061785242710218238216101920),(1544,8855225365589321138288),(1545,1080960127903875184),(1546,72543851184605551442641040),(1547,31133418919791602168225814),(1548,1507475),(1549,11745337483),(1550,1286297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299624081b316d5 0x8744d0822b1675 0x24cc14b82930c46 0x2dac49f895296d7) (w 0x18b40558b3f0b42 0x188c24080270ade 0xa5c0f786370526 0x1e2c1de83c2804f)) (q (w 0x207421887110e46 0x18c41fd82810866 0xcc03947238c4e 0x212c4e88893141e) (w 0xff406c88510fde 0xa3c0ea816702ba 0x1c8c0fa818913b6 0x9c53f8a310552))) (q (q (w 0x90c24081ef0c6e 0x24cc31982930c46 0x5540974027852e 0xa5c3b941ef9596) (w 0x12a42d541f58526 0xd2c1a181f50396 0x4a0fac0270902 0xa5e0898719016e)) (q (w 0xa5c5a581a31639 0x68c58e860a852f 0x1dfa391c06d00e2 0x1c8c25481130e32) (w 0x9c2408297068e 0x2c405b8756852f 0xa5c0e580650226 0xa5e01384810526)))) (q (q (q (w 0x1fc01883030869 0x19741a385a50392 0x44c01a80a90952 0x1a4000833f0222) (w 0x7d424082930cc2 0x252c1ec41c9804e 0x8845ce82a908fe 0x16c238cc389038e)) (q (w 0x1c645cb8699068e 0x22d405484a9094e 0x90c08984350866 0x72c034833f095a) (w 0x9c14b81c9038e 0x12a434b47198902 0x72c38c85af068e 0x9c24082970392))) (q (q (w 0xd1c34b41c983ea 0x19408941f58b5e 0x14a40fe8214852f 0x1b5423686e28e33) (w 0x1dce14685568e47 0x164a3bfc1c914c9 0x70c57a800b001e 0x1994110878b838e)) (q (w 0x3c30c48b58d8e 0x24ce36880050016 0x5940e182210456 0x199c455866e92a7) (w 0x55405b8a6716ce 0x7240d982430eae 0x9c240818d0312 0x24b408a41c98526))))) (q (q (q (q (w 0xa4c5b0892d8cbe 0x9c58781c901d6 0x12040b282251616 0x2c4408a41c98526) (w 0x2c40d381a51463 0x9c24081c914cb 0x120414989530cda 0x2c41f141c9804e)) (q (w 0x2e9c058811487c7 0x2fcc565812f0346 0xc00381ee8347 0x162449641a38346) (w 0xa4c013806901d6 0x9c24082930346 0x1a421241a38392 0x1862588c027125b))) (q (q (w 0x1b440f281ef000e 0x2cfc4088b98967f 0x71c0e181c91622 0x68e24080270346) (w 0x1c3a18ac10f9d 0x2c4603481128393 0x6be0d1850b035d 0x2cfe35984e30d6d)) (q (w 0x129c45a86c71731 0x120401381af0526 0x68e0d1877f08da 0xaa20d7cb610429) (w 0x1854005877f8442 0x6845d88a65016e 0x70c36685a9034e 0x68c24082930cd2)))) (q (q (q (w 0x299460980270946 0x68c01384810946 0x6861d98b5e804f 0x155a0d1c3850749) (w 0x82412941a790e6 0x120604782548527 0x51440789bd04a9 0x75c44249bd84da)) (q (w 0x29960578214910b 0x178c316896b0c79 0x2d7e0f58b0c92d7 0x2dae5f381530c11) (w 0x13de24a84f713d9 0x2c325c7c3fb0ab1 0xec44a04b9796ca 0x2e761a388aa9283))) (q (q (w 0x2ec64fb815d1489 0x1b4436784e30da5 0x1d542718af297d7 0x14005800f0c32) (w 0xa4c0d84beb97d6 0x2c00781348527 0x251a5f9c445000a 0x3c0974bf783c6)) (q (w 0x307e0a5800b1827 0x1a82610c1c31305 0x133a611c5b9068e 0x138c3734c258872) (w 0x67c1534c278dd6 0xa9a0cfc26d101e 0x255a407c23b038e 0x1384576495786ea)))))) (q (q (q (q (q (w 0x15bc2b18a709853 0x30ae135885294e3 0x842616c0f104b1 0x9e412b4c2f82a2) (w 0x94213cc25917ee 0x94a618c27503c6 0x36c1284c3383d6 0x2914010821484a3)) (q (w 0x2fdc10a4c3583d6 0x155a61bc02102a2 0x22ca61cc77907be 0xe941d487cf05ea) (w 0x30ee1ba8a2a9167 0x2dbc584860d09f1 0x283e00e8a0e8c1b 0x30f617e82fb0a5d))) (q (q (w 0x13ee0f581e309f5 0x2dda61fc08f04b1 0x6345844b7789c6 0x2d410a4c418c1a) (w 0x31160ab82129887 0x85410c815317ed 0x31261d88996988f 0x109a625c923173d)) (q (w 0x59c0674c4d875a 0x952627c2ad0862 0x26244934c5184ee 0x171c24889d89313) (w 0x15cc250809f0bb2 0x17342eb83ef0ace 0xce24ecc5cf083a 0x9ac4ea4c53886a)))) (q (q (q (w 0x22fc4ec85dc93ab 0x174c1fe85bf18a6 0xfec2ef83f90b96 0xfe45e549d98672) (w 0x172c2e989d90672 0x158408e89d493b3 0x1d744ec456f8ade 0x1d7619c85cb0ba6)) (q (w 0x2756075895507d9 0x17742e384e317b1 0x159c1f788c5013e 0xfec2ef83fd0b7e) (w 0x176c5bd835d05fa 0xfdc16b82f30de6 0xce42e983f91176 0x173420e85cf0b96))) (q (q (w 0xfe445d8c530eba 0x173c2e583390ba6 0xbf63ae85cd083a 0x1d7605880b70b81) (w 0x174c005800f0b81 0x185a462c5d3000a 0x1b2c007800b000a 0x2f660ba830493b3)) (q (w 0x314e00780050261 0x8ac1138bf317cd 0x2c002860a98ab 0x92262bc699001e) (w 0x9c3104c59804e 0x9c39246218056 0x14e421386c098b7 0x40262ec3390aba))))) (q (q (q (q (w 0x4bc1094c5f8872 0x2c4a3800f000a 0x31860a5850b10d6 0x318e1548281050a) (w 0xf0a632c4e90a51 0xe0448747118e22 0x31a60eb8b7498cf 0x154a631c22b18c6)) (q (w 0x2382635c527085a 0x131c635844b09e6 0x31b602b86a098d7 0x31be29d85390ca1) (w 0x183a638c57d0ae1 0x31ce005800f000a 0x31d608f811b0b35 0x31ca63bc00b0025))) (q (q (w 0x142c94c738d72 0x31e6363800b001e 0x2bca63dc2810551 0xce42b84af3801e) (w 0x1bf445983e898fb 0xc0437946fd86ea 0xbec3794c7f85ee 0x9c56f4c8185e6)) (q (w 0x91e013824695bf 0x1d820ccc1710331 0x13d43f24c8388ea 0x1cfc2974c858ea6) (w 0xba643c3d10a56 0x149a03dc2ff00f6 0x19a2644c44b088e 0xa6a450c8a10dee)))) (q (q (q (w 0x1ba22c6c58d15d6 0x402645c5830afe 0x19dc17c41018922 0xefc35585ed081e) (w 0xafc164858e991b 0x5e46194c8f8582 0x7ac26d4c9184de 0x325630e817e9927)) (q (w 0x231a64bc1cf0555 0x144c25848c7828a 0x3543a145138abe 0x2a040874c998222) (w 0x12c264dc0d71503 0x1944bc444f889e 0x327e0a787a6993b 0x1ec206dc0db0e85))) (q (q (w 0x271432347b181a6 0x328e10e829a9943 0x1512652c21d17c5 0x442653c4b10a1a) (w 0x2f543a14ca980ca 0x32b606a88e69957 0x151a287c50f0539 0x2e22287c50f0aca)) (q (w 0x9c14e482d905a 0x32c60138570995f 0x10d2659c02718f9 0x102c5bd4cb586aa) (w 0x43265bc4350862 0xa0c3d3410d8146 0xa0c11c87a69973 0x32ee54282ab055a))))))) (q (q (q (q (q (q (w 0x2a140e381c30f4d 0xb4421e4cbb9976 0x32e613f8cb8887b 0x32f627682350a55) (w 0x1ac265fc265048d 0x1e9a660c4a3155e 0x2222145c2890516 0xbe42184cc3804e)) (q (w 0x31400b8846998b 0x5e0ff82050192 0x10ba423c31905f1 0x14ec6584cc78eea) (w 0x332e23a86089993 0x2cd245bc191116d 0x28c3a24ccd89d2 0x10c23a2c10f0222))) (q (q (w 0x3262667c485078e 0x1d0a668c10d15fe 0x33443a2806901a6 0xe34083474595fe) (w 0x10cc1e48b7a820f 0x22dc0ad4cd18862 0x13a42ab48b7999a 0x334e1e6874e999b)) (q (w 0x32c266ac54b0a4d 0xa143d34cd78a7a 0x336e0de89c499b3 0x131c04281930939) (w 0x10d442c83010606 0x64e1b189a9090a 0x131a66ec3f711c1 0xf4418e831f02de)))) (q (q (q (w 0xd8c21a8433117e 0x6f40dd86b10b5a 0x5be33b86ab0366 0xaa266fc3f9117d) (w 0x103c45f4ce1846a 0x22aa207c433086a 0x3640874ce3867e 0x339e2c28cb099cb)) (q (w 0x32ce35385851965 0x3362674c4071999 0x15fc6584cd98502 0x33b61b1843299d7) (w 0x23da677c1d10d61 0xfec2198431108e 0x333420885ec908f 0x10c2678c25b04ba))) (q (q (w 0x10fc2344cf38eca 0x17b4090881a99eb 0x9c5ed85cf0e8a 0x1ad4323825f0d4e) (w 0x191c29b8cb28e8b 0x6f424f86b09967 0x9c65987210536 0x191c12f86a70b0a)) (q (w 0x1d0a14dc7450c56 0x42e085892b00be 0x32ca14dc29b0d6d 0x143c2b8474589fe) (w 0xfd460e85ec9967 0x17c01b8bae99ef 0x4a43a081130b5a 0xce40138cf71966))))) (q (q (q (q (w 0x97c29b86a70b0a 0x1adc4ef80a90c8e 0xa6c10f85cf043a 0x1d1435a429b8d6a) (w 0xa6e35b829b0d66 0x1d16112822f0f4d 0x32ce2c2825f0ed9 0x1ac21b0c35b06c1)) (q (w 0x74c3d34cf78eda 0x21c0954cf983b2 0xa740138249048a 0x5cc4e281b7036a) (w 0x1aa4251862b0d5e 0x14dc3538585004e 0x132432386b704be 0x42c06a8caa810f))) (q (q (w 0x16b411880a913be 0x49c09485ed0b9e 0xa6c35380870242 0x4ae66d862a810f) (w 0x87408880d503dd 0x1945fc829d17ea 0x330434a85ad0686 0xce401386770952)) (q (w 0x1adc12f86a70b0a 0x4ac04386b10c8e 0x21c35886470d6e 0x854257810a810f) (w 0x16b411880a913be 0x21c09381290b9e 0x97c29b86a7004e 0x21e14d86470d6e)))) (q (q (q (w 0x285a085ca170d59 0x9162c281b5804e 0x42a124c80d1961 0x161419c8027094e) (w 0x1ab2085c6b30d4e 0xce4358849f048a 0x18ac66d86b30d4e 0x21c35b86470216)) (q (w 0x7f44c740878cbe 0x3064655410b96fe 0x16b411880a91362 0x21c09381290b9e) (w 0x21e353865f0536 0x1552122c7490c8d 0x253214dc20303fe 0x13fc35944af993e))) (q (q (w 0x2fe605287428d53 0x161464fc0270691 0x2272655c6470a7a 0x22763da8c650602) (w 0x319466683010825 0x11cc0d344138f6a 0x285e50b86b2834f 0x13d423f83010a55)) (q (w 0x79c51e4cc194ea 0x161419c8c9e99f7 0x9c50b4cfd8d4e 0x9742f68ce9142f) (w 0x1ac40de86ad0e92 0x2b26564894c99d3 0x44c5ea80370e85 0x33fe0548bf50e82)))))) (q (q (q (q (q (w 0x8c423983d30a5d 0x173c67f85ac9a03 0x49c09485ed19ff 0x129c6554d038242) (w 0x127c67b4d058c56 0x191c6828cab19ef 0x15c67f4cab8b0a 0x9c1508725043e)) (q (w 0x14f467e4cff8c8e 0x6f467f4cfd8c8e 0x127c25286b10d2a 0x9742f68d0519fa) (w 0x161432386b51956 0x32ae19c86a70d5e 0xc04494848f1315 0x25343da8c6508d6))) (q (q (w 0xa2c144822f029e 0xa2e35886770d56 0x191c357853d19cd 0x262e353865f0672) (w 0x22dc673c3ef14ad 0x19dc145898b101a 0x129c25486950d5a 0x197c35380871956)) (q (w 0x285a145c4a30d62 0x22de35686470b0a 0xa2c45b8ce71999 0x129c25486b10d2a) (w 0x32ac19c86a70946 0x1f4a145c65f010e 0x92412d802715a2 0x14f42c286ad0c12)))) (q (q (q (w 0xa2c31581731956 0x1a9c04386af0c8e 0x96c67b865f0672 0x191c145862b0b0a) (w 0x319245bc65f0d4e 0x2d9c4f684b70e8a 0x1ab4674824909d2 0x92635786470a7a)) (q (w 0x6f42ab84f51591 0x8742f6841319ce 0x6f414f871704ba 0x127c25286b10d2a) (w 0x18ac0b988b70492 0x1aac3578cab0516 0xce432380270cee 0x21c32f86a70b0a))) (q (q (w 0x21e32f86a71a06 0x9260fc81ff0425 0xa2e35b8ca10cbd 0x1f6238bc1ed1511) (w 0x124c24a88bf0e8a 0x253245bc6770d56 0x1d14257498b829e 0x129c3b6862a895f)) (q (w 0x1d16323825f0af2 0x14dc013849f0691 0xd224f6c6470af2 0x9c4f686b10e8a) (w 0x197c32385790a6e 0x6cc0c983308e8b 0x19dc35584a3138a 0x4aa0c9c6b70cbe))))) (q (q (q (q (w 0x1c2c08849ed8952 0x7042d68065052e 0x197c4f68695138a 0x64c358812b0c8e) (w 0x1adc04386470e8a 0x22fc218412b8cbe 0x5bc4e2419386b2 0x4ac04384a30c56)) (q (w 0x5be323865f0d6e 0x1d162198cdf0869 0xd645bd88bf0a41 0x10ca3a2c5ad0e8a) (w 0x7043a241938326 0x5bc358828b13db 0x21c32f86770d56 0xd7c3b2412b8256))) (q (q (w 0x33a20b7c87d0326 0xa2e35885831986 0x285e357853d0691 0x1ad42bf8027094e) (w 0x285e24f8a169513 0x1ad42bf8647004e 0x191c29e8cea9593 0x2b4428982a095a3)) (q (w 0x1db412d8559091e 0x18ac56486b10d5e 0xfec32380271512 0x1ad42bf812b010e) (w 0x285c35845138cbe 0x144c544862b037a 0x191c01386b50afe 0x2ad41e145138cbe)))) (q (q (q (w 0x5cc35984f30872 0x1abc0ad85530a7a 0x127c45b862b0d5a 0x1db61fd86470946) (w 0x12ba122c5830489 0x13cc27a8a350932 0x96c67889050ab2 0x197c32384a9048a)) (q (w 0x144c3b686b107f6 0x1d12122c0870256 0x1c9433b86ab00ae 0x1abc14584a50d2a) (w 0x9c3b682450c56 0x4ac043865f0c8e 0x147c21742458a26 0x22dc6358553097a))) (q (q (w 0x27b4358428b8cee 0x144c12281b30516 0x197c33b86ab07f6 0x2f72122c12b010e) (w 0x36439a428b80ae 0x1aac3a4825d0bda 0x9141fd85610cee 0x4ac04386470cbe)) (q (w 0xcc41fd8cec895f 0x1c2c39a45138946 0x12a434a829707f6 0x7040de85ad0c56) (w 0x91425785130d62 0x197c33b86ab0256 0x48c2e7412b810e 0x1aac0c983d10b5a)))))))) (q (q (q (q (q (q (q (w 0x1cea122c4310cee 0x4742e785ad16f6 0xfe42f682d70232 0x19dc35583fd07ee) (w 0x47406c85ec895f 0x1aac66887410b5a 0x2b0467245138cee 0x4641c685ed139a)) (q (w 0x4aa385c5cf07b2 0x1c2c32f80870a26 0x21c40e8431048a 0x21c257812b0cbe) (w 0x842043c12b0cbe 0x5e0fc8141002e 0x89c65c8c970f4d 0x32e2095c0870442))) (q (q (w 0x4ac15482ad03aa 0x7344b4412b810e 0x325a0e6c22b08e2 0x88411387a719b2) (w 0x75466c4245810e 0x21c12282a9055a 0x12be54d8256848b 0x144e28185070dd9)) (q (w 0x9e2385c17517ed 0x14cc37040e381c6 0xd0c2db42798a6a 0x23e2392c88b0b56) (w 0x1ba23a2c9830306 0x10a4213834b075a 0x222e1fa8a708edb 0xf5a45bc5750d7d)))) (q (q (q (w 0x14ac29483890602 0x171c14a85c291f3 0x52c0058c5293db 0x74c0ec8946942f) (w 0x1a7429c86a083a7 0x29c63678af283b3 0x10aa259c1bd0965 0x6ec1454a898e4a)) (q (w 0x2a6e29c86e68517 0x2ad632e80570b49 0x1b8a564c5390d95 0x1d5a568c6ed0a72) (w 0x1642579c7ff052a 0x197a1f8c3f307e2 0x31c21f9c6a70b0a 0x77c12345918a72))) (q (q (w 0x314e0a9894c97bb 0x14ba635c9430bc9 0x37c06d4c7188e2 0x2c5fb8c5081b7) (w 0x140078c7681bf 0x25264a4865298ef 0x1a82650c1610431 0x13ec2954cab89fe)) (q (w 0x484094859c89f7 0x144c35486b49987 0x1a74248869e8d53 0x1400785e099bf) (w 0x141c36c4ce78016 0xa7a406c80d0d5a 0x3544954ce9852a 0x14007861499d7))))) (q (q (q (q (w 0x141c6124cf18016 0x328665080cc984b 0x15c267bc4ed0a51 0x13442944cfd8e3a) (w 0x340e0c18a1699ff 0x2bec682c53d13b1 0x195429e86e09a0f 0x75c4a34d0998de)) (q (w 0x342e13987ab0c1a 0x343635985390d5d 0x168a687c5390dc9 0x1a72688c64f16d2) (w 0x2fca689c6450a7a 0x1b8a68ac2850502 0x1b8a68bc65702e6 0x24ca68cc6570a7a))) (q (q (w 0x2dba68dc2850502 0x2bea68ec1450502 0x14dc3284d1f9962 0x14f429a86589a43) (w 0x16042bb86ea9a47 0x194c0b986de9a4b 0x16f445585b69a4f 0x6fc2de4d298b6a)) (q (w 0x34b60fa88aa9a57 0x15c2697c0a90431 0x20145324d318d52 0x5140ee4805815e) (w 0x21043294a658282 0x2bec29b861e9083 0x14ec29b86ee9a67 0x196429986549a6b)))) (q (q (q (w 0x140c3514d359a6a 0x34e61378c969a6f 0x19a269dc1d1054d 0x33c269ec5d9024e) (w 0xecc3514cf18d9a 0xecc32b4d3f8b9a 0x16ec1d9859a9a83 0x109c2148d3f068a)) (q (w 0x2fdc50b8a7a9a7f 0x4942d64d438f56 0x16c463b4d458b9e 0x16fc092859c8b63) (w 0xa1464b4c7598ea 0x177c1d986f098ef 0x35066a085c4992f 0x1ada6a3c3f50bf5))) (q (q (w 0x1bc26a4c5df075e 0x140c3d34d479a8e 0x5a45228c4a9a97 0x3536113814102ba) (w 0x1a523a6c2270e99 0x142436e4d379a6e 0xebc2ea4d4f8d6e 0x17ec28185ec9aa3)) (q (w 0x35564868a709aa7 0x355e35885030dd1 0x15226acc2491299 0x151a2a4c6a519be) (w 0x2cfe35b86b5167e 0x3f408183910139 0xe4643589468207 0x3482152c1cf0549)))))) (q (q (q (q (q (w 0x251c3e94d219a46 0x2a341408d151ab7 0xf5a6aec4e9199a 0x31943da8a3908fa) (w 0x24047884288fb 0xf5c68a8a389abf 0x1ed447c8301199a 0x194a68ac4e918ca)) (q (w 0x2d7a6b0c6df0a7a 0x27de24f89f716ca 0x9e613c8d0f0ddd 0x34843724d0f8ae2) (w 0x348e2b88d219a46 0x358e327853d0da9 0x8641d480251549 0x359e23184de9acb))) (q (q (w 0x115c67f4d699722 0x2e7c22d86f299ff 0x119e23383a888b7 0x147c107839f08d1) (w 0x35a467f8aed08b6 0x359c109445b86ea 0xb341c5895899ff 0x16641c586f29acf)) (q (w 0xdd458684db08c2 0x359e6b385988de7 0x1664168838f121d 0x8844a38c549ad3) (w 0xa9614182a49ad7 0x302226ec38b09b9 0x302615282a904fe 0x35b632785010cad)))) (q (q (q (w 0xc400c8303074d 0x35be16883da8033 0x2dae0a08b6b12ed 0x182262ac22118a9) (w 0x8ac5af8d7188c6 0x35ce0f5821511be 0x355630f8d551265 0x35d627f85010db1)) (q (w 0x2b7a6bbc5050dd9 0x13fc2dd4d798a0a 0x8ac38c8c4a9af7 0x1a841a285b89afb) (w 0x36066ba85709aff 0x360e32c81730dc9 0x1bb436d8d790dd1 0x2eba6bcc6570de2))) (q (q (w 0x1c126c2ca6702b2 0x361e4df8a67004a 0xfaa629c14118a5 0x35dc36d4d89862a) (w 0x78c4de4d779aea 0x363629284689b17 0x1ba26c7cd770ae1 0x32ac3514d9189fe)) (q (w 0x364e28286d69957 0x14143504d958dce 0xb941d34d978d36 0x34ee1428d3a9b33) (w 0x74426384e516f9 0x144514d9b892a 0xa146cd4d9d928e 0x1f3c5b28cfb1b3a))))) (q (q (q (q (w 0x2ce624f8c631672 0x366e59c844b15d9 0x26ea6cfc3751ac9 0x146094da187be) (w 0x21e2609c00b0296 0x116c10c48798502 0x319423a845d1a2a 0x118451d83da88b7)) (q (w 0x34561d283a905ea 0x12aa1a7c34f16dd 0xbd41ed4da3832e 0x193a1edc3a50752) (w 0x25a25a1c6571686 0x7c2157c213055e 0x68c27c487990f2 0x61c6d041a390ee))) (q (q (w 0x68c45985569b43 0x8640ae8bf68347 0x9cc3d58b83042a 0x36761138d9c9b4b) (w 0x30cc4848da104a9 0x33c26d0c27303d6 0x2e426d3ca850506 0x146d4c00f025e)) (q (w 0xa0c005814b128e 0xe7c1754dab950a 0x12942348dad8046 0x8645c8852909a2) (w 0x320e0a98c8308ea 0xaa26d7c18d03b9 0x15c26d5c8111b56 0x81c5304db19a6a)))) (q (q (q (w 0x5a45214db394ca 0x36d65428c4b1b56 0x36de408898f1299 0x202a6dcc1f912d1) (w 0x34d46c74dbb804a 0x25a45fe894c9b7b 0x36fe2808cb097fb 0x32c42d14dc18d8e)) (q (w 0x371665886569b87 0x175a6e3c53d0e19 0x290a6e4c5c50a7a 0x35726e5c229113a) (w 0x115c26b82bf10e6 0x13a46e5847508e6 0xe1a6aec22918ca 0x1edc6c58cff0016))) (q (q (w 0x54c0f5821510d6 0x118c5f347b7948a 0x33fe0f58a451b16 0x4bc5f38c9117e5) (w 0x29146478b6b137a 0x14cc30f49bd83d6 0x339e2f88ce69b97 0x2fdc53d8d8b142d)) (q (w 0x21c613987ab10e2 0x1b1a6e6cc3d16f9 0x37041c84dcf8a02 0x75c57d8969128e) (w 0x2a1c15482ad0506 0x14243574dc1832e 0x7441564dd18daa 0x367e05d8d9e9ba7))))))) (q (q (q (q (q (q (w 0x79c2858dd30721 0x65c6908dc1159e 0x367c1a44dd3893e 0x348424f8dd30942) (w 0x217609f885c9ba7 0x191432383af1271 0x168c01384a11b3e 0x374c01385c5004e)) (q (w 0x31d456781e710ba 0x65c690849f1b82 0xaf418687989b3f 0x17945bc86569b83) (w 0x2de601385c50cb2 0x2a1c15681d717f9 0x7f425f85289ba7 0x217c5fe81f9054e))) (q (q (w 0x217e0cb8dd3159e 0x31d442f8b791b79 0x127c6cf81971ba6 0x2a262528a8890bf) (w 0x177c2eb88ab0bb1 0x6cc6948a89024a 0x107c10c80bb174a 0x320c15684a50e4a)) (q (w 0x65c42f8a0d02a6 0x195c596865296f3 0x2cb601385c50b46 0x320e2ec83af0d61) (w 0x34a62ce834b0bed 0x168c2f2854d0ca5 0x1e722a6c0270cb2 0x12ac5658d9f81aa)))) (q (q (q (w 0x2e7c27583d7058a 0x374e10c80bb0a52 0x171432981251661 0x1c846e18571004e) (w 0x2ec5e08d211ba6 0x28340b4815d0432 0x217c5bc841f055a 0x14243584b31832e)) (q (w 0x14242f64bc18dae 0x34443224dc38be6 0x270c6e14d118c8e 0x17141d786469387) (w 0x270e4e185709ba7 0x34a2688c0271a21 0x1baa6eac42b1286 0x194a46cc5bd11b2))) (q (q (w 0x23626ebc5a30f52 0x219469448d99baa 0x14ac27089c30842 0x23641d58d491ba6) (w 0x202a210cd2118ea 0x2dfc41f88bd10b6 0x368c21080bb0432 0x2cc456781e710be)) (q (w 0x2362210cb79032e 0x216e63a841f174a 0x3484378870d0db9 0x37541d588f490cb) (w 0x108442d80bb10ca 0x2de45988c7510be 0x217c5988c750a9a 0x36dc5968dbc8843))))) (q (q (q (q (w 0x65c5438a0d18a6 0x302a2a6c42110be 0x363c6db8acf14ca 0x312c6d9852890cb) (w 0x179444586529387 0x2cb601386590b46 0x14ac6d9845d1299 0x65c4e188d90756)) (q (w 0x108442f854d18ea 0x2cc663a8dd49387 0x1bc4375834b17c1 0x2cc663a8b310b7a) (w 0x2ec1d382e51a7d 0x325c59b8ba507ea 0x107c4e18b310756 0x219442f854d18ea))) (q (q (w 0x108469a854d165a 0x1e62210c19710be 0x43c08980d5141e 0x217e63a88d88a9b) (w 0x2fd405d87cf0a99 0x153405b879890cb 0x7540a5454d93be 0x32b42a682ad150e)) (q (w 0x2c5456742a5854a 0xa3c0f38249040e 0x65c15482ad039e 0x2b2a4e1c421054a) (w 0x27e2596c79902b2 0x28540954b31816e 0x180c013860710ca 0x10845fa8b31195a)))) (q (q (q (w 0x1e62095c9c31a6a 0x11cc1eb82c90986 0x2b3c29585290176 0xa3c0fc82071806) (w 0x2cc40f982ad039e 0xfd43d243d79832 0x181c3aa85e10c32 0xaa412d84c307eb)) (q (w 0x4ac1eb8c191662 0x65c20f84211386 0x178413283f48257 0x44a1ebc6030eaa) (w 0x10865ab83f58176 0x270e6d5815d1485 0x2b3e0668ca1005d 0x7cc52189c30eb1))) (q (q (w 0xb141648acf07aa 0x283c3cc81e70f92 0xdc4ef82150432 0x270e054810f0226) (w 0xb1416483d50191 0x1e6443281f103f6 0x44c01b8215141e 0x36d45fa80a9021e)) (q (w 0xab400b87588193 0x2a44e180c90552 0xb1c20b83e483f7 0x1e6415f82c9057a) (w 0x32fa152c9df054a 0x180c3aa85e103be 0xdc0688c19042a 0x32469a810f0226)))))) (q (q (q (q (q (w 0xdc0fd8bd5054a 0x4ac054810f0226 0x82c58640c9883e 0x3241158ce5026a) (w 0xa0c62a412b97ea 0x44410580330206 0x8a411080d5021e 0x2dc67241fb97ea)) (q (w 0x3240fd812b054b 0x7ee5a185c48257 0xf56064822b172d 0x107c5d2812b10bd) (w 0x105e064822b0452 0x82c5d283d511b1 0x31d4115841f0176 0xf5606482290256))) (q (q (w 0xea41ed846509b9 0x1d5449a85e089bb 0x86c0f685c10c32 0x8ac0cb849f1016) (w 0x8a40958c75044e 0x228a3acc3d50192 0xde4161821b09ba 0x1d6420b87c903da)) (q (w 0x8ac114841f032e 0x196226ec3d50192 0x1c84691802718d6 0x8ac20f8ba5093e) (w 0x324114812b18ea 0xdd42508d668eb3 0x127c432c60915da 0x8ac26e800d0eb2)))) (q (q (q (w 0x201c37e47598192 0x105c46cc37501d6 0xf563ac84dd07aa 0x149426ec4d508d1) (w 0x105c20282e913d6 0x3240ac821b093e 0x15c220bc3d5016e 0x21943acc7211a22)) (q (w 0x24d60038d210942 0xdd457688bd1ad1 0x105c49a885b0c12 0x8ac11483d5016e) (w 0x1f22095c12b0192 0xf5601b80730886 0x105e001880b1639 0x35aa221cc3b0f91))) (q (q (w 0x89c1158c8f0276 0x130c42689358b3e 0xbfc01849c39662 0x180a041c07d0106) (w 0x270c09542ff9962 0x9c486412b8192 0x18643018755121b 0x205c32b4a438c0e)) (q (w 0x9c2e286590caa 0x34d42508758902f 0x1fa614187e88eb3 0x2ec08783d50225) (w 0x2bec0138d54961b 0x44401981030506 0x2cde5fa8a4301aa 0x2c345d2849f10be))))) (q (q (q (q (w 0x88420f819714d2 0x324113822b0452 0x4ac3ac885f8256 0x44a3acc0c90456) (w 0x2ec20b8b439576 0x216c1528b3696f3 0x65c42f8b790eb2 0x89c11582290442)) (q (w 0x290a3acc12b0192 0x2cda42dcbf5195a 0x73c6aa485f9662 0x16408880350106) (w 0x205c598884d07ae 0x884113875910be 0x874114822b0256 0x15c35140358192))) (q (q (w 0x31b42dc40838b76 0x1ee00a807a8193 0x2282095c0bb035d 0x2a43ae41af832e) (w 0x72600681c887af 0x2e4a3acc6c70f15 0x1074570475d8726 0x1c6611287188f17)) (q (w 0x1df2240c0910901 0x140c40f477d858a 0x217e11c8c4e903f 0x21a2450c1e31311) (w 0x11e40e648698aee 0x230e2bd88c2839b 0x2aca37fc2950dfd 0x10244d149898a7a)))) (q (q (q (w 0x29de1678a769347 0x305227bc14509ed 0x3945df4ab38702 0x1636013858c95c3) (w 0x100200bc1ff002d 0x14242284401911a 0x146e2be851a966f 0x312a20cc4190ed9)) (q (w 0x14e4612476d8456 0x263e408898e9727 0x42a287c55f0a1d 0x440e4410b9022) (w 0x1df6167877c8393 0x268a4c4c0271311 0xbec53b44ef89de 0x12ce2c184b29347))) (q (q (w 0x143a0cfc221033d 0xec41b450f8ada 0x2e061668b8094ef 0x208a5cbcb610ae1) (w 0x12444344bbf8176 0x33c430f8beb19ce 0x2d02434c27913b2 0xb444ff4b41816e)) (q (w 0xe0e541837d0706 0x1ba43588c27103d 0x20bc30349ff8bb2 0x186430b86150eaa) (w 0x300e0058b2c905f 0x6c53b8b4116e5 0x2234088810f1096 0x302e01a8b7381da))))))))) (q (q (q (q (q (q (q (q (w 0x26f64ef8c351379 0x142c3db8bb10559 0xd40cb8c0b137a 0x30cc0c182aa8f6f) (w 0x302c0f58c5504de 0xd23dbc0350f6e 0xd63db80bb1046 0x6340bf8d0b04a5)) (q (w 0x1ede1398d8b1612 0x1eda605c187142d 0x9cc5b182ab03e6 0x28fa3dbc035032e) (w 0x10ac392876b0936 0x28fe21383ef07d2 0x1e040f88c2f0271 0x109c07580e707de))) (q (q (w 0x1e0409c4c158282 0x39c60a83ef016e 0x75451f842701d6 0xaa414282ad0f6e) (w 0x34243548d1f006a 0xaa414282810f6e 0x2a44b64a3f806a 0x25b615683ab174a)) (q (w 0x84404580f710f1 0x31d43c680a9021e 0x24fc0ea815d02ce 0x347c1548281055a) (w 0xa04142896d147e 0x1aa401a841f0552 0x22e0cb87b71a12 0x2c002834b0025)))) (q (q (q (w 0x1d9c3c28cf1001e 0xd2e213842b07de 0xd2c43ccc771a3d 0x107c5d28d090d52) (w 0x168c09285c48697 0xd2c43c8d091962 0x22c11382210452 0x1aa43db80351a12)) (q (w 0xa040eb8d1e8117 0xd2e1548d3b055a 0x89c11087eb1a3d 0x1aa40458d090696) (w 0x300a045c7b7006a 0x2fba0f2c14b03ca 0x2ff21a5c28114ca 0xa144a6815d03ca))) (q (q (w 0x20440f982ad0502 0x65c3db808b0456 0x37041f5408b806a 0x1ede64f8dd683cb) (w 0x16b243cc53d1759 0x34dc04180570a06 0x16b428185ba947f 0x2fbe6a58932975b)) (q (w 0x1ac4601c1bf18b5 0x300c3714c158d5e 0x2eb460a85030dd2 0x5fa51fc7ad147e) (w 0x30cc1558b630306 0x22c3db8b6384e6 0x375c43c8197006a 0x65c01a808b16c6))))) (q (q (q (q (w 0x8a44b647b79512 0x7545cd4879974a 0x2a261108c7a92db 0x283463a815d1a5d) (w 0x1dba49fc93f055a 0xa1c15581dd0316 0x24fc113822918ea 0xd420f88790f6e)) (q (w 0x341c658418b832e 0x1c843a68afb0edf 0x2a240c587eb093e 0x65c01a808b16c6) (w 0x2bec5f7876e8317 0x62c63b896d0edf 0x2a24045819716c6 0x116c44e418b806a))) (q (q (w 0x318c40882ad1aba 0x107c045818b0456 0x36746d2408b806a 0x13da0c5c2730f56) (w 0x127c0c5813f1672 0x62e13987ab1b16 0xaac0c68b571441 0x9cc584882b0552)) (q (w 0x89c60c445b9512 0x2ec0898b791576 0xf6c16a800e8f6f 0x25c63b896d0452) (w 0x29a46c283d51832 0x2a241c9845b0f6e 0x2ec0878113006e 0x306450787c887ab)))) (q (q (q (w 0x2ec0878113006e 0x44c01b844288b7 0x105a221c0bb021e 0xf5422183791a2a) (w 0x116c11482270176 0x89c24f8b7887ab 0x62c5f98d9b08b6 0x2ec54483d50fd6)) (q (w 0x116c115845b044e 0x65c20f80350116 0x1b0c3808516806b 0x65c37a8d2c8117) (w 0x138c04586bd094a 0x1922045c6c30d8a 0x89c5c1418b9962 0x105e0df8b9c87ab))) (q (q (w 0x127c25286b10d2a 0x342c1ea45178d5e 0x294c12a8c0b030e 0xf561398b090f56) (w 0x1af2380c0570f15 0xafc26b493f8a72 0x2ce624888c29443 0x1afc3618879132d)) (q (w 0x1b0c36086c509c6 0xd404586be90f3 0x2d8e60c8b2c8117 0x2d8a045cba50115) (w 0x2a4114810f01d2 0x1b0433d86a90116 0xd40cb88790d76 0x14cc3548c7c8117)))))) (q (q (q (q (q (w 0x192401386c10d8a 0x183a045c0350116 0x2cc4088884b00b2 0x2db243ccb3110ae) (w 0x28446398b6d8442 0x6d435d4b798e9a 0x1b0401a8b790c92 0x21e4045849f006a)) (q (w 0x26a41ec408b806a 0x238c1b48879886a 0xb244e6813896f3 0x10c440e83d9071a) (w 0x7c410880b707fa 0x29940ae828f17ea 0xaa41568a0d0312 0x65c5b9808b1452))) (q (q (w 0x300e65886529737 0x1962420c90d1081 0x2ce4328490d9962 0x30564868adf0c9e) (w 0x35e460a88411a55 0x21064ff8d350d52 0x21024ffcb950c8d 0x2dcc0cb808b1452)) (q (w 0x1952420cb9b043a 0x34d435488411962 0x314c506484196e6 0xb3401d8abe9737) (w 0x4442528b7900e6 0x3ac5214abf9452 0x21340cb8a69157e 0x21060458b731082)))) (q (q (q (w 0x1fbc08980790559 0x290a03cc0a90452 0x2dcc59884c3109a 0x1aa468f48419082) (w 0x1e40174a439a6a 0x1df43f78113002a 0x1ca017c74d0152 0x283c0894079806e)) (q (w 0x27340394abf816e 0x20741a983d9071a 0x21441fe84330862 0xb144ea813c984b) (w 0x26a64d4887906fa 0x10c401d838107cd 0x238407583f70222 0xf9a4eac6430c06))) (q (q (w 0x30be07581110076 0xf641c082c9027a 0x1e943454c3b8862 0xfdc47086930d1e) (w 0x26a41ae8c3b07de 0x76c612828f0292 0xab455f825b0312 0x213401781970552)) (q (w 0x131c18088788f4b 0x29a45a14879886a 0x34d469849a9816e 0x21e44ea8027157f) (w 0x74415581911352 0x1e941108a43028e 0x1d340178b73109a 0x22e0cb808b1082))))) (q (q (q (q (w 0x41e20581070861 0x24ca205c2271485 0x29c23d2c26f04da 0x10ca420c26f04da) (w 0x26a642c87118e22 0x12124eac27f1265 0x31ca612c4310792 0x62c0c4826d1a9a)) (q (w 0x1b0436285070a66 0x8ac15680350d4e 0x36a20c5c08b03e6 0x52c1c880050016) (w 0x2044285826d1a9a 0x1db261dc1890456 0x3022625c14102d2 0xa3c4a68005001e))) (q (q (w 0x2dec02388da9813 0x190c301804797e2 0x14ac1e3874b1022 0x11c5604c4f8456) (w 0xf1c3a588110cee 0x9c50a822b0a56 0x62c69a8c19189e 0x924239821502b2)) (q (w 0x7e44b482070a52 0x62461d8a0d1812 0xab462581f31022 0x11e04581970456) (w 0x181c5bd89c111cd 0xf1c60c80470d16 0x14a4295815908e6 0x7e4103824912d2)))) (q (q (q (w 0x62c3a58a0d1812 0x30ec0c48811032e 0x8ac1568c4b03e6 0x73429440478116) (w 0x62e11581f9040e 0x62c3b6847117f9 0xab461d8c4b008e 0x65c045822b03e6)) (q (w 0x1b046648648808f 0x1e4087408b806a 0x10ec47b40798226 0x22c1fd84330862) (w 0xaa413982ad0d52 0x21dc2ab408b808e 0xaaa0e6c3fb0862 0x1db60238a891882))) (q (q (w 0x28565388cc915f5 0x89c3b68273050a 0x1aa40238a890116 0xd40e68c728117) (w 0x736544874d0fd6 0x1d340e682731429 0x2a24354808b0fd6 0x574609408b808e)) (q (w 0xab41398285129a 0x22c115881103e6 0x3152023c0471512 0x22e0f58c330306) (w 0x7366788adf15f5 0x19123b6c2210c3e 0x1cb432784a5173a 0x2e5432986570ca2))))))) (q (q (q (q (q (q (w 0x196401385a30c8e 0x11040964a15804e 0x124408081b904c2 0x6e61a3878a825b) (w 0x1db40e78a151a45 0x874114808b0366 0x11c47982ab0552 0xd1e252872084c3)) (q (w 0xd1c220cb9d1a6d 0xd1e5d687890d5e 0x140c37184a50881 0x2eb43908789068e) (w 0x9845f781cf1aae 0xaac0d9822111e6 0x2fbc68f42618552 0xaac690822103a2))) (q (q (w 0x23cc13089f70552 0x2ec2130c047032e 0x335c324434799fe 0x6cc60a476d8d7a) (w 0xa8c1a38d211b8a 0x23ce1308197008e 0x214e32c88530ca1 0x2de440e83ef1962)) (q (w 0x25b469088f3094a 0x11c15183470eda 0xd4130825b032e 0x194c66b86de91e7) (w 0x285451488f2942b 0xd1c01a896d0eda 0x65c02382610546 0x92458a896891e7)))) (q (q (q (w 0x62457d81e7040e 0x9841518347142b 0x34846588197008e 0x65c151834711e6) (w 0x28fa479c04704c2 0x1c844b68a29894a 0x305658a82489813 0x2fbc627c1e7040e)) (q (w 0x62447987211812 0x11c13082a3068e 0x9bc62a4347832e 0xfbc40e48f383d6) (w 0x270c3298b7910a6 0x96c396864f094a 0x195c01a8649043a 0x191c5ca86530cb2))) (q (q (w 0xd1c15688f30452 0x3484658804704c2 0x9841a382ad11e6 0x145c3904853808e) (w 0x145e3c489c3175a 0x270c25284411759 0x1c8428b85030dc6 0x270c5d644418f12)) (q (w 0x214c6ab8441037e 0xd1e0238347055a 0x110621a88991239 0x27dc1308a150559) (w 0x65c02383470e9a 0x28e447e84308a2f 0x21e4470849f0c12 0x8a41518afb0322))))) (q (q (q (q (w 0x193432185170442 0x27dc13080350c92 0x65c02383470e9a 0x145e0138d2284c3) (w 0x27dc28b849f0e41 0x65c02383470e9a 0xec42eb426184c2 0x1e5c3b643478d5e)) (q (w 0x28e441a82d68a2f 0x1e6c429c75f11c6 0x1e6e191853f0c86 0x335c342876310a5) (w 0x65c30484ab0f36 0x20d45bc479b84e6 0x1f9c26a8874906b 0xf3c175840d08d2))) (q (q (w 0x217c27383c905f2 0x5a44b68643106a 0x9cc28b879b094a 0xab40ae8977006a) (w 0x9840a182270552 0x134c3c342eb808e 0x207421d8b131356 0x1a141fd84330862)) (q (w 0x1e6c25282eb19ae 0x25dc28b896d0286 0x9cc02382ad02ba 0xd413082270552) (w 0xbac514872085d7 0x89c4b682a904e6 0x60c6a142eb84c2 0x2a241398c330556)))) (q (q (q (w 0x3c68382fe8307 0x1d9a005c0050016 0x112c005843b87f6 0x60c155876d069e) (w 0xd40238a8905d6 0x73c51f400b84c2 0x2c3908bef094a 0xbac0c18a890556)) (q (w 0x1dba005c04704c2 0xbac0c1800b050a 0x2e02382611512 0x1212175c3fb0f09) (w 0xbac4a3897107f6 0x1d345b28c730296 0x984544800b0fd6 0x4ca005c047006a))) (q (q (w 0x10642dd404783d2 0x2312130c6c30d6a 0x195a0d0cbeb0342 0x1ea43244419836a) (w 0x145e01386530b46 0x1db632383ad0c91 0x18cc2e184e31891 0x18dc31d863d0c56)) (q (w 0x2ce4327476f8c72 0x32c432886590ca6 0x193c5ca89f48f37 0x191c32c86550ca6) (w 0x1aa441ac571004e 0x218c6c0485384f2 0x31cc6738beb0c3e 0x9e412d826d04de)))))) (q (q (q (q (q (w 0x168c44585e490f3 0x9c32c86530c92 0x21e613c88791b02 0x2fac30f8a0919e1) (w 0x96c136826f13b2 0x1aa441a888b84f2 0x1e946e2483584f2 0x20d63548279106a)) (q (w 0x1884136826f13b5 0x9c40b86489133 0x18e44b5802a902f 0x35540d08c7291fb) (w 0xaa410e822112a6 0x71c44581c3038e 0x24cc0d08d54923b 0x9bc10e822718e6))) (q (q (w 0x247446b82ab055a 0x9b44348c728343 0xab41548c21038e 0x68605581a10452) (w 0x2e943d1872d19e1 0x5944a981c3116a 0xaac512821d0442 0x129c0d082710552)) (q (w 0x68600580ab0532 0x70c0e382211485 0x177408d826090d3 0x21e43618d470bf6) (w 0x72c0e388690552 0xa3c054801684c3 0x129c13082290552 0x2afa00bc1cb0386)))) (q (q (q (w 0xab410e8229102e 0x265c3ac4017802e 0x9fc678893317d6 0x5c5d288690552) (w 0x98625381c3038e 0x2fac3ac83ad132d 0x2a146d38c731266 0x129c1308a251976)) (q (w 0x98600b81c70386 0xaac15682830815 0x68400b826111ae 0x1dba00bc00b0156) (w 0xec439641a18016 0x1e8c4628cf10f4e 0x8741108953116a 0x70c0e382990552))) (q (q (w 0x2c0d081c71116 0x20741f78bd68343 0x18dc31d863d13c6 0x68425386350c72) (w 0x68600b800b11c6 0x226442f83cf1351 0x2c313863114fe 0x98611482a9002e)) (q (w 0x6cc3ac8b3913b1 0x62413681c719e2 0x9840e387a5094e 0x8a4154826d0f46) (w 0x222a0d0c00b0342 0x68415582ad044e 0x34d4354879a8343 0x2c31081b3094e))))) (q (q (q (q (w 0x71c41a42618342 0x188425388690552 0x2bba205c1a10016 0x102c05f82611962) (w 0x5c20f86a90532 0x371200bc1a11a6a 0x68469a86a910a6 0x129c00b82ad0452)) (q (w 0x5e00581a10c42 0x1d3425188991641 0x98625186208343 0x2c00b81a11422) (w 0xaa404582aa802f 0x22c47989bc8117 0x2f9c0cf8a448117 0x22c30e8b5f0343))) (q (q (w 0xeb435b408b83d6 0x2e64156440b8d8a 0x195c396821d0c9a 0x193c4ff86530cb2) (w 0x5c0458621004e 0x22c31084a70016 0xd222eec00b002e 0x177400b808b1a42)) (q (w 0x71c0e189d48bbb 0x1e3a396c2ad0552 0x5242d4476f8506 0x16a611482ad0552) (w 0x70c2d481cd0f45 0x177411482ad038e 0x22c31084a70e42 0x25a2045c0170016)))) (q (q (q (w 0x7ac5af84a316d6 0x22c00582610c12 0x5e045849f002e 0x35dc5cb408b88b6) (w 0x22e045801704f2 0x73637385330dd5 0x2f9a130c0ed1501 0x22c0f586091b16)) (q (w 0x554034875c8117 0x2d840f4821903de 0xe4c0e480bb0256 0x22c00b85710b53) (w 0x26422eec2791aee 0x682164c2bb0592 0x18242ee8b5f03d6 0x34843cd408b8116))) (q (q (w 0x68604581b31aee 0x106637684190db5 0x19420d0c08b0342 0x9c32a865316ee) (w 0x96c6bb8d210ae2 0x35dc690890c8bbb 0x1e3c2ee84188f1f 0x6860d0808b054e)) (q (w 0x195432985190c9d 0x34842b880270cb2 0x68410e8d770116 0x15120d0c08b1af2) (w 0x146612d84199852 0x6cc46145dd854e 0x348430485dd0922 0x196432884910342)))))))) (q (q (q (q (q (q (q (w 0x15c400b808b004e 0x193a2eec08b1a42 0x22c2ee86dd15be 0x143628688548bbb) (w 0x12c2132c2650831 0x1b540d984910a1a 0x124420c44b18a02 0x1b5425882a704b6)) (q (w 0x5c2ee85010dba 0x6840458d210c12 0x1b5c2808c028833 0x22c69084190963) (w 0x34845cb80168833 0x4b2286c4190116 0x329c30984c904c6 0x1d6431084910a02))) (q (q (w 0x140436e864f0daa 0x22c69081b30a1a 0x4b620c82210342 0x182400b85190555) (w 0x124409681a11a42 0x32c432842638116 0x24340458d2104c6 0x17ca131c08b1a42)) (q (w 0xaac63c828304ca 0x1b7432786d50922 0x5c09682630a02 0x6840458d210c12) (w 0x12c420c82270442 0x17ea096c08b1a42 0x2b7c32b426384ca 0x5a132c6f10dd2)))) (q (q (q (w 0x124432b8d2104c6 0x98e37886e90dc6 0x6cc310844f0201 0x124432b82ad0e5a) (w 0xfd2080c6f10dd2 0x254c3108c5b00aa 0x24cc14182ab0366 0x98c0808221044e)) (q (w 0x1b6c32b86e304ca 0x5c30481a1025a 0x26cc2d1408b8116 0x262a080c5c50c92) (w 0x70c153412d8282 0x140456f41a18506 0x9961138c5284c7 0x2f9c5f98c911269))) (q (q (w 0x362c67f80bd016a 0x7ac2538d7316d6 0xfd61ba83e48507 0x82c26b84610751) (w 0x10661ba86f31ad2 0x1082227cbbf002d 0x2ec0878b0d01ce 0x13fc658446194d2)) (q (w 0x5c230808a8963 0x313c1474461889e 0x143615482ad0312 0xa0c28684a50831) (w 0x129c045801708c2 0x3545d742838116 0x29a405d8bf5021e 0x113c00b82830726))))) (q (q (q (q (w 0x137410d44198116 0x29740ac82e90a4a 0x3540898baf1456 0x2ec22d8bf5021e) (w 0x34b435e444f8726 0x5c227841888c3 0x2c32045c2830116 0x2d846aa428394d2)) (q (w 0x1d34508845b0442 0x2a1a20cc08b002e 0x10643db444f8442 0x1066045849f002e) (w 0x217226ec50119ad 0x116a286c141044e 0x5c1c981c910ca 0x31e200bc08b0832))) (q (q (w 0x5a20cc9331b7e 0x22c251808b093e 0x22e113812c802f 0x874114889f0b85) (w 0x362c3068c411306 0x18ec31b846d04e6 0x5c005862b0c66 0x30e40d1412d9aee)) (q (w 0x12646058a7b0416 0x2c24620813f1306 0x1eac6c583d50c1a 0x4b600b812d04e6) (w 0x68e1558b6d1881 0xf43048da102fd 0x8a60f58c3304aa 0x4b600b8273025a)))) (q (q (q (w 0x13dc6a1822110e1 0x4b41148273110a 0x68a096c01704e6 0x350a0d1c01704e6) (w 0x28f40d5817512ee 0x68c0f58c330c12 0x5c139812d0946 0x18843db800a825b)) (q (w 0x371c35e41a3825a 0x8a632486bb0d86 0x1d921eac9e512d1 0xafc1058147114e) (w 0x135c26c8b6f0aae 0x1264025832089ef 0x1dd43b287c9066a 0x229c45e83a90f42))) (q (q (w 0x7b426989470f9e 0x2a025c44b0416 0xc86096862108b6 0x1dd41dd87650865) (w 0x12c26f82bf0ebe 0x31e2025ca3b0896 0x346c4ec8afb09ba 0x8a402584f7050a)) (q (w 0x12ac190822716c2 0x188400580350c12 0x5c54481a3025a 0x68e07581ee8097) (w 0x8a6324853b0d81 0x195a190c53b0ca5 0xe6c32243358a76 0xe6c35e44dd8c92)))))) (q (q (q (q (q (w 0x137626e853d0d3a 0xd1a27bc76d0cad 0xd1e4ff8d190a7a 0x192428cc53d0d79) (w 0x1776525869a8b87 0x106657d8d070831 0x4b454487911746 0x1062025c0170096)) (q (w 0x5c3a68a890fd6 0x66a025c04b025a 0x89c0c1412d80ae 0x9cc15582a91882) (w 0xfec1f241839512 0x24cc2588a708833 0x43c2108c7715b6 0x2c54480bb0506))) (q (q (w 0x99400b8d090c42 0xa0e00b81830096 0x110c1bc84671639 0x188400582830176) (w 0x129c00b804b0306 0x2e025849f0096 0x116a025c1e91885 0x10dc229418396c2)) (q (w 0xb1415f82c88507 0x195c08086528593 0x10de0f68c428203 0x2d426d838b07b5) (w 0x110e1bc82c303da 0x12ba229c0b50f81 0x343a257c0e9195a 0x87c5f144b18e42)))) (q (q (q (w 0x1d5c30a85c10c1b 0x1d5c10f85c08c27 0x1bce49d887a8d3b 0xa5433487a90b49) (w 0x188c10f8b3a8e5b 0x1cb64f6841f0e5a 0x1d6633789430bcd 0x1d6414a87fd11f9)) (q (w 0x1d6620f872d195a 0x49c08880590b49 0x27b40748759024a 0x584405475995e6) (w 0x2e943ac84b082c3 0x16923b6c00b083e 0x3bc44b478f824a 0x24c37947918012))) (q (q (w 0x1db40f487908de7 0x1e46072884a8edb 0x1e6e18680eb07d5 0x2c3b6871d1b61) (w 0xc34571476d8e42 0x4a3d1c0ed106e 0x2e943d187b78f52 0x87c28d47a3883e)) (q (w 0x1e8c3348c270bb2 0x107c5d287210016 0x83c25781b08f47 0x19408a817b04b2) (w 0x3b444681ef095f 0x1ff63b6800b0f46 0x7a40588ae10421 0x223409c82408423))))) (q (q (q (q (w 0x1e8c076883d095e 0x12be005876d0ffa 0x146c5ae87a9184d 0x39410e811500ca) (w 0x1c8425782110162 0x12be3b6841f174a 0x1e8e58781291695 0x2c5c3fec1270b81)) (q (w 0x1e443d1811101d2 0x205c25784b0902f 0x1792257c76d0016 0x1964080894310b6) (w 0x12bc20f8ba5004e 0x4062578d351a62 0x12c631f81270b89 0x40425880271b1d))) (q (q (w 0x40600584af1a6a 0x5e430488a10521 0x3a465688f104aa 0x1f1446f44af83d6) (w 0x12bc57989df0162 0x107c5d2800b0e5a 0x6ac48c44af8202 0x2cd45af8be7148a)) (q (w 0x6ae64781eb0c3a 0x7ac30488a117cd 0x7ac42788de8edb 0x214e074876c906b) (w 0xac41a8d5f0c26 0x40400581ab095e 0x215610f87f0895f 0x18fc329864f0b8a)))) (q (q (q (w 0x12aa42dc00b004e 0x216c691485d861a 0x1d5a257c721095e 0x2c442983d7024e) (w 0x2802432c817106a 0x21744d883ed0142 0x107c5d2872101d6 0x1d5242ec00b010e)) (q (w 0x217445782ff0a6e 0x40443284b10e42 0x31d242ec00b095e 0x2c45fa811300ca) (w 0x2174690892d05fe 0x1c8408084af10ca 0x7a43ac41018016 0x2c4f683b30256))) (q (q (w 0xbfe08085a90202 0x12be0f480b51145 0xbfe17f8d771a1d 0x7ac0d580bb1145) (w 0x2f6a080c10105fe 0x1b7433285d504be 0x34842b88d6d0a02 0x406080885b0016)) (q (w 0x2a45a987b315e5 0x1d5427181e085ff 0x1f343ab86070b26 0xbfc4d080a90422) (w 0x8443e6861483c3 0x7844d080a90eb3 0x786005810105fe 0x1e8e05487a30225))))))) (q (q (q (q (w 0x268410c8ca11015 0x18da42dc0a90756 0x2eba42ec669052a 0x216c05482110f9a) (w 0x4044d081e1075a 0x204c3e2890083c3 0x222412a47c5814a 0x9e40f08d8e90b7)) (q (w 0x21963d987a283c3 0x1e62434c0af175d 0x214c647813516be 0x4040f081ab0f8a) (w 0x35dc0058cfc8357 0x21ba0f0c1ab1a6a 0x2a414b85a30382 0x9c31f86530f8b))) (q (q (w 0x4040d581e11b7a 0x26453341e18016 0x1e8c28b48538436 0x268405489df052e) (w 0x18fa437c41f0e3a 0x98e332866f04c6 0x35b42808cb30db9 0x21c600582630ae2)) (q (w 0x16cc4578cad0b25 0x484094870d0be6 0x1884005826310e2 0x21c61f788a484c7) (w 0x2c4378d2104c5 0x98e0d5810103c2 0x2d1243cc70d0cc9 0x15c438f80af06ea)))) (q (q (q (w 0x78443782631a42 0x98e00581010356 0x2522200c0e10801 0x98c37586d70a02) (w 0x6ac080800b10de 0x291c043426383c2 0x78413183ab075a 0x40600581010356)) (q (w 0x6ae0f4884f1201 0x78608a805915e6 0x184c60b8769106d 0x28405d80b10cbe) (w 0x1994311872d03c2 0x2bca131c00b162e 0x22bc08885a500b2 0x27b458b8263024a))) (q (q (w 0x292c32e42638016 0x2c5c3a082628e5b 0x60c32f42638016 0x2c13183ad109f) (w 0x15b449089ec84c7 0xa54319846d0016 0xbfe00582ff04c6 0xa5417f81831029)) (q (w 0xfaa131c41f04c6 0x182402089270a9e 0x3a417fc25504b2 0x7ac41a80b115e6) (w 0x98e080800b04c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,136352394903646),(7,1026919682631073939),(9,657604719695413264),(11,1135043458492268638),(12,64986588856281901023961222),(19,516155),(21,95663820357678),(23,132506252222617),(26,869265103337013295),(35,873801144060690566),(37,118210050850963),(39,9334975834338937225364),(40,66498447057536491931697290),(46,1094477525197996179),(49,7933036814230610911367),(60,927837190817448070),(61,114910240563337),(65,9150512881256066572303),(67,117660630597718),(69,1089977225179422889),(79,1581151),(85,9298240000218438680622),(100,8929151952371149299727),(103,8154433764214355206280),(109,7896048723000072126550),(111,76472970648190606449524875),(113,1026923530787553437),(123,121508115734677),(124,121508719665298),(128,5111781310923741778155441098596446),(129,56826155056903920744022156),(131,1013427026764472460),(133,623997044361407791257462661287),(134,86321931640974),(149,14429863999),(150,2914864813214439653393),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(155,15089887040847405711394),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(165,107214464712872),(173,1139547611231781084),(176,1035923583015133318),(183,9335174022963675021457),(190,102266259734699),(191,95669055742090),(192,102266125508746),(193,1761343),(197,9187564022333110132913),(201,9187505493132220842129),(204,770149624362426406),(207,869297544567840935),(208,869295894897729693),(209,873799494524952722),(211,626472924513734003457416249532),(213,8486344542704291176582),(215,1080969473349263407),(218,576523981135003707),(220,4169428079254035374094),(228,1597526),(230,1135040163111460976),(233,8892357563211104788625),(236,133054732394574),(240,4665429634338672011091809619984447),(242,8117499738720474120326),(247,873799494524878986),(248,1089973376486105234),(249,16711688380),(250,8265069165717538734161),(253,614090803521065521106926387256),(264,102816686661779),(276,1089994267609227360),(283,15101198493),(290,1139528365952344150),(291,549472143847866394),(292,12685058214),(296,6936818042713054355603),(304,13020659899),(305,2765619113909139490731205522966168738997190719),(306,1089998116370202793),(316,16913416315),(321,1022408932553719911),(325,355820107844632593),(329,56826413437433838415724686),(331,11745280145),(333,139104060121269),(338,1286279),(343,8486371572000918749358),(344,80273610948675),(353,133605160050835),(356,136354475991235),(364,1139543211977146575),(367,12885680192),(371,968391031765778567),(373,16980418785),(374,1035941177416278150),(375,1035947225669755014),(376,7379494858986439647366),(380,8412728726838417309849),(382,121506236194840),(383,76473524244175848721301643),(386,103366643761299),(391,113263389532298),(393,1026942225639629000),(400,1080966173405634672),(402,508960089509019718),(403,13892796561),(408,7896071250343319298097),(409,117661569466463),(410,1116994970424639603),(411,7933032281490435760271),(412,1835103),(419,9150548933144977825881),(420,74961887282221612415041598),(421,9335133471322622247056),(423,1139544862250991793),(432,8892357580805304238225),(446,1089988771796639890),(447,1121529913046376658),(449,8929188015255713890442),(451,116009685147786),(456,6789212565475876470904),(461,35667112144808293027143702),(475,9187505488733838868674),(476,8412692696941886718105),(481,1089992070465749194),(490,1035929081311797422),(491,10134568984),(493,74961665925842512922214550),(497,12349300883),(504,123314123386407213708361757),(505,1008923977161121878),(506,133605428486346),(512,1026931779137937547),(514,127008090284167),(517,9298167937122211668057),(519,9187505493131415535773),(521,626472924476817976968210743453),(522,139104060383445),(523,4612194984014454841361),(524,139103322128586),(525,508960090113040416),(528,14429601937),(530,1163403),(539,133605092688019),(541,139103321989293),(542,1089994819244777677),(543,1982691),(544,68009751991583457846370444),(545,9150679558429120594067),(551,12953493661),(552,4353900032388126924879),(553,14497276051),(557,1761464),(560,67707446605564675520987184),(563,1040449725516800150),(567,109962371203209),(574,5132066197314019215469570044534936),(575,1080992019110232232),(576,103366643605651),(577,1117024664621293736),(578,8892357587952868163778),(587,1085495067303846033),(589,131957301805228),(590,138554371711148),(599,8486470650642293743750),(600,7084387477404552478753),(601,4169450602749730758703),(609,1187979),(610,783705505234690097),(622,4543769838733748794241218685624342),(626,118211527385238),(627,11342651527),(631,9335147007962980720844),(635,9150593984536695742522),(636,1117027414004367540),(637,76171514087164425658630323),(638,1135043461982617780),(646,9298244486775166017692),(647,37783396511001936975593504),(649,136355683164247),(651,594278925565718316634610327584),(652,123153557487675),(653,4464643554371925901368),(656,15101264085),(658,131957033476281),(673,9335169527061703000269),(676,623994322949643622496663617596),(678,1094481374428242058),(693,1695883),(695,4612194977416445403153),(707,120960171851915),(708,14429667470),(709,14765154446),(710,76171181365643983679062064),(711,9298276039463033012434),(712,36574359992916715519066174),(713,1035908187906162790),(714,14429692051),(715,136905574113449),(716,1135043461982617785),(719,125903880405126),(724,118210050777151),(728,810742502202146832),(736,684627416971264024),(737,123157785567328),(750,4665464278825865425430412798918688),(752,702641815480746012),(767,75264561522086766211317954),(769,837749804301860922),(770,4612194984016132825105),(771,1089951383434608754),(772,1884387),(773,927821796849270862),(774,4464621008332886638617),(775,1008886590141939808),(776,963883579619401744),(777,4868253719796054703968757376999456),(778,1080944184179867760),(779,80273610948714),(780,1116972981198831736),(781,76473450448213247966978242),(782,1859759),(783,1135006073687965820),(784,102266259095598),(791,16980386000),(846,58034047809302028981575737),(852,136355683942519),(889,463035217066341946819152117792),(890,8264925050529462878257),(891,864786795631353905),(892,1026942225639678146),(893,544997684231815238),(894,1094500068206264470),(895,4722659247634904252433),(896,3800421136337515962385),(897,9150621011629736509529),(898,73148498426724169733521542),(899,8523422688884410425519),(900,508963937799643153),(901,8412557569159909957800),(902,4722915988551550877758),(903,11946606649),(904,73148424815413553627054292),(905,133603012034707),(906,139104395993295),(907,16309305491),(908,136904768397462),(909,4169401061505165893649),(910,105565599940671),(911,126458199482487),(912,136354878636151),(913,1117019159009247337),(914,1080977169931051089),(915,102266258858047),(916,8965991420966902775942),(917,4169256928722152669222),(918,4178651786017125322088333785432096),(919,1139544858761191562),(920,38690238206454625577926688),(921,963883581632667694),(922,1026944424864137370),(923,1139547611231568050),(924,1080981572138434655),(925,123709018415257),(926,14429667481),(927,1103510016911671490),(928,1261721),(929,963850593868234838),(930,869297544769151130),(931,761192459732680840),(932,4722659249834732945440),(933,136904298733721),(934,16174817449),(935,132506252411081),(936,1008911882130563130),(937,138553499058305),(938,1134987379708313724),(939,864771402066083904),(940,72542449087919866625704048),(941,9298028310144627409052),(942,118210050506886),(943,9335079445721628926146),(944,1121523865061171369),(945,9335079445721024839833),(946,9335079445721964413122),(947,139102986444973),(948,914336286801248320),(949,139102114128026),(950,9298276039463301243034),(951,106114617548957),(952,1013423729169449105),(953,626471412470831097305934168220),(954,8412728724089973891266),(955,13893132383),(956,136355885244595),(957,64080595611984007657504902),(958,132506252288153),(959,12953551029),(960,1802435),(961,116011027513491),(962,16980418780),(963,9335065930524431892674),(964,1135043459901522039),(965,463918595744325646),(966,106113140949128),(967,7084198295981418356761),(968,1532051),(969,9335079443522337177794),(970,113811198787734),(971,1117015867252465760),(972,873799492578656390),(973,14765645963),(974,13892796555),(975,8117544790663156564162),(976,68917073721256414755258518),(977,7084337938361695871009),(978,9150454359204419666040),(979,963869287847886934),(980,4169401061505165950993),(981,16980418748),(982,1117010367815278650),(983,11745312907),(984,10537345171),(985,12550611091),(986,1139547611231617208),(987,2961588370577343084492020838498336),(988,133606032556210),(989,16309330098),(990,846779546229497995),(991,12550586510),(992,118761685434515),(993,864771402401169472),(994,337599989490859278662502904540922831691834),(995,78624410157102),(996,968356393055764614),(997,96217603424395),(998,102816082477195),(999,14430003350),(1000,1117025761380720704),(1001,1139547611231699122),(1002,1228947),(1003,136352327803005),(1004,76473745654665222408388792),(1005,1139547611231748312),(1006,136352327802993),(1007,68009899673635630839889984),(1008,138555109933185),(1009,136355549806721),(1010,136354475802753),(1011,1026944424864284875),(1012,132504104575133),(1013,139104395731117),(1014,954867036932235413),(1015,123708011389064),(1016,4464621029226963206169),(1017,8892357587952868188354),(1018,120960373612683),(1019,1134992872366907451),(1020,8486340029205837258813),(1021,8929061886975671803965),(1022,45944568216195854194188321),(1023,783706608773414958),(1024,9039899997201130422428),(1025,1008869545362612320),(1026,65289927314005957083865224),(1027,16309330130),(1028,6899780423982248935510),(1029,1035923583082487942),(1030,133056343752823),(1031,1121502422705234089),(1032,16711983288),(1033,102816686481555),(1035,58035339211999274425131041),(1036,10537320590),(1037,4611978786491785805853),(1038,15101296841),(1039,4722911482202070384665),(1040,12617998514),(1041,1532054),(1042,37783396483988588099002448),(1043,11476877451),(1044,103366643630227),(1045,14429937811),(1046,544750140360461448047842189410),(1047,41875712504042075561106832066444476508),(1048,8412683687543608770754),(1049,6604483882421530288226),(1050,8966153550553152667782),(1051,73147908202978552159813771),(1052,138554371571884),(1053,76473561164692741804105885),(1054,102816753819802),(1055,134704335896755),(1056,8929093430319905046642),(1057,1094477525466431626),(1058,12550815914),(1059,76473708765682324488077465),(1060,32342270848831749764554766),(1061,1261715),(1062,147),(1063,105558888153151),(1064,1286286),(1065,1089987120783999126),(1066,4464621029226963279897),(1067,123155705282656),(1068,8412728729038313029826),(1069,463043377573878745003681251360),(1070,1080969475363045439),(1071,1013428676367556761),(1072,14765670587),(1073,4612208489314705178653),(1074,7084391993652321984545),(1075,13892763783),(1076,7932789082711705829462),(1077,15369437304),(1078,3505174140419945242641),(1080,8153897781426429370400),(1081,1139536064882999490),(1082,9335079437474352136386),(1083,1117027414004408500),(1084,569510451233532417204929691710),(1085,120960373448851),(1086,9335174022963675136194),(1087,76473708765686722736128212),(1088,128107534688406),(1089,1103514963975757970),(1090,132504104698025),(1091,36876591452328371157786706),(1092,6973445756352802979872),(1094,1597594),(1095,1026944424595808450),(1096,1085491220020134095),(1097,113809252540462),(1098,837754752104185914),(1099,842270998531358858),(1100,7121294488450246623278),(1101,1139544860908855483),(1102,76473745663680668939780273),(1105,1035925782508257414),(1106,3579091739248066830368),(1108,8929188018558074314926),(1109,563012083009585200),(1110,7084252354570109820987),(1111,126455515340934),(1112,118211594215559),(1113,8412710711340798935190),(1115,1080987064529297504),(1116,9039931536143424225474),(1117,8412728726839155589314),(1118,968389382498336903),(1119,9187505493132019597506),(1120,12953518253),(1123,1116998273120706712),(1124,1026944424931295426),(1125,475405851677038353932152881216),(1126,5111783787408652626005325860470984),(1127,1121515066820534441),(1128,563009333425307708),(1129,9039481123398356762680),(1130,601702334265841999153923293240),(1131,12953493680),(1132,133605092409483),(1133,62871522186868501603516555),(1134,1013430876934627531),(1135,133603213492374),(1136,8892357587952331268290),(1137,1117016417008984216),(1138,1761434),(1139,10335953035),(1140,125908444364895),(1141,4722875442959758254112),(1142,139104060407869),(1143,7896134285344537362527),(1144,133603213525146),(1146,133605160050838),(1147,9335169527061367455961),(1148,75264635291046463315312792),(1149,4722875446808652931120),(1151,4722659249284238778385),(1152,102815478497427),(1153,4538335941879778246681),(1154,139104597319868),(1155,136905573990569),(1156,133605831098555),(1157,123709823754385),(1159,120960373604556),(1160,75264044999737504878420162),(1161,4464404833902378024992),(1162,4501537040869876047934),(1163,563012083009732682),(1165,97866602373255),(1167,1135041812513890484),(1169,76171514204269013099806900),(1170,13892763793),(1171,134156727894203),(1172,508966138500882511),(1173,84672462856331),(1175,3579091732100301332494),(1176,102815746965565),(1177,1116991675178483832),(1179,75264635254961033997729862),(1180,3579064710501799034897),(1181,8154037394664548139040),(1182,1035925232752582790),(1183,123153557643360),(1184,36573806464478319221088278),(1185,38690238350587407785787421),(1186,92919873872022),(1187,1026919683100868776),(1189,1121523863249158325),(1190,1089973376754548902),(1191,113809789468811),(1192,3578961118364319547417),(1194,13624361099),(1195,133605160050823),(1196,69521204589670402503540930),(1197,1253518),(1198,436899747295911968),(1199,118207835914375),(1200,972895730904776839),(1201,76473745663674070997852354),(1202,616567892894588977933727752392),(1203,1121520017039089872),(1204,1035929081311772840),(1206,12953395345),(1207,35667112131297494145056847),(1208,133605831123122),(1209,130307229155533),(1210,95667913965614),(1212,12550643854),(1213,116010826219667),(1214,136905506963637),(1215,1121523865061335251),(1216,61056436064227560790884384),(1218,9335174029561080512725),(1219,846779546028163211),(1220,481918149437308975),(1222,1080992019110232231),(1223,623997044361407791257462669479),(1225,38688024583653881836445721),(1226,38690090632502035968401433),(1228,4612122919274195460125),(1229,616563661100750440629039333570),(1230,3505174140419945242649),(1231,4612230989720387452953),(1232,12416393279),(1233,1135044011537080521),(1234,1139544312227045589),(1235,9187505488733100589209),(1238,1040450275608510671),(1239,10403102859),(1240,1228939),(1242,4464404833902377828377),(1243,136905573990593),(1244,38690090632502035968426009),(1245,1139540462862344379),(1247,126457998590099),(1248,62871522186870151340761227),(1250,562985691509030944),(1251,120960037634187),(1252,120960037904523),(1253,4722803379867624931353),(1254,120956816359563),(1255,106114483200145),(1256,8117522241875204046988),(1257,133603280773274),(1259,123708816728209),(1260,98967590600810),(1261,810743601982406702),(1262,12349489299),(1263,16308961427),(1264,10066796595),(1267,1121529912979284173),(1268,9335174031210012442829),(1269,127008023134343),(1270,864786796167815192),(1271,95667646185518),(1272,139102516641946),(1273,76473745663681218561597640),(1274,4612231017211802476632),(1276,10067517575),(1277,4722884455656973852734),(1278,38689795484596856615723040),(1281,6825871803763126566944),(1282,8412728729037172129949),(1283,4722897970853902270523),(1285,1163399),(1286,8855306451275415355536),(1287,12349202567),(1288,132504104689837),(1289,9187564034979104710865),(1291,1026919682631098536),(1292,1121523315238314134),(1293,1139544862251253964),(1294,626472924366137526820678467778),(1295,76473745632148872733720770),(1296,134156727894211),(1297,9335169527061367455956),(1298,12953551001),(1299,8117544759873340907660),(1302,14094516411),(1303,118761685926041),(1304,91269532639374),(1305,132504104698001),(1306,8929215041255417430220),(1307,139100771664029),(1310,1139544311555596466),(1312,10268860558),(1314,133603213639846),(1316,440756829941709134368380616792),(1317,38689795628729638756933664),(1318,623997044361353740367232049351),(1319,9334894772295564476554),(1320,14765605051),(1321,1139516821147566234),(1322,14765211787),(1323,508960090381475872),(1324,1089992070465708237),(1325,972895730502123655),(1327,1139544860908757171),(1328,136902151209136),(1329,1139544862318362829),(1330,1080963428250927248),(1331,1089973375546343570),(1332,133056410632327),(1333,76171514204269013838307544),(1334,9298280542513911234761),(1335,16980386008),(1336,1089970077414260850),(1337,14765605011),(1338,139104932921525),(1339,73147908135406415270502539),(1340,134706416558269),(1341,1139516821147631786),(1342,136904768684201),(1343,123709353738286),(1344,106665245892762),(1345,115462546604170),(1347,106115221594269),(1348,16980123829),(1349,436899747228819481),(1350,139104597278893),(1351,4501537032073783025726),(1352,9335079437474217869466),(1353,752135225852944398),(1354,4501487493026295537711),(1355,8265082710607321956496),(1356,9298023808193931870364),(1357,1090003059474301035),(1358,842266600015085719),(1359,873796744135131270),(1360,4353949574183386660902),(1361,8486470663288824971407),(1362,8486470663288824971398),(1363,8486470661086043594886),(1364,133605831139506),(1365,133605831139509),(1366,2914864813214439620625),(1367,4612194960923368357905),(1368,127005942472854),(1369,8855450582408893153424),(1370,7600923328665922953231),(1371,1695879),(1372,427877702755024928),(1373,73148498426724169733521551),(1374,5132048862526765507744630599442567),(1376,10134569046),(1377,73147908225496550296666251),(1378,84671925928022),(1379,3505174140969902538784),(1380,15368937587),(1381,106664977285258),(1382,1089992620221554834),(1383,65289373785565913397985414),(1384,136355683197048),(1385,1139531665762648237),(1386,76473745596118427319787714),(1387,9187505490382569357407),(1388,10537255051),(1390,1139547611231699131),(1391,563014832191422523),(1394,4612122919273658318877),(1395,12550643862),(1396,1121530463204548777),(1397,1135039056150757441),(1398,134156727894231),(1400,8929021365024385925136),(1401,7084333430913241235519),(1402,8412584591307564245127),(1403,564559297937638673671957897362),(1404,57128607958316401283940490),(1406,11745280135),(1407,11745304711),(1408,1253523),(1409,12617998506),(1410,103366643818669),(1411,103366643761291),(1412,9335169527061367193780),(1413,864790096045736000),(1414,1040449723100692614),(1415,864787345521631296),(1416,11745280139),(1417,1080981022584717456),(1418,1099011915244781735),(1419,864793943195304000),(1420,102816283992218),(1421,8486466149785069477952),(1422,1360019),(1423,7084252339176946802713),(1425,96217603424391),(1426,833262149740863630),(1427,14429937839),(1428,1008891537675518010),(1429,75264598406562216347639958),(1430,1040438178899705994),(1431,594269251760900024081905549337),(1432,1187975),(1433,14429675654),(1435,468430992672743503),(1438,1761414),(1439,5111781311527614365127498734944316),(1440,106664104747146),(1441,8929260061855977750674),(1442,968389380350853254),(1443,837754752641056826),(1444,73450730012249808406995078),(1446,118209245298823),(1447,118207299010694),(1448,118209446797447),(1449,12550586507),(1450,7084360467906450227263),(1451,118207299068047),(1452,14429937806),(1453,118210855911559),(1456,14429921343),(1457,127006613635210),(1458,1974499),(1459,1139547611231781052),(1460,3800466176182080364561),(1464,7195099482442733838508),(1465,16242098363),(1466,136902151110825),(1468,614090803336724210853124178064),(1469,8412728724089973784721),(1470,9335115476166841483452),(1471,9187577558973266985127),(1472,1008923428546789520),(1473,1139516821147680944),(1474,1139547610761617589),(1475,72846193360509896266252482),(1476,120960373448861),(1477,1139544860908757149),(1478,1117024664621359272),(1479,139104060448956),(1480,136902151127206),(1481,4243233078744013488178),(1485,599235523086565989850484686992),(1486,4612194984014454849553),(1487,136904768684225),(1488,1117015863091470423),(1489,12953444521),(1490,1117015867252736089),(1491,106663836344454),(1492,7896134288640320413774),(1493,134702523916454),(1494,1117010364996706320),(1495,675620217716523094),(1496,8966153550553823977646),(1497,869298094524981415),(1498,70428415467721786926940354),(1499,8929233021562488823895),(1500,133606099534002),(1501,1139516820946280621),(1502,76473561182720885484126380),(1504,1080990368768385136),(1505,35667554911710304667295782),(1506,1121522216330772632),(1507,508963939007725616),(1508,1026944423119003802),(1509,8412728725739174199490),(1510,4624946526731039330177480918401192),(1511,8412728729038313152706),(1512,626468994619191868047584755868),(1513,1008925627905581208),(1514,10268844167),(1516,846779546028318867),(1517,4464548950739855573017),(1518,806211407535628314),(1519,4353895520541424107599),(1520,4464548966684519170080),(1521,508942495779250208),(1522,131957301805227),(1524,8929061897423448850567),(1526,139101174407344),(1528,75264635309063060177043649),(1529,124806650757288),(1530,1286291),(1531,1026923531391565992),(1532,7895895597313065795670),(1533,9039994569494434594958),(1534,73148498426729669305155752),(1535,16711688368),(1536,9298194954321929101383),(1538,9187577558970179903655),(1539,16308813971),(1542,9187577558970179903638),(1543,614061785242710218238216101920),(1544,8855225365589321138288),(1545,1026919682631073959),(1546,9003105609685990285490),(1547,31133418919791602168225814),(1548,1507475),(1549,11745337483),(1550,1286297),(1551,8412526040113757872262),(1552,869297544769167533),(1553,8929151952371149840465),(1554,8892357587952868016281),(1557,4612194984015327404061),(1558,102816283967627),(1559,14765670539),(1560,842272647530389658),(1561,133603280773290),(1562,133603213639815),(1563,8412557571908487667847),(1564,9335169510015715664027),(1565,9298280515572386455729),(1566,136903225057464),(1567,842270998262898835),(1568,76473708765688919074701489),(1570,127005942497455),(1571,8523422685585539956886),(1573,9298280542510689689769),(1574,38690090776634818378260512),(1576,1139513522210095258),(1579,927840490828922958),(1580,549472143847800858),(1581,481917598943272974),(1582,73148276782031671162241056),(1583,4243237584543737667631),(1584,1121497474366013608),(1585,139104932995265),(1586,1139547611231748280),(1587,990911229328998604),(1588,136905372475561),(1591,12483256435),(1592,1121528813870317752),(1593,1008905284121591904),(1595,139101174341777),(1596,1035926881885814886),(1599,133606300901577),(1600,133605092892873),(1601,8855401009271242760281),(1602,1103505066894467201),(1603,1121520015294005401),(1604,16711983320),(1605,136355549028417),(1606,8302030247994227081244),(1607,138555110088899),(1609,134156727763131),(1610,124806113878154),(1612,7895913608963064643670),(1613,106665245892765),(1614,102816082534545),(1615,74961887282221612415041595),(1617,6825871803763126665264),(1618,833228057832972320),(1620,11745312913),(1621,1117025762320244814),(1622,10537279627),(1623,4722659249834733010976),(1624,576527830432333883),(1626,123709555335313),(1627,8412728726287990104209),(1628,7896075762190894997590),(1630,1121529912375124149),(1632,76473745650164369412497576),(1633,702640713217089569),(1634,8412728728487684751513),(1635,68917073743777711762563266),(1637,136904835883177),(1638,1139547611231649980),(1639,9187564041576979857602),(1640,8412728728487013326993),(1641,136905372737737),(1642,9335174027911947329752),(1643,576525630670880827),(1644,9335016377732847435862),(1645,4612194960923368480800),(1646,8892357587952935248066),(1647,1080977168656080974),(1648,136902151209141),(1649,941321049181347888),(1650,1286294),(1651,810742502202245148),(1652,4722659249833994739744),(1653,86321730297995),(1654,132506252443793),(1655,7896075755594160406614),(1656,1080962878159519856),(1657,9335079445721628868802),(1658,1089998668676251814),(1659,1121529913448792245),(1660,8892294512816187121750),(1661,139104530219189),(1662,58035302313994332433989726),(1664,136904701452441),(1665,1026919682966642856),(1666,810742502201974843),(1667,837768498281513083),(1668,16241868923),(1670,133055269265494),(1673,113262180917326),(1675,1116994970222714923),(1676,136351925100664),(1678,1139544862251032757),(1680,16912957563),(1682,138554572284001),(1683,1080966172666880043),(1689,9297996781647895527547),(1690,138554706968699),(1691,1117010369157455950),(1692,106115422855313),(1694,8855301930079440609313),(1696,9150422813660022513722),(1698,7895891089862395871265),(1700,9298122867041077305433),(1703,1135033564296872055),(1704,8486186877131357364311),(1705,1117010365802012700),(1707,1117024663345487984),(1708,1089975026156241062),(1709,626472924476817994559859818664),(1712,131953878589552),(1713,126456320450662),(1714,8486470663288825249942),(1718,1117019163908300858),(1719,9150593986187239162008),(1720,1859751),(1722,133056342990967),(1723,136355684073591),(1725,1116971880411979792),(1726,9298280542513307066518),(1727,8929151952371149709393),(1729,1135009369000632363),(1730,73148535320199122744590422),(1731,73148498539327906729279638),(1732,130306893521050),(1733,106115422920878),(1734,72544072590572630381633702),(1735,74962330076136975482208318),(1736,1117024656970113136),(1737,1080990362393010288),(1738,1090003066655006832),(1739,1089997567486255182),(1740,1040450275608486038),(1743,13892821131),(1745,131956832059439),(1746,9334921798841802260630),(1750,119310837670039),(1751,8855504605810728960144),(1755,623997044361407791257596919988),(1756,8486353555403184652456),(1757,1035937327380496551),(1761,1035945572509343772),(1762,74960263581430259351732318),(1764,102264782938136),(1765,9297969755651815989363),(1766,626472924218563568183016915128),(1767,126459206115447),(1768,126458199466090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205612b827b01bd 0x164a437c0e90f5d 0x1a762e0869d0fe2 0x1a723f8c0e5021d) (w 0x1eda34ec86f0f22 0x2a410887cd052e 0x1d0a34ec69d1342 0x268405482110f9a)) (q (w 0x16a420f83ad174a 0x205e43288168f6f 0x30b234ec7b70d3a 0x1a7413147b782f6) (w 0x87c0fd42638016 0x145a0fdc0270b8a 0x107c0fd80a9052e 0x9c131863f0e3a))) (q (q (w 0x1f146a041fb8016 0x34c2f24517804e 0x12c409087410f46 0x1c7431f851703f6) (w 0x7ee013800b04c6 0x98e058886f0c29 0x98c3e687f10c29 0x19a432982950c6e)) (q (w 0x7ee005802703f6 0x98e41b830d0e59 0x98c17fc1eb05fd 0x2c5c05880bb0eae) (w 0x199a131c5c70766 0x20d433588790a72 0x3bc527426384c6 0x145e00484b183d2)))) (q (q (q (w 0x179c58b827d1501 0x196c2e382630236 0xee407c80ca84c7 0x32e186876b07d6) (w 0x37a07cc1e9149d 0x1d0206fc81502f2 0x4040058263162e 0x87c2cd426383f6)) (q (w 0x173234ecbe30f52 0x87c0048a4b1586 0x1cb605d82ff17c6 0x1cb408a80590d39) (w 0x98c0fd802b0202 0x184c0f4885a8d3b 0x98c0de800b0d3a 0x184a34ec1fb0056))) (q (q (w 0x2c34e80f101de 0x2e92309c1fb0056 0xb5a34ec41f0176 0x2d4a396c2dd0ed6) (w 0x2e9425785c10d3a 0x184e20f86130766 0x16fc2e5827d1935 0x4043098121024e)) (q (w 0x23ac0ec461384c6 0x1a7641b830d122a 0x1c84004826303f6 0x40430980af05fe) (w 0x1a76004869c8f8b 0xfac402830b0771 0x22946b283ef06da 0x66412b8a370196))))) (q (q (q (q (w 0x53440581610286 0x2f8c10e869d0432 0x24006802b037a 0x184c3e288351aee) (w 0x32e08081fb04c6 0x95c12a81e90261 0x22340ccc88902c3 0xac13181bd0196)) (q (w 0x12aa065c0ed03f6 0x1b3a1dcc11500d6 0xb4402469d9592 0x2a41dc402d845a) (w 0x2bc5fc43b98c26 0x2ebc00881988f8b 0x98c0de83b90f8a 0xeb430981fb0056))) (q (q (w 0x1f1440441998196 0x32c1d6819901e2 0x1d0430940cb8c26 0x39406b85e08333) (w 0x32c090819901d2 0x27ec36f40cb84c6 0x2ec35882ff0dce 0x32c08081fb021e)) (q (w 0x98e29c86de8333 0x4040cc80f90c29 0x3bc30a40f98196 0x3e41dcc0f10333) (w 0xfbc2c340cb8196 0x3e652584270cba 0x1c342c3c53d0ccd 0x1f1633286138c7e)))) (q (q (q (w 0x2f8c10f8dc90e19 0x1fc46b189148fe3 0x2c05d87210f8a 0x1fc606581fb0056) (w 0xeb420f84dd1229 0x1f144c0830d0bba 0x2bc3908087075a 0x7ec00580a10fe2)) (q (w 0x144425a44dd8196 0x19aa288c1bd0ae2 0xeb404386fd140e 0x199431f850101f2) (w 0xc344c040f98cc6 0x12d42eec3431a26 0x11b428081bd122a 0xe9c1ba8d868fe3))) (q (q (w 0xeac1d68087074a 0x1a6a3f8c02b0fe2 0x21c41f5830d0836 0x14ec1a18510900b) (w 0xdd439686d90d36 0x21c1d283a706da 0x193c40283ab075a 0x137407c87f10d8e)) (q (w 0x7ec01581010016 0x166a07cc00d0196 0x4a4093874111ce 0x1cb63c785c689bb) (w 0x13743c7c74111ce 0x184a07cc00b01f2 0x7ec00586650016 0x4f468244dd8196)))))) (q (q (q (q (q (w 0x29430181390276 0x4bc10b4613911a 0x1c4c68442178266 0x22346e48613042e) (w 0x1c345f1821d043e 0xdec6c746138056 0x1f02389c87107d2 0xeb43818087014a)) (q (w 0x107c00587130756 0xeb41618086814b 0xdec1f488710756 0x164c052853b0db2) (w 0x32c00586130c9e 0x2960fd84dd01f2 0x212c309c7410b81 0x3e426e80a5024e))) (q (q (w 0x2a408d85c6814b 0xdc06a81130bce 0x137629e85b481f3 0x21a381c0eb0149) (w 0x1c4e1d583ad074a 0x164c04a808f1145 0x1c0c0fd80a50e1a 0x85c66b86848f83)) (q (w 0xf5c2b280e70c06 0xac5f1821d043e 0x2943e287030f82 0x85e00581fb0196) (w 0x1c0e06a80a90b7d 0x17823e0c0370226 0x49c3e080d901ce 0x2943e282170242)))) (q (q (q (w 0x29606581fb0016 0x7ec386853d0dbd 0x29436b80cb0ca6 0x32e3878912814b) (w 0x7ac33585910ccd 0x166a10bc17b04b2 0x16c53b8219015e 0x8740d981c10362)) (q (w 0x245ed829d053e 0x9640f5825704b6 0x1a7406f814f02f6 0x7ac6bb82170ae2) (w 0x85e005817b04b2 0x101c2ea87f917b5 0xdd437e83e9015e 0x35d428085918d8e))) (q (q (w 0x2c43c85710e3e 0x161c31f45d5842e 0x17762ee842a8b0f 0x2bc38983751a11) (w 0xeb41d980871b92 0x2c10b85d50bba 0x3ac05281fb0202 0x175643485c0842f)) (q (w 0x10dc22180c30135 0x35d40f683790586 0x107c1a480b50ae2 0x85c0fd870d0b26) (w 0x4cc09882588887 0x14f430b45dd911a 0x2fc120470f8c06 0x17543cc8139027a))))) (q (q (q (q (w 0x1c3a164c3930592 0x53c50b45d58bba 0x249c049844b1202 0x14e433547139212) (w 0x1bcc52447c18cce 0x285c0a783ad03d2 0x9ec3898d0d0d3a 0x58412c8c510c12)) (q (w 0x1bce008856503d2 0x1f1630487171a11 0x1f123f8c53b0c89 0x1a72379c46d0de6) (w 0x9ec0a78a170e26 0x240412c8c510c12 0x2d400881e902c2 0x1c4c36c48058f8a))) (q (q (w 0x182436a827b0a72 0x7a40b0825918a2 0x20143798d630022 0x29408084430baa) (w 0x1c342c94443842e 0x19943908a8e8bab 0x2d1400581fb0e1a 0x7ec2ea808f012e)) (q (w 0x17562218217014a 0x137a379c0ed0e1d 0x11b4684821b0506 0x1fe406542838aca) (w 0x3bc141866501ba 0x1bcc04a808f012e 0x2c10b84430baa 0x101c1f440cb83f6)))) (q (q (q (w 0x1d5c093861281bb 0x2c42587af042f 0x16fa141c0cb014a 0x3e406a8121024e) (w 0x15c2221c0090f46 0x17ca2eac50103f6 0x19942c9812117ea 0x32c14184430baa)) (q (w 0x1c3a141c00b014a 0x1ff22eac84b0f5e 0x110c07387570f46 0x32c14188170baa) (w 0x1b5a065c0a50016 0x7ee0fd80cb0e1a 0x9640f582630dcd 0x2a6a131cd6102f6))) (q (q (w 0x96430486df0e26 0x5840f4827704f6 0x98c6b086150022 0x32c052810103f6) (w 0x7ec1dc8d60814b 0x15c2052c0cb014a 0x336c37840cb852a 0x19b4065863a8203)) (q (w 0x2ec37e40cb8016 0x1b4406587211aee 0x305c35140cb814a 0x284054830d174a) (w 0x16a43e686b5106e 0x9640f58009083e 0x29436d857102f6 0x23c46bb41fb8196))))))) (q (q (q (q (q (q (w 0x7ee065817b03f6 0x2e943518065181d 0x2c44d08795022a 0x98e20f85a90422) (w 0x20f40ba814f001d 0x2d4025805d11be 0x98c2b887211aee 0x29436881fb0c32)) (q (w 0x2946e2805d8196 0x98e034858883f7 0x7ee06581fb0e42 0x174141cc9f0cad) (w 0x30c1204443814a 0x86c04d814f0402 0x7b41bc84370586 0x18642218d8f016a))) (q (q (w 0x17432b802703f6 0x176052800b0196 0x346456882ff0ed9 0x30e4fe863a8137) (w 0x1bc437682770e25 0x182437185350a72 0x96c12c81850186 0x15a4347816103d2)) (q (w 0x19b402e809b0c32 0x346405286e90016 0x3c402ec05d014a 0x35dc5ee8aa88137) (w 0x17ec12e86091962 0x384005866d0cae 0x344052809b0506 0x39430c409b80ba)))) (q (q (q (w 0x30e02e80a50136 0x2546588bb91aed 0x17404d8619012e 0x26e05280c30cae) (w 0x29407280e90c31 0x29404d8d1900ba 0x2fd4656861880bb 0x48409485fb0b76)) (q (w 0x2c052866d00ba 0x26e25782c880bb 0x2572052c25f0a1d 0x30e20f826309ee) (w 0x5840208009106d 0x1da2065c88d1606 0x1e0c1cb875705b6 0xfbc5c483eb06d6))) (q (q (w 0x96c43185470bce 0x5820fdc65f0196 0xfbc4164263930e 0x218c2a385e70507) (w 0x22340fd826304b6 0x7ee33586670872 0x15c40fd88330255 0x19946bb86670872)) (q (w 0x19ac271800b0cd6 0x232c332412b8016 0x171c05783a506d6 0xeac1d683b30cbe) (w 0x19ac33784e30256 0x178a095cd770016 0x138c43185470506 0x18d431e86330872))))) (q (q (q (q (w 0x24c20fdc2950c72 0x162404d81fb0072 0x35dc20f800b0b52 0x26e6c78b730256) (w 0x4ae2b8874113d9 0x19740fdc0a1182d 0x20dc53b830d022a 0xa0e32f86650012)) (q (w 0xb0e52781e90ead 0xa0e16188e50505 0xc3408a81fb0c51 0x18ac004883714ee) (w 0x7a457942c3852a 0x24e42d042c9949e 0x2ec2c481e10f8e 0xa5431982c90586))) (q (q (w 0x35dc04d85710506 0xecc095409b8016 0x128c6bb800b0136 0x1c746c7409b80ba) (w 0x25ea04dc00b0136 0x7f452f412b8132 0x174251809a83c3 0x1f2c0fd86448137)) (q (w 0x9c3278603061a 0xa0e58d865c83f7 0x1db404381fb0691 0x21c1d68cfd0016) (w 0xdec1ba87210eda 0x26c00583e907d6 0x199405286dc83f7 0x1db42b88d6d0a02)))) (q (q (q (w 0x2c0fd83ef0136 0x1db4005871d014b 0xe3c2cc42c38136 0xb260f689df09b6) (w 0xfbc16480c30c05 0x24ea061c76d004e 0x9c061837509ee 0xb0c052876d083e)) (q (w 0x293a052c09b03f6 0x1992061c1eb05fe 0x15c438f85010b22 0x26c05280c30e3a) (w 0x26e02e84a30016 0x7a42ee40a584f2 0x14e42ed41fb949e 0xe9405782c38bae))) (q (q (w 0xeac1d683b31a1a 0x2c1f487c110e2 0x14e436a42c98136 0x25bc68642ff8db2) (w 0x7642c4836b0aca 0xeb42c48d0c8693 0xec18682ff0692 0x2941f582c903f6)) (q (w 0xb416142ff8136 0x37c49d83ab0766 0x7ec3c18873106e 0x101c04d888d0d3a) (w 0xbfc1ee80a507fe 0x128c04d8d090592 0x1db4690402d80ba 0x31342c48086814b)))))) (q (q (q (q (q (w 0x137c1f781330076 0x182444683e907da 0x344a0fdc0c30f8a 0x26042b2830d12de) (w 0x358c1b58375010e 0xb26052800b0186 0xb2409d81391a0d 0x7ec1ba8087075a)) (q (w 0x223400580c30f8a 0xb404d80a519f6 0xb602e84a30c12 0xb204dc0271129) (w 0x26c2b840a581da 0x34246bb802d01d6 0x317c335409b814a 0x30e33386650c7e))) (q (q (w 0x33f20fdc0eb0e1d 0x7ec0058721014a 0x137a052c02d014a 0x2920fdc095012e) (w 0x26c30481fb1666 0xb602e84a3005a 0x166a04dc5370d49 0x239c052c129024e)) (q (w 0x43c10b878f0152 0x49c38142179096 0xdc07c81130242 0x36409085e081f3) (w 0x213410b80f90eae 0x1692016c02d0016 0x3e666185e7023e 0x85e14e89e1048d)))) (q (q (q (w 0xb2619c83bd0809 0x17ac322899d0b99 0x8c416f8087083a 0x2cb406c821d0456) (w 0x416480ed094a 0x3332164c0070006 0x2b1c12d87f707f6 0x2a343b942ff8672)) (q (w 0xe3e0018b428693 0xbfa1d9c0b70592 0x19142d584c5023a 0xb7c043841d0bd6) (w 0x2cc406c83b3013e 0xbfe05b8afd156e 0xbfa1d9c88f0671 0x25cc5be42ff81da))) (q (q (w 0xce45c382d7119a 0x10de0018a6687bb 0xf7421b824b0435 0xdb401282e31912) (w 0xe944ab83a707be 0x1c17f80bd077a 0x43a164c2c90672 0x12aa164c2c9016e)) (q (w 0xcc455c42e395fa 0x97408e82e30946 0x21c20e85eb0c8a 0x184405b809f05be) (w 0x21b432242e39662 0xb7c043841d0bd6 0x3641718b2d043a 0x184400380030002))))) (q (q (q (q (w 0x2dc087809f1662 0xbfe559837c85c7 0xb8e05b882305c5 0xb8a198c7f7158d) (w 0x13f2171c0b710ce 0x2aac57683b50f0e 0x1c19c837512ae 0x219a164c2e30592)) (q (w 0x299a1eec2e3017a 0xc0aa806d16b2 0xb8c1ee84ab017a 0xe3a1eec6090592) (w 0x128c30482c9017a 0x2f441182e307ba 0x149410c42c985c6 0xdd421f8469093e))) (q (q (w 0x5644f5840505d2 0xb2617180bd0592 0xbd4186806b0679 0x148c12083d90272) (w 0x2c416483b30406 0x25c43ba809f0152 0x182426c87770672 0x1e645d3879c85c7)) (q (w 0x1ddc16482e30426 0x15ac09942e38162 0x2c43bb82c905c6 0xb8c2b5859e85c7) (w 0x1782171c2c90162 0xfec0098331023a 0x22343c0877101b2 0x4cc0de82bb057a)))) (q (q (q (w 0xce43ff86030c2a 0xcc6075894e85eb 0xb2441a82f51145 0x12a4198809f05be) (w 0xb8e304871705c6 0xb24560841d0c15 0x3ac3d784aa85eb 0xb8c304871705ea)) (q (w 0xe3e0bd825885eb 0x23ba1eec2e30955 0xb8c17a83dd1622 0xb8e16486090e2e) (w 0x1e8409983f90fe9 0xb2419c80bb0f9e 0xdd426f8717100e 0xbd405d8aa485eb))) (q (q (w 0xb8c30483750592 0x1dd41b787a085c7 0x220c50d42f5869a 0x240788836869b) (w 0xf76254870486df 0xfb41f583f706f9 0xe7466344378672 0xce43c083e506da)) (q (w 0xfac07883dc8887 0x24164830d0886 0xf7619c83fb0f0a 0xf92221c3bd1911) (w 0xeac4fa44af8616 0xafc15d83a0898b 0x64443b89048577 0x138e1fd88f7028a)))))))) (q (q (q (q (q (q (q (w 0x10f41fd88f70936 0x1e0417183b30672 0xece19c83fb0f0a 0xf7456283370f91) (w 0xb241c980bb1666 0xece1d9833785c6 0x2614217832d0785 0xcdc21e83b3117e)) (q (w 0xfec3c2878105c6 0xc541e1432d8672 0x3ac477433785a2 0x126a1d9ca73086e) (w 0xfec47b84e3066e 0xfec21882e30672 0xec3e443c38672 0x2a9408a83eb06ee))) (q (q (w 0x2a0a1eec0bb1666 0x23bc29180e70256 0x22fc18a830b0aa6 0xfec1d987850f02) (w 0x28d2287c2c90672 0x143c21789850622 0xcb41ee83b30786 0xb8c164833907f6)) (q (w 0x164c2628606865b 0x21343aa86150c32 0x1e6c171832d0592 0x86c05482408767) (w 0x4e409781330f32 0x20942c9413d827a 0x1d5430a86190c2e 0x29cc197858a8787)))) (q (q (q (w 0xecc217833f0786 0xcb416483390f36 0x159c2b0882e865f 0x3ac18684368767) (w 0xb2442683b30787 0xcbc1f782e3065a 0xce2197c2c9167a 0x109447742ff85fe)) (q (w 0xece19782c9109a 0xecc212c03b086d 0xb2442688ef01d6 0xb2459e832f05c6) (w 0x167c3c08ad6865f 0xece3cd832f0592 0x185c04f8c2b05bd 0xfbc3aa86150bc2))) (q (q (w 0xecc1e1833907fa 0x213419682e30592 0xcc42298bae8767 0xecc1c980bb077a) (w 0xcc619782c90672 0x17ac66f826b11a1 0x15bc35b43b38d4a 0xff41d9841d0bda)) (q (w 0x27c1f482df07de 0xece07587390672 0xeca1e1c9a306d1 0x3ac473861105fe) (w 0xb8c164884d11de 0xbb217fc331065a 0x32241d3836d149a 0xbfc05d83bd154a))))) (q (q (q (q (w 0xce4196832f0662 0x1622171c2e30592 0x128417142ff812a 0xcbe2198338865b) (w 0x21c20e88490c89 0xec01c843711e2 0x239c088861100aa 0xb2442688ef01d6)) (q (w 0xb8c25187330666 0xb8e196809f05be 0x1912196c0eb138d 0x107435286a3133e) (w 0x444774331810e 0x2d45534333801a 0x10de1648b3c8767 0x114e25282e385c6))) (q (q (w 0x3052198c33105bd 0x9540bc82911002 0x129c0f5884311e2 0x10742a444c581da) (w 0xfbc2b38561167e 0x32c12d833907f6 0x6f419880ed098a 0x129c04f873305be)) (q (w 0xfec39c82e30592 0x1cec17e833907fa 0xfe447483f705ae 0xce416484530666) (w 0xf3421a42fd865e 0xfdc16b82fd0663 0x23a419c832f07f2 0xbf616484530666)))) (q (q (q (w 0x213447780eb14a9 0x127c17e432f8592 0xddc43d42fd85c6 0x12be257890e88a7) (w 0xb8a17ec43705f9 0xc6447b450f893e 0xcba2a4c3bd1176 0x1094088432f886e)) (q (w 0xb2442688ef01d6 0x109617184a5086e 0x2aba21bc4211619 0x173435286450246) (w 0x3ac20e86110e82 0x1ce4477808716f6 0x131421b88e90666 0xfdc1fe884d094e))) (q (q (w 0xb2419c832f07f6 0x27c16f850f05fa 0xb8c25282e3084a 0xb26186836e813f) (w 0xeec368868f05ad 0x9ac67442df877a 0xbf602b8c5a85c7 0x27e2197c11d0b35)) (q (w 0x34c4e843338172 0x10761ef810e8673 0x109608c81230b39 0x1762197c32f0b7d) (w 0xcf2262c5b70246 0x3a430a450f87c2 0x1b3434482d68ac3 0x15be07488e68acf)))))) (q (q (q (q (q (w 0x33122c5c06f0229 0x16461ae83571192 0x15c2197c425065d 0x15cc3754425813e) (w 0x6c1d345718af6 0x15d4374401b803e 0x6c17645998ae6 0x166e05d8589074e)) (q (w 0x1a5c32e81290b55 0x168609485b48b3f 0x33822d5c0270e61 0x27c56f427f84fe) (w 0x199c09385d68b77 0x109e04f84268bab 0x28122eec1d50109 0x5cc14545e18e9e))) (q (q (w 0x16862d086bc8be7 0x2942e881230b5d 0x184604f8cb0814b 0x1992309c47914f9) (w 0x10d2379c66d0a02 0x15e4334471386be 0x233c5ba471d8aea 0x15c4378471f8476)) (q (w 0x1cc628086d68ae3 0x17ea399c1c716e9 0x17ee3fc825d0a02 0x1ce632e857f0d45) (w 0x1cee3ee8c8b0cd1 0x1ba22eac5d50d79 0x90c2fd47318e62 0x1da612e8cae8bf7)))) (q (q (q (w 0x296a3b6cdcf0da1 0x16143344773817a 0x1cb433047778b02 0x15ec34f472d814a) (w 0x15f4499478f8d46 0xeec3b2479598e6 0x1e6e1a18d3c8777 0x1f5c378857f0cdd)) (q (w 0x1e8e14a89fc8f43 0x1cf22b8c5990ae1 0x32b42e0459981ae 0x10a604f84288e7b) (w 0x19ba3e2c0d712bd 0x4c238ec71d15d6 0x22dc36247c982f6 0x59444e47d79a4a))) (q (q (w 0x1fd65f98d5a8fbb 0xf64e9803d1865 0x10aa1cbc09f072d 0x27c38d442b813e) (w 0x108e04f84228e37 0xca21ccc09f0731 0x27c1954329813e 0x1ea604f87a88657)) (q (w 0x6d23fec09f15c9 0x27c01541b5813e 0x200604f89988057 0x27ea402c09f17c1) (w 0x27c3104807813e 0x202604f8cd68c43 0x1c3240ac09f1229 0x27c01a470d813e))))) (q (q (q (q (w 0x205e04f892e806b 0x2262411c09f1285 0x27c0054825813e 0x5e04f80168017) (w 0x172016c09f0059 0x27c288405d813e 0x1b9c63186ee813f 0x2322288c5810aee)) (q (w 0x20b6219868b0d9e 0xef44b38a6d1191 0x20be34586cf0d66 0x31a43f4827f14e1) (w 0x1d8623c87608fd3 0x50423c823b1246 0x29e4294423b98c6 0x10cc53882350552))) (q (q (w 0x2ffc26084bf03a2 0xd74679423b8476 0x218230dc87d0c36 0x186c37748379152) (w 0x1a2c11d866b0af2 0xb04510423b8d9e 0x13a424982d70c37 0x135a421c78502b6)) (q (w 0x15e432f484996ca 0x15e4332485b8d6e 0x157c1cb48638dba 0x30042bc828290cb) (w 0x1212432c85b10ca 0x1284432822b1022 0x186c424836b093e 0xf3442183bd0756)))) (q (q (q (w 0x21960f383909093 0x21a636985790cc5 0x21b634985790cb5 0x21b421984c10559) (w 0x158c6c1819a8983 0x1a9402b85bc90e3 0x121243bcab50af2 0x112c1e688430982)) (q (w 0x2e1a260c8490a46 0x13062608c890f02 0x212635285790cb9 0x21e626083c7085d) (w 0x13ac43c84bd0a4d 0x130611d84c1078e 0x131a275c5790dc9 0x59609f8165093a))) (q (q (w 0x21a443cccd31191 0x2ffa444c4c110da 0x3224464814b03a2 0x22243a78cbd0ec2) (w 0x52e11d84c107f6 0x13b429188c1128d 0x216415f861b09be 0x8ac4084761879a)) (q (w 0x52c5b28c690ec2 0x8ec26083fb1112 0x12f44bf890e8297 0x32245c3842f05a2) (w 0x1c4211dc7810942 0x1543c544bd85a6 0x1d86253847e8983 0x1e8a445c3450651))))))) (q (q (q (q (q (q (w 0xdc303488f84b6 0x2256089810f012e 0x6f4295821d0b19 0x22662d586548b1b) (w 0x2ce05c80b30c0d 0x181a44fcad90226 0x1b02450c4c300be 0xff421848a594ae)) (q (w 0x20341fd8966914f 0xd5c50f48b5893e 0x29c424a88b506ba 0x1a2c36787d9044a) (w 0x127c40683bd0c26 0x23841b6899a8fb3 0x29b434586cf06a6 0x127c40683bd0fb2))) (q (q (w 0x1b6428487d9105e 0x129c0154353893e 0x17e2417c7a30fb3 0x2eac29548b587fa) (w 0x62453848b7844a 0x8ac4b681f3055a 0x23161398c3a9187 0x299a465c22b1736)) (q (w 0xbb404b802501da 0x25941c287750b36 0xd4c34586cf09ca 0xef405d83a5074e) (w 0x20341de8435101a 0x157c09186fe812f 0x10c43b28a6a919b 0x18e446685b90e26)))) (q (q (q (w 0x87411885db094e 0x1b3c5cf852f0cd6 0x1952466c0970d16 0x19ac072826b0b1a) (w 0x26dc30386ef0bf2 0x18e402c8765140a 0x44c218810f0e7e 0x1a2c36782971662)) (q (w 0x25c23983530dce 0xa8409185da8b1b 0x15b42af821d0462 0x3240ce48cf8382) (w 0x864558814d0c72 0x16e42b681c1119e 0x19ac39f89b6919f 0x1a2c466858d119e))) (q (q (w 0x163604b83530dce 0x864558815900f1 0x163404b83530a4a 0x1cfe01b8b6280f3) (w 0x2336115810f0226 0x1d9424c88ed19d1 0x54c31c891f14e2 0x157c10c8ab10a52)) (q (w 0x1c6436788bf079a 0xd4c37381c100f2 0x25c466866b0246 0xf442ed85b90d16) (w 0x7040918a030b1a 0x1b9c2b6855f0b72 0x16341e885db06a6 0x1a2c04b88cd0cd6))))) (q (q (q (q (w 0x1bbc08c82e280f3 0x18e443e85f9037a 0x1e414b835913ae 0x22fc2ed88cd0cd6) (w 0x1a2c367858d07a2 0x25c1a986e70abe 0x129c3d1863880f3 0x17e407481190ff6)) (q (w 0x1b9c2af8cad11ce 0x2c4303809706a6 0xb8e05485db016e 0xe40198c310205) (w 0x19542fc80e912f2 0x181c05489c504d6 0x40e12d80b70162 0xb5c3b283190ab1))) (q (q (w 0x1bbc43e8b13187a 0x1e8c10e825b0206 0x157c34586cf0542 0xd4c37381c10ada) (w 0x176c17185b90246 0x15b43ec80790152 0x130c4654103812e 0x8ac0f982ad0e0e)) (q (w 0x2c430381030cd6 0xd4c3678079016e 0x1e604b84a5012e 0x116a04bcb1d0841) (w 0x2c335856d1946 0x40e03c86a90abe 0x704171c49f0dcd 0x157c005866b1aee)))) (q (q (q (w 0x2254233435380f2 0xd4c2dc8b31012e 0x1e435480bb1aee 0x2fd441587fa812f) (w 0x55c58643538842 0x36121acc003163a 0x43c01b835901da 0x2ec2898d770226)) (q (w 0x19ac04b810306a6 0x1e4354855f0016 0x6c4117870a80f3 0x5545a8821914ce) (w 0x6204bc003017a 0x1140d88081041a 0x8941188a7102ee 0x31c200cc6cf012e))) (q (q (w 0x2063548bb70462 0x14ba04bc0bd12c1 0x29c2081c219131a 0x42c0fe83539776) (w 0xac10c8ab1042a 0x1e4360855f006a 0x20321acc22b0ada 0xd43ec4467894e)) (q (w 0x15b403c86c10abe 0x1c6c57845138cd6 0xd4015820714c2 0x1b042b6855f0cd6) (w 0x20341e285db00f2 0x247a1e2c3ab0a26 0x11fc29483c506a6 0xac289880d0782)))))) (q (q (q (q (q (w 0x1e4360855f006a 0x19ac11584ad0ada 0x8640a7835886a7 0x1b042af80350056) (w 0x2ec115856d00f2 0x119c33589b7095a 0x1b042af80350056 0xd66335856d00f2)) (q (w 0x53c40680bb0431 0x8ac1ac83530a26 0x157c33580350056 0xd4e2b680790d82) (w 0xd4c2af800b0cd5 0xd6625186e686a7 0x19ac01a802b06a6 0x1e4360856d0abe))) (q (q (w 0x129c05d880c86a7 0x7c40fe8b7e878b 0xf1410a82190946 0x37a289c009094e) (w 0x144c085858d81e2 0x129c10a84a30d9e 0x144e1e28219029e 0x144c097812b1689)) (q (w 0x1a2c253880d02aa 0xe921e2c3c50432 0x214c34586cf076e 0x119c1e2820b0412) (w 0x13c3fd89508a27 0x7c404a808d0a26 0xd4c03c86c10ada 0x8bc1128a71043a)))) (q (q (q (w 0x13e1e282310bb6 0x23610d80b308cd 0x4bc40684a90765 0x13c046815702aa) (w 0x96c4a8404f8d16 0xa4c03085b8811b 0x1b9c15081b30382 0x9ec5ec84a30c0e)) (q (w 0x15b42af804f02ea 0x8bc1128a71043a 0xf1411885db024e 0x13e1a980790d82) (w 0xc6410684e506c9 0x11400c81b1032a 0x6cc0e085b900b6 0x157c25186e70542))) (q (q (w 0x176c093821d0ada 0xd4c03c86c10462 0x894538804f02ee 0x129c40683c5045e) (w 0x8742b6808d0952 0x1b041e282310bb6 0x206a022c35300f2 0x1e436081270ada)) (q (w 0x12a46bf404f86a6 0x71400c405b80ea 0x1b0419f805b0b72 0x29c4253880d00f2) (w 0x661e2822f044a 0x6c404e81890209 0xe9c1d0820d06da 0x38402481770012))))) (q (q (q (q (w 0xbb41668a4c80b7 0x384021830d00b6 0x10ac21483ab07de 0x1b04093855f0d9e) (w 0x124000835300f2 0x129c406804f0bf2 0x176c02286ef02ee 0x894538821d0462)) (q (w 0x1a400c83c5045e 0x10e0e086e68033 0x16e2024c1e904a1 0x181c03084a30086) (w 0x195412d81750092 0x206c2d5829d0bf2 0x8742b6855f0542 0x49c117822514e2))) (q (q (w 0x1b041e282310bb6 0x114377835300f2 0x15b404640198032 0x8741a980790d82) (w 0x10e1e282310bb6 0x16ac0d982930ca9 0x8742b6855f0542 0xf1411885db024e)) (q (w 0x1bbc1a980790d82 0x660218019008a 0x1bbc00c81751131 0x29c410e855f008a) (w 0x176c093822f044a 0x1e436083c50462 0x129c6bb401986a6 0x2a42ed40198032)))) (q (q (q (w 0x1e436081270087 0x1294350404586a6 0x1b042af842b0686 0x2034022804980f2) (w 0x1e405d86b3176e 0x2ec40682e30152 0x162419d859a808b 0x1e404086b2809f)) (q (w 0x22541d2405b8756 0x11402d8061880a 0x12842cd405b8756 0xe9c1d28d8701da) (w 0x16c4068d7714da 0xeac02280190a7e 0x2d6c06f816080b7 0x125413d855907be))) (q (q (w 0x36ec6c3821b17ee 0x35dc30983a7074a 0x6434586cf101a 0x1bbc03ac49f008a) (w 0x17e202dc3ab00b6 0x35c02740819002 0xe946c388010bf2 0x20346bb8a6d074e)) (q (w 0x1b0403a86ef093e 0x11400c835300f2 0x1ac303404f80b6 0x11400c81ab0eba) (w 0x26fc5524075901a 0x34410b408d8006 0x195412f8abb022a 0xd4c2b2856d0abe))))))))) (q (q (q (q (q (q (q (q (w 0x11440684a1011a 0x87437f40b38032 0x157c5ab8a0f0b72 0x41600c863906a6) (w 0x1b0408287c50101 0x16e02d835300f2 0x2cc02d88951549 0x11400c84a1011a)) (q (w 0x2d4c303405b901a 0x20602280190e0a 0x20402281050f7d 0x148c5fd40b3901a) (w 0x45445883df14c6 0x2040598abb14ce 0x35dc1db80450032 0x2034345804f0d9e))) (q (q (w 0x232027c05b0dde 0x64406804f0942 0x1b9a027c49f008a 0x1a82024c04f0092) (w 0x27c35483431b32 0x15942b6855f0a16 0x18e41a980790d82 0x13c37380450032)) (q (w 0x18202dc0490756 0x18602483ab008a 0x8c45b189af0e81 0x1a2c03086b3176e) (w 0x1bb4024804500f2 0x1d46c3404980b6 0xeac04b83a7074a 0x1244068019008a)))) (q (q (q (w 0xb74652810280b7 0x6431c8353074e 0x35dc02786e7008a 0x18a030c049101a) (w 0xcfc2dc8b330612 0x1b042af842b0f52 0x203402786e700f2 0x19c2c4805b0092)) (q (w 0x20343678061076e 0x16e40248d770d16 0x13c373805b0f52 0x86202dc0790d82) (w 0xe9c29782f7131a 0x1b9c31c8353194a 0x13c024880d1aee 0x10aa00cc019008a))) (q (q (w 0x1a841a180190756 0x157c02786e700b6 0x181a00cc0790d82 0x33ac3a080d317aa) (w 0x4a42ed85f90b72 0x11400c81270242 0x6603c86c106a6 0x4940214045884a)) (q (w 0x181a021ccad0b72 0x2142024c0a70146 0x176c09285b91142 0x10e05880430092) (w 0x176c2dc84c30091 0x10c2fc811b023e 0x13e0ea8a708087 0x16e11c823314e1))))) (q (q (q (q (w 0x2282030c043021d 0x17e408f85b901ce 0x10c030811301b2 0x43c06988a08087) (w 0x13c15640618226 0x3f2027c9cf150e 0x212031c0770546 0x1d61b18ced01f6)) (q (w 0x9c437385bb0ca9 0x29c4377816b00ea 0x18c15588d7050e 0x6408488a10112) (w 0x1092027c04f139e 0x13c42840638af6 0x13e02186c100c2 0x18602182370d81))) (q (q (w 0x195203acb891a69 0x1ccc53840778c22 0x2de203cc76f04fe 0x181a040c2fb0952) (w 0x1a4036831b0672 0x20444f88bb076a 0x13c02186c100f2 0x1a2c03086f9095a)) (q (w 0x3644e840798d9e 0x1b0445d83b50636 0x1a2c03086f90086 0x36402840818d9e) (w 0xf64028c38d139a 0x1be402186c111c6 0x18417d86cf0d16 0x1b82040c081009e)))) (q (q (q (w 0x274406b865518b6 0xf1c488831b0192 0x1be402186c1117e 0x6fc367868b00c2) (w 0x13c2dc80790c72 0x238c02840618102 0x1a2c36787f3090a 0x1b0403086e70fd2)) (q (w 0xab2027c04f0086 0x13a028c1d702ca 0x13e02186c107fa 0x18602183fd0d81) (w 0x10c203ccb9f0015 0x10c360804f00c2 0x1a2c2908b7a809f 0x13c2fc81170b72))) (q (q (w 0x1b3c02186c10bb6 0x2061e3800a80c3 0x1a2c3678b7b00c2 0x45c2dc80430d82) (w 0x1862ed804f0bf2 0x2a0402985dd1081 0x3b426183f90606 0x1b3c69a8d3910b2)) (q (w 0x17e408b85b90d16 0x10cc21a804f0bb6 0x1da044c0430d82 0x6411a82a904da) (w 0x184044800b1186 0x17e408b85b90a7e 0x2a030c04f0bb6 0x1b0434586cf10fa)))))) (q (q (q (q (q (w 0x20421840778086 0x1b3c03b8b7b0812 0x16e402186c10d16 0x176c02785f9022e) (w 0x1bba030c0610dde 0x15ec2ba86ed02de 0x10c360868b0d9e 0x17e408b85b900c2)) (q (w 0x131a030c5db009e 0xab40b680510aa2 0x29c40c7844080a3 0x33b451988d700a2) (w 0x18437381db06c6 0x13c2fc81170b72 0x13e02186c10bb6 0x10c360877d1059))) (q (q (w 0x1a2c3678591009e 0x18602780430d82 0x31a031c0630dd9 0x9e203bc43101ee) (w 0x1b0434586cf108e 0x15ec212804f0086 0x644d0823d0dda 0x230403086e7009e)) (q (w 0x206054804e80c3 0x10d442f807b019d 0x54178407b8862 0x2265388205018a) (w 0x5040b387ed0189 0x1ec1e783c90112 0xaa40408113021e 0x1b04030805b055a)))) (q (q (q (w 0x22d2027c04f0086 0x19ac02186c1023a 0x130c02dc5b9009e 0x1243ea860680c3) (w 0x12602d8bd500c2 0x1b0434586cf19a1 0x289a02dc0490086 0x16e408e85f90636)) (q (w 0x1a2c36782f900b6 0x10c36080490862 0x1b04219804f0cd6 0x17e406c80490086) (w 0x19ac02d85b9023a 0x327431c4049809e 0x16e01382950caa 0x214263804d1071))) (q (q (w 0x104450283030602 0x275c1b18ced0bc2 0x33b440a86e680c3 0x1b0402d80190822) (w 0x17e409185b90086 0x19ac02485db0232 0x15e4212407b809e 0x16c00c807b0dde)) (q (w 0x48c2dc81190bf2 0x13c33580490bb6 0x176c08c88b480b7 0x1b04027866b0092) (w 0x36406e407b8086 0x2dec1c0805b00ea 0x17e465b807b0866 0x176c09181190b72))))) (q (q (q (q (w 0x1b04027866b0092 0x10e34586cf0086 0xc2024c2951029 0x226c33540318606) (w 0x13e01382950caa 0xe0402dc8611a11 0x109203ac4250712 0x1bb42bf801900b6)) (q (w 0xe2c0278381078e 0x161403a405b8712 0x64027805b0d82 0x5a027c3890716) (w 0xfec452405b8e96 0x15f428886ec80eb 0x204c3e681ee80f7 0x228a040c9a10152))) (q (q (w 0x7a461f40899236 0x7a41278382812f 0x5540f4812e813f 0xa42059c219042a) (w 0x138440f40c587fa 0x33e1ec89728193 0x29da07bc03b06dd 0x23c405887570726)) (q (w 0x9c31f80b7162e 0x3f625c842e81f7 0x442081c3810aa6 0x18fc05b8b1701f6) (w 0x13241b740fb804e 0x1d5c41380fa820b 0x18fc05880b7162e 0x29dc09940fb804e)))) (q (q (q (w 0x32c0c2825903d2 0xc1c195410981da 0x596117821482c3 0x18fc07680fb021d) (w 0x132a07dc84f004e 0x1c720b6c55f0aba 0x13242ff416f8942 0x1e84436888902ef)) (q (w 0x63e3a9871d10d2 0x21dc0dd883710e1 0x128c0158ced0b7a 0xf1c44484c90ac6) (w 0x63c1e683130cde 0x1e841de871d10d2 0x188a0c7c16f0ea6 0x232467688770946))) (q (q (w 0x15e4434886d079a 0x1d4c3d0871d031e 0x22240b08176832b 0x21a4436871d1092) (w 0x1e841de8283032a 0x127c0c785790ea6 0xef445f843d0e3a 0x2224264886910da)) (q (w 0x5863a987a10e3a 0x8ea0bbc4eb0ccd 0x584264886914d6 0x1d4c3d0871d1112) (w 0x63c2358b36831f 0x127c43181770872 0x222442d816f1092 0x5be3a987a10e3a))))))) (q (q (q (q (q (q (w 0x23245c38a13085d 0x29b4250849f12b2 0x5840b788890992 0x1c74434886d0f42) (w 0x161463941618ea6 0x160c330416f9616 0x5ba0bbc7770d7e 0x63e0a48143028e)) (q (w 0x65633d85850cb5 0x2e142aa827b02dd 0xb6439d41ab82c2 0x6aa0dfc1610fca) (w 0x161433241c588f2 0x161433341f18d76 0x161436042058d7a 0x157424580c30872))) (q (q (w 0x1d44102817303e2 0x33c42c18b0a8187 0x2a340ff816f1122 0xffc2ab89070a56) (w 0x1dd2106c16109e6 0x5dc1fd842f0f02 0x584644820d0942 0x1b042c2866a841b)) (q (w 0x6fe10681be8467 0x83639d83cd02ed 0x8de499857f1615 0x1e043c287750865) (w 0x1cec0bb83fb078e 0x6fe2508161037e 0x94630c857f0ead 0x9fe117822502dd)))) (q (q (q (w 0x160c331865b05ad 0x10e40b642838ace 0x19742c2869682db 0x90c0614291837e) (w 0x5fc020836e8187 0x13a42a58a348527 0x1f9413f852885b3 0x58424a82d904ff)) (q (w 0xb660bb87e5037e 0x6ae3f28ae90355 0x128c09f82931605 0x2c140b742e382ee) (w 0x13a451a854f05c6 0x6fc0b08b850356 0x9fa171c2d90fca 0x13a45b382ed8312))) (q (q (w 0x131c17187510186 0xb3418083c105b2 0x127c3f281610596 0x158c0bb84a30056) (w 0x2a3425b827e8187 0x5dc0b088730aa6 0x8ca13fc195031e 0x1d4413f84e918be)) (q (w 0x127c0f887e502c2 0x5dc251802b040a 0x225a13fc0c30ac6 0x21cc4e482d981da) (w 0x5dc2518195031e 0x8cc21c883302c2 0x138427984e905ae 0x1f940b0855f0aba))))) (q (q (q (q (w 0x127c0f88195031e 0x9fc0618177040a 0x12fc25d81aa85c7 0x71426341ab82ee) (w 0x319a0e2c1770fca 0x71424982d70712 0x30c13f82e30356 0x6540c781bf02c2)) (q (w 0x1e4c2a940c382ee 0x1f94263851f0602 0x10540bb8195031e 0x6ae0b080c3091e) (w 0x12fc0b082ed0aa9 0x20cc1ea41c582ee 0x13a429182330872 0x123c0d581c509c2))) (q (q (w 0x128c0f882050186 0x5842af855d093e 0x319a061c1770fca 0x5dc0df836106b6) (w 0x63c0ca80c30df2 0xdac27088868357 0x15741f28553040a 0xd9c18c8a970abe)) (q (w 0x6fc5c088430466 0x7163f2816102ee 0x96c62c81730409 0x7c213fc7510aba) (w 0x5dc0d5849f038a 0xbec0c781950df2 0x22fc39c40c38186 0x6ae06181bf0ce6)))) (q (q (q (w 0x15fc36d8681117d 0x942171c0c30cca 0x946003800d0022 0xd5c21681bf121d) (w 0x1e2c17142ed8186 0x19dc0098057093e 0x2384003800d0022 0xac1b1833f0356)) (q (w 0xd5c16f85630946 0x58429f87df0afe 0x6ae06184ad06ba 0xbb2171c78502c1) (w 0x10b417181ab0702 0xfec51a41ab8186 0x50c0a3823685c7 0x10342a142378292))) (q (q (w 0x30c0d5843285db 0x6ae061816107f6 0x2cb2178cb7b0865 0xef425e42fb844a) (w 0x1cec1e38283081a 0x58406181ab041a 0xa0c20689e88607 0x6ac106873b078e)) (q (w 0x30e18181610186 0x6fc32e85830d3d 0x83620884308357 0x5dc0618a6f02c1) (w 0xa0e3898cf282ef 0x33ca181c2bb0ced 0xc4448743078e9e 0x1f941fd83e5085e)))))) (q (q (q (q (q (w 0xc4e06181bf02c2 0x584061830702ed 0x106219cc16105d6 0xdac0b08339057a) (w 0x124c13f85588673 0xfa406881bf121e 0x2184251802b02c2 0x2554187427f8ac6)) (q (w 0x2dc5a1430f87c2 0xfb407380eb0276 0x13d4309816f061e 0x6fc24f84a30a4e) (w 0x21cc23b87db0806 0x30c0ca818f04fe 0xa6c298413b82c2 0xa6e0618161190a))) (q (q (w 0xdac18983390275 0x104541430f82ee 0x3b41f6827b1606 0x5be309816e8677) (w 0xa6c187833b8676 0x9fc4398477037e 0x30c19c8195031e 0x5840bb836b0626)) (q (w 0x9fc439847719aa 0xc4c19c818f032a 0x5dc061816106d6 0x30c0df833a861f) (w 0xa6c09d87e502c2 0x6540c7887308ee 0x5840bb87e504fe 0x9fc439847719aa)))) (q (q (q (w 0x1f940bb80c302c2 0x5b209dc195031e 0x127c29381f109c2 0x30c3ed8233040a) (w 0xfca0b6c1610fca 0xdb4119843908a2 0x11c416b89f303e2 0x8140b6846b08ee)) (q (w 0xc3c0bb855f0926 0x5840ca818f0fca 0x221c102416d8276 0x7c4531823309c2) (w 0x11c450f887313e6 0x1f942af855d08ee 0x8160b08195031e 0x6240f881c5098d))) (q (q (w 0x100c24b8559093e 0xe9a0e2c1610596 0x131c1798a350176 0x1f6c0df85590312) (w 0x71450f82cd0186 0x63c0ca87e502c2 0x8ce2a7852683e3 0xdf42c480bb0111)) (q (w 0x1f6c24f84a3137e 0x20fc0b087e50186 0x7c41ef82330aaa 0x63c0e28a1f059a) (w 0x5843f280c3032a 0x5b4102829b02de 0x30c0bb830f0276 0x7c40b740898fca))))) (q (q (q (q (w 0x4ec102829b0186 0x1f940b68177061e 0x37c3b9813282df 0x22a42a782550c26) (w 0x1f6c25185270f06 0x3b40b7887307fe 0x4ec0b682050112 0xc3c0bb80c302c2)) (q (w 0x2260ca818f0fca 0x58406183fb0475 0xc1a09dc1770112 0x5dc09d823704a2) (w 0x22604481610186 0x4ee00680110025 0xc1a0b6c29302f9 0xa440df86730d32))) (q (q (w 0x58406180890356 0x1092061c4250113 0x24fc36041618a12 0x9c29d842482df) (w 0x5f62ba86a482ef 0x2b4a0c7c5750849 0xd7c464419584f6 0x326a0d5c6ab0cee)) (q (w 0x15cc00b41bf8cee 0x1adc156822b0d6a 0x5e043824503b6 0x1a9c1b1805119d9) (w 0x17b411c85cf0236 0x235c15682710f4e 0x5c0ed8d391466 0x1a9c03085ec80a3)))) (q (q (q (w 0x1aac33b81270232 0x1d0a030c0510cbe 0x7163d98bd50ade 0x1840edc5cf002e) (w 0x33e413a81be80c3 0x76a00bc01700c2 0x197c00b85ed0232 0x130c3a1401780a2)) (q (w 0x2c598822b1832 0x1ac412286b70aea 0x9b41304017802e 0x21ea028c677002e) (w 0x1d0c04280930356 0x43c473805f00a6 0x2dd4471816b0222 0x9c42f6811b0d4e))) (q (q (w 0xab411c85cf0556 0x34e402887a703aa 0x17c03e4061802e 0x3a407280530e86) (w 0x46c35388e300c2 0x8e40b585ed0b9e 0x2dd415582ad04e2 0x34e402887a703aa)) (q (w 0x7142e74017802e 0x5c32f80870232 0x239c5608ae680a3 0x1442f68017010e) (w 0x21c02885ed01ae 0x43464c4017802e 0x35142d6811f0bda 0x1d02028c0170d4e)))))))) (q (q (q (q (q (q (w 0x1ec40288743006e 0x35142d6811f0bda 0x2892028c0170d4e 0x44c00a878d01ea) (w 0x17b402880a7021e 0x4a408f8d450cbe 0x14600b85ad0d4e 0x5406b87ef010d)) (q (w 0x1440538113021e 0x44c00a87ee80a7 0x17b408e865f014e 0x14400b85ad00a6) (w 0x1e9c2bd8cee80a7 0x89c030c6b50016 0x113c15582a903e6 0x45c2f681230cbe))) (q (q (w 0x5c2d680530b9e 0x32e41138a0e80fb 0x17b4560811300fa 0x173c09181170cbe) (w 0x5c2d6800100a6 0x10b458989d080a7 0x1ac005840f0a5e 0x15d456c80370066)) (q (w 0xa1c5fa86b70e86 0x1fbc2e781170bda 0x5c2d686ab0cee 0x1d34358805300a2) (w 0x89c156816902ce 0x1d2c2b8805a8067 0x17b408b85cf005e 0x16b40198cb919b2)))) (q (q (q (w 0x182019c051002e 0xaa40f982270442 0x2732019c0330556 0x1d0c4538c8d0182) (w 0x17b406d87b3021e 0x197c091811d0b9e 0x1440298033010e 0x1d1a00bc0170b5a)) (q (w 0x252a014c029015a 0x8d467b403383fe 0x14e29a818e80a3 0x362202dc9a70f69) (w 0x23243cf40618496 0x15dc411406b85ae 0x1044207857080fb 0x21621986cd0d12))) (q (q (w 0xfec46483cd0ae1 0x10cc21a86cd0d12 0x2b64608088814f 0x29e35f833f014d) (w 0x1a2413183050ac1 0x5ec0cc40c182aa 0x55434482630182 0x9dc13d8cf08183)) (q (w 0x1d62060c14f0182 0x5540a78cf103fe 0x36e0aa83b881af 0x4360e68d950849) (w 0x4342d481090229 0x61404480db11e2 0x55434480d704de 0x98a060c0c102ae))))) (q (q (q (q (w 0x35e06081550d12 0x55406b80950ac1 0x256060817504a6 0x2545fb87bd0331) (w 0x35c060814f0d9a 0x2404608409582aa 0x6240c281b10183 0x7fc3e6809519e2)) (q (w 0x2540608b2481af 0x93408740c18f9a 0x25410c80d70182 0x2c8c30a40c19606) (w 0x86c3e681e9049e 0xe3a04ac0950182 0x2c405b86150772 0x30604a820b012a))) (q (q (w 0x5542b040d78426 0x25404b825901ae 0x1a243d78aca81af 0x92c04a820f0182) (w 0x2c1c0f740d781ae 0x254344809701ae 0x5ec5a040c18182 0x25606080950d12)) (q (w 0x1272060c9230a5d 0xab206bc1910aa2 0x36e11581f31876 0xad415c84890d05) (w 0x43628280188213 0x30a0b3c30108fd 0x52c37640c38032 0x52e2ba85730dce)))) (q (q (q (w 0x2407787831505 0x666093841a82d7 0x6ae0de855d11f5 0x13ea0d8c3ab0835) (w 0x30423f82cd0602 0x28b20dfc1e303d6 0x7a409982bd057e 0x73640186ba838b)) (q (w 0x620edc1bd1155 0x81621281f18a0e 0x712119cad50ebd 0xa5407d41c5816e) (w 0x8de0448425046b 0x18e211ccc830d7d 0x126373866b0092 0x2ec0748a770221))) (q (q (w 0x7160e281e903d6 0x1afa11dc0f114a5 0x7920fac72503ea 0x3020f2c00101e2) (w 0x42a060c22f08f2 0x8bc0608219188e 0x7140f181eb128e 0x42e1ca83288183)) (q (w 0x91632785370db9 0x93e0ae87dd1299 0x285a0e6c1cd0999 0xab2128c15f107a) (w 0x9c4ba41cb8396 0x9c626482c884a7 0x43c05888930221 0x180a129c62904a6)))))) (q (q (q (q (w 0x283c01b81f30496 0x44c11583e3004e 0x158c005822b042a 0x299422f877084eb) (w 0x9240c580331016 0x35401f875b0282 0x190c32286030466 0x2ca40f982ad118a)) (q (w 0x9c1f18275016e 0x2c115850b10d6 0x1e74301403f8ac6 0x9cc06d42758c8a) (w 0x2c413a80db83e6 0x158c0058027016e 0xd401f810f007e 0xfe12982350ac6))) (q (q (w 0xfa13ac8bf0a5d 0x1efc322427f8952 0x182a143c27f004e 0x1914143806d0f22) (w 0xa1e01f802704fe 0x65c14387c70f7d 0x9c13f8645007e 0x9c4378644850f)) (q (w 0xa1c05b80b10c16 0xbba01fc27f007e 0x53c5fb427f873e 0xa1e10c82151842) (w 0x1a9434a8509031d 0x12a434f869b154a 0x20fc1c88bbb1a42 0x2ac40a7815503fa)))) (q (q (w 0xfc10c8215181a 0xa46005822b0a16 0x2c11581c30559 0xa6e01f84248527) (w 0x13d42768d21021a 0x53c602869b18ae 0xa4c005822b02ae 0x14a418087608527)) (q (w 0x71c57b88b703fa 0x244339822b1022 0xa4c156800b1722 0x12a4148800b0456) (w 0xa4628486a6838f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026919682631073927),(5,16644579456),(7,1026919682631073939),(9,657604719695413264),(11,14362001441),(12,16241320050),(13,118761685377159),(19,516155),(20,92919001415815),(21,11677450286),(22,9150620962150102802529),(23,132506252222617),(24,977373488317800582),(25,136904768463029),(26,106111462809647),(30,133603280773259),(31,639039),(33,16241279009),(34,1089941486756053054),(35,873801144060690566),(36,73148867388627239809499250),(37,118210050850963),(39,76473487292155195501846575),(40,1121529913448865973),(41,563014832191529022),(45,626472924476817982466171535513),(46,9150666050923337351265),(48,8744747595568975929523),(49,74962329589742717631340606),(53,68917073730261414785384642),(58,626470808044463457229750263840),(59,68010047157495888950247560),(60,127557845917824),(61,1089977221353717857),(62,563003285641101341),(64,873801143792377919),(65,9150512881256066572303),(66,8855450579656489574512),(67,117660630597718),(68,1572993),(69,1089977225179422889),(70,8486470661087654232211),(74,131953946124400),(75,102815746941075),(77,1135020364050055227),(79,73147908220992952347222154),(82,1008889889078911009),(83,1080934836585889873),(85,9298240000218438680622),(86,12349448321),(89,7158178974896439345290),(96,9298280534813705658540),(97,1089976671128141886),(98,76170628665955890754912428),(100,9039481123396276125721),(101,8929188005362323898502),(103,614089896642359503180113969304),(107,15906611389),(109,16711688379),(110,139102315061402),(111,9335079424827686338699),(113,1026923530787553437),(123,1089988770118361227),(124,864776900026572833),(125,12885426239),(126,1085497817425477848),(128,623996737628375285744263356448),(129,76473561187224485581463763),(130,963881383482187891),(131,1013427026764472460),(132,8188166211),(133,4390725957743834423310),(134,16241320039),(149,14161477779),(150,2914864813214439653393),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(155,15089887040847405711394),(156,873791246241448070),(157,107212048482320),(158,9150458864450562769030),(165,1089994813539852402),(173,1139547611231781084),(176,576527829425643582),(178,136901144420502),(179,1080992019110371496),(181,113262248444051),(182,1089988769246183595),(183,133055940354144),(187,70376663965755),(190,1135020364452995150),(191,95669055742090),(192,102266125508746),(193,1761343),(197,9187564022333110132913),(199,563017031550378046),(201,9187505493132220842129),(202,1139531665762640045),(204,4169401058206027358233),(207,869297544567840935),(208,869295894897729693),(209,873799494524952722),(211,626472924513734003457416249532),(213,37178638385738198343491631),(215,1080969473349263407),(216,977343248056573984),(218,70376462540859),(220,4169428079254035374094),(223,623997044287575755326850752680),(226,12550824087),(227,8855306452374993764430),(228,1597526),(229,106115221545105),(230,569520122418710388207933718578),(233,8892357563211104788625),(236,133054732394574),(237,4612194984014522097711),(240,139102986346675),(242,8117499740371754827915),(247,873799494524878986),(248,16241320023),(249,16711688380),(250,1080987069696835665),(253,133605830647955),(258,1089941486755831870),(262,139103322177693),(264,102816686661779),(267,3042678390072443475174400144441370),(276,1089994267609227360),(281,9335174022963675128002),(282,12885418031),(283,105561304514607),(284,8855446079355061403737),(285,1139516821147566219),(290,1135033562417815654),(291,549472143847866394),(292,12685058214),(295,5132066196407472253557909057052841),(296,68915671633577930871070874),(297,95662746624046),(304,13020659899),(305,7158183480145334190214),(306,1089998116370202793),(312,963884132261257331),(314,75264192587205291147804856),(316,16913416315),(319,1035947224662728838),(321,9335079445721628819601),(323,8412584595156324704406),(325,355820107844632593),(328,1008923972261961824),(331,11745280145),(333,70376932425806),(338,1286279),(343,8486371572000918749358),(344,80273610948675),(349,14497276099),(353,133051108515864),(356,1089988771460898955),(364,102816284000394),(367,8302012232500166361208),(369,76473487328184548854448332),(371,968391031765778567),(373,16980418785),(374,9335169527061703041229),(376,8412728728488221622417),(378,601707776166416069465973735574),(380,8412728726838417309849),(381,9187518986886055084170),(382,3947959048583220944913),(383,118209513676942),(385,14497112150),(386,103366643761299),(400,1080966173405634672),(402,508960089509019718),(403,13892796561),(404,43985767284750),(405,43435675926542),(406,14765629579),(407,702645114417717281),(408,136904298856649),(409,14429593735),(410,1116994970424639603),(411,1090001416717254861),(419,9150548933144977825881),(420,76473561092630749182853276),(421,9335133471322622247056),(422,626470808745917169124538679442),(423,1139544862250991793),(428,133052651946096),(432,8892357580805304238225),(439,1089988771125354635),(447,1121529913046376658),(449,8929188015255713890442),(451,116009685147786),(456,6789212565475876470904),(459,531473140380483654),(460,531473140380483606),(461,35667112144808293027143702),(473,1035946125620830342),(475,9187505488733838868674),(477,76472970819354333613318338),(481,623997044361407779714067169424),(490,1035929081311797422),(491,10134568984),(493,74961665925842512922214550),(494,1035948875004362886),(504,123314123386407213708361757),(506,133605428486346),(512,1026931779137937547),(514,127008090284167),(517,9298167937122211668057),(519,9187505493131415535773),(521,626472924476817976968210743453),(523,4612194984014454841361),(525,508960090113040416),(526,14832787606),(528,14429601937),(529,576514084792107088),(530,70376932425790),(531,576514084792107040),(533,576514084523606048),(539,1040449723100708998),(541,139103321989293),(543,1982691),(545,136904567431383),(551,12953493661),(553,120960708993171),(557,1761464),(560,67707446605564675520987184),(567,109962371203209),(574,5132066197314019215469570044534936),(576,103366643605651),(577,1117024664621293736),(578,8892357587952868163778),(589,131957301805228),(599,120960373604491),(600,1139513521740079242),(601,4169450602749730758703),(608,644071377401937999),(609,1187979),(610,8855121781696299016225),(622,79173092073488),(625,9335169527060629233837),(626,118211527385238),(627,11342651527),(631,9335147007962980720844),(635,9150593984536695742522),(636,1117027414004367540),(638,1135043461982617780),(646,9298244486775166017692),(647,8154397743114857177230),(651,139100771696787),(652,123153557487675),(653,4464643554371925901368),(658,131957033476281),(673,9335169527061703000269),(676,5132048861619960485089967471206594),(678,1094481374428242058),(693,1695883),(696,138555110064257),(707,105565599522880),(708,14429667470),(709,113809789468807),(710,1139536062601035915),(711,9298276039463033012434),(713,1035908187906162790),(714,14429692051),(715,136905574113449),(716,118210050629785),(719,8265069192107898028065),(720,1008885488482263073),(724,118210050777151),(728,810742502202146832),(733,68727396507707),(736,684627416971264024),(737,123157785567328),(746,1008911879848673313),(761,3947959051882494025745),(765,74961887021007882399752251),(769,837749804301860922),(770,4612194984016132825105),(771,1089951383434608754),(772,1884387),(774,4464621008332886638617),(775,1008886590141939808),(776,70376932425787),(777,136905372663977),(778,1080944184179867760),(779,80273610948714),(780,1116972981198831736),(781,16376553667),(782,1859759),(783,1135006073687965820),(784,12483674158),(791,16980386000),(846,16242221179),(852,136355683942519),(889,1117019164310954048),(890,8264925050529462878257),(891,864786795631353905),(893,544997684231815238),(894,1094500068206264470),(895,4722659247634904252433),(896,3800421136337515962385),(897,698140964698685464),(898,73148498426724169733521542),(899,8523422688884410425519),(900,508963937799643153),(902,576527830633734206),(903,837749804301860987),(904,73148424815413553627054292),(905,123709555286161),(906,139104395993295),(907,16309305491),(911,136903694753961),(912,136354878636151),(913,1117019159009247337),(915,102266258858047),(916,8965991420966902775942),(917,4169256928722152669222),(918,1008911879848984609),(919,1139544858761191562),(920,1117024664419229808),(922,1026944424864137370),(923,1139547611231568050),(926,5792962266562240233496),(927,1040438178899779727),(928,1261721),(929,963850593868234838),(930,869297544769151130),(932,4722659249834732945440),(933,136904298733721),(934,16174817449),(938,1134987379708313724),(939,864771402066083904),(941,9298028310144627409052),(943,9335079445721628926146),(945,9335079445721024839833),(946,9335079445721964413122),(947,139102986444973),(948,4722659249284775673885),(949,139102114128026),(950,136354878759031),(953,118761685852295),(954,8412728724089973891266),(956,136355885244595),(957,64080595611984007657504902),(958,132506252288153),(959,12953551029),(960,1802435),(962,16980418780),(963,9335065930524431892674),(964,1135043459901522039),(965,463918595744325646),(967,1117024662808698958),(968,1532051),(970,9150593965844059193473),(971,1117015867252465760),(972,873799492578656390),(973,72542633411202530060918817),(977,4722875425365692899360),(978,9150454359204419666040),(979,963869287847886934),(981,16980418748),(982,1117010367815278650),(983,11745312907),(985,12550611091),(986,1139547611231617208),(987,102816284008587),(988,133606032556210),(989,16309330098),(991,12550586510),(992,133053792870464),(993,864771402401169472),(996,7158178969948368552070),(997,96217603424395),(998,102816082477195),(999,14430003350),(1000,1117025761380720704),(1001,1139547611231699122),(1003,138554573062273),(1005,1139547611231748312),(1008,138555109933185),(1009,136355549806721),(1011,1026944424864284875),(1013,139104395731117),(1016,927843786075037774),(1017,8892357587952868188354),(1018,76473745663674068514472104),(1019,1134992872366907451),(1020,8486340029205837258813),(1022,563003285104230429),(1023,783706608773414958),(1024,563003285641371677),(1026,544988887132012576),(1027,576523981403381822),(1028,70376663900219),(1029,1035923583082487942),(1030,133056343752823),(1031,1121502422705234089),(1032,16711983288),(1033,102816686481555),(1035,436892599530430478),(1036,10537320590),(1038,15101296841),(1040,12617998514),(1042,869298643609649198),(1043,11476877451),(1044,103366643630227),(1047,69820188958170200666505248),(1048,8412683687543608770754),(1050,8966153550553152667782),(1053,76473561164692741804105885),(1054,102816753819802),(1055,134704335896755),(1057,76473745663681218024734920),(1058,12550815914),(1059,76473708765682324488077465),(1061,1261715),(1062,147),(1064,1286286),(1065,1089987120783999126),(1066,4464621029226963279897),(1067,123155705282656),(1070,1080969475363045439),(1072,14765670587),(1074,8965946380572113043576),(1075,13892763783),(1077,15369437304),(1081,1139536064882999490),(1082,9335079437474352136386),(1084,9187564041576979865794),(1087,76473708765686722736128212),(1088,128107534688406),(1089,1103514963975757970),(1090,132504104698025),(1093,436892599261995022),(1094,1597594),(1095,6973445782741283364896),(1099,842270998531358858),(1102,76473745663680668939780273),(1105,1035925782508257414),(1108,8929188018558074314926),(1110,7084252354570109820987),(1111,126455515340934),(1113,8412710711340798935190),(1115,136903694655654),(1116,9039931536143424225474),(1117,8412728726839155589314),(1118,968389382498336903),(1119,9187505493132019597506),(1123,1116998273120706712),(1124,1026944424931295426),(1129,9039481123398356762680),(1130,601702334265841999153923293240),(1132,133605092409483),(1133,62871522186868501603516555),(1134,1013430876934627531),(1137,1117016417008984216),(1138,1761434),(1144,133603213525146),(1146,133605160050838),(1148,75264635291046463315312792),(1151,4722659249284238778385),(1152,102815478497427),(1153,4538335941879778246681),(1154,139104597319868),(1155,136905573990569),(1156,133605831098555),(1157,123709823754385),(1159,120960373604556),(1160,75264044999737504878420162),(1163,563012083009732682),(1170,13892763793),(1171,134156727894203),(1172,508966138500882511),(1173,84672462856331),(1177,1116991675178483832),(1179,75264635254961033997729862),(1182,1035925232752582790),(1184,36573806464478319221088278),(1186,92919873872022),(1187,1026919683100868776),(1190,1089973376754548902),(1191,113809789468811),(1194,13624361099),(1195,133605160050823),(1196,69521204589670402503540930),(1197,1253518),(1201,76473745663674070997852354),(1204,1035929081311772840),(1206,12953395345),(1212,12550643854),(1214,136905506963637),(1220,481918149437308975),(1222,1080992019110232231),(1223,623997044361407791257462669479),(1225,38688024583653881836445721),(1226,38690090632502035968401433),(1232,12416393279),(1234,1139544312227045589),(1235,9187505488733100589209),(1238,1040450275608510671),(1240,1228939),(1242,4464404833902377828377),(1243,136905573990593),(1244,38690090632502035968426009),(1245,1139540462862344379),(1248,62871522186870151340761227),(1250,562985691509030944),(1252,120960037904523),(1253,4722803379867624931353),(1256,8117522241875204046988),(1257,133603280773274),(1259,123708816728209),(1260,98967590600810),(1261,810743601982406702),(1262,12349489299),(1263,16308961427),(1267,1121529912979284173),(1269,127008023134343),(1270,864786796167815192),(1271,95667646185518),(1272,139102516641946),(1282,8412728729037172129949),(1285,1163399),(1286,8855306451275415355536),(1287,12349202567),(1288,132504104689837),(1291,1026919682631098536),(1292,1121523315238314134),(1293,1139544862251253964),(1294,626472924366137526820678467778),(1297,9335169527061367455956),(1302,14094516411),(1303,118761685926041),(1304,91269532639374),(1306,8929215041255417430220),(1310,1139544311555596466),(1312,10268860558),(1314,133603213639846),(1320,14765605051),(1321,1139516821147566234),(1324,1089992070465708237),(1328,136902151209136),(1330,1080963428250927248),(1331,1089973375546343570),(1332,133056410632327),(1335,16980386008),(1336,1089970077414260850),(1337,14765605011),(1338,139104932921525),(1340,134706416558269),(1341,1139516821147631786),(1342,136904768684201),(1343,123709353738286),(1345,115462546604170),(1348,16980123829),(1349,436899747228819481),(1350,139104597278893),(1352,9335079437474217869466),(1353,752135225852944398),(1354,4501487493026295537711),(1356,9298023808193931870364),(1358,842266600015085719),(1359,873796744135131270),(1360,4353949574183386660902),(1361,8486470663288824971407),(1362,8486470663288824971398),(1364,133605831139506),(1365,133605831139509),(1366,2914864813214439620625),(1367,4612194960923368357905),(1368,127005942472854),(1371,1695879),(1373,73148498426724169733521551),(1374,5132048862526765507744630599442567),(1376,10134569046),(1381,106664977285258),(1382,1089992620221554834),(1383,65289373785565913397985414),(1384,136355683197048),(1388,10537255051),(1390,1139547611231699131),(1398,134156727894231),(1401,7084333430913241235519),(1402,8412584591307564245127),(1404,57128607958316401283940490),(1406,11745280135),(1407,11745304711),(1408,1253523),(1409,12617998506),(1412,9335169527061367193780),(1413,864790096045736000),(1415,864787345521631296),(1417,1080981022584717456),(1418,1099011915244781735),(1420,102816283992218),(1422,1360019),(1423,7084252339176946802713),(1426,833262149740863630),(1427,14429937839),(1428,1008891537675518010),(1429,75264598406562216347639958),(1430,1040438178899705994),(1431,594269251760900024081905549337),(1432,1187975),(1433,14429675654),(1438,1761414),(1440,106664104747146),(1443,837754752641056826),(1444,73450730012249808406995078),(1446,118209245298823),(1447,118207299010694),(1448,118209446797447),(1450,7084360467906450227263),(1451,118207299068047),(1456,14429921343),(1457,127006613635210),(1458,1974499),(1459,1139547611231781052),(1460,3800466176182080364561),(1464,7195099482442733838508),(1469,8412728724089973784721),(1471,9187577558973266985127),(1473,1139516821147680944),(1475,72846193360509896266252482),(1477,1139544860908757149),(1478,1117024664621359272),(1479,139104060448956),(1480,136902151127206),(1481,4243233078744013488178),(1486,4612194984014454849553),(1488,1117015863091470423),(1489,12953444521),(1490,1117015867252736089),(1491,106663836344454),(1492,7896134288640320413774),(1494,1117010364996706320),(1495,675620217716523094),(1496,8966153550553823977646),(1497,869298094524981415),(1498,70428415467721786926940354),(1499,8929233021562488823895),(1500,133606099534002),(1501,1139516820946280621),(1502,76473561182720885484126380),(1504,1080990368768385136),(1505,35667554911710304667295782),(1506,1121522216330772632),(1507,508963939007725616),(1508,1026944423119003802),(1509,8412728725739174199490),(1510,4624946526731039330177480918401192),(1511,8412728729038313152706),(1512,626468994619191868047584755868),(1513,1008925627905581208),(1514,10268844167),(1517,4464548950739855573017),(1519,4353895520541424107599),(1521,508942495779250208),(1522,131957301805227),(1524,8929061897423448850567),(1526,139101174407344),(1528,75264635309063060177043649),(1529,124806650757288),(1530,1286291),(1531,1026923531391565992),(1534,73148498426729669305155752),(1535,16711688368),(1538,9187577558970179903655),(1539,16308813971),(1542,9187577558970179903638),(1545,1026919682631073959),(1548,1507475),(1549,11745337483),(1550,1286297),(1551,8412526040113757872262),(1552,869297544769167533),(1553,8929151952371149840465),(1554,8892357587952868016281),(1557,4612194984015327404061),(1559,14765670539),(1561,133603280773290),(1562,133603213639815),(1563,8412557571908487667847),(1564,9335169510015715664027),(1568,76473708765688919074701489),(1570,127005942497455),(1571,8523422685585539956886),(1573,9298280542510689689769),(1576,1139513522210095258),(1579,927840490828922958),(1581,481917598943272974),(1582,73148276782031671162241056),(1584,1121497474366013608),(1585,139104932995265),(1586,1139547611231748280),(1587,990911229328998604),(1591,12483256435),(1592,1121528813870317752),(1593,1008905284121591904),(1595,139101174341777),(1596,1035926881885814886),(1599,133606300901577),(1600,133605092892873),(1603,1121520015294005401),(1604,16711983320),(1607,138555110088899),(1609,134156727763131),(1610,124806113878154),(1618,833228057832972320),(1620,11745312913),(1621,1117025762320244814),(1622,10537279627),(1626,123709555335313),(1630,1121529912375124149),(1632,76473745650164369412497576),(1637,136904835883177),(1638,1139547611231649980),(1639,9187564041576979857602),(1645,4612194960923368480800),(1646,8892357587952935248066),(1649,941321049181347888),(1650,1286294),(1651,810742502202245148),(1652,4722659249833994739744),(1656,1080962878159519856),(1658,1089998668676251814),(1661,139104530219189),(1664,136904701452441),(1665,1026919682966642856),(1667,837768498281513083),(1668,16241868923),(1670,133055269265494),(1673,113262180917326),(1675,1116994970222714923),(1676,136351925100664),(1678,1139544862251032757),(1680,16912957563),(1683,1080966172666880043),(1689,9297996781647895527547),(1690,138554706968699),(1691,1117010369157455950),(1700,9298122867041077305433),(1703,1135033564296872055),(1704,8486186877131357364311),(1705,1117010365802012700),(1707,1117024663345487984),(1708,1089975026156241062),(1712,131953878589552),(1713,126456320450662),(1714,8486470663288825249942),(1718,1117019163908300858),(1719,9150593986187239162008),(1720,1859751),(1723,136355684073591),(1725,1116971880411979792),(1726,9298280542513307066518),(1733,106115422920878),(1734,72544072590572630381633702),(1736,1117024656970113136),(1737,1080990362393010288),(1739,1089997567486255182),(1740,1040450275608486038),(1743,13892821131),(1745,131956832059439),(1746,9334921798841802260630),(1750,119310837670039),(1751,8855504605810728960144),(1755,623997044361407791257596919988),(1756,8486353555403184652456),(1757,1035937327380496551),(1761,1035945572509343772),(1764,102264782938136),(1765,9297969755651815989363),(1766,626472924218563568183016915128),(1768,126458199466090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac252893d0559 0x307a149c0210016 0xbbe4b682ad0312 0x73c0f988651ab1) (w 0x8ac28582ad03aa 0x262435e41d59722 0x2a179c64904b6 0xd4179430783aa)) (q (w 0xbce0058b9103be 0x244434484910d09 0x151c2a283ef0866 0x1adc2848808861f) (w 0xc3c32c86e50dba 0x348425282f3077a 0x5a42948c6509c2 0x283438f825b1ab2))) (q (q (w 0xa4c18381f3055a 0xac005822b1022 0xbce0c483908527 0x7e428582ad02ba) (w 0x8ac10a821903e6 0xe42149c2930016 0xc1e4b68c771512 0xc3e156815d1419)) (q (w 0xab44b681f905e5 0xbce115850b03e6 0xc6c12380d101fd 0xa3c5028537081e) (w 0xf3445f809d0d4a 0x1c7c0f68c65078e 0x96c6ac818902d2 0x20440f98a0d061e)))) (q (q (q (w 0x1d2c32286730456 0xac01a82930d2e 0x77c005803f038e 0x71c0058bff14ca) (w 0x2741878b90813b 0x2760e3800b0456 0x81c5f883f91215 0xab44b6818918ae)) (q (w 0x19cc34b809d03e6 0x71c01580350526 0xfc005822b1022 0x2a2417781f2813b) (w 0x1a7c2ba86a501ff 0xf520e3c22b1022 0x8ac0e582ad094a 0x8ac40880fe8397))) (q (q (w 0x840e581c681ff 0x2741158b91042a 0x33c42bd8932838f 0x25b45448c770397) (w 0x73c53042478ae2 0xbcc0e341cf850a 0xc3a0e3c09d048e 0xa3e11381c7029e)) (q (w 0x253463281690559 0xa3e1138141051e 0x1a7a149c1df1311 0x1dd4042417d82fa) (w 0x1dd420740858d12 0x5f404285750d26 0x1f5c38f875b078e 0x50c0a0809d051e))))) (q (q (q (q (w 0x1dd43174085844e 0xe2450d8570851f 0x1d7c14782d10716 0x50c2b887e30d1e) (w 0x26944a642ef8af6 0x238c187849b051e 0x1a24254876308b6 0x1e3c3f1857105de)) (q (w 0x4fc0a18227010a 0x2160e3809d0282 0x1f8c544843b19e1 0x10ec499428f8ae2) (w 0x1f8c544828f0af6 0xa3e042809d0ae2 0x2832177c4a91419 0xa3c1158085038e))) (q (q (w 0x315c27a8d1c85e7 0x2532189c22b1776 0xc4a19cc005183e 0xa3c04282f30952) (w 0x2e44180898c85e7 0x1460f38cbd00a2 0x8ac17982ef02f9 0x2740e38085051e)) (q (w 0x88412482a8810b 0x5f62b9861e813b 0x128404241c79266 0x52e0a586ee8493) (w 0x1e52147c7e10015 0x318c3a687eb1512 0x1fac5448c5685df 0xbce12480850e9a)))) (q (q (q (w 0xcee00585730d45 0xab40c581d118ad 0xcec115874d03e6 0x92404282f30d4a) (w 0x2c4078312810b 0x25425486970b02 0x732124c08504e6 0x1b040ef84e10a72)) (q (w 0x1aec35e834f021a 0x1a5c2528bb107aa 0x2c01a822b14c2 0x924015808504e6) (w 0x3734287410d807e 0x6343a28a0f1376 0x36940ae8dbb1016 0x12941ea81c50432))) (q (q (w 0x1eac33d8697039b 0x2141398a610456 0x1a7c34481cc85e7 0x8ac53082f30b02) (w 0x1eac124810d0fc6 0x6fa086c08504e6 0x29841578bb11896 0xe7414841cd8456)) (q (w 0x263c03c8909031e 0x3040b2821302c6 0x18240e6826f18e6 0x20442528d8b0d76) (w 0x14d435f828f0456 0xac01a86c50d7a 0xac01a86970fae 0x21408687d7007e)))))) (q (q (q (q (q (w 0x5540cf8c1e80f3 0x3040c7c213029e 0x8ac40880791842 0x1e6042810d051e) (w 0x308414381c5031d 0x1e3a060c22b1022 0x214060800b0952 0x4360c38b8e8183)) (q (w 0xfec27188dd07c9 0x29ec6198a531872 0x89c0e58273021a 0x2c2b882470696) (w 0x2e0c5d88c40821b 0xd2c3c7810d094a 0x15c413980c1048e 0x1e604280790016))) (q (q (w 0x862060c45f1319 0x8ac5c8810d838a 0x21406d8078830f 0x63e06d808480f3) (w 0x1dfc136817d0f49 0x1c5462b417d838e 0x28440be8a8905de 0x1e4042800b0e9a)) (q (w 0x2d41d44079831e 0x219a042c2e506f2 0x42d2812507ae 0x5f61d6842a824b) (w 0x63e04b81850901 0x9440cfcbf30f71 0x57c0f588f1030a 0xafc48441cd83fe)))) (q (q (q (w 0x1204098c131026a 0x325448442499866 0x2404b8093031e 0x86c0e689d2812f) (w 0x20d20c7c1eb042a 0x63c0fd861d08c6 0x7ac00180970436 0x736076818e812f)) (q (w 0x9b6098882711e1 0x1834351428791e2 0x2dc07682868523 0x1efa04bc1cd012e) (w 0x175a143c1c500de 0x2eba157c1190e82 0x22043b98a7d01be 0xb961c982d7076e))) (q (q (w 0x100c1f583150ab1 0x7a40e282e485e7 0x2b44016816e85cb 0x24145f28001093e) (w 0x157427c8b090e5e 0x27c412a81e304ae 0x5be4e9827905e6 0x32c0008287013d)) (q (w 0x27c4179816f05ca 0x95413c869d111a 0x296204fc25713a6 0xe1443040cb8806) (w 0xe4c13c80cb1436 0xe1451a40cb9a12 0xe0a0b7c543121e 0x22ec5c3425781da))))) (q (q (q (q (w 0x1b041fd82ed050f 0xdb41458487102e 0x1545ab8aa30b72 0xb9634580bb0b12) (w 0x5bc2a9804f01f9 0xc2c36083fb05c6 0xe0c000836f005a 0x1a742ae86ed05ca)) (q (w 0x127c2b4802b0dc2 0x128c250816b03b2 0x3b404f82730f82 0xf7207ecd0904f2) (w 0x21844548589141e 0x8bc027852914f2 0x29c407e84790c26 0x9cc13b827b0f82))) (q (q (w 0x9e468480ed013e 0x127c2b484a30056 0x3c4303404f8942 0xa1e1fd828681fb) (w 0x1b41c18abd0955 0x405b811500de 0x9e416680ed0006 0x1be0278d090d3a)) (q (w 0x3432172c0bd05cd 0x155a065c2e50196 0x21cc27c8a2300c2 0x2d440f1868b05a2) (w 0x8bc0ca8a7080c3 0x2d4405981e300c2 0x1bc4398001017a 0x342434582790d3a)))) (q (q (q (w 0x3424001800104ae 0xdb41a640618952 0xc02782d7121e 0x9e434e806f10e6) (w 0x18603084a90d16 0x5641748d8d0431 0x95c05e84ab080a 0xc000804f087e)) (q (w 0x1daa030c0611a12 0x342413c806101da 0xb5c0658060832b 0x9e40378873032a) (w 0x186027868b0d3a 0x962037c4b10c0d 0x27240208a1b0ef2 0x3c41fd83e907d6))) (q (q (w 0x1574447809e8197 0x3c402786e70086 0x3424030819700de 0x3bc07e419584f2) (w 0x2a444e4883081df 0x1ba07ec2e110e6 0x34240308279032e 0xfec01a86c080df)) (q (w 0x294c037804107d6 0x9e42ae81950cd6 0x1be684806101de 0x10c37383ef00e9) (w 0xec592810c80eb 0x12a40ec807507d6 0x5ec06f8259029e 0x3bc027869d04f2))))))) (q (q (q (q (q (q (w 0x15a4037802b00c2 0x59427c40759a12 0x3144538809306e6 0xfa404c825504f6) (w 0x18407780750c0e 0x154a04ccd0904f2 0x9e404c8a1b066e 0x181c6848453009e)) (q (w 0x2eda027c06100ea 0x10c3708c5d0f66 0x9e41fd83ef0c0e 0x18403a804f1a1a) (w 0x12a454140439a12 0xac077804306ee 0x181c684856900de 0x84a021c06100ea))) (q (q (w 0xedc441404f821a 0x1e640f284af1392 0x14bc2948a790a2e 0x13c0a78c3702c6) (w 0x2764342869d045e 0x9dc021853904f6 0x40a030cd0904f2 0x32c17183e902de)) (q (w 0xdbc18580f107f6 0x127c41786de80df 0x157403786bd005a 0x184371825b0ad2) (w 0x9f42fa82af0002 0x1f0407880430a72 0x1be684827904e6 0x1b7c67a846b0355)))) (q (q (q (w 0xb424f80fd02a6 0x2764342869d0aba 0x184371827704f6 0x3c402185390002) (w 0x342413c82730f82 0xbb41b6828680eb 0x1af41fd80cb07d2 0x9e40ec806f00ea)) (q (w 0x10c29c86850d3a 0x3c42b4802b00c2 0x129402e40759a12 0x7941fd84a10d7a) (w 0x14e42ae800100ea 0x342428b80610086 0x2654161407584f2 0x157403a813909ce))) (q (q (w 0x1f0412d86850ad2 0x9dc13d89d904e6 0x184371827d0bea 0x342428b80430a72) (w 0x26d4161407584f2 0x1f0407682ae8133 0x9e413e85f504e6 0x32e68480430a72)) (q (w 0x1be68482c900dd 0x87411689930585 0x96c2b4855d00ea 0x9ec4ec82730f82) (w 0x9e413e85f504ee 0x1d602185391a12 0x96c2b4855d1371 0x18437182730f82))))) (q (q (q (q (w 0x14e413c8d090196 0x2bc4a240df8086 0x1d40a780df0bae 0x10c29c827b13b2) (w 0x1d6684827904ee 0x1bc27388130271 0x276411680750d0a 0x9dc021853904f6)) (q (w 0x32c04c8d0904f2 0x9cc3e0825b0ad2 0x1843718d0904f2 0x452021c0430a72) (w 0x3b4030c06d016e 0x1d60768d0880df 0x1d4021809f1a11 0xe2c2a487108087))) (q (q (w 0x23c203ac4310c5e 0xf4124409981da 0x26604c8042807b 0x9b204fc19f142d) (w 0x2dc01e824d0162 0x10c0e680430132 0x2be1d6851a8133 0x318c0b1845d02cd)) (q (w 0x8ac5c887b518ca 0x35c43e940cb8016 0x37e04c8d210086 0x2ec04380c91629) (w 0x34840658587043e 0x8540548dc90aba 0x10c10980df1a32 0x32426c40ef8132)))) (q (q (q (w 0x346410f80ef0c12 0x2a40438dc901be 0x161c10982150176 0x15740218d210196) (w 0x35c451e40c98132 0x3484065815f0482 0x32404c855d0086 0x2352077c0bf0a16)) (q (w 0x8742b2839906d6 0x86c05d80870192 0x10c69080cb01de 0x43a077c0990aba) (w 0x186c3048159174e 0x57c12084f1147a 0x26469080cb0436 0x3c6064855d0086))) (q (q (w 0x28405d834701dd 0x142c04c80bf01e2 0xeb428c84f6817f 0x29bc47a850b010e) (w 0x2a469080430756 0x3c646984d881df 0x2a410d821d08c6 0x3f430480f081fb)) (q (w 0x159405f8dc901de 0x15740218d210196 0x2fe064821d0132 0x1f6c04383ab0731) (w 0x115c1b583750142 0x37c30484db0436 0x2fc68c87d309d2 0x10c2b2855d0196)))))) (q (q (q (q (q (w 0x168a05fc0991a42 0x130c38740c989ba 0x14f42fa40cb97aa 0x2c0406540df8bca) (w 0x47c064811b1b92 0x3be26186168197 0xaa03dc07b0111 0xed416f40f184a6)) (q (w 0x40e27484d681fb 0x222086c3510661 0xb44277411b848e 0x57e1fc832c8273) (w 0xeca0b1c70307ad 0x160c3d141658006 0x656177808882df 0xcda016c57d0059))) (q (q (w 0x22345e4419f863a 0x73614a872a8357 0x25620eac0db03a9 0xaec5da41d98576) (w 0x7964a0803e83c7 0x1472123c003115d 0x9c10b42498af6 0x8c13f8cb4842f)) (q (w 0x19c19e8113094a 0x22414f402386aa 0x36b453e424d8532 0x1294117821908d2) (w 0xb2129c47502a6 0x3fc0ea402d8a16 0x9561128cc081ff 0x1522046c0b50119)))) (q (q (q (w 0x14f43254257885a 0x14f4320426d8d92 0x6543f142778d06 0x1d6a0cac28f0016) (w 0xa8c26342799b72 0x35c21a830104f2 0x15c42868195093e 0x7440e342798016)) (q (w 0x15c415482ab0442 0x8862868279038f 0x1b4c16b8cdd07fa 0x15cc34983f907ee) (w 0x65400583fb0ae2 0x71e44281c684f3 0x6541fd800b0ae2 0x75c23d84c684f7))) (q (q (w 0x35c137861f04fb 0x337413c8d8b04f6 0x15cc369869305ae 0xfec2b883f907ee) (w 0x9f2137c1950016 0x33740e387a501ae 0xfe41fb86d105ae 0xfec2b8826f0d1e)) (q (w 0x337411081950016 0x9bc368868f05ae 0x15c41fc83fd07ee 0x128c0ca800b07f6) (w 0x65400583fb0ae2 0x1e4191806a81af 0xb4440e806b8862 0x35c0058571090a))))) (q (q (q (q (w 0x71e0ca868f0da2 0x1fcc01788e300d5 0x71c2b986d30d26 0x2c2b880d7103a) (w 0xd5c633402f832a 0x18bc3c08785090a 0xc3c3bc821280d7 0x1e1c1138ba30aa6)) (q (w 0xda458981cb0632 0x2a2440e806b0236 0xc8c31787670862 0xbc3c0800b00f2) (w 0x2b2005c0d7032a 0x93a017c00b0456 0x35e0a0800b0456 0xab4544889d0672))) (q (q (w 0x8ac285886b01b6 0x27208dc44d0016 0x7cc3ad820716fe 0x1134017811b01b6) (w 0xbe079800b0456 0x1c1c04e8a930055 0x7cc156875b0366 0x8ac285886b01b6)) (q (w 0x1b7407985630016 0x992017c02f0aea 0x2c115847518ca 0x2c1158c608237) (w 0x35e08d80d6832b 0x71e1568a89032a 0x2c115802f01b6 0xbe005822b015a)))) (q (q (q (w 0x3020c6c18d171d 0x8ac0e340c185ee 0xc7c17841c78016 0x2f34237807f80fe) (w 0x301418083c7141a 0x81c01989b717e2 0x1d6c3a58141013a 0x2b40e386c50d26)) (q (w 0x142c43581f3055a 0x15d42c0800b0456 0x2c01780db00aa 0x15c2db402f81e6) (w 0x84e2b1819c8397 0x2f34109805500fd 0xf1c018802b141a 0x26dc5f88c050042))) (q (q (w 0x7e4103814d042a 0x1d6c3a58141013a 0x2b40d981c70fae 0x1a2406d81f3055a) (w 0x142c43580f3005e 0x862b1800b0456 0xbe2fe85750bed 0x5740e38195089e)) (q (w 0x8ac06d82ad015a 0x2d9a018c0210016 0x73c4a682a71b5e 0x51409f82851776) (w 0x1fe00581870456 0x2c0a084a704a9 0x71e03f81c6828b 0x2c01881870fae)))))))) (q (q (q (q (q (q (q (w 0xc40c381c6839f 0x15c0dc41c78016 0x16f435b86dd03f3 0x1c0436b42138aea) (w 0x84c2db80a70d62 0xac1de84d104a6 0x5a45d1871f0a52 0x107c5c8856300f2)) (q (w 0x113c4a681d5055a 0x73c01081c7005e 0x2c1158031030e 0xc405681948063) (w 0x840e3802f089e 0x2702010c00b0456 0x19dc0888b63179a 0x142c4358055040a))) (q (q (w 0xef4180874b0042 0x25f46028a0d078e 0xcc04e8b7f08b2 0x6240ca8207136e) (w 0x2c0f9822b055a 0x11644be8d35033a 0x81c602882516fe 0x65404e814d0066)) (q (w 0xab40d981f30312 0xbe00580db0456 0x2f3445f831f11b5 0x9c32182f116c6) (w 0x36c3a5850b10d6 0x26dc1e380330602 0xab40c48195040e 0xbc00581f30456)))) (q (q (q (w 0x81c5bf8c05141a 0xab40c48195013a 0xbe00581f30456 0xc6013853702c1) (w 0x194c37586b10dae 0x16cc20b86d48067 0x27603c81610dba 0x1adc2d684170d5d)) (q (w 0x18844b68d21013a 0x134412980331746 0x312c5c881690a52 0xef411582ad02ba) (w 0x2c06d802f0e3e 0x191a04ec0790042 0x29e2d1864f03f2 0xcc05380270139))) (q (q (w 0x2e4429484d104a6 0x312c0b48621077a 0x25b45d1871f02ba 0x1e406d82ad005e) (w 0xbe010800b0456 0x2ff2019cbff0015 0x35c12a81951776 0x276005822b113a)) (q (w 0x57427a818d0329 0x274027827316fe 0x2c017822b0066 0x2b606d800a814f) (w 0x8ac0ac80ff1419 0x2b406b80a70016 0xc1c0ee40db805e 0x142c06d8b9100fe))))) (q (q (q (q (w 0x2b406b800b0456 0x5140ca407f805e 0x35c03f80db9776 0xbc005822b015a) (w 0xa1408d819480ff 0x1fc5308bed1706 0x2c115802f014e 0x16bc37a8aac805f)) (q (w 0x2c11580da80ff 0x69a053c03301ae 0x21ac27a8a750502 0x274005822b0a16) (w 0x188401a867b0066 0x2760178021014e 0x2740ca828503e5 0x276019800b01ae))) (q (q (w 0x6946c58d030475 0x13c0ae850b10d6 0x27400580330456 0x183c01a87fe814f) (w 0xc140108159014e 0xbc0d28d8b1a06 0x13c0ae850b10d6 0x9cc019800b0456)) (q (w 0x13c0d284ab013a 0x1e41918033013a 0x16ea04ec00b0456 0xea432486a70a12) (w 0x183c3048716814f 0x2740a08151131e 0x35e017800b0456 0x83c0df883f014d)))) (q (q (q (w 0x2dfc06b89691b76 0x1b1435f800b0456 0x27405580350d76 0x8ac5658021005e) (w 0x2ac01a867b0016 0x29e04e802f0042 0x19ec005822b1595 0xbc01080ab006a)) (q (w 0x7c42dd40d7813a 0x192406083a90d4e 0x83c0f681e91afa 0x2ac01a86c50d7e) (w 0x4ac04e802f0042 0x183c4ee800b0456 0xd405380d702b2 0x84005822b0156))) (q (q (w 0x14a2053c09d005e 0x22c0fe88b702ce 0x129c04e822b1b6e 0x2c0c38b91014e) (w 0x2bd457c8a608117 0x8ac285886b141e 0x129c0458051030e 0x2dc2060c00b014e)) (q (w 0x3043cc82ad0386 0x864048808b00a2 0x129c005822b1722 0x30843ad408b814e) (w 0x8ac02881950342 0x22c0a7809d0016 0x2eca028c0a7094e 0x1444c78b7f040e)))))) (q (q (q (q (q (w 0x27404580a7094e 0x2dfa028c00b0456 0x85410c8aa5107e 0x8ac03c83230176) (w 0x22e02880010016 0x8401a87af0155 0x144075809d005e 0x1aec01886a68123)) (q (w 0x8404886c50c92 0xc6045809d005e 0x22e36285370c91 0x2a018c0ad0061) (w 0x1bd4230409183aa 0xd435f86c50122 0x8403c83230156 0xc4253809d005e))) (q (q (w 0x1e40a6807e8123 0xd432480270d7e 0xc404881570156 0x860178021013a) (w 0x2b401084c300a1 0x6540c581f28043 0x2c01981d103ae 0x17cc34d400b8042)) (q (w 0x87c32b40218b66 0x6444a3402f8b8a 0xc63e98ccd02b6 0x19943368b2f0b8d) (w 0xe2c27e40338cc2 0x33340c8815a806b 0x1a7c14885cc80a3 0x1794135865880f3)))) (q (q (q (w 0x13c45c5407f8fee 0x27624784b28123 0x29e1f58acd07d9 0x2fd43e18ad90ead) (w 0xc3420040ab8646 0x3ac0738756815b 0x179c09280aa8183 0x2ae33085a5023e)) (q (w 0x21a06bc5370cdd 0x111457640878016 0x8f414640db90e6 0x51c5e287ab10d6) (w 0x101c43980db0292 0x13a430d850b07f6 0x1e6c21140db8086 0xdd445940ff884e))) (q (q (w 0xfbc1058903010e 0x36c16580bf059e 0xfec2e180df0196 0x31fc47c40cb8086) (w 0x32c1fd84e918ca 0x32e02180db1b92 0x186c065823100b5 0x36c16782cb09d2)) (q (w 0xa32065c4070086 0x4742d740db880e 0x3e607c85ef0cc2 0x46e2ef85370b89) (w 0x47e33483430cb9 0x348204dc09b0c89 0x14dc32140cb8196 0xd0c32941258d26))))) (q (q (q (q (w 0x3d40148798828b 0x2c689828d015a 0xfac539846b1252 0x170c18a8c651ac2) (w 0xf444d3823f1086 0x123c66683d30796 0x7844a3890702b6 0x32c3c28051017e)) (q (w 0x10c69084e90c36 0xc64317847c8053 0x11e423a8a1d0c12 0x258c0ad8c650602) (w 0x2fc0f08947120e 0x186c065878500a2 0xa40218d2109d2 0x2fc0f08947045e))) (q (q (w 0x32c3c2804300a2 0x11b412440299a42 0xeb44ab8086815b 0x10c21240cb8756) (w 0x83440e88b881eb 0x2145dc41518822 0x31a042c1ed06f2 0x1d92063c0cd0402)) (q (w 0x33620885f10bd2 0x241a0aec4730ec9 0x97432e416789d2 0x120c21a41698bd6) (w 0x13c0434187971a 0xc5a4418983e2 0x63617c8a6e8317 0x59c64481ff0fe9)))) (q (q (q (w 0x171a0b3cccd0f6a 0x6462df85d10242 0xa320cac1190bdd 0x33ec0288ccd15ba) (w 0x2240b086648343 0x35c31f41a581f6 0x69e379842481af 0x69a0dfc50917bd)) (q (w 0x59a0d3c0fb0112 0x22fc47c416780a2 0x70e274805b0f6a 0x71e044817d0cd9) (w 0x162a0e7c3ad1009 0x5f435d41d1816e 0x17420bec6ad0db6 0x336c36e41d58c1a))) (q (q (w 0x2c11b41d78c9e 0x7860018be883bb 0x7c60a181471a0d 0x22f20f9c1bd178d) (w 0x7b405f41f9817a 0x10c55b80990e1e 0x79c3bc834883fb 0xfac07080bf1a42)) (q (w 0x264014800b07ca 0x129401640e1861a 0x348468c83fb0b86 0x38404c8029156e) (w 0x58a04cc1fd0086 0xef421a40e1824e 0x185466d875682c7 0x354435d41fd8eaa))))))) (q (q (q (q (q (q (w 0x1ebc036860283ff 0x1b450542018222 0x8064258200841b 0x2ef2109c14b0849) (w 0x2dec0a88107009a 0x136208843313ae 0x1aca061c0430185 0x129c2d486d90f16)) (q (w 0x1943508c230186 0x2d0408a805500e2 0x6434580490f6e 0x195412c84ad0ad2) (w 0x181a024c00b004e 0x1efa032c06d00d2 0x18e40f48065038a 0x1240138655046a))) (q (q (w 0x3b432a40498016 0x1261ac8049004e 0x12431c800b0469 0x19603d84248093) (w 0x1b02022c0490089 0x1ec07a406580ca 0x1bba061c0490032 0x15d437686c10466)) (q (w 0x1a2c367857b00f6 0x1df44648c2480f7 0x41e0a5804481eb 0x67c37388bf00c5) (w 0x10c42a9806b04ae 0x1b3c1fd80750c5e 0x84c02480190d16 0xc8c06186c10086)))) (q (q (q (w 0x333a031c0190092 0x1ec022406b90f2 0x12403240458086 0x41a00cc0190086) (w 0x11437380190e2a 0x6603186a10086 0xb2022c2310429 0x126253821902aa)) (q (w 0x18e00584a70c45 0x1960b3815d0fb5 0xf0a03acc811191 0x1cf203dc31707f6) (w 0x6440528b3117ea 0x2aa400c40a58532 0x126c16580ce8187 0x1a5c37a812c819f))) (q (q (w 0x41e01585af0d7e 0x1aa044c00b0111 0x137c00c412d8c9a 0x54625086728297) (w 0x7620aec3fb0f01 0x1cdc00c4191877a 0x7660448424833f 0xc05f87290085)) (q (w 0x3dc1c140098012 0x62e0c580188427 0x1a7a052c0a50b8d 0x2240bb41cb8396) (w 0x886044829a82ef 0x62113c3750031 0x136400c41e783ce 0x8ce26d80188457))))) (q (q (q (q (w 0x6211bc4d10031 0x224150423b89aa 0x8fe044842a847b 0x62124c089084d) (w 0xdc400c424f89d2 0x95e1bd801884a7 0x62132c3790031 0x7ac00c426b89a6)) (q (w 0x7b60f6801883d7 0x1d22137c0890539 0x13243e842738112 0x9ee484801884f3) (w 0x6213ec58f0031 0x132443f415b82b6 0x4e609c801884ff 0x62140c9e70031))) (q (q (w 0x224308428593be 0xa362648a34850f 0x62147c4c914d1 0x2240da429192c6) (w 0xa562648704836b 0x299a14ccaab0031 0x2b7400c429b8992 0xa7e04488fe853b)) (q (w 0x62150c4c91575 0x22425a42a39656 0xaa63e98018854f 0x62155c089100d) (w 0x30d400c42ad95da 0xaee4938018855f 0x62161ca450031 0x323c00c42c996ce)))) (q (q (q (w 0xb86649801885bf 0x62171cc650031 0x132442342e58dfa 0xbb6044880885cf) (w 0x62177cccd0031 0x25f400c42f18826 0xbde04486fe85e7 0x33a217cc4c90d51)) (q (w 0x132440643018112 0xc1e044870c860b 0x365a185c4c91aed 0x1324655430d8992) (w 0xc4e58a8018861f 0x6218ac54d0031 0x236400c431788fa 0x3de26480f68633))) (q (q (w 0x172114c4c90451 0x1c5c00c405d8112 0x85e0448216863b 0x6218fc4c910a5) (w 0x7ec00c42f585ea 0xcb61fa801883f7 0x5b2198c8f10031 0x13241c1416d8992)) (q (w 0x40e0818018866f 0x6219cc61b0031 0x16c00c433b8fb6 0xcf6044876880b7) (w 0x58219fc0891395 0x274c00c41618112 0x13240448204868f 0x25e04b8018840b)))))) (q (q (q (q (q (w 0x6204fc09f0031 0x63c00c41318262 0xf601e8018831f 0x62021c4c90085) (w 0xdfc00c434b8f76 0x29e26480a6869b 0x620c4c4c90311 0x22407f405180a2)) (q (w 0xd3e3fa801881ff 0x62048c0910031 0x32c00c40318062 0x21604280188197) (w 0x5f20e1c1c30031 0x13240f040898112 0x59e0b3801882fb 0x620f0c8f50031))) (q (q (w 0x301c00c41a18342 0x1d603a801886a3 0x1ea00cc0650031 0x132410940658992) (w 0x1924282828680f7 0x84414286bb0052 0x1a430780b11562 0x1efc324421380da)) (q (w 0x28c21a9c0b1004e 0x2140c543558162 0x142428286a706af 0x1aec1a980b103b2) (w 0xa21a9c35502ae 0xd4c004c0110012 0xd5628281d886a7 0x1424282818b0d4d)))) (q (q (q (w 0x7a458c43598d76 0xd6e00186491652 0x1c405884a706b1 0x3c1ad828706a6) (w 0xd4c109822f044a 0x3e2004c6b90012 0x44c087806701a6 0x1c61aa8c78801f)) (q (w 0x4ba109c04303b1 0xa1e5a687cf0f96 0x20ea0a0c14104a9 0xb2c6b742558932) (w 0xb5c18d89d086a7 0xd5606c8bc88637 0x156a110c3230441 0x4642e540cd819a))) (q (q (w 0x6521acc65b0bd2 0x2c7c3304195824e 0x339a0cac0a5032a 0xd6e58585b1023a) (w 0x6f437b8bd50ead 0x4a43ab435d832e 0x1a5a009c0130c1e 0x87c17b435f9752)) (q (w 0x6660cc80f085ef 0x29fc06783fb04fd 0x18ec1d881990c5a 0x18ac3188623045e) (w 0x26844f6849f0c6e 0x2bca067c00b0056 0x27bc072821b02b2 0x276c5fb858d107a))))) (q (q (q (q (w 0x2c318802b019e 0x16340a9804e819f 0x18c40678c4713de 0x25e454c40cf894e) (w 0x2c0c422807b0016 0x3c4191816d02d6 0x33e06784a701da 0x19ba072c0e7168d)) (q (w 0x1b2a073c07f115a 0x31413140f18a6a 0x1dea037c06f051a 0x130c3bd40c5995a) (w 0xfbc54585d282db 0xb4c35c828d0102 0xfc191867d05aa 0x112c15d85a90f4e))) (q (q (w 0x51c22280270c9a 0x1ba040c1490286 0xb5416982eb01da 0xaec01f83230cfa) (w 0x193422285a90896 0x2c2c5aa8081004e 0x1be0a381490286 0x334369408183b2)) (q (w 0xb3c12d825f04ba 0x1b1a066c4490896 0xd8c2d84199894e 0x5240d981bb098e) (w 0x112422381470286 0x1aaa0d9c1bd0d9a 0x31e43b685090886 0x98e1df8a2e8377)))) (q (q (q (w 0x110c36884ff0101 0xa3627f81d884ff 0xab41758dcb04fd 0x50c0a484450896) (w 0xaac365427f828e 0xaec13f87a700de 0x50c0a484450896 0x1bc12642ab828e)) (q (w 0x51c585864d019a 0x3360a182ab0292 0xac253816118f1 0xbac69980cd0366) (w 0x2c2c13f87a70556 0x1bc0a381490286 0x50c0a481ba819b 0x20425381bb828e))) (q (q (w 0x1bc0dd81d8849b 0x2134598816c8377 0x50c167814906b6 0x19f416a82d3028e) (w 0x338c36540cd819a 0xbac30f86cd0866 0x2c2c037802b0366 0xff40a381490286)) (q (w 0x9340dd849f019a 0x50c175861f01e2 0x7c2066c1470292 0x112c02181490576) (w 0x111415d40f1888a 0x3c4040416d8896 0x1bc24f80708103 0x51c0a1816d01e2))))))))) (q (q (q (q (q (q (q (q (w 0x141404040718292 0xa4c1a540f198f2 0x50c0a380f082db 0x2c2c12f816d0292) (w 0x19340a381490286 0x127c365806f0056 0x50c30f80710946 0x1e12078c1470292)) (q (w 0x51c0a487ab01b6 0x3c612180f101b7 0x1c607880710c99 0x662078c0bd02f9) (w 0xab4355416d8a0a 0x112c2228c790a12 0x5b40a381490286 0x3120bec4a70102))) (q (q (w 0x17c42d88bf51662 0xac66d81210252 0x193406d861f02fa 0x19f416a82d3059e) (w 0x51c0a481431616 0x1b3406686b900de 0x16642f840c580e2 0x2c2c09381210ba6)) (q (w 0x1ae40a381490286 0x14b206dc0c5019a 0x2c2c223844b194a 0x1b340a381490286) (w 0x1a6406d81b100e2 0x1b4435586c7094a 0xaec27f85070a0a 0x33435c844b088a)))) (q (q (q (w 0xac03886cd018a 0x5b415d406f80de 0x314225844500de 0x25a037c00b0102) (w 0x264110407184e2 0x31620586f08103 0x1982066c0bf03b1 0x1fc31f40db838e)) (q (w 0x1c4560407f81ce 0x19ba038c0bb010e 0x39e2f386610ffa 0xfc25281610b25) (w 0x24c2b580990646 0xb5a038c071016e 0x1bc3b2409380de 0x51e03787348287))) (q (q (w 0x22ea0a4c06f10e5 0x1bc45f416d80de 0x66603787e682fb 0xeda002c06f0009) (w 0x1bc50e41b380de 0x7c603787f28377 0x21d2110c06f0521 0x1bc548424d80de)) (q (w 0x9fe0378c4684e3 0xb9a148c06f05c9 0x1bc178429380de 0xaee0378a168557) (w 0xeea167c06f05e9 0x1bc0e942d380de 0xb5603788c883a7 0xa0a16bc06f06c1))))) (q (q (q (q (w 0x1bc071428380de 0xb96037858c81c7 0x2f2a02dc06f00b5 0x1bc0d542e780de) (w 0xbae0378c128357 0x632128c06f04a1 0x1bc1a7418d80de 0xc6037803085e3)) (q (w 0x70a13ac06f04e9 0x1bc07a41c380de 0x136037804c81eb 0x64a035c06f00d5) (w 0x1bc00c419380de 0x1d603780748033 0xd5217ac06f0635 0x1bc5e7431b80de))) (q (q (w 0xad454a862080df 0xd2e32082770572 0xd3e4d680711b31 0x1a1c15c82b30df5) (w 0xad4159832486ab 0x1a4448b868686b7 0xae415a83fb093e 0x97413943618d06)) (q (w 0x104198834a86c7 0x1a0c1b080eb07d6 0x90e121834a86c3 0x90c32081eb05b1) (w 0xe5a121c3610d06 0x90a16cc2b70566 0x128c1aa4243894e 0x123c13b810886ab)))) (q (q (q (w 0x1a441fd815b053a 0x1a0c15c82b5122e 0xd5434682430c12 0x90c33f84a30d0e) (w 0x12340b888448213 0xad41a581eb017e 0x42634181090572 0x189411a81eb0199)) (q (w 0x12a41a540cd8016 0x25c1ad86710d06 0x6ea084c1090cf2 0x424343415b87fe) (w 0x2ccc00f81128213 0x89c05d82910752 0x142424f867e82e3 0x1a0c066834a8377))) (q (q (w 0x19d408481bb0946 0xacc19540cd82e2 0x141c16c4109856a 0x2e4c3414171819a) (w 0x33415b8c710cfe 0xc9434341bb83be 0xad415981bb0487 0xadc15c84ce8377)) (q (w 0x6ec3384277819a 0x1140ef82770132 0x1a342e480a90462 0x5c41d583ad075e) (w 0x332022c0cd0a0e 0x127c34341718086 0x127c12141bb86b6 0x19fc15a82b30ce2)))))) (q (q (q (q (q (w 0x77c0b882770a0a 0x19fc25280cd0cf2 0x77c0b882770a0a 0x141422a4171819a) (w 0xacc252867f03bf 0x86c0a680cd0572 0xacc0ef42438176 0x19fa0efc0cd0572)) (q (w 0x90c33881df0376 0x2ec0b8821b029a 0x11633c80450cea 0xac20b8c2050199) (w 0x44c598808f0986 0x15402b85a70222 0x8d40b8408f8212 0x23c33880990016))) (q (q (w 0xef4146868c8213 0x2640848675069e 0x114066808f0ce2 0x116312800b046a) (w 0x19fc066850503b9 0x3340218625008a 0x23e14680cc808b 0x1ecc57f87cd0561)) (q (w 0x9c32080450152 0x17241d883968213 0x19042d486750212 0xadc159808f004e) (w 0x33434684ff008a 0x4262538044811f 0x42433f81b50c81 0x129c33f4171819a)))) (q (q (q (w 0x6ee02280cd0a0a 0x33415b82b90995 0xe5c1d5893683bb 0x19fc33a81dd09c2) (w 0xacc0ec81090b52 0x5c402282b70572 0x33402181bb011e 0x23e07d81d8808b)) (q (w 0x2fd45988cad0ead 0x25604a8652819b 0xf6a084c5950841 0xb8a0b8c3a50712) (w 0x5b20ddc3171996 0x46419e41dd9216 0xba411383a88233 0x2c04a885c83bf))) (q (q (w 0x8340724095804e 0x3ec39380270402 0x81c18940278016 0xcc40a98179013e) (w 0x3a41a381eb0586 0x9c15f812b165a 0x27c4aa8104813f 0xafc0958b2d01d2)) (q (w 0x30ac2f1409f804e 0x30bc071863507de 0x2cb40bc82e50c7a 0x4fc04f80fb03d2) (w 0x8d43138027019e 0x5e442241058016 0x33c082821513de 0x129c013800b046a))))) (q (q (q (q (w 0x2a740bc82ea820b 0x1ffc01e80e9040e 0xabc10a8c4502a6 0xb840f582c3050a) (w 0x2c11a809f020a 0x127c04a403d804e 0x25201ec03d012b 0x178c1f786351856)) (q (w 0x18f401d80e314a2 0x5e407682e50b12 0x72413f8b2d027e 0xe4c05d8b270096) (w 0x2c07d8235007a 0x2a8431a403d804e 0x60c31582db0ada 0xf400582350c66))) (q (q (w 0x9a025c14d007e 0x12c02740958f7e 0x209c198404b804e 0x8d415787ff01d2) (w 0x1e4402580270016 0x3b4541404b804e 0xc8c3e680b3057e 0x27e013804b007e)) (q (w 0x164c30b8bc304f5 0xfc2b683871582 0x18240a680b70422 0xf404f80270096) (w 0x83c02580270f6e 0x13c013403d813e 0x3b4013403d807a 0x962030c0610097)))) (q (q (q (w 0x254058820b0f92 0x18433b804b004e 0xf45b082350c56 0x212c3a140958016) (w 0x184025809500d2 0xf45b082350c56 0xd4409840698016 0x256013817b00c2)) (q (w 0x12c01e883d004d 0x8bc0f28618813f 0x28405883d70b26 0x33c04f82bb022a) (w 0x5d40bd8095035a 0x2d84013823500c2 0x1a4025800b007a 0x1a6025811080c3))) (q (q (w 0x5fc0c2882900f5 0x63c01e8b610646 0x8d4034803913de 0x12c01380610016) (w 0xc8c03d4039807e 0xf45b08027007e 0x9c19881150096 0x9c01c89010096)) (q (w 0x1864228026807f 0xe4030820b007d 0x6141284039807a 0xe410480611042) (w 0x9e013803d0096 0x9c0ec403982c2 0xfe0ff86ac807b 0x9c0ec810b047d))))))) (q (q (q (q (q (q (w 0x2fc0f58d608097 0x65c45140618086 0x1ee013820480d3 0x25635f823901fd) (w 0x27e36f82ed0ca5 0xa2a059c1f5067d 0x103421940cf9a4e 0x9c0ce40e385ce)) (q (w 0x3ee013819a81d3 0x9ba07fc0270479 0x9c5ed4105804e 0xae013802a8217) (w 0xc1a022c04507e1 0x9c0294111804e 0x41e013810680a7 0x632013c0270425))) (q (q (w 0x2c066412b82ba 0x4c60ae8292819b 0x682057c503015d 0x2c09e413f8016) (w 0x54e281803c827b 0xf20b0c5090735 0x43433641799782 0x1ec043410d8a06)) (q (w 0x60e182803c82ff 0xf20c2c30b0079 0x31bc01e418d9a42 0x66e014803c831f) (w 0x27aa0cec22707d1 0x4120d0c6090476 0x35240b04105843a 0x1543df41ad8d6e)))) (q (q (q (w 0x76635b83450f16 0x4541188a410345 0x73c11f86f11a92 0xac02a86b70d26) (w 0xd140508b690f16 0x7640cd40a18d6e 0x6b40b080a9018a 0x107c35b85090142)) (q (w 0x316390803c8143 0x3e20b0c0b106ad 0x49401e41a399ca 0x1d0c0c8868e824b) (w 0xafc16285090a02 0x57409241918b26 0x6b627f803c824b 0x1b0a0ecc4a70055))) (q (q (w 0x7dc11941ad835a 0xb4c0ee41e58406 0x3f418141dd8506 0x30a07ec2c70726) (w 0xefc03b41e98266 0x3e405c8ce483ef 0x68a0ffc00b00be 0x5402f800b03ee)) (q (w 0x7fa0d1c0b9021e 0x2e40d180c7077e 0x4a435d40c7802a 0x44a094c6650b66) (w 0x982063c0b9018e 0xa3c087821b0496 0x68e05c800702b2 0x68e0d180b903bd))))) (q (q (q (q (w 0x2e41d1841d0861 0xef4185802683bf 0x17c396801f03be 0x9e0d1800b018e) (w 0xcbc2d281170bcd 0x2e4013811280bf 0xda4188832c804f 0xb3c03a84e503e2)) (q (w 0xccc39680b9000e 0x1d6013800b018e 0xef41da860904f9 0x1d407181e1044e) (w 0x68c01383330e5a 0x1c00580b9018e 0x11940a54027967a 0xb740494075963a))) (q (q (w 0x28c15280ee8127 0x34c30b40a3821e 0x17d415280a301aa 0x199c2ea85a10242) (w 0xaa051c00b083e 0x5d401540b98946 0xcec2398148818f 0x150405740d382ce)) (q (w 0x140c01e821f0216 0x38e20385ee815f 0xf2077c2530699 0x340c8410f8312) (w 0x46610f8118822f 0xc02090c1c101fd 0x36c043416784be 0x5d6689803c81b7)))) (q (q (q (w 0x16f20c4c5870079 0x14cc0c240a18142 0x38e1fd80e28347 0x168a05ec0bd0059) (w 0x7e40f441c18242 0x77e18e856b044e 0x6fa024c0bd0091 0x6741b58087075a)) (q (w 0x31205ec40701ba 0x14dc37840c5804e 0x51432240dd8cae 0x67614482f0828b) (w 0x34a05ac0b50315 0xa2c2d9418b8362 0x7a63048102837f 0x149a0f8c2a31ac9))) (q (q (w 0x89c127822103c6 0x7e601c808683ef 0x7fe218871305a9 0x1c60388a9f0295) (w 0x7fc0c983cd05a9 0x10cc40e83688297 0x28e05186bc8327 0x168a100c3fd07cd)) (q (w 0x80e32c86450c0a 0xaa0a7c14f0055 0x1b4015415582aa 0x1ce0cb807280db) (w 0xaa0bdc17b0055 0x6a4015415782ae 0x816254802a8353 0xa52103c61d0055)))))) (q (q (q (q (q (w 0x65c1504209832e 0x83e587802a841b 0xaa108caff0055 0x2d440154213964a) (w 0x7be0f7802a842b 0xaa110cc0d0055 0x65c1234233852e 0x8f60cb8436846b)) (q (w 0x225a121c7cd0055 0x32a40154247832e 0x2360cb808c8497 0xaa0b5c19702d5) (w 0x65c08342519836 0x65e143802a820f 0xaa004c0090055 0x2bf40154253964e))) (q (q (w 0x126024802a84b3 0x5a015c0f10055 0x2f542c94017804e 0x18fa078c4c31602) (w 0x194a130c00b02ee 0x2c06b41c18382 0x56e166815a81af 0x6cc0ad80930741)) (q (w 0xb2c184824c8127 0x2abc2d940938126 0x96c04e82c882b7 0x364125409d82de) (w 0x93663781848367 0x44635d81110d85 0x1a605881ed00d1 0x69a0c2c0990309)))) (q (q (q (w 0x1afa0d3c0990016 0x17ec13941d583aa 0x2ec5a7894f01aa 0x35b439081bd010a) (w 0x69c0c280810e62 0x77c3904085840a 0x6140428007007a 0x312042c0990c12)) (q (w 0x17ba042c0850132 0x266396860f195a 0x3a042c4a10109 0x3e55b860f0162) (w 0x652042c4a50109 0x19c06680c592b6 0x2a449240678156 0x164a055c0f9032a))) (q (q (w 0xc14282809306ee 0x75a049c56b156e 0x95c0cf41858a0a 0x4cc115419f83da) (w 0x2adc2b5819f026a 0x5a0d3c24f0672 0x9540ce407b80f6 0xaac02d8d010b2e)) (q (w 0x24a02dc231049e 0x21404085050d02 0x364c0c286648127 0x2c04980810a0a) (w 0x69c0424081840a 0x2adc2b586028127 0x6142b581fc830b 0x24c55b82050016))))) (q (q (q (q (w 0x20455b80690102 0x1a625084a5040a 0x19a433380530cdd 0x38419340538016) (w 0x367c009800f124a 0x2ac03380f317ea 0x8c4643400f956e 0xa403d80688027)) (q (w 0xb540a34067810a 0x196c029810d0182 0x19c0d38ab7002e 0x2140058069001e) (w 0x4cc038821a80a7 0x15ac4268135025e 0x8c45674071956e 0x48c2e083d707a2))) (q (q (w 0x4415e80230276 0x14c03882c5001a 0x2c0078ab700ce 0x1aa011c069010a) (w 0x1a4007802302a2 0x3e0058323010a 0xc0aa80b70535 0x65a011c1d900ba)) (q (w 0x14e05d81651666 0xac0078aa5063e 0x1a60ec80678176 0x5fa035c0a90465) (w 0x8e011802900d2 0x2ec14d815700a5 0x6b2015c00f0056 0x5fc114802b0012)))) (q (q (q (w 0xa9a004c0230452 0x5145f1841b0a2a 0xf419a853b0fe2 0x3c0048261037a) (w 0xa6c17f821a8047 0x73407d814d00aa 0x13fc13c81bd1a2e 0x2ec004800b0046)) (q (w 0x3342d240238336 0xe9a015c0e7082e 0xc3414d80250362 0x2ec007808d0412) (w 0xddc01d8b4e804b 0x14e0a4827107d6 0x8c012828f1679 0x5a413940238012))) (q (q (w 0x96007800b0c8a 0x8c0438507031d 0x194c6c881768047 0x6d436b40698046) (w 0x1baa038c0230ca6 0x2d5c02981af02ce 0x19a43448b330b12 0x1ee42686530016)) (q (w 0x1ea040c0d1042d 0x2ec038828f1432 0x1a603480230012 0x8c034832102fd) (w 0x14c0b386c48047 0x19ec32488570b12 0xca2029c00b0cc2 0x1a5c0fa85af00ae)))))))) (q (q (q (q (q (q (q (w 0x1c61b185ee80d3 0x1aec1478a1900a5 0xf427f85050d86 0x19840de82290176) (w 0x2401186bf0016 0x26011822902fe 0x12410e82110065 0x2c031866d00ba)) (q (w 0x83c06c85888047 0x2c0078063016a 0x196c0fb80e68067 0x2c00780630012) (w 0x3c08f80230066 0x23a011c0090016 0x8fc1d6866d0052 0x199401180870a12))) (q (q (w 0x3c005811f00c6 0x9040c082128047 0x79c1088033918e 0x4036821503de) (w 0x724005816100ba 0x852024c1d90726 0x359455282a30342 0x2ec0078053844e)) (q (w 0x18e0ec80090092 0x3724090806b0191 0xf46b18d1910aa 0xc00381ef043a) (w 0x8c02e87210002 0xc2000c1d900c6 0x93c110822f083a 0x6ec47c80308007)))) (q (q (q (w 0x8ac00180a90416 0x93c0a081e90c12 0xc60cd80008007 0x2abc6e181b30b65) (w 0x193c34d83430ffa 0x3c01885091a9e 0x400180870046 0x60ec800900c6)) (q (w 0x89c056821d1ac9 0x2c332800f0196 0x2ec00586f30cda 0x32946b2400380ba) (w 0xc05d8023844e 0xe00780010012 0x89c6b286090545 0xc018c00f0176))) (q (q (w 0x47c0e340038012 0x7ca031c00f0016 0x1a6c2368bd503ea 0x20a036c6a300f2) (w 0x8fc1d68ba517aa 0x2241a182db0652 0x174031806d0686 0xc043800f0002)) (q (w 0x21c00581a480c7 0x1b603180290006 0xa400780390d35 0x353c4e2864e80f3) (w 0x1e404e803d0a12 0x18c014806d037a 0x40048003010e 0xa444f58b328007))))) (q (q (q (q (w 0xbc2031c0bb044e 0x93c02880910b2e 0x19140128cdb0d4a 0xa028c1bd001e) (w 0x36c036c00900c6 0x1e6005800f023e 0x19ba03dc65b0315 0x24333807b0056)) (q (w 0x47c32e80030002 0xae03c800b001e 0x3c69b800f02e9 0x21c0e7865680f3) (w 0x1ee03680790686 0x316c041c0550225 0xd0c0de81cf0dc6 0x1b40158079010e))) (q (q (w 0x106a03dc07b0002 0x1e403d80a91742 0x92203cc06d010e 0x14402d83ef06be) (w 0x19cc66d86a5004a 0x24001800f0c8a 0x401581bd00da 0x76c328400380f2)) (q (w 0x14604e83430cb2 0x2a420d8cdb1a91 0x1e40018051013a 0x24000806d0056) (w 0xe5404183288003 0xc014803d0686 0x4036808700f2 0x27a000c0030836)))) (q (q (q (w 0x2402480039aae 0x2ec029402b8002 0xa400481790093 0x764000800f0056) (w 0x1cc4030803c8057 0x18c00140518002 0xe000800900a2 0xc018c0090061)) (q (w 0x16e075892a80a3 0xa4000805102f1 0x72c02540518006 0xa4007869f03ea) (w 0x14403180870006 0xae00480010056 0x213402d8b310c29 0x252015c02b0002))) (q (q (w 0x34c5e98a1b07de 0x2a434f800b049e 0x1a24001805100c6 0x40158009001e) (w 0xc40086ea8007 0x8e400586690bee 0x144031802b0152 0x2cc65680010012)) (q (w 0x2dc05486150bb2 0x14403180870056 0x240078001109a 0x170c0fc86ba8003) (w 0x170c08880490002 0xe0048001001e 0x1a45ea88570e81 0x8c04381d505b6)))))) (q (q (q (q (q (w 0x1a5c35f800b0cc2 0xc35d8009001e 0x752011c0010d86 0x198436180230152) (w 0xe001800b0002 0x66c00140238062 0x142401180868007 0x76400086bb0006)) (q (w 0x41c08480708007 0x1afc0de86bd02e6 0x42e1803c8047 0x198400180230f2e) (w 0x3c00086490016 0x1b1407182ee8047 0xc0412d825f04ba 0xc0de86490012))) (q (q (w 0x2c00086610d7e 0xc2c13040018046 0x1964098802e8007 0x5dc00081a30382) (w 0xe2001c30b0006 0x3ac07285930a76 0x8cc12580b70162 0xe03380870006)) (q (w 0x1d0416882c705e9 0x3640c9881d0866 0x19c0c1400987fa 0x164a001c0030052) (w 0x92c05b80b101d6 0x82c13a40238466 0x89c14080c303c6 0xae10383bd00a6)))) (q (q (q (w 0x5e2018c3fb027d 0x79401940498056 0x98c6b28aa30632 0x3c00582270176) (w 0x1c8400581888067 0x3ac09e404b8066 0x146119824b016e 0xbc095815f03dd)) (q (w 0x11b40e08203043a 0x12c00786570ca2 0xc304831d00a2 0x1c8c384402f8002) (w 0xf429e80c91a26 0x144025802f001e 0xcc3908609063a 0xf2017c0010006))) (q (q (w 0xcc390802f1ac6 0xb7a017c0030002 0x4001802f02ba 0x40198721013e) (w 0x8c0ad402f8006 0x14246a786650c9e 0xac18d80870062 0x8e103800f0016)) (q (w 0x66c0118007022d 0x8e103831d001e 0xa401186890091 0xc0078001005e) (w 0x8e05b82588007 0xae5fa8251027a 0x21342618b310279 0xc0078da2805f))))) (q (q (q (q (w 0xfac01d80728007 0xff406c8851054a 0xef405d81e08063 0xce2828509010e) (w 0x256a01dc1d90005 0xf92024c7410e7e 0x241a4826b0332 0x4e41fd802f03ce)) (q (w 0xf46378d21017e 0x14600780010016 0x17dc4ad81190bb1 0x142029ccad00b2) (w 0x18c04340518336 0x2c13c866d0a06 0x195a030c00300a2 0x35ea033c4ff0202))) (q (q (w 0x19c0ee8d170516 0x3c27f830f05f2 0x99403a83a880cf 0x1eb2034c42103da) (w 0x2ec034406d80c6 0x9740268d5280d3 0x336c0b7878904b6 0x184033806d00d2)) (q (w 0x400180510076 0x17d414f85b4809b 0x97417e859c80d3 0x6f4012806902de) (w 0x86c11d8468804b 0x7c00e89eb0a4a 0x44c11e845b0036 0xc05d802517ea)))) (q (q (q (w 0x15c62d86e28037 0x21c69b8bad0a06 0x19c036804d0036 0x40078061037a) (w 0x6e01d80510006 0x6c6c880631aad 0x10c200dc0510006 0x761de816300ca)) (q (w 0x2c12d82ef00fd 0x96005807f0286 0xef400781ff0039 0x6c0288507010e) (w 0x52c00d401d8002 0x105c337404d8002 0x2c32e85a50cce 0x1fc028c16f001e))) (q (q (w 0x6c0ec831b0032 0x2c001801d0002 0xbec1a44019809a 0x144005824f033e) (w 0x5f416a802502be 0xc6c0ec8019079a 0x74000801b0006 0x33c3344019809a)) (q (w 0x16dc007869f0016 0x6601d8019009a 0x1a3c0e4870f02a5 0x640038011001a) (w 0x40c12f86928037 0x21c01e850702de 0x6c285802901fa 0x196c321868903b2))))))) (q (q (q (w 0xc00c82c1057e 0x92a000c00b0002 0x32b4062400390ae 0xc11a813d00b2) (w 0x40058b3100ba 0x7d4260895a8007 0x2c2cf872d0252 0xc0008017001e)) (q (w 0x26c40fd813c8007 0x12c19780a90e82 0x8c304824d0056 0xe01780030002) (w 0xa00cc031065d 0x4f2001c00f1b46 0x3074396401b909a 0xbc000800b01f2))) (q (q (w 0x50c11b8a8c803b 0x1dc0c383cf08d2 0x1e245ce86e2804b 0x6342818bad1a6e) (w 0x54002821b004a 0x88c1478159003e 0x12401b8073045a 0x9c054874112b6)) (w 0x7640d7800f002e 0xbc0008003003a 0x58016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651104),(1,1117024664419844282),(2,9150666031135617917041),(4,1080987619452756112),(5,193),(7,1695930),(9,136904298741913),(11,704545),(12,68009678096507571972464673),(13,136352462094470),(14,1117024664017191098),(16,569514683064129314324029595695),(17,1105966),(19,1761313),(20,16711630971),(22,126452830773345),(23,16644587665),(25,1121520014756601959),(26,1135043461982658740),(28,8188125271),(30,999542),(31,8486511197880870289497),(33,1007731),(34,15052993577442286829597),(35,873801144060690566),(39,12550865062),(41,72540899358726002427043899),(45,10067517579),(46,1117024664419352673),(47,7084252369418885275673),(53,10268844078),(55,1013431426757615810),(57,7600707155339020124207),(62,563003285641101341),(64,46851410082763886079467552),(67,14362820694),(69,1135030263882932320),(70,1035946125620830255),(75,1532018),(76,554655171647659662982215114780),(77,1135020368278282318),(80,623986462644401837423509233696),(81,15033253921),(82,1008911879848075288),(83,963881381267652723),(87,4612231007314452684825),(92,1974318),(94,5131910190874507340768048686309455),(95,1458299),(96,105563519238208),(99,102815948431406),(100,102264246067216),(102,10537279552),(107,138550948356160),(110,1135043458022465656),(111,102265051373596),(116,26391433494542),(119,136904366006386),(120,126454106038374),(122,132506252230809),(123,963873134192189555),(124,1008911880117420065),(127,35737886392352),(130,101709188136992),(133,544988885588344857),(135,963871486468112499),(141,1135009370880303128),(146,123708145877110),(150,9187564039925631762490),(155,15089887040847405711394),(157,107212048482320),(159,9335174021863827538034),(164,139103053611202),(165,136904298741905),(167,11342766126),(181,113262248222767),(182,1013429227600052418),(184,74961665952865759953879190),(189,102815813951534),(193,126458199490675),(199,12483215475),(200,569520427749565089913957826679),(202,1008911880117485601),(205,16711630966),(212,94019452526638),(213,15100780698),(220,4169428079254035374094),(223,69518547749545002960019498),(225,626472923665098192828168077426),(226,12550824087),(231,544988887064903712),(232,13892796551),(233,1085466478256726161),(236,1892398),(240,118761685434482),(245,12550824050),(247,873799492578656302),(248,616563661137643928776458027122),(256,1013425378436554906),(260,69520097492256814946738223),(262,69520097492256815550717999),(275,14430134386),(289,102814404665390),(290,1135033562417815654),(291,842270997189050415),(294,136354878406771),(297,14429937710),(310,12483256421),(325,355820107844632593),(327,127006076362867),(328,118207835979890),(332,124259243827314),(338,1286279),(340,1139547610090455154),(342,134155586953330),(349,98967590625448),(363,1085484072456175761),(376,9335173996571838972018),(377,136904365744242),(379,4464404825654161514513),(386,126458199466099),(394,873799493316853874),(397,15101083805),(398,15167807602),(407,702645114417717281),(411,7896134289743120777331),(425,1117015867454496920),(428,878307490923741217),(430,58034084702790174990802991),(610,8855121781696299016225),(693,1695883),(707,105565599522880),(708,14429667470),(713,1035908187906162790),(737,123157785567328),(765,74961887021007882399752251),(772,1884387),(778,1080944184179867760),(780,1116972981198831736),(889,1117019164310954048),(912,136354878636151),(918,1008911879848984609),(928,1261721),(972,873799492578656390),(991,12550586510),(1020,8486340029205837258813),(1036,10537320590),(1058,12550815914),(1062,147),(1093,436892599261995022),(1123,1116998273120706712),(1138,1761434),(1153,4538335941879778246681),(1159,120960373604556),(1197,1253518),(1302,14094516411),(1358,842266600015085719),(1361,8486470663288824971407),(1408,1253523),(1432,1187975),(1440,106664104747146),(1447,118207299010694),(1457,127006613635210),(1458,1974499),(1512,626468994619191868047584755868),(1514,10268844167),(1530,1286291),(1548,1507475),(1581,481917598943272974),(1622,10537279627),(1650,1286294),(1673,113262180917326),(1676,136351925100664),(1703,1135033564296872055),(1713,126456320450662),(1714,8486470663288825249942),(1718,1117019163908300858),(1761,1035945572509343772),(1764,102264782938136),(1768,126458199466090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2c2e3800900bd 0x1400c8001001e 0xc017801d03b2 0x1852001c001001e) (w 0x194c3348b3100a6 0x16005884d0dd2 0x2a408e8ce50bed 0x19a400284c50b6e)) (q (w 0xe00180010016 0x256c60c80370f31 0x262002c2310e82 0x2fd40668015824e) (w 0x14052819501e6 0x2d8c10640059662 0x2a44ad81ef062a 0x2fd43a080d50462))) (q (q (w 0x2c00280f90e5a 0x4001814b000b 0x1400780088033 0x2600080190006) (w 0x76197805f0b8d 0x1400c80130012 0xe000800b0006 0xd7402a8c5b0145)) (q (w 0x17405281d912b6 0x34003867b024e 0x26344865b0022 0x5c34785030249) (w 0x400186430012 0x76434040098016 0x256c02a80730372 0x5c09d81230b96)))) (q (q (q (w 0x4e339800d000e 0x86402a814d01d1 0x2a4035895b06ba 0x5e008800d0462) (w 0xaf415f80d90401 0x5c2e581270cf6 0x1a2400780130012 0xc000800b0cb6)) (q (w 0x4c004801706b2 0x4001865b0d12 0x1862000c00f0016 0x2f5402d8b01005a) (w 0x16c00d40038152 0x127c00040098152 0x222a00bc24d0027 0x3640d5401980ae))) (q (q (w 0x6c3a0872c8037 0x33400582a50182 0x1d0400a80a48037 0x5607982a501b2) (w 0x200ec0f50039 0x127c104401f8172 0x965fa80010176 0x66a015c0390b25)) (q (w 0x5c01280870a0e 0x83440c4025803e 0x2fd4012828f016e 0x2042c44025803e) (w 0x199432787f9041a 0xc1428280bb011a 0xa4007800b031e 0x9600b801f004a))))) (q (q (q (q (w 0xa401280270305 0x358a009c013002e 0x344c68c85c3017a 0x364009800f007a) (w 0x9605d8290802f 0xb40578b310141 0x374045811b048a 0x5c01e80d70136)) (q (w 0x4c0128087001e 0x1c8200bc0d90e82 0x4c06c8017004a 0x5c41a9890e802f) (w 0x7841138aa312b6 0x96009800f0176 0x240a004cbd50011 0x4dc0e78341008a))) (q (q (w 0x97407f8601036e 0x87c085826904ce 0x6406480031b92 0x9b42e18d6305b6) (w 0x37c2c38d131a32 0x3c000800b0172 0xf40128087002e 0x89c0828d648007)) (q (w 0x35b439085fb0176 0x2c00b80030de6 0x3462001c013001e 0x3246e4858705ee) (w 0xbc07a80b9007a 0x5e00080030016 0xd424988c717a1 0xa64037816d1aca)))) (q (q (q (w 0x3d40f08227055a 0x1824007800b0636 0x1c8405d80010026 0x424f8003002e) (w 0x2c00a801a8007 0x65200ac003109a 0x2c00a80f90012 0xbc00e40098006)) (q (w 0x400580090636 0x260cd80038006 0x5605d822703e1 0x5404385090011) (w 0x2c24f8b650cca 0x4c0018001001e 0x2cc4656802a8017 0x5e34d831d037e))) (q (q (w 0x8bc263849505e1 0x5240e981c308ee 0xbcc09f82a90806 0x1f200cc0ef05ae) (w 0x646a780f1007e 0x5c6e1828b0b66 0x193c34d86bb02e6 0x21c0048dd10a12)) (q (w 0x2e424f8b65002a 0x40098029001e 0x160058003000a 0x260008003025a) (w 0xf401980211ba1 0x2d9400a80090016 0x14014814b093e 0x3c0008003003e)))))) (q (q (q (q (w 0xac04340038026 0xa40068011169e 0xc003802d0d1e 0x424f80030cf6) (w 0x140c88124800b 0x340088007001e 0x6000849f0006 0x7ac000400381da)) (q (w 0x1e0638000800b 0x2004c17b0001 0x90c000400b81ee 0x3e1238000801b) (w 0x2008c16b0001 0x25c0004013945a 0x5e0278000802b 0x200cc1c50001))) (q (q (w 0x94c000401b908a 0x7e0238000803b 0x2010ca9d0001 0x1405f40018f7e) (w 0x53c00b40058086 0x1401e4025845e 0xaec1128016800b 0x1e01280070352)) (q (w 0x1600e87210009 0x240038b410001 0x64006801e8003 0x1401180010036) (w 0x7c007400183b2 0x43a002c0010ad6 0x45400d80210416 0xcdc053800b0082)))) (q (w 0x4008804311ca 0x40e880050003 0xafc000c0150006 0x4c15e80008007) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h91 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1328 82),(R u109 Z2362 109),Z3985⟩,⟨Z402,Z1539,Z2697,Z4092⟩,⟨(R Z720 u80 80),(R u98 Z1839 98),(R u63 Z3023 63),(R Z720 u80 80)⟩,⟨(R Z1074 u117 117),(R u98 Z2145 98),(R u63 Z3272 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1421 91),Z2446,Z4018⟩,⟨Z512,(R Z1631 u160 160),(R u127 (R u119 Z2840 119) 127),Z4111⟩,⟨Z793,Z1955,Z3112,Z793⟩,⟨(R u119 Z1159 119),(R (R Z2217 u111 111) u123 123),Z3900,(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1446,(R u34 (R u18 Z2551 18) 34),Z4051⟩,⟨Z595,(R u98 (R u65 Z1695 65) 98),(R u119 Z2895 119),Z4138⟩,⟨(R u82 Z907 82),Z2016,Z3184,(R u82 Z907 82)⟩,⟨Z1202,Z2257,Z3921,Z1202⟩⟩,⟨⟨Z332,Z1507,(R u119 Z2632 119),Z4070⟩,⟨(R u109 Z653 109),Z1780,Z2965,(R Z4159 u117 117)⟩,⟨(R u82 Z999 82),Z2056,(R u63 Z3235 63),(R u82 Z999 82)⟩,⟨(R Z1259 u27 27),(R u109 Z2311 109),Z3942,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1369 91),Z2367,Z3992⟩,⟨(R u65 Z434 65),Z1545,(R (R Z2721 u55 55) u181 181),Z4096⟩,⟨(R u79 Z761 79),(R u109 Z1880 109),(R u63 Z3035 63),(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3488,(R u82 Z1113 82)⟩⟩,⟨⟨Z175,(R u91 Z1426 91),(R Z2459 u176 176),Z4022⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 (R u119 Z2852 119) 127),Z4116⟩,⟨Z797,(R (R Z1983 u55 55) u167 167),(R (R Z3119 u123 123) u128 128),Z797⟩,⟨Z1167,(R (R Z2222 u111 111) u123 123),Z3905,Z1167⟩⟩,⟨⟨Z281,(R Z1471 u157 157),(R u98 (R u82 Z2586 82) 98),Z4056⟩,⟨(R Z614 u80 80),(R u98 Z1732 98),Z2912,(R Z4143 u117 117)⟩,⟨(R u82 Z914 82),Z2025,(R Z3201 u190 190),(R u82 Z914 82)⟩,⟨Z1214,Z2262,Z3926,Z1214⟩⟩,⟨⟨(R u79 Z340 79),Z1514,(R Z2644 u123 123),Z4075⟩,⟨(R u79 Z658 79),Z1792,Z2992,Z4163⟩,⟨(R u82 Z1009 82),Z2060,(R u63 Z3240 63),(R u82 Z1009 82)⟩,⟨(R u91 Z1273 91),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3948,(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u91 Z1388 91) u95 95),Z2371,Z4004⟩,⟨(R u65 Z446 65),Z1552,Z2755,Z4101⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1932 98),Z3079,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3641,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u91 Z1430 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4027⟩,⟨(R u91 (R u79 Z550 79) 91),Z1659,(R (R Z2881 u55 55) u184 184),Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),(R u119 Z1990 119),(R Z3123 u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2233,Z3911,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1494 u95 95),(R (R Z2615 u55 55) u179 179),(R Z4060 u117 117)⟩,⟨Z618,(R u98 Z1739 98),Z2947,Z4150⟩,⟨(R u91 Z951 91),Z2042,Z3223,(R u91 Z951 91)⟩,⟨Z1223,Z2268,Z3931,Z1223⟩⟩,⟨⟨(R u79 Z346 79),Z1529,Z2678,Z4079⟩,⟨(R u109 Z664 109),(R u34 Z1810 34),Z2998,Z4167⟩,⟨Z1023,(R u109 Z2096 109),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1023⟩,⟨Z1286,Z2342,Z3954,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u91 Z1392 91) u95 95) u123 123),(R u63 Z2388 63),Z4010⟩,⟨(R u65 Z452 65),Z1606,Z2799,Z4107⟩,⟨Z789,(R u98 Z1943 98),(R Z3093 u188 188),Z789⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2193 u171 171),Z3866,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1437,Z2499,Z4031⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1669 1) 34),(R u119 Z2888 119),Z4134⟩,⟨(R u82 Z901 82),(R u119 Z2000 119),(R u63 Z3135 63),(R u82 Z901 82)⟩,⟨Z1189,Z2253,Z3915,Z1189⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1499 u95 95) u125 125),Z2624,Z4064⟩,⟨(R u109 (R u79 Z648 79) 109),Z1746,(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨(R u91 Z963 91),Z2052,(R (R Z3227 u125 125) u128 128),(R u91 Z963 91)⟩,⟨Z1227,Z2273,Z3936,Z1227⟩⟩,⟨⟨Z385,Z1534,Z2691,Z4085⟩,⟨Z716,(R u98 Z1829 98),Z3015,Z716⟩,⟨Z1057,Z2106,(R u63 Z3268 63),Z1057⟩,⟨(R u82 Z1319 82),(R u109 Z2357 109),Z3958,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R u109 Z2363 109),Z3986⟩,⟨(R Z403 u80 80),Z1540,Z2699,(R Z4093 u117 117)⟩,⟨(R Z721 u80 80),(R u98 Z1840 98),(R u63 Z3024 63),(R Z721 u80 80)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),(R u63 Z3273 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1423 91),(R Z2456 u176 176),Z4019⟩,⟨(R u79 Z539 79),Z1643,(R u127 (R u119 Z2841 119) 127),Z4112⟩,⟨Z794,Z1958,Z3113,Z794⟩,⟨Z1161,(R Z2218 u111 111),Z3902,Z1161⟩⟩,⟨⟨Z244,Z1447,(R u34 (R u18 Z2561 18) 34),Z4052⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),Z2897,Z4139⟩,⟨(R u82 Z909 82),Z2019,(R Z3198 u190 190),(R u82 Z909 82)⟩,⟨Z1210,Z2258,Z3922,Z1210⟩⟩,⟨⟨Z333,Z1509,(R u119 Z2633 119),Z4072⟩,⟨(R u109 Z654 109),Z1781,Z2966,(R Z4160 u117 117)⟩,⟨(R u82 Z1000 82),Z2057,(R u63 Z3236 63),(R u82 Z1000 82)⟩,⟨(R u91 Z1262 91),(R u109 Z2320 109),Z3943,(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1370 91),Z2368,Z3994⟩,⟨(R u65 Z437 65),Z1546,(R (R Z2722 u55 55) u181 181),Z4098⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u109 Z1887 109),Z3071,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3496,(R u82 Z1114 82)⟩⟩,⟨⟨Z184,(R u91 Z1427 91),(R Z2460 u176 176),Z4023⟩,⟨(R u79 Z545 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u119 (R Z2855 u117 117) 119),Z4117⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1984 u55 55) u167 167),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1168 119),Z2223,Z3906,(R u119 Z1168 119)⟩⟩,⟨⟨Z283,Z1479,(R u98 (R u82 Z2587 82) 98),Z4057⟩,⟨Z615,(R u98 Z1735 98),(R Z2933 u185 185),(R Z4144 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3220,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1216,Z2265,Z3927,Z1216⟩⟩,⟨⟨(R u79 Z341 79),Z1516,Z2647,Z4076⟩,⟨(R u109 (R u79 Z659 79) 109),Z1794,Z2994,Z4164⟩,⟨(R u82 Z1010 82),Z2064,(R u63 Z3242 63),(R u82 Z1010 82)⟩,⟨(R u91 Z1274 91),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3949,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2374,Z4005⟩,⟨(R u65 Z447 65),(R u63 Z1557 63),Z2793,Z4102⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1936 98),Z3080,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2170,Z3756,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1432,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4028⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u184 184),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),(R u119 Z1994 119),(R u63 Z3125 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2242,Z3912,Z1182⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u179 179),Z4061⟩,⟨(R u79 Z645 79),(R u98 Z1740 98),Z2948,Z4152⟩,⟨(R u91 Z952 91),Z2045,(R (R Z3224 u125 125) u128 128),(R u91 Z952 91)⟩,⟨Z1224,Z2269,Z3933,Z1224⟩⟩,⟨⟨Z349,Z1530,Z2681,Z4080⟩,⟨Z671,(R u98 Z1826 98),Z3003,Z671⟩,⟨Z1038,(R u109 Z2097 109),(R u63 Z3265 63),Z1038⟩,⟨(R u18 Z1290 18),Z2344,Z3955,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z2390 63),Z4012⟩,⟨Z455,(R Z1628 u160 160),(R Z2802 u117 117),Z4108⟩,⟨Z790,(R u98 Z1944 98),(R Z3094 u188 188),Z790⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2195 u171 171),Z3895,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1438,Z2512,Z4032⟩,⟨(R u91 (R u79 Z557 79) 91),(R u98 (R u65 Z1689 65) 98),(R u119 Z2889 119),Z4135⟩,⟨(R u82 Z902 82),(R u119 Z2003 119),(R u63 Z3137 63),(R u82 Z902 82)⟩,⟨Z1190,Z2254,Z3916,Z1190⟩⟩,⟨⟨Z329,Z1500,(R u119 Z2626 119),Z4066⟩,⟨Z650,Z1763,(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨Z966,Z2053,(R Z3229 u128 128),Z966⟩,⟨Z1228,Z2275,Z3937,Z1228⟩⟩,⟨⟨Z386,Z1535,Z2692,Z4086⟩,⟨Z717,(R u98 Z1836 98),Z3016,Z717⟩,⟨Z1063,(R u109 Z2109 109),(R u63 Z3269 63),Z1063⟩,⟨(R u82 Z1322 82),(R u109 Z2358 109),Z3959,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1331 82),(R u109 Z2364 109),Z3988⟩,⟨(R Z405 u80 80),Z1541,Z2705,(R Z4094 u117 117)⟩,⟨Z722,(R u98 Z1841 98),(R u63 Z3029 63),Z722⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),(R u63 Z3274 63),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1424 91),(R Z2457 u176 176),Z4020⟩,⟨(R u91 Z541 91),(R (R Z1653 u80 80) u95 95),(R u127 (R u119 Z2849 119) 127),Z4113⟩,⟨Z795,(R (R Z1979 u55 55) u167 167),Z3117,Z795⟩,⟨(R u119 Z1162 119),(R (R Z2219 u111 111) u123 123),Z3903,(R u119 Z1162 119)⟩⟩,⟨⟨Z276,(R Z1469 u157 157),(R u98 (R u82 Z2577 82) 98),Z4053⟩,⟨(R Z612 u80 80),(R u98 Z1730 98),Z2901,Z4140⟩,⟨(R u82 Z910 82),Z2020,(R Z3199 u190 190),(R u82 Z910 82)⟩,⟨Z1211,Z2259,Z3924,Z1211⟩⟩,⟨⟨(R u79 Z334 79),Z1510,Z2636,Z4073⟩,⟨(R u79 Z656 79),Z1789,Z2978,(R Z4161 u117 117)⟩,⟨(R u82 Z1007 82),Z2058,(R u63 Z3237 63),(R u82 Z1007 82)⟩,⟨(R u91 Z1264 91),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3945,(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1375 91),Z2369,Z3996⟩,⟨(R u65 Z440 65),Z1547,(R (R Z2726 u55 55) u181 181),Z4099⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u109 Z1893 109),Z3073,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3553,(R u82 Z1115 82)⟩⟩,⟨⟨Z187,(R u91 Z1428 91),Z2472,Z4025⟩,⟨(R u91 Z546 91),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2859,Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z1987 119),(R Z3121 u123 123),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1171 119),Z2229,Z3907,(R u119 Z1171 119)⟩⟩,⟨⟨Z287,Z1481,Z2594,Z4058⟩,⟨(R Z616 u80 80),(R u98 Z1736 98),(R Z2934 u185 185),Z4146⟩,⟨Z917,Z2039,Z3221,Z917⟩,⟨Z1217,Z2266,Z3928,Z1217⟩⟩,⟨⟨(R u79 Z343 79),Z1527,Z2652,Z4077⟩,⟨(R u109 (R u79 Z660 79) 109),Z1795,Z2995,Z4165⟩,⟨(R u82 Z1011 82),(R u109 Z2091 109),(R u63 Z3243 63),(R u82 Z1011 82)⟩,⟨(R u91 Z1277 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3950,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2375,Z4006⟩,⟨(R u65 Z449 65),(R u63 Z1562 63),Z2794,Z4103⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),Z3091,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1126,Z2178,Z3774,Z1126⟩⟩,⟨⟨(R u65 Z225 65),Z1433,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4029 u117 117)⟩,⟨(R u91 Z554 91),(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u184 184),Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),(R u119 Z1996 119),(R u63 Z3126 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1184,Z2250,(R Z3913 u117 117),Z1184⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u179 179),Z4062⟩,⟨(R u79 Z646 79),(R u98 Z1742 98),Z2958,(R Z4153 u117 117)⟩,⟨(R u91 Z960 91),Z2046,(R (R Z3225 u125 125) u128 128),(R u91 Z960 91)⟩,⟨Z1225,Z2270,Z3934,Z1225⟩⟩,⟨⟨Z353,Z1532,Z2682,Z4081⟩,⟨Z703,(R u98 Z1827 98),Z3004,Z703⟩,⟨Z1051,(R u109 Z2102 109),(R u63 Z3266 63),Z1051⟩,⟨(R u18 Z1306 18),Z2345,(R Z3956 u117 117),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,(R u63 Z2399 63),Z4014⟩,⟨(R Z509 u66 66),(R Z1629 u160 160),(R Z2804 u117 117),(R Z4109 u117 117)⟩,⟨Z791,(R u98 Z1948 98),(R Z3096 u188 188),Z791⟩,⟨(R (R Z1154 u55 55) u151 151),Z2200,Z3896,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1439,(R Z2537 u117 117),Z4033⟩,⟨(R u91 Z558 91),(R u98 (R u65 Z1692 65) 98),(R u119 Z2891 119),(R Z4136 u117 117)⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R u63 Z3139 63),(R u82 Z903 82)⟩,⟨Z1191,Z2255,Z3917,Z1191⟩⟩,⟨⟨Z330,Z1503,(R u119 Z2627 119),Z4067⟩,⟨(R u109 Z651 109),Z1777,(R Z2962 u123 123),Z4157⟩,⟨(R u82 Z997 82),Z2054,(R u63 Z3232 63),(R u82 Z997 82)⟩,⟨Z1231,(R u109 Z2307 109),Z3938,Z1231⟩⟩,⟨⟨(R Z400 u80 80),Z1536,Z2693,Z4090⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),Z3017,(R Z718 u80 80)⟩,⟨(R Z1071 u117 117),Z2114,(R u63 Z3270 63),(R Z1071 u117 117)⟩,⟨(R u82 Z1323 82),(R u109 Z2359 109),Z3960,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u82 Z1332 82),(R u109 Z2365 109),Z3991⟩,⟨(R u1 Z423 1),Z1542,Z2720,Z4095⟩,⟨(R Z723 u80 80),Z1852,(R u63 Z3030 63),(R Z723 u80 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3328,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,(R u91 Z1425 91),(R Z2458 u176 176),Z4021⟩,⟨(R u79 Z543 79),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2850 119) 127),Z4115⟩,⟨Z796,(R (R Z1982 u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z796⟩,⟨(R u119 Z1165 119),(R (R Z2221 u111 111) u123 123),Z3904,(R u119 Z1165 119)⟩⟩,⟨⟨Z277,(R Z1470 u157 157),(R u98 (R u82 Z2583 82) 98),Z4054⟩,⟨(R Z613 u80 80),(R u98 Z1731 98),(R Z2911 u128 128),Z4142⟩,⟨(R u82 Z912 82),Z2021,(R Z3200 u190 190),(R u82 Z912 82)⟩,⟨Z1213,Z2261,Z3925,Z1213⟩⟩,⟨⟨(R u79 Z335 79),Z1512,(R u119 Z2639 119),(R Z4074 u117 117)⟩,⟨(R u109 (R u79 Z657 79) 109),Z1790,Z2989,Z4162⟩,⟨(R u82 Z1008 82),Z2059,(R u63 Z3239 63),(R u82 Z1008 82)⟩,⟨(R u91 Z1265 91),(R (R u109 Z2324 109) u111 111),Z3946,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1381 91),Z2370,Z4000⟩,⟨(R u65 Z443 65),Z1551,Z2753,Z4100⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1901 u117 117),Z3075,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3639,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u91 Z1429 91),(R (R Z2482 u111 111) u128 128),Z4026⟩,⟨(R u91 Z548 91),(R (R Z1658 u80 80) u128 128),(R (R Z2880 u55 55) u184 184),(R Z4119 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1174 119),Z2230,Z3909,(R u119 Z1174 119)⟩⟩,⟨⟨Z293,Z1490,Z2596,Z4059⟩,⟨(R Z617 u80 80),(R u98 Z1737 98),(R Z2938 u185 185),Z4148⟩,⟨(R u91 Z948 91),Z2040,Z3222,(R u91 Z948 91)⟩,⟨Z1222,Z2267,Z3929,Z1222⟩⟩,⟨⟨(R u79 Z344 79),Z1528,Z2665,Z4078⟩,⟨(R u109 Z663 109),Z1796,Z2997,Z4166⟩,⟨(R u82 Z1012 82),Z2093,(R u63 Z3246 63),(R u82 Z1012 82)⟩,⟨Z1280,Z2329,Z3952,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u91 Z1391 91) u123 123),Z2381,(R Z4008 u117 117)⟩,⟨(R u65 Z450 65),(R u63 Z1568 63),Z2795,Z4105⟩,⟨Z788,(R u98 Z1942 98),(R Z3092 u188 188),Z788⟩,⟨Z1129,(R Z2191 u171 171),Z3848,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1436,Z2488,Z4030⟩,⟨(R u91 (R u79 Z555 79) 91),(R u34 (R u1 Z1668 1) 34),(R u119 Z2886 119),Z4123⟩,⟨(R u18 (R Z900 u2 2) 18),Z1997,(R u63 Z3128 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1187,Z2252,Z3914,Z1187⟩⟩,⟨⟨Z310,(R (R Z1497 u95 95) u125 125),(R u119 Z2621 119),Z4063⟩,⟨(R u79 Z647 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨(R u91 Z961 91),Z2051,(R (R Z3226 u125 125) u128 128),(R u91 Z961 91)⟩,⟨Z1226,Z2271,(R Z3935 u117 117),Z1226⟩⟩,⟨⟨Z382,Z1533,Z2690,Z4082⟩,⟨Z704,(R u98 Z1828 98),Z3013,Z704⟩,⟨Z1052,(R u109 Z2103 109),(R u63 Z3267 63),Z1052⟩,⟨(R u82 Z1316 82),(R u109 Z2356 109),Z3957,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1413,Z2435,Z4016⟩,⟨(R Z510 u66 66),(R Z1630 u160 160),(R u127 (R u119 Z2837 119) 127),Z4110⟩,⟨Z792,(R u98 Z1949 98),Z3111,Z792⟩,⟨Z1156,Z2205,Z3899,Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1440,(R Z2539 u117 117),Z4050⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),(R u119 Z2892 119),Z4137⟩,⟨(R u82 Z906 82),Z2011,Z3177,(R u82 Z906 82)⟩,⟨Z1192,Z2256,Z3918,Z1192⟩⟩,⟨⟨(R u79 Z331 79),Z1504,Z2630,Z4068⟩,⟨Z652,Z1779,(R (R Z2964 u123 123) u125 125),(R Z4158 u117 117)⟩,⟨(R u82 Z998 82),Z2055,(R u63 Z3233 63),(R u82 Z998 82)⟩,⟨Z1235,(R u109 Z2309 109),Z3939,Z1235⟩⟩,⟨⟨(R Z401 u80 80),Z1538,Z2696,Z4091⟩,⟨(R Z719 u80 80),(R u98 Z1838 98),(R u63 Z3019 63),(R Z719 u80 80)⟩,⟨(R Z1072 u117 117),(R u34 Z2131 34),(R u63 Z3271 63),(R Z1072 u117 117)⟩,⟨(R u82 Z1325 82),(R u109 Z2361 109),Z3982,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
