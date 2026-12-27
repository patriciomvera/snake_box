import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577883 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055537627226) (lf 90119) (lf 90119)) (lf 4058562945784431820814) (lf 5973385299) (lf 576525630872207422)) (node (lf 936828446616682632) (lf 94300641405253634983526424) (lf 6241869901) (lf 113259361976336)) (node (lf 32437673631771) (lf 1581240) (lf 108807751456828358694338600) (lf 136350046027806)) (node (lf 811043) (lf 7315529805) (lf 134706483716307) (lf 12483076154))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 35737416572945) (lf 1761367) (lf 3277077)) (node (lf 12013756563) (lf 279255615845777434) (lf 778319) (lf 105563317338136)) (node (lf 102815008776339) (lf 1745097) (lf 59930564976683) (lf 15435874339)) (node (lf 1026919682631073954) (lf 4058707078566841466894) (lf 8121147479) (lf 12885770304))) (node (node (lf 112709673787531) (lf 4094107701) (lf 5973401673) (lf 3293509)) (node (lf 30238650343447) (lf 68723839311917) (lf 63229100089443) (lf 10469425180)) (node (lf 121508719730829) (lf 5973352521) (lf 130307430383788) (lf 113261375242286)) (node (lf 12416524455) (lf 7583965261) (lf 4722911483303528562776) (lf 16107044931))) (node (node (lf 96217938927759) (lf 65424767508519) (lf 136903761928345) (lf 3309941)) (node (lf 3246879176145877778440) (lf 4228341807) (lf 4353927054535982596166) (lf 10940039198)) (node (lf 35736342749209) (lf 1663051) (lf 4722875450107926216784) (lf 14362001462)) (node (lf 1417261) (lf 50033618231379) (lf 16242131130) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 15436914790) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 6241820693) (lf 8658067521)) (node (lf 1204243) (lf 136901614280857) (lf 8389369941) (lf 126453501706256)) (node (lf 32437673615371) (lf 680003) (lf 136904835915977) (lf 1335350)) (node (lf 1859747) (lf 13758980237) (lf 68727597867123) (lf 131953878499386))) (node (node (node (lf 10403029131) (lf 16107044970) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 4353854988144777674774) (lf 3326245)) (node (lf 10182981059645553156114) (lf 12550758555) (lf 6376087583) (lf 117657945423896)) (node (lf 120409073901723) (lf 1630279) (lf 495455339820105802) (lf 16107462768)) (node (lf 56628540203047) (lf 113813078204559) (lf 7986896951) (lf 12885917760))) (node (node (lf 112711552868493) (lf 12685058227) (lf 8120901717) (lf 3244363)) (node (lf 30238650327047) (lf 106115557187741) (lf 1089996469384528034) (lf 13087506460)) (node (lf 990895282651873420) (lf 7047028745) (lf 7584210991) (lf 15369355310)) (node (lf 15637749897) (lf 7583965201) (lf 136905641238745) (lf 16643981379))) (node (node (lf 113810124955787) (lf 4353710855362368028694) (lf 1117012018828214424) (lf 3187075)) (node (lf 119309428007063) (lf 4228243487) (lf 128108608413863) (lf 105563719991326)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 16175169768) (lf 15435874358)) (node (lf 12684992683) (lf 102158438002440724053245970) (lf 576529479565541436) (lf 15369683030)))) (node (node (node (node (lf 106663500726410) (lf 16108003440) (lf 106663500726410) (lf 106663500726410)) (lf 26941189365777) (lf 16443416787) (lf 1056881)) (node (lf 5570453523) (lf 136901614182553) (lf 8389369885) (lf 136349106503696)) (node (lf 87421711769739) (lf 1728707) (lf 132506789159081) (lf 12886237248)) (node (lf 1417379) (lf 15906611405) (lf 112434676543674628493180980) (lf 12885450816))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3162419)) (node (lf 99516339626131) (lf 35738222026797) (lf 6376071249) (lf 10201415704)) (node (lf 8043618172539944263818) (lf 127007486189767) (lf 1941613) (lf 16644333688)) (node (lf 95668787273890) (lf 114363102445710) (lf 113038991888536552793096246) (lf 14362894422))) (node (node (lf 1171471) (lf 12416622741) (lf 8120901657) (lf 3318163)) (node (lf 118208171548823) (lf 106115557073053) (lf 958565) (lf 15369207836)) (node (lf 87421510402190) (lf 13490512009) (lf 7449927759) (lf 133052584837166)) (node (lf 90068884478223274941366282) (lf 114912858284177) (lf 136905574121656) (lf 117661569302606))) (node (node (lf 927828394321764490) (lf 66524279136309) (lf 423388948615217178) (lf 86871082516496)) (node (lf 119309428007049) (lf 4722659250934311747632) (lf 1044962122311188646) (lf 117658348077086)) (node (lf 4362346525) (lf 120410282221707) (lf 1990771) (lf 16643981366)) (node (lf 15906349229) (lf 120410819158163) (lf 1056863) (lf 133055269191766)))) (node (node (node (node (lf 110511187435657) (lf 16644874360) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 16443482325) (lf 3187075)) (node (lf 14161191059) (lf 1531963) (lf 121510666338460) (lf 10939990040)) (node (lf 120407060603027) (lf 1646787) (lf 9150666052578913616040) (lf 13825761358)) (node (lf 1876137) (lf 1695823) (lf 1103514964915290292) (lf 119859653066816))) (node (node (node (lf 13624500363) (lf 16241361010) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105250) (lf 118761685827734) (lf 3178821)) (node (lf 117110136348821) (lf 33539064438813) (lf 576512435524599840) (lf 10201563160)) (node (lf 103914386186389) (lf 1035941177416278210) (lf 68726792233005) (lf 102266258800686)) (node (lf 3825606697) (lf 5436465225) (lf 66528440164409) (lf 15435874371))) (node (node (lf 43433863667727) (lf 16443154581) (lf 136903762043081) (lf 3309929)) (node (lf 117658348617879) (lf 4362592311) (lf 2007269) (lf 133051376877596)) (node (lf 10671538318) (lf 15638143177) (lf 62129856946257) (lf 12885426230)) (node (lf 102816082649227) (lf 1080978823360118984) (lf 1121530463204868280) (lf 126457662455886))) (node (node (lf 114908697059469) (lf 66524279136297) (lf 14698504347) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 12953551032) (lf 66528037642343) (lf 126454441230366)) (node (lf 4362346513) (lf 981897982089117834) (lf 531488535422320690) (lf 13087752250)) (node (lf 61026184060971) (lf 8929206034056162730178) (lf 974911) (lf 15369715802))))) (node (node (node (node (node (lf 155655) (lf 136354072559706) (lf 155655) (lf 155655)) (lf 4058562945234340462606) (lf 7852433491) (lf 8658067577)) (node (lf 114358941237388) (lf 94300641436780481642561560) (lf 8389369947) (lf 117657408552976)) (node (lf 50029859676187) (lf 1597507) (lf 136905372803303) (lf 10604216350)) (node (lf 1368227) (lf 14027432139) (lf 16309313747) (lf 15369453626))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 62126769446953) (lf 65426915254355) (lf 3178789)) (node (lf 14161240211) (lf 12685107379) (lf 778271) (lf 10201096216)) (node (lf 120407194820755) (lf 1876169) (lf 61030076801099) (lf 15436374118)) (node (lf 1368103) (lf 4058707078016750108686) (lf 8121147447) (lf 131954281152576))) (node (node (lf 95118293049483) (lf 7852204085) (lf 8120901719) (lf 3342661)) (node (lf 47830836387863) (lf 68723839311901) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 846763051944411276) (lf 7047094345) (lf 7584211051) (lf 117659421818926)) (node (lf 11342766217) (lf 5436448785) (lf 4722911483303528562744) (lf 16107724912))) (node (node (lf 113810124972175) (lf 65424633258023) (lf 1117012018962530504) (lf 3162487)) (node (lf 84122774184073) (lf 4228341791) (lf 4353927053985891008550) (lf 95668115193886)) (node (lf 2214846489) (lf 58829979623499) (lf 4722875450107926020144) (lf 14630469686)) (node (lf 3288703019) (lf 63227757764691) (lf 68727329235005) (lf 13825441870)))) (node (node (node (node (lf 1597579) (lf 868453) (lf 1597579) (lf 1597579)) (lf 11745443982) (lf 7852433429) (lf 8658034801)) (node (lf 1812111379) (lf 106115288604825) (lf 6241820701) (lf 9664544784)) (node (lf 50029859659787) (lf 811075) (lf 136904835915945) (lf 12482723875)) (node (lf 434221) (lf 14832771277) (lf 68727597867093) (lf 133053390143546))) (node (node (node (lf 11476770955) (lf 16241279082) (lf 11476770955) (lf 11476770955)) (lf 32439284424723) (lf 4353854987594686316566) (lf 3162407)) (node (lf 86321931657363) (lf 846779546229620890) (lf 6376054863) (lf 119856968712216)) (node (lf 120409073868947) (lf 56630687948871) (lf 495455339820105770) (lf 16241279011)) (node (lf 56628003266567) (lf 114363102478534) (lf 7986798679) (lf 13825065027))) (node (node (lf 112711552966797) (lf 12148170901) (lf 5973385241) (lf 3162451)) (node (lf 47832447049751) (lf 103916399665309) (lf 827491) (lf 113260167282716)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 7449960551) (lf 126455514972206)) (node (lf 1400875) (lf 132505178595533) (lf 136905641107641) (lf 16644595832))) (node (node (lf 113811198697611) (lf 4353710854812276670486) (lf 1794139) (lf 3219847)) (node (lf 101715094446217) (lf 1581121) (lf 127008828350631) (lf 10603749406)) (node (lf 2214830105) (lf 99740291233316286277107722) (lf 16175169744) (lf 868406)) (node (lf 11611234445) (lf 120410953392339) (lf 576529479028670524) (lf 126458199326806)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 14832836821) (lf 8657969217)) (node (lf 10134659219) (lf 864792845361676440) (lf 121510733455517) (lf 9664692240)) (node (lf 102815008792731) (lf 1859779) (lf 136904835670185) (lf 548899)) (node (lf 1482915) (lf 14832738445) (lf 136905641320661) (lf 13087801408))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 118211661586583) (lf 3211577)) (node (lf 99516339658901) (lf 35738222026781) (lf 6241853473) (lf 131951596797976)) (node (lf 8043618171440365453450) (lf 127008023060679) (lf 68727060930667) (lf 1015843)) (node (lf 126455112851618) (lf 113813011087502) (lf 2039929) (lf 14630469699))) (node (node (lf 25840603766799) (lf 16443187381) (lf 103972048106303450790821912) (lf 3162467)) (node (lf 118208171532435) (lf 864795044787683500) (lf 1876195) (lf 126454307012636)) (node (lf 87421510402190) (lf 14564335817) (lf 7449927727) (lf 136351119769646)) (node (lf 102816082665643) (lf 132505178595473) (lf 136905573990584) (lf 119860592590926))) (node (node (lf 927837190414786698) (lf 35737953558569) (lf 423388398255423514) (lf 10939924496)) (node (lf 828746454143238280) (lf 4722659250934311747616) (lf 127558852591782) (lf 119857371365406)) (node (lf 35736342700049) (lf 120410416439435) (lf 64329148424243) (lf 1015862)) (node (lf 15906218125) (lf 133605361377491) (lf 1056831) (lf 136353804124246)))) (node (node (node (node (lf 110512261177481) (lf 1015909) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688721) (lf 14832803989) (lf 3326211)) (node (lf 10403111059) (lf 279256166205636650) (lf 121510666272924) (lf 95667712540696)) (node (lf 102814874558603) (lf 1679555) (lf 61030211084387) (lf 14362632278)) (node (lf 1482925) (lf 61028331806795) (lf 1117027413064843444) (lf 12885729344))) (node (node (node (lf 7453250302387237781643) (lf 16644014200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1089970077883973778) (lf 118211594469526) (lf 3195205)) (node (lf 954862087250813074) (lf 68723570860077) (lf 576512435256164384) (lf 86871887822876)) (node (lf 103914386186381) (lf 1035945575462789314) (lf 110016382146554406048989228) (lf 105564793733166)) (node (lf 7046832169) (lf 7583965263) (lf 66528306077785) (lf 15436636262))) (node (node (lf 87420906365067) (lf 9002857885867424759956) (lf 119311441666201) (lf 3342697)) (node (lf 117658348609682) (lf 4362592303) (lf 1892455) (lf 136349911810076)) (node (lf 87421510402190) (lf 14564270217) (lf 62129856946225) (lf 548918)) (node (lf 837765199746654370) (lf 941365585509941392) (lf 1990875) (lf 13825294414))) (node (node (lf 114908697059465) (lf 66524279136281) (lf 990912328639266970) (lf 105562780467216)) (node (lf 972878684850667656) (lf 12953551032) (lf 62129454243913) (lf 10604068894)) (node (lf 319523) (lf 1679437) (lf 531487984525656114) (lf 113262180548666)) (node (lf 61026184060967) (lf 8043744303020015894674) (lf 909407) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630748250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 7852466261) (lf 8658067569)) (node (lf 114358941237384) (lf 106115288703129) (lf 6241869853) (lf 119856431841296)) (node (lf 50031738724379) (lf 581699) (lf 132506789404873) (lf 11678277678)) (node (lf 1400995) (lf 14832738507) (lf 1099011914909499570) (lf 126456320278586))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 62126769446929) (lf 4353854988144777773126) (lf 3195173)) (node (lf 14161436819) (lf 103916399583387) (lf 6376087639) (lf 13087473688)) (node (lf 102815008776331) (lf 1745101) (lf 61030076801067) (lf 868387)) (node (lf 56628003282983) (lf 114912858300615) (lf 7986896999) (lf 133053792796736))) (node (node (lf 95118293082253) (lf 7852236853) (lf 5973401625) (lf 3211591)) (node (lf 47832447000599) (lf 106115557187765) (lf 106994141352965631956762658) (lf 105563585773596)) (node (lf 990878240020267148) (lf 5436416009) (lf 7584211047) (lf 119858445107246)) (node (lf 15637749927) (lf 7583965257) (lf 4722911483303528431672) (lf 16241279043))) (node (node (lf 113811198713999) (lf 4353710855362368127014) (lf 977398781112287384) (lf 3211639)) (node (lf 101715094462613) (lf 4228309039) (lf 128108608643271) (lf 10603642910)) (node (lf 2214846481) (lf 58829979639883) (lf 4722875450107657584688) (lf 827446)) (node (lf 4094042157) (lf 63228026216531) (lf 576529479565672540) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 1876074) (lf 1335443) (lf 1335443)) (lf 11745411214) (lf 14564368595) (lf 1056889)) (node (lf 3422724115) (lf 136902151184553) (lf 8389369933) (lf 131951059927056)) (node (lf 50031738740763) (lf 1630403) (lf 136905372803273) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 68727597867061) (lf 136351925076026))) (node (node (node (lf 13624254603) (lf 16643981418) (lf 13624254603) (lf 13624254603)) (lf 63225878470707) (lf 119311441748167) (lf 3309863)) (node (lf 99516071190675) (lf 1548349) (lf 6376054815) (lf 15369175064)) (node (lf 120409073868939) (lf 98531217821732469624815622) (lf 495455339819909162) (lf 16241680498)) (node (lf 88859811084653856798556166) (lf 936862535504150670) (lf 7986798647) (lf 13826023502))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 8120901705) (lf 3277139)) (node (lf 87421443301523) (lf 103916399599773) (lf 860261) (lf 117658213859356)) (node (lf 990895282651824268) (lf 14564270279) (lf 7449960527) (lf 11677810734)) (node (lf 58827831877675) (lf 114912858316945) (lf 136904835801273) (lf 1015875))) (node (node (lf 113811198828687) (lf 1515577) (lf 423388948615282762) (lf 83572547584016)) (node (lf 119307280490633) (lf 35738222010417) (lf 127558852821190) (lf 13087522846)) (node (lf 35736342732817) (lf 120410416455883) (lf 16175136976) (lf 16107044918)) (node (lf 15906218155) (lf 133605092925651) (lf 1056887) (lf 14362165334)))) (node (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 16443449557) (lf 1056833)) (node (lf 10403094675) (lf 1116998273120764072) (lf 121510733389981) (lf 85772107743256)) (node (lf 120407194837147) (lf 598083) (lf 8855486620552901755048) (lf 1597603)) (node (lf 1417385) (lf 15906480269) (lf 136905641320629) (lf 113262583201856))) (node (node (node (lf 11476885643) (lf 16107143280) (lf 11476885643) (lf 11476885643)) (lf 133602810945683) (lf 118761685926086) (lf 3277113)) (node (lf 117108525703317) (lf 68723839311931) (lf 576512435524665424) (lf 133051108442136)) (node (lf 8043618172539877081226) (lf 127008023109831) (lf 68726792478797) (lf 1335420)) (node (lf 126455515504802) (lf 1712209) (lf 66528440393817) (lf 14631329882))) (node (node (lf 43432789811215) (lf 12685058197) (lf 136903762043093) (lf 3309923)) (node (lf 86871620378770) (lf 851282596235411612) (lf 1908965) (lf 10469851164)) (node (lf 10671571094) (lf 15638077641) (lf 7449731119) (lf 11677958190)) (node (lf 96218878664843) (lf 132505178579089) (lf 1121530463204868280) (lf 13825253454))) (node (node (lf 1187857) (lf 35737953558553) (lf 14832853203) (lf 95667175669776)) (node (lf 972861642219094152) (lf 4722659250934311682080) (lf 127008761233574) (lf 10604027934)) (node (lf 2214797329) (lf 927853687049044106) (lf 531488535422451794) (lf 105565599039546)) (node (lf 1062952877763674252) (lf 120410953375891) (lf 974959) (lf 14362312790)))) (node (node (node (node (lf 109962438246537) (lf 1876092) (lf 109962438246537) (lf 109962438246537)) (lf 35737416605713) (lf 16443416725) (lf 3350935)) (node (lf 12013723795) (lf 279256166205636634) (lf 778331) (lf 10200989720)) (node (lf 120407060603019) (lf 1745091) (lf 61030211084363) (lf 14631067738)) (node (lf 1876141) (lf 4058707078566841499718) (lf 8121147507) (lf 15369502784))) (node (node (lf 86321394720907) (lf 3825639475) (lf 1777753) (lf 3227973)) (node (lf 954862087519248530) (lf 68723570860061) (lf 576511335744536608) (lf 10940022812)) (node (lf 103914386137229) (lf 5436416071) (lf 132507057627309) (lf 11677491246)) (node (lf 7046897705) (lf 5436465169) (lf 66528305946681) (lf 868419))) (node (node (lf 96216999387275) (lf 65424767508531) (lf 136903762043033) (lf 3309933)) (node (lf 1253401) (lf 4362592287) (lf 61029942616135) (lf 10469998620)) (node (lf 2214846493) (lf 15638012041) (lf 62129856913489) (lf 1597494)) (node (lf 783720904639398026) (lf 1080978823225868432) (lf 1990843) (lf 131955220676686))) (node (node (lf 79724123619464) (lf 66524816023577) (lf 1810525) (lf 9664225296)) (node (lf 972878684850651272) (lf 12953551032) (lf 66528037642313) (lf 131951999451166)) (node (lf 352291) (lf 5436448843) (lf 16443662563) (lf 117660227125306)) (node (lf 4058562945784431853606) (lf 8929188018558074372242) (lf 909375) (lf 14630600794))))) (node (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 11745444006) (lf 7852499029) (lf 1056893)) (node (lf 114358941221000) (lf 136902151184565) (lf 68725718605853) (lf 15369109520)) (node (lf 32437673615379) (lf 614467) (lf 132506789404841) (lf 442403)) (node (lf 1466531) (lf 15906480331) (lf 2007157) (lf 12483117114))) (node (node (node (lf 9597722763) (lf 15436054630) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 4353854988144777773078) (lf 3227941)) (node (lf 7748434236364146507923) (lf 12685107371) (lf 6376087631) (lf 113259898847256)) (node (lf 120407194820747) (lf 1026937276964864194) (lf 61030076604459) (lf 1335402)) (node (lf 30239724199943) (lf 114912858267791) (lf 7986896983) (lf 136352327729216))) (node (node (lf 112710479126669) (lf 12416622771) (lf 66526426882073) (lf 3162443)) (node (lf 30238650327059) (lf 106115557187757) (lf 1035953273856082082) (lf 10469531676)) (node (lf 990895282651873428) (lf 7047159881) (lf 7584211023) (lf 11677769774)) (node (lf 15637881001) (lf 5436416017) (lf 4722911483302723125304) (lf 16241942642))) (node (node (lf 96217938911371) (lf 4353710855362368126998) (lf 1117012018962432152) (lf 3252619)) (node (lf 101715094462601) (lf 4228309023) (lf 128108608643239) (lf 102265185058846)) (node (lf 4362346527) (lf 58829979607051) (lf 132506990739664) (lf 1876022)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 576529479565672508) (lf 14362124374)))) (node (node (node (node (lf 1597587) (lf 16107044965) (lf 1597587) (lf 1597587)) (lf 96218677297294) (lf 14832804051) (lf 8658034753)) (node (lf 5570256915) (lf 136902151184537) (lf 6241755165) (lf 133050571571216)) (node (lf 87421711769747) (lf 1663171) (lf 136905372803241) (lf 12885426211)) (node (lf 1384611) (lf 14027432077) (lf 112434528969722038816768052) (lf 12483264570))) (node (node (node (lf 10403045515) (lf 1015914) (lf 10403045515) (lf 10403045515)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3244331)) (node (lf 117108257235091) (lf 35738222026805) (lf 6375989279) (lf 126454038577176)) (node (lf 8043618172539944263826) (lf 118211393167559) (lf 495454789460115498) (lf 16643981347)) (node (lf 127005338443943) (lf 114363102478478) (lf 7986667575) (lf 14362001475))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 5973286937) (lf 3211609)) (node (lf 118207768879251) (lf 106115557138589) (lf 893029) (lf 119857237147676)) (node (lf 1302559) (lf 15638012103) (lf 7449960495) (lf 131953073193006)) (node (lf 58827831894059) (lf 132505178595529) (lf 136905574121688) (lf 1597564))) (node (node (lf 783713206245908618) (lf 35737953558581) (lf 423388948615282714) (lf 85771570872336)) (node (lf 119309428007061) (lf 35738221944865) (lf 127558852821158) (lf 113260301500446)) (node (lf 2214830097) (lf 113813212455051) (lf 132506990739664) (lf 16241279030)) (node (lf 12684992653) (lf 118211795902611) (lf 1056879) (lf 131955757547606)))) (node (node (node (node (lf 92919001391241) (lf 16643981413) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 14564368533) (lf 3162371)) (node (lf 12013707411) (lf 1116994424494424216) (lf 121510666338508) (lf 86871619387416)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 13825064995)) (node (lf 1482921) (lf 8707854109071898132620) (lf 136905641074869) (lf 117660629778496))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 837768498751226002) (lf 118761685926038) (lf 3350935)) (node (lf 117110136316053) (lf 68723570860085) (lf 576512435524665376) (lf 136349643374616)) (node (lf 1286173) (lf 963883583378350274) (lf 68726792478765) (lf 11677384750)) (node (lf 3825541159) (lf 5436465229) (lf 66528440393785) (lf 1876163))) (node (node (lf 43433863553039) (lf 16443220149) (lf 119311441764505) (lf 3211625)) (node (lf 117657945956498) (lf 4362592315) (lf 1941733) (lf 131951865233436)) (node (lf 10671571086) (lf 14027399305) (lf 1974385) (lf 12482723894)) (node (lf 102815948431499) (lf 132505178546321) (lf 136904768684216) (lf 15369617486))) (node (node (lf 79724190736521) (lf 66524816023607) (lf 14698569931) (lf 9664118800)) (node (lf 972878684850667668) (lf 4722659250934043246624) (lf 1908841) (lf 15369224222)) (node (lf 4362346521) (lf 981896882577490058) (lf 531488535422451762) (lf 12482797626)) (node (lf 1433647) (lf 133605092909203) (lf 974943) (lf 14630559834)))) (node (node (node (node (lf 109962438312073) (lf 15435907174) (lf 109962438312073) (lf 109962438312073)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3178773)) (node (lf 14161207443) (lf 279256166205571098) (lf 778327) (lf 102264782405656)) (node (lf 120409073885339) (lf 1679561) (lf 61030211084331) (lf 1876131)) (node (lf 1876149) (lf 4058707078566841499662) (lf 8121147495) (lf 126456722931776))) (node (node (lf 95117487743115) (lf 7852171315) (lf 5973401685) (lf 3260741)) (node (lf 1237015) (lf 68723839311925) (lf 1859683) (lf 95667980976156)) (node (lf 121508719730837) (lf 7047028807) (lf 131957302001836) (lf 13087653934)) (node (lf 7046766601) (lf 62127843434513) (lf 66527500640313) (lf 1597546))) (node (node (lf 113809185431691) (lf 31339772698647) (lf 136903762026649) (lf 3285391)) (node (lf 3246879176145877778452) (lf 4228341815) (lf 61029808365639) (lf 10603487262)) (node (lf 18144022437905) (lf 8560262142083443769480) (lf 62129856716849) (lf 13825065014)) (node (lf 837764100167843978) (lf 1728595) (lf 1794235) (lf 133054732320846))) (node (node (lf 936828446616682632) (lf 66524279021593) (lf 6241869909) (lf 13087408144)) (node (lf 1269787) (lf 1581244) (lf 108807456308923179341512744) (lf 133051511095326)) (node (lf 417827) (lf 6241787981) (lf 16443662547) (lf 119859250413626)) (node (lf 4058562945784431853582) (lf 8929206032956583854226) (lf 778303) (lf 131956025983066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f610d82250e75 0x20f433a82190cf5 0x20fe1a98326907b 0x21061d9834b075d) (w 0x210e41085490e95 0x210c2a285530e9d 0x211610b82f69087 0x1aca423c4510d5d)) (q (w 0xeba424c83308a2 0x2092425c065079a 0x89417b4847908e 0x116c193484d84ea) (w 0x13e42cf85c0909f 0xb6c16c873690a3 0x215625184ba90a7 0x9dc132485782ce))) (q (q (w 0x71428c485985b2 0x21761c1883e90b7 0xf44193485f8762 0xdbc1934861879a) (w 0x2196194842490c7 0x1b5a433c21905ed 0x1702434c7ff090a 0x5d425d486b89ee)) (q (w 0xb9c374486d8792 0xb643ab486f8eb2 0x152c410487185ae 0x127c3f248738a86) (w 0x16843a14875893a 0x16bc3b848778ea6 0x168c3b048798b42 0xeca43dc8790fe6)))) (q (q (q (w 0x168c3b4485f90be 0x16b4412487d8b3e 0x1bca43fc87d0ee2 0x1592440c49d0946) (w 0x16fe17b84bb0b7e 0x220e3f283350ff5 0x145a318c6690c61 0xbc2442c34f09d2)) (q (w 0x94c2cd4887856a 0x15b41c685689113 0xd2c1a984389117 0x223e1238236911b) (w 0x59c448c2b505e5 0x140c2b448938c0e 0x225e22e85d6912b 0x68244cc2dd05e9))) (q (q (w 0x3440ac489b850a 0x227e0688154913b 0x1d82450c6e30e86 0x1f42451c15501a2) (w 0x5540ab80d100da 0x229e0368156914b 0x22a63d8871b0021 0x22ae39b806d0ebd)) (q (w 0x1c24456c0670021 0x1d52457c7370eba 0x22b639a87cf115a 0x12e2458c2d705e9) (w 0x129437948b38946 0x22de16f86e6916b 0x1dfc08c811d0021 0x4245cc7790e1a))))) (q (q (q (q (w 0x46c38ec7b50e3a 0x47e45c811f022e 0x4245cc89f10e9 0x4245dc7350f9e) (w 0x4245ec7930e22 0x444386c7790e1a 0xcd41d548bf821e 0x226e145889a9183)) (q (w 0x1f4a427c457109d 0x1f92461c74500da 0x1f4a255c4a70956 0x42462c71d00d2) (w 0x1c6c3e888c780d2 0x2326250849f0f62 0x1e5a465c26d04d1 0x1c09748cd893e))) (q (q (w 0x1c7c008412f8262 0x4238fc3270263 0x9aa467c123024e 0x168c3af48d1845a) (w 0x16bc3ac48d38fc2 0x16bc37848d58f2e 0x1c2400848d78dca 0x75410548d98eba)) (q (w 0x1d8413b87f291b7 0x16bc3b948dd8f2e 0x1d84221877091bf 0x238e22e85d291c3) (w 0x634319866b0c49 0x239e034815691cb 0x1d9c38482c71135 0x1b410548e98eae)))) (q (q (q (w 0x1fa438d81a091d7 0x23b631c83168e37 0x1cd640e87350341 0x23be37285a30e01) (w 0x23c62a4855309fd 0x18760c6861d0c51 0x55a314c2d90dc9 0x49439d88f380ce)) (q (w 0x1dd43ac88bd05ca 0x23de066815491eb 0x1dd447a88f98242 0x1c2447c801091eb) (w 0x1df247dc7570eba 0x48438e48fd893e 0x56a47fc129024a 0xc4421d490180ce))) (q (q (w 0xb9439d4903861a 0x1e543ac806d120b 0xb6c16c88aa920f 0xb6446c4907920e) (w 0x24260928121117a 0x1e92485c06d02b5 0x1e9a486c7a70b3a 0x552487c7590b46)) (q (w 0x140c41a49118246 0xf942374913904e 0x1fbc28187ea922b 0x6bc28384f2922f) (w 0x106c09f80bc9233 0xcc03740bd84aa 0xcea037c3b10756 0x24c05e413f861a)))))) (q (q (q (q (q (w 0x22d645a86f09237 0x22d425684a90fc9 0x1bf42a186fa916b 0x1be42a886ee923b) (w 0x1bbc2a686fa923f 0xad415986dc9243 0x1e641f287a49247 0x20ba492c5df0bba)) (q (w 0x1e52493c6d50586 0x13d2494c73b0aaa 0xbda495c30d0626 0x1cfc008492d85ba) (w 0x1c64008492f8e0a 0x128c37847198f5a 0x128c37c4931893e 0x1bfc26086fa9267))) (q (q (w 0x128c37b49358946 0x24e625186e0926f 0x1ac49dc1d90415 0x24fe1748200927b) (w 0x250622b83ef086d 0x15ac2b483550a2d 0x152c2a288289287 0x135426c85d0928b)) (q (w 0x25261ac856c928f 0xe0c1ee494b86a6 0x25361d883b306a6 0x253e414854f0e9d) (w 0x253c2a485430e99 0x1d0c2218752929f 0xc8419283dc92a3 0x2556062826892a7)))) (q (q (q (w 0xa7a4abc2c305e5 0xa5a4acc2bd039e 0x21124adc1950336 0x14aa422c5ff0be2) (w 0xe342a0495d8a66 0x6640e3856d0ad2 0x18c422868492bf 0x12743e987991186)) (q (w 0xb0c2f448458942 0x258622885c49187 0x15da4b1c5330bc9 0x43c0aa4965845a) (w 0x25a612782d492cf 0x15024b5c0d30021 0xaf42f5496d89ae 0x25c60e7820292df))) (q (q (w 0x185a4b9c5ff0bf6 0x1431189758cd2 0x13dc2e14977831a 0x25ee2c4870092f3) (w 0x1e824bec35b0039 0x1c0a4bfc82d04ee 0xaf42f4497b92f6 0x185c00249818922)) (q (w 0xd2c09f46178c32 0x260e15685ea8c33 0x17a24b0c27b12c1 0x14cc2f549858b12) (w 0x26262c48578930f 0xeba4c5c5ff053d 0x9a230cc3b30c32 0x9dc35b498d8346))))) (q (q (q (q (w 0xb5417d498f84ea 0x1cea16ac195032e 0x1f7a4c8c73704ee 0x12843af49938942) (w 0x265e25087e2932b 0x266624e84a10fa5 0x17124cdc1a904d1 0xf3c193499d84f6)) (q (w 0x26860d48202933f 0x1f424d1c5f11301 0x86c2b249a5893e 0x128425186ee934f) (w 0x26ae11682649353 0x1b924d6c2770dd1 0x9dc3e549af8946 0x8b42bd49b18f26))) (q (q (w 0x26d625087ac9367 0x26824d2c4a11349 0x1bb24d0c5ff0bf6 0x24e649c80110946) (w 0x99a4dbc0c104cd 0x128c37149b9845a 0x26f605f82689377 0x82a4dfc4a30df5)) (q (w 0x128438c49c183d2 0x1c2446389949387 0x127446247098eba 0x1dfa462c9990732) (w 0x231e0918121093a 0x1fea4cac5310acd 0x12843ec49c5893a 0x192e334864a938f)))) (q (q (q (w 0x19a432349c98c72 0xda618b83690c72 0x24ba323c5890fc5 0x13dc2e349cb80da) (w 0x1d3c10b868c939b 0x261a4e7c1f70432 0x9ec3d349d1857a 0x2756299856293a7)) (q (w 0x1e624ebc3350765 0xaf436249d9893a 0x2776209832693b7 0x277e1c5888d086e) (w 0xeaa4f0c06d075d 0xd410549e3865e 0x279e1a6843693cb 0x15d24f4c12302b5))) (q (q (w 0x94c2cc49eb8b12 0x5524f6c5cf0bae 0x1c4425186e9119e 0x233e24e87990f26) (w 0x1a44f7c12702ad 0x128c3ca86e912d6 0x233c38887930942 0x174c13682668e23)) (q (w 0x27c615e829a919f 0x173c2e981c70a29 0x1c4638889d893e7 0x15824ecc5f10bd5) (w 0x1c4446649f58a66 0x233603683b28e23 0x1a6635286990021 0xc044fbc24f05fd))))))) (q (q (q (q (q (q (w 0x144ba863893f3 0x92417e4639862e 0x25da4bac88f046e 0x42115c2290456) (w 0x13644f6418f831e 0x16c0ab49fb8b9e 0x1f4c25287d093fb 0x41436644ab8956)) (q (w 0x134c26349ff8fca 0x66400d8326898f 0x280625087da8037 0x280e30386150f51) (w 0x126a502c34d066d 0x12ea24cc499064a 0x1a40ac449b8792 0x28261f98436940f))) (q (q (w 0x282e2e781c70ba5 0x25824f3c9e70875 0xad414e49618b46 0x16743004a0d85c6) (w 0x28463038600941f 0x40414f4a13893a 0x255e3048956942b 0x150250bc60f05e5)) (q (w 0x184c30045418722 0x151c1dd839e9433 0x150c29985289437 0x287e281856c943b) (w 0x15b2510c10d08e1 0x40c2384a2389ee 0x7540d04a2586ca 0xc9a513c1af0022)))) (q (q (q (w 0x28a64a585690a7a 0x171a515c3bd0975 0x11142144a2d88a2 0x7c0434a2f8186) (w 0x28ce19a843a9463 0xeba51ac48308e1 0xec251bc037005e 0xf142b04a3980c6)) (q (w 0x4540ab44fb89f6 0x28f606284289477 0xe7a0a8c05b02a1 0x10a251fc055077a) (w 0x121425b4a418196 0x1b8c08886be9487 0x12da522c16302d6 0x13dc2704a478906))) (q (q (w 0x292e0b1869a9493 0x574526c491096d 0x294616482fc949f 0x1f2321c643062d) (w 0xb9c4db4a5381ce 0x29560bb82f2936f 0x12d252bc3b50971 0x59425d4a598906)) (q (w 0x226e44d830094b7 0x12d252ec10d1419 0x9b42e14a5f876a 0x111e223899c94c3) (w 0x1b8a4cec3390869 0xeaa531c67500c6 0xeec2b1433b8676 0x299e21e84b494cb))))) (q (q (q (q (w 0x10a2534c43d096d 0xcac2124a6b8186 0x29b624e846c8657 0x164432086510cc1) (w 0x226c34d4a6f862e 0x1c140b381630e76 0xeec25a489b8e92 0x13bc0e085d694e3)) (q (w 0x18f418b4a738a16 0x29d619b84ec8c7b 0x216e276885b09e9 0x296253bc5030b9d) (w 0x120c25c4a79893a 0x33c52586e294f7 0x1cfc382801112d6 0x292e2d6860092d7))) (q (q (w 0xc5a53ec10d0541 0x182c2e046418c82 0x298a53fc4f90b3e 0x42531c16702f2) (w 0x1b8c35f8111021e 0x1c140b381711142 0x1802382c4210e7e 0x29242b34a818c12)) (q (w 0x27264e483169507 0x11c2542c45f0ba5 0xb7c39c4a87820a 0x107e05a841e9513) (w 0xbea545c167096d 0xcd421a4a8d855a 0x2a462818566951f 0x131a549c27505ed)))) (q (q (q (w 0x60c0d844c78312 0x6d60c181b48363 0x16621fdc31107f5 0x624264459989b2) (w 0xcde18683368993 0xffa11dc1870475 0x6140ed43ff8622 0x77e0c281de83b7)) (q (w 0xfe20eec18503b9 0xc441fe43f98622 0x6ce0c181b287fb 0xce2442c4d51109) (w 0x61c11c4339861a 0x8de0c382368473 0x166a444c4d91111 0xc3c1bb459b89b2))) (q (q (w 0xdd6187837486ef 0x21721bcc30f06f1 0x135428a485d861e 0x146626a85188a2b) (w 0x145a29fc4d70a7d 0x61c447451789aa 0x23164628880911f 0x28124e5c0691395)) (q (w 0x5f40e84a05861a 0x13fe26684fe83a3 0x215a2c8c4d10b21 0xc1419648578c2a) (w 0xdae183836a865b 0x163a280c4cd0a01 0x5fc118458f89a2 0x8be0bf822e8463)))))) (q (q (q (q (q (w 0xf9a267c4cf0a75 0xc241f443e78612 0x6b60bd81ac87d3 0x130a262c1810989) (w 0x232449844c38302 0x232626688f08a77 0x2582478c0cf1281 0x1c244d749418c1a)) (q (w 0x258624e8a348e13 0x221a436c61110d9 0x22e4440488785ae 0x25d60c389749173) (w 0x277a24dc6110935 0x61451349df9206 0x23d647a886e944f 0x9aa449c2dd1125))) (q (q (w 0x21144404a3585be 0x25962d48964908b 0x10a254ac2e704cd 0xb8c50a4a97893e) (w 0x2a6630a84b6942b 0x28ba54dc49d148d 0x18442b04a2f8946 0x2a7e2a28560953b)) (q (w 0x2902550c49d08dd 0x111451e4aa38b5e 0x2a962d78600947b 0x122dfc60f0b7d) (w 0x188c0c640058c36 0x188e312818c8c37 0xc5a0c6c6270319 0x18fc18b46258c76)))) (q (q (q (w 0x189e33285b0862f 0x194a2d8c6630b61 0x19a4315463b8cd2 0x16c633485b08c57) (w 0x1892311c66b0c45 0x199c0c646258cd6 0x18f6333863c831b 0x190218bc65f062d)) (q (w 0x18dc002463f8ca2 0x60e0c18010800b 0x420c9c1930021 0x61400841898312) (w 0x61e0c38010830b 0x420c8c1910021 0x1c8c00846378dc2 0x194639680108c83))) (q (q (w 0x42329c7290021 0x1cc4008465f8d7a 0x199639380108cc7 0x682008c6730021) (w 0x340d040098012 0x68638a81a0801b 0x130a262c30b0989 0x132c26244c38616)) (q (w 0x130e26584c2898b 0x131a098c7b70261 0x134c26444c78626 0x132e0e288848993) (w 0x6820c4c3130311 0x1bb431b41a18f6e 0x19063dd86408c6f 0x194a328c7c70ca1))))) (q (q (q (q (w 0x1b2432f46538f86 0x198e3e586628cbf 0x42332c7bf0cc9 0x182444340118cfe) (w 0x19a62d188588ccf 0x286a335c2e112b1 0x12a451046738942 0x1b263038a9a8d7b)) (q (w 0x2452370c4ad1545 0x16bc51e4715894a 0x65428b856c8e47 0xb7c39b472792da) (w 0x1cb600481868e53 0x1d34398c54b0c01 0xd9423647b78b3e 0x221615a88b090b3))) (q (q (w 0xcea443c36f125d 0x32c54a491586da 0x286e2a6860092b3 0xdda510c94f0c01) (w 0xec41d58a3d8066 0x2a9e13e82f29547 0x2aa63a68a1d0e9d 0x1d32160c2c10c39)) (q (w 0x21dc3004aab9436 0x2abe2c98a76955b 0x2892558c2d105fd 0x344974a25890e) (w 0x9b45464ab38012 0x2ad62ed8744951b 0x2aca55bc2ad05fd 0x2ae63a48287051a)))) (q (q (q (w 0x2aee2f585310ad5 0x11ba394c7290e71 0x15cc2f44abd820a 0x162424388c2957f) (w 0x2b064e581569187 0x15d2561c5470c01 0x18fc32e4ac58b0e 0x13fa0f3c1e7099e)) (q (w 0xcaa563c6230cae 0xcc497432b87ca 0x2b2e2c48a7e9593 0xe72566c5330bcd) (w 0x179a567c54d06ca 0xb1c17f451f8a3e 0x2b4e2d3860095a3 0x140c53a4ad58e86))) (q (q (w 0x2b662c385d295af 0x2b6e081848708dd 0x2b763a9859d1555 0xfa2559c7491565) (w 0x29c43a749c99392 0x2b860de84fe95bf 0x11b2571c0d1086d 0x1c1434d4ae587be)) (q (w 0xca41ef843495cf 0x10d404f83fe95d3 0xbfc39d4aeb8872 0x141427647058e0a) (w 0x13dc4ca4aed8666 0x2b9e0bb8ae695df 0xfa2578c33309d9 0xd542b443e9811e)))))))) (q (q (q (q (q (q (q (w 0x34421c4af38ad6 0x25841f4846c95eb 0x179429a83170c9a 0xfa61b2873d0e8e) (w 0x2aac2da874d0eaa 0x2b742248443089a 0x16d653885358ea6 0x14c420185e50ea9)) (q (w 0x11c4236808f1392 0xee41db873d0e8e 0xd942d08535096a 0x2b7455587530e9a) (w 0x12d41da856a811f 0x16d43a7808f076f 0x120c3aa408f8a6a 0x90c2c8408f811e))) (q (q (w 0xdd21dcc5c10b8e 0x2b842e24535870e 0x164631286570b82 0x15dc2ba809107cd) (w 0x195e16780088b6b 0x2aac2ce85db0ea1 0x23e04787450ea6 0x196a000c0010659)) (q (w 0xad42f4432d8c3a 0x2b760b382f28cb7 0x2b861dd816310a9 0x13ba316c62d0359) (w 0x12ea57bc4f5069e 0x9b41794af98776 0x16f62de85e895f7 0xbf407d891b01f9)))) (q (q (q (w 0xc841998aea9237 0x2bfe282856c95fb 0x12e2580c365073d 0x3fc14e4b038922) (w 0x2c1e08a86be960b 0xc9a584c32113d9 0xc02585c4950926 0x1cec34d8b0d851e)) (q (w 0x295e52b8a1e961f 0x6360c6862f03a1 0x19d20e8c3bb0971 0x25ac34d805b02ea) (w 0x1b8c0aa88a102ae 0x16a439b462f8e86 0x2c460d884ee9143 0x2172589c43d0ba5))) (q (q (w 0x14341934b15881a 0x116422a8326962f 0x2c6e21e88569633 0x2bc258ec50909d9) (w 0xca451745098a12 0x13b41a68a7495e3 0x118422f8326963f 0x2c8e06587369643)) (q (w 0x29dc592c41913d9 0xe2c41f4b278a06 0x14344f6483f8826 0x29cc5884b298642) (w 0xc841aa89ec9657 0x2cbe12b8598965b 0x1662598c1790971 0x27d2599c515032e))))) (q (q (q (q (w 0x22843a849f58776 0x2b7e2818ade9143 0xed41dd856d0e9d 0x22845554b35896a) (w 0xcae2d2832a966f 0x1d2a59cc0ff02a9 0x14cc54e4adf95be 0x1cda59dc3bb153b)) (q (w 0x120c56f8b3d8b5a 0x2cd256fc08f087a 0x2b7e56f843d0906 0x1cda59ac35315fd) (w 0x2d063a18b3f8b5e 0x267256fcadf0ea9 0x120c57283990e7e 0x27d43a785030a1a))) (q (q (w 0x1d341b285f5011e 0x120c4b149f589ee 0x2b961da856c92c7 0x2d0e3aa8483096a) (w 0x15c4227844b07d1 0x12e21f4c483166e 0x2b8c371816715ca 0xa3c588873b0b02)) (q (w 0x2d0c1f4869b0522 0x175c21084830e96 0x173c2c389630e9e 0x2cdc3a6875513ea) (w 0x2b7c5a08b3d011e 0xfa621e8854811f 0x2aac59b808f1569 0x17941da8994811f)))) (q (q (q (w 0x1f24fac483096a 0x18c0ab4aab808a 0x18bc08986be956b 0x1b240b1816b0dc6) (w 0x10843a287550bc2 0x2b5421e845d0d36 0x140c3a54adf8ea2 0x2b963a6854b129e)) (q (w 0x5ac3718b070c5d 0x1a6c25b8b0782c6 0x2cde21e842108ba 0x1a6c0bb83010e75) (w 0x2d0e2818a209683 0x2d0422f8327122a 0x23c3a087490e7e 0xed425b83590b9a))) (q (q (w 0x1d0c2d3843d096a 0x1d445728adf166e 0x2b7e19a84ec922b 0x2914031896b02b1) (w 0x5d4371862f0cea 0x1a6c364862f82c6 0x2b5421e842108ba 0x2ad2522c08f0e82)) (q (w 0x1b8c35f8675022a 0x2cde0b1816b02ea 0x17445a0cb2f05f9 0xebc531873b051e) (w 0x118422f832706da 0x1d2439f8b370d36 0x12dc047874108c3 0x29143a284b5076a)))))) (q (q (q (q (q (w 0x291621e87510eaa 0x1092012c02506d1 0x1184534436987ca 0x10f419483690e8a) (w 0x1d0456f87430ea2 0x1cfc26484ed011e 0x17d43a6854b0e96 0x5d434d4461948a)) (q (w 0xf4c193867508be 0x2cd453484610796 0x29142a5894f0e96 0x1d2439f89150e9a) (w 0x18ba230c08f0e82 0x1a6c25b862f8842 0x291626084e0922b 0x1d2a59ac5970ba5))) (q (q (w 0x1324572854b15be 0x6c427a4b458e9a 0x2d1e19a8adf0a16 0x2c3a5a2c73f1689) (w 0x19d425c817502f2 0x1d2a5a4c3b507a6 0x2d2e572854b1656 0x2284300874d0992)) (q (w 0x12e2230c4610e7e 0x2b241d848a182de 0x1d2a564c3351182 0x213c48a47318e62) (w 0x2d3643283aa922b 0xcd4564809f0871 0xed45334ac9951e 0x2d3e4b5843894cf)))) (q (q (q (w 0x2baa4fac86b13e9 0x6c25a8c321065e 0xcd45a9c4f5038a 0x1cfc2648b5595be) (w 0x28825abc08f0e82 0x16244354b598b3a 0x2d6e2ce87550ada 0x2d62057c0af014d)) (q (w 0x254452f875116b6 0x2d5e230875316ae 0x11b44b583df0875 0xeac1d883610066) (w 0xdcc4278b4e92d7 0x1d2439f83ab06da 0x2c1e2108b070d36 0x1d343a9859d0e61))) (q (q (w 0x11862308b570ea2 0x87e10f82230c39 0xeba560c0cd1581 0x19842c74b4f86c2) (w 0x2cfc5104b578c7e 0x18bc5738b0e96b3 0x1d045ac87430c5f 0x2b9e25b8753011e)) (q (w 0x25aa587c38513b9 0xcd425b84b5076a 0x2ab24b5c08f0e82 0x2882556c94f0b66) (w 0x25ac5acc74b0b3e 0x11842ed8745155a 0x160c5a3496b95ce 0x15f45954aad951e))))) (q (q (q (q (w 0x1d0c59f8b430b9e 0x23c3a0843d155a 0x2cf45104aad8ea6 0x2d5a556caad0e96) (w 0x17ac2f28245080a 0x25ac5568460848b 0x17942dd8560880b 0x1d3c3a6894f0a66)) (q (w 0x23c3a08ac9076a 0x1d542d98951087a 0x1016202896b16b2 0x140c46083870acd) (w 0xf4c2b645bb8796 0x267e1e5899e92d7 0x29dc547858115bd 0x14342b64aad8a06))) (q (q (w 0x278a286c327079e 0xfdc21b4ae7879e 0x1d0431784b69657 0x287c398462f811e) (w 0x2cf63a18b3f0e9a 0x18be202862f14be 0x10f43a68aad0e61 0x2cfe04787410ea6)) (q (w 0x2cfa5a1c09d111d 0x2ab43a587370b5a 0x23c3a08753087a 0x18bc5a48753167a) (w 0x1d4c047874108c2 0x260c382462f880a 0x11a42b58531096e 0x16cc202831f064a)))) (q (q (q (w 0xec2382c43d0c5e 0x260e19a88c1147a 0x1d2439f87051229 0x1d5421e808f0e82) (w 0x118a382c43d14be 0x264248ac31f064a 0x13dc2e3826d0602 0xdc0ab49918ada)) (q (w 0x2642556c3b3147b 0x21dc21e840514ce 0x1c1631785b30e0a 0x2a3c56483ed133d) (w 0x1d2a4c8c7490e7e 0x23c3a089910f6e 0x1c9e1c387268f6f 0xeac4c8c3870ad5))) (q (q (w 0x2b26124823694cf 0x166c444825705f9 0x226c29e83b6967b 0x2cfe29e856a876f) (w 0x161418082471566 0x2cf4445850709ca 0x3344434b3d864a 0x298c34d83af02b2)) (q (w 0x1b8c59e873b02ee 0x16cc4a88a67076e 0x221e2c389f4876f 0x2acc2b581f105fd) (w 0x55a4fac301048e 0xebc3718377146e 0x27d439d8a6302ce 0x141c27288870b0a))))))) (q (q (q (q (q (q (w 0x12dc1db856d1546 0x254443b808f0e82 0x176c3a287550b66 0x221e5338aa2876f) (w 0x176c1db83df10ca 0x21dc3a1808f0e82 0x15aa1dbc5b312a2 0xedc19d87278e4e)) (q (w 0x16cc04787410e7e 0xcee2d9895114be 0x176c551834f0ad9 0x1edc19d83cf063e) (w 0x1d0420284610e0a 0x9219dc62f011e 0x1304554852b09f6 0x253c047873d0e8e))) (q (q (w 0x963a6874f0a66 0x2b540478b550e81 0x12244a780250e96 0xede19d8483091a) (w 0x1d2c202c50315bd 0x11862ce85a50ea6 0xec41948a2309c1 0x10ec1d4847a89f7)) (q (w 0x11845a286008c5f 0x1d5426483b70e0b 0x23c3a087510e7e 0x1d2c4358ade8e9f) (w 0x1d4c2c486010a96 0xedc230874d0e9e 0x1d4439f87550992 0x1c123a7c08f0e82)))) (q (q (q (w 0x1d043a8873f0992 0x141c0d84705811e 0x1ede19a8adf09ea 0x1edc3a584c10b69) (w 0x162422688ed0c96 0x11843a787050ea6 0x122439e87470e86 0x1d340478741091a)) (q (w 0xcec24184c9076e 0x11863aa87510e7e 0x2a5a2dacad30ea1 0x1d2c27683291646) (w 0x1d342da854b15ca 0x1d442d3873f0992 0x170419f8a968b6b 0x155c39e87470b22))) (q (q (w 0x1624300854b1646 0x123424485b50ea6 0xcec26483b70e9a 0x11842d387550e7e) (w 0x2d2c569433f8ea2 0x108419f843d12a2 0x1cfc3a684c908c2 0xd0c2c8433f8ea2)) (q (w 0xede2c484bb0b82 0x272c06983f50c5d 0x2882230c11502ae 0xe9c2b645918b4e) (w 0x169c21480bf02b6 0x13b419485030ea2 0x164439f84c90a06 0x1b8c2308743022a))))) (q (q (q (q (w 0x11f424886bf067e 0x1d443a2808f0e82 0x10a63aa833b0906 0x136c21483b70ea5) (w 0x155c2d3873d0e8e 0x1b8c23087430b22 0x11f424886bf067e 0x1d443a2808f0e82)) (q (w 0xcec2418489091a 0x169c3a687310eaa 0xcfc37184610e86 0x1d0423e84910d7e) (w 0x120c3a88745011e 0x5521dbc7550676 0xedc222869b1582 0x1d0423e84610e86))) (q (q (w 0xcfc3718115011e 0x124435f84830e8a 0x1d142ed833b0eaa 0xcfe19d87550906) (w 0x2a3a1dbc40d07fd 0x10a619a8439013e 0x1186051809b1465 0x1646276835910b5)) (q (w 0x16d628582910bad 0xee2317c3311639 0x1d0a1dcc63f0cc2 0x16742d38753168e) (w 0x1cfc2648a210e0b 0x1cc604787410ea2 0x1b8a39ec335160d 0x7bc44d804d156a)))) (q (q (q (w 0xc9c05a8145028e 0x1cfc23d837306da 0x1d1e59b869b0e92 0x1d2651b8119125d) (w 0x1d1c1ef84771699 0x2bfc39e87430e92 0x124435f84b308fa 0x1d4439f84c90e0a)) (q (w 0x1d542418745067e 0x1cc404787410676 0x1d1c04f89ca8e0b 0x1b8c08a815702aa) (w 0xf4c1e7867502ca 0xcfc23e87310e0a 0x120c3a284910d7e 0x23c3a0833b0eaa))) (q (q (w 0x1cc614583008e0b 0xbfc16782d11566 0x1b8a39dca630e76 0xf4c33a81651476) (w 0x13042a5873b09f6 0x1c143a585a5004a 0x1afc24684890e9a 0xcfc59b869b0922)) (q (w 0x1d0419d84830e8a 0x176c3aa8751011e 0xcec3aa84830e8a 0x23e1f28426804b) (w 0x54a19dc84f15e9 0x169c1b4433f821e 0x19d6303875486d3 0x92236c3e508d9)))))) (q (q (q (q (q (w 0xe442b340258cea 0x8b451a4567864e 0x1b8e28184ec8ceb 0x175a382c5db13d9) (w 0x10542cc473b851a 0x174239fc5d10e7b 0x12442f4474784ae 0x1d2e2f989848e93)) (q (w 0x17a23a6c06302b1 0x27c0c1474f95b2 0x1dac2a6875e8f6f 0x21ae2aa875e90cb) (w 0x21de43d833510fd 0xbc44dc10f11b1 0x27d62488a9892a3 0x61213ec27d0ee1))) (q (q (w 0x11443644a21806a 0x27562a189d49447 0x12ea44dc1111135 0x1251ac445093e) (w 0x236252fc1070212 0x298e3b3800d0012 0x1db2533c3bd0ced 0x2a663b585430ada)) (q (w 0x1daa554c35306b2 0x28ca560c76d0a86 0x26043604ad387ee 0x16240f981f10296) (w 0x11e43b9896d0eae 0x2a8c20984170bbe 0x1d9c2b58387064e 0x1d7c1d58aa90bde)))) (q (q (q (w 0x2a6428187710a9a 0x152c3b485430eda 0x26063ae876f0ed6 0x2a6619285db1545) (w 0x260454c8991064d 0x2aa43b3875d0756 0x15343af85430eda 0x121455049818ed6)) (q (w 0x296652c877295ab 0x17ec2f7843d14b5 0x1db41e98677076a 0x15343af89810a86) (w 0x28f41bb4ad98ed6 0x2b6437288ab119a 0xf2c2a7873708d6 0x15343af85430eda))) (q (q (w 0x236256cc9810ed6 0x56a572c43b01a6 0x236457ac123019a 0x2c1e2ed84c895ff) (w 0x2bfc233850309da 0x22ac466837315ca 0x152c3b4854f0e6e 0x1db41e58327081a)) (q (w 0x1d9c55489810a86 0x1d7c56c87630eba 0x1b92233c76b0a9a 0xf4c33b846714b6) (w 0xed42f7843d0bf6 0x150c3b6854d0ebe 0xeca233c9810ed6 0x279423d498180d6))))) (q (q (q (q (w 0x2aa41e58327081a 0x1d9c03583af107e 0x296252dcac10eba 0x1d8c2fd85ef087a) (w 0x1ac1d783b514b3 0x13a42b64a5b94b6 0x152c3b68769041e 0xe9401c876b0a86)) (q (w 0x296e233806b14b6 0x296c39b854f0ed5 0x15b4274820c94b7 0x150c3b6854f0e6e) (w 0xea43b5854b0ed2 0x222a56cc467074a 0xc9c2318ae58a06 0x150c3b68aa90ece))) (q (q (w 0x1dac2a58769066a 0x1b0257fc75d08ce 0x48c08c86e5149e 0x1dcc57f840d08f6) (w 0x17ec2f7843d15b2 0x118a527ca5b11b2 0x293c209883f143e 0x1db455487670eba)) (q (w 0x152c3b483350a86 0x1612231c4670ed6 0xcd448a4235846a 0x119c3b5854b0ed2) (w 0x296e0ef8206949f 0x25b2554c4830ee5 0x15ac274820703da 0x1cdc2338a4f0ada)))) (q (q (q (w 0x1da42a1876d0a9e 0x2962233c76b0a96 0x1da2231c3b508c6 0x118c233854b143e) (w 0x21943b585430eda 0x119e03683b088c7 0x2362527c38306ed 0x298a52cc1250242)) (q (w 0xbf256cc2d1059e 0x2c761678aff850a 0x51a591c2e10c01 0x1941064b37822e) (w 0x2cde0588b36967b 0x2560a480950299 0x21c0e4835d1461 0x2d1e0e281b2968b))) (q (q (w 0xeec25086110969 0x2d2e0d782069693 0x2d3616382c514c5 0x1cdc455806114cd) (w 0x291e3038a4694cf 0x11c2047c5a7011d 0x28dc46c4b5786ca 0xa2c5314b598136)) (q (w 0xcc41934b5b850a 0xecc017893896bb 0x26a44988461066a 0x2d860b786ba96bf) (w 0x1c0442d8acb1265 0xe9421a843d1632 0xc9c1f586fd1352 0x1bfc3818931126e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb444085db0992 0x2d7c428893296c7 0x2c6423d870112f6 0x24dc2f8843d107e) (w 0x214637688811262 0x27cc2c38965135d 0x24d454f84f90e02 0x2d8c4288a8f1266)) (q (w 0x1b9c4df86ff0a66 0xfac2ef85db0e06 0xf441e983270dfa 0x24dc2f883b5079a) (w 0x1bb444089a91262 0x11ec04d893887a3 0xebc20c805f10a3 0x2304440893713e6))) (q (q (w 0x2d8e49884371352 0x25ec53f84b1153d 0x12c638084f90be2 0x12c453fc5db0dfd) (w 0x2204258c9bf0a66 0xf444d488c11266 0xf445b186fd1262 0x1bb449b83270e06)) (q (w 0x2a7c58c84b0953f 0xf444d488c11266 0x1bb438186fd1262 0x1aea258c9371102) (w 0x24e44c58119057a 0x3fc51b86e7039e 0x220423d85df137e 0x27444df498b9352)))) (q (q (q (w 0x22042f885df0dce 0x262c23e8b0b0d76 0x1c0c258884b1376 0x1bf43768881126e) (w 0x24c44f189a907a2 0x14aa258c3d11352 0xeba4c5c531039e 0x27461e889a900be)) (q (w 0x176c2b689351491 0x230449985f70bf6 0x24c44d483ab0652 0xfd425889e39102) (w 0x12c649883d11102 0x12c625889d11271 0x13ee2fb85fb09f5 0xcd449985db126a))) (q (q (w 0x24c44d483d10762 0x68c27a49d19102 0x177c373872712e6 0x1bb41938a990992) (w 0x1444df894906da 0x10d458c80651376 0xea449b836d0dda 0xf4449c83f513a2)) (q (w 0x220425883731262 0x68c10043d19352 0x176c49a8a1c8e4f 0xd8449883351266) (w 0x1bf438189a91102 0x252625889bf07a2 0x2c643808acb14fd 0x1bb41fa8435087a))))) (q (q (q (q (w 0xdb449889371272 0x12c44d4888106e6 0x252438183d10dfa 0x2c64583859092e7) (w 0x24c449b89390852 0x24ca4e8c8811352 0xf444a489d112e6 0x26a4258836d06e6)) (q (w 0x22021e8c6ed1102 0x25ec4b244b190a2 0x177c37f89350dce 0x2c6444089af0bb6) (w 0x1bb449b8931086a 0x20fc017847a90a3 0x24ce1b983ab0766 0xeac499883f0961))) (q (q (w 0x10d421d885106da 0x22044d48931126e 0xed425e44b18dda 0x15ac29889d8897b) (w 0x12444c386fd097a 0x19c435d82bd02de 0x25ec4d144bd8be2 0x46425e86e690a3)) (q (w 0xf44440847b0bbe 0x10f449c89bf0e06 0x261c54186fc897b 0x24d42ef86e7057a) (w 0xc9c35d83910bb6 0x11f44ef84131616 0x17ec2f88431097a 0x1bb444089370bee)))) (q (q (q (w 0xcbc19489bf0e06 0x12f64d489310962 0x25942c388cf12f5 0x24d42ef86e7045a) (w 0x2fc4d785db0dfe 0x17dc2ff84bd086e 0x173a25ec9311102 0x138427b8851164a)) (q (w 0x1c0c2fb85fb0862 0xcbc58586bb0652 0x24dc44089311352 0x214649a86ff0dda) (w 0x277c4c389e30df9 0x177c37382bd10a2 0x26fc38185f10bb6 0xcbc58586bb08fa))) (q (q (w 0x220449889a90962 0x26ea428c6ed126e 0x138c0d1820f0cd6 0x1b9c19485f70bf6) (w 0x1aec38188810bbe 0x47401a802f126a 0x214423d85db01fe 0x12c44df8881097a)) (q (w 0x13ee27d89a8897b 0x24d427d8a1d0df9 0xd841d283a90bb6 0x22044d484b1097a) (w 0x27ca258c9bf0e06 0x15d225ec9ed1666 0x24e227dc5f712f6 0x275410d89bb00d6)))))) (q (q (q (q (q (w 0x17c425e842d10be 0x136c37689a9126e 0x1c0c27d83eb07ea 0xf4433883c9137e) (w 0xfcc37f89350dfa 0x12c41ef89311102 0x116459683aa87a3 0x24dc27d83d1065e)) (q (w 0x24d437f83df1352 0x220423b893107e6 0x262c1cb43d18962 0x24e403580271376) (w 0x2b9c19383cb075e 0x11d423b86e707a2 0x26a449b85fb0bbe 0xfac1fa89bf0dda))) (q (q (w 0x220425883f3126a 0x2b142e743d19262 0x12c6112856488eb 0x13ee21a87b70871) (w 0x2c64380897b0b81 0x13d427b84fb087a 0x17c437f84c909da 0xcd437689370bee)) (q (w 0xdb449883d10df2 0x176c4d4888106e6 0xfd423d48519102 0x24dc27d883f1272) (w 0xcd446086ed1102 0x21445af89a91262 0x13d2467c3d10df2 0x1bb446789338992)))) (q (q (q (w 0x1be42ed89a9066a 0x233e498888107a2 0x22042ed86ed1265 0xf4437c8931066a) (w 0x25c44df49339352 0x17ec2ff85df0dce 0x1ac4dd888100a2 0xcd442883b3119e)) (q (w 0x26a41e886f91262 0x13d21e8c9330346 0x2740c34851931a 0x14be0e7852e830f) (w 0xf42440c1951285 0x34c4f443d18946 0x17c413a82f2919f 0x77a2f8c2b30bfe))) (q (q (w 0x83410581b3032a 0x24ce10580351263 0x233449aca4f0761 0xec458a8438926f) (w 0x25264f281569273 0x233c0ab81271385 0x25964d2899907a2 0x270c488c0d31221)) (q (w 0x26641e8896500ce 0xd3419c4973934a 0x270a1a6c43b086e 0x26641e881270246) (w 0x263611288849317 0x25ca4d1c37508f5 0x9aa4d4c3d1114e 0x60c10749af8346))))) (q (q (q (q (w 0xc3c46649bb830a 0x48c4dd49bf861a 0x26fc03689a9024e 0x24c24d4c3d112e6) (w 0x23fc01b871d08c2 0x127c3f2806d02b6 0xf444b9849d1352 0xcd447f89329263)) (q (w 0x1b40ad8931119a 0x26a43f283d112e6 0x2332498c49f093a 0x70401c81b3066a) (w 0x24ce036820d0416 0xebc4e1c0390415 0x34c4a4871c93a3 0x1b44d487e51262))) (q (q (w 0xf4424f849d12e6 0x25260348aac9263 0x23124b9c0d30e39 0x25cc0ac815508c2) (w 0x266419a83d11292 0x2d4c27649a990ea 0x28c088871c93b3 0x18c0688ae302a6)) (q (w 0x5c434286ab0d9e 0x23124efc17902ee 0x56421b89e38146 0x200c06888b908ba) (w 0xf4413a82770d56 0x17c436748b990ea 0x23fc35581110efe 0x5640ab80d112e6)))) (q (q (q (w 0x1d322f8c2eb108a 0x5e44ef86850862 0x5dc35548458be2 0x10ea2f8c0d10be2) (w 0x17c40ac815513c6 0x26641e888b9108a 0x172c2cd45f190ea 0x20042c2841504a6)) (q (w 0x994271822d097e 0x10dc194830104da 0x231c05080a30876 0x1a4462897302aa) (w 0xf442fb85fb0bfe 0x1d140d488751332 0x1c444d489c51262 0x232a271c7630be2))) (q (q (w 0x1d140d485f70bfe 0x138c1808159017e 0x27143b185f10e22 0x127449883d11352) (w 0x17c6069815489c7 0x13d2388c0d30d31 0x19d43864845866a 0x21d62fb81570252)) (q (w 0x55c09381231151 0x2c2c4f886cc9173 0x27641d4833108f6 0x27c11689a10fd6) (w 0x14ec09181550ec2 0x13240e788b900a2 0x23f43f687f10fea 0x26943f487b10e86))))))) (q (q (q (q (q (q (w 0x127c49883d10bfe 0x14ee27185db0bbe 0x2684462cb550c81 0x62402889310e12) (w 0x1c344e58665039e 0x14ec48885df00d2 0x262c463c3d109c6 0x2c2c4f886ca9197)) (q (w 0x2764219833308f6 0xcc11689a1138e 0x232c0aa87190e12 0x264c4cb84c9039e) (w 0x26d43a0877b1402 0x17fc02888c70fae 0x176c2ef84a11262 0xf44271853b1222))) (q (q (w 0x21d40d486408e13 0xecc46c8651066a 0x49c23c80bf125e 0x1c244b2815702b2) (w 0x138c2ed853b1222 0x25da1e8c93107a2 0x19e20d2c1ab034a 0x251c40c41ab8436)) (q (w 0x138e10c8a9288f3 0x202229dc38b07b9 0x1c2626984d515be 0xcd44eb89391465) (w 0x21d619a84f28e83 0x2d3a463c00701ad 0xd3c1d848cb876a 0x13ba47ec3cf0ada)))) (q (q (q (w 0x85c17a49318a06 0x2596260852a9273 0x55a4bbc34f027d 0x13042bb498b8222) (w 0x184c1df84b09327 0x24143ac44b18a8e 0x1b243cc485390a6 0x265e3088af8920b)) (q (w 0x266637481650cf5 0x1dec37781010d95 0x1d8c2d787e49343 0x20540048650934b) (w 0x81c0f481de9353 0x240c28206936b 0x271600481830342 0x271e3c180090e19))) (q (q (w 0x22bc4e5c2df0e19 0x277e0fb815700ce 0x1d8a4e5c9cb11b1 0x1b924f1c77f05be) (w 0x48c47b48b7916e 0x27c61728a8893d3 0x27c447482e10e6d 0x29262ff84709403)) (q (w 0x41452483650ed5 0x1b043b988ab090e 0x82c0fb82d111d2 0xbfc1638a0103d2) (w 0x27160d089c49493 0x2410580670ded 0x4c44e24a4f83b2 0x293e53182e7149e))))) (q (q (q (q (w 0x293c00688f90ded 0x60a527ca6305ce 0x29fe1058207005e 0xa2c1428ad1149d) (w 0xb1c1728ab2949f 0xa1452782ff169a 0x280417f4a4f8516 0xb8c3ab4a01949e)) (q (w 0x23dc45b42e385ce 0xb8c45b89df05c6 0x7a43ae8a7e93bf 0x280417f8b5b13be) (w 0x29244f14a83949e 0x2d6c4ef8a830246 0x293c17188b71402 0x19e41de88a093bf))) (q (q (w 0x82c03680610ef6 0xb8c45b85ff0be6 0xb440f486c30922 0x344e348a185fe) (w 0x1e0c3c788a11493 0x293c50089df05be 0x18da450c28b050a 0x277e37b8009001a)) (q (w 0x280615585dd0475 0x271245bc2e3116d 0xb7431449c5801a 0x15e2437c86f0c53) (w 0x3445e457987ca 0x21ba3cec79d0012 0xe344b64a4f9142 0x81a541c5690ada)))) (q (q (q (w 0x4840ad4a898366 0x19c45e4a99819a 0x2ab61de84b8953f 0x22f2562c1c10365) (w 0x23d2565c121024a 0x2286450875905be 0x17fc2fe83bd1601 0x2be657b833691eb)) (q (w 0x1d62580c8f50f31 0x121c3a54b0785be 0x2c1e58387748e97 0x13d258ac1c1040d) (w 0x23d44834b258652 0x5545274b3380a2 0x3344578156969f 0xb6416d8a4f169e))) (q (q (w 0x29643ab4b4f9142 0xb645a78a4f05ae 0xf243ee48a19142 0x121436e4b4f877a) (w 0x121438a4b538906 0x17fc2f98a2a96bf 0x2b560828ad496c7 0x19e43c6845116c5)) (q (w 0x1dea5b2c69f0ef6 0x21c45834a2b9456 0x2d9e03389ca960f 0x271e4e382df14c5) (w 0x1e0a5b4c1e905fd 0x2dae0068a6305be 0x5a421b843d16c5 0x254405186c102d3)))))) (q (q (q (q (q (w 0x184455867702aa 0xb7c0fb80d30416 0x22ac5b3820a9157 0x2da416f88a10d3a) (w 0xa1c14682df14c6 0x28c0b448ab960e 0x2dac16881550d86 0xbfc3bd867901a6)) (q (w 0x2c1c036806116ce 0x271c46d89ca82d3 0x1a7c0b4815901a6 0xa1c14688a11156) (w 0xb843ab4169960e 0x5a4455c9f10e52 0x34c4f289ca82d3 0xb8439b815902ae))) (q (q (w 0x27dc583495185be 0xa5c0ef8b149397 0x256c4a880671396 0xb8439b81691142) (w 0x2b14103495185be 0x27de0368b649397 0x17cc0ef89331455 0x1d5c4f8895b0bfe)) (q (w 0x1a7c0b4878d08a2 0x82a499c8a112a2 0x1d5c4f8893313ee 0x22844a8816900ea) (w 0x24ce08785f082d3 0x228434f817502d1 0xfdc1a6416992a2 0x34c4f2870c869b)))) (q (q (q (w 0x19e4030815902ae 0x25443ab89f102d2 0x82c15282fe82d3 0x55c52c82d91596) (w 0x4842f8495182d2 0x18403380108be3 0x1e8416c876a93cb 0x2a7c16c88ae93e3)) (q (w 0x24240ab48af83ee 0xbfa484c5f1115e 0x5a448489f7854e 0x93c16381a09457) (w 0x81c17f8b4b0306 0x25440338a2b1396 0x5a448481690be2 0xaac1238a009213))) (q (q (w 0x272e16c876292a3 0x28ae21485cd15bd 0x2ae2562c90910a5 0xa341438a6305ca) (w 0x10342ee83fe9573 0x2ae21ffc43b0872 0x2b140b4890915a2 0x1d14172876296c7)) (q (w 0x23625b4c5df16cb 0x2012497c92f05ca 0x2d4e5a986cf0922 0x1d42323c6470fbd) (w 0x1afc3aa87530e96 0x1dcc3a5876e8d7f 0x1afc17286c10ee2 0x2b1415682c90d7f))))) (q (q (q (q (w 0x177c5b285dd16c6 0xc44a8890902d2 0x17c4497812502ae 0x1d0a3a5c1691212) (w 0xaaa3a9c76105ca 0xbfc429492f830e 0xaac04e8a0092a3 0xab42ee86be958b)) (q (w 0x25441638ab90592 0x214a35fcb6910a6 0xbf235fc6bf0602 0x293c1804951858a) (w 0xc044374ab98d3a 0x2ae2527c697149e 0x293e4378a4f05ce 0x55a47dc06711f5))) (q (q (w 0xa6435f88fb14b2 0x55a47dca4f0d3a 0xc0445e4ab9824a 0x2a664508a991572) (w 0x1afc4508301115d 0x2c5254cca9911f2 0xb1c0068b63854e 0x1ab418082ff049e)) (q (w 0x1a8435f80670d32 0x293c47d82d91532 0x2da6090815696cb 0xb6454c8ab90d31) (w 0x2da45b28a4f11f6 0x55a47dca4f16ca 0x22bc0ab4a4f8226 0x35c4848300915f)))) (q (q (q (w 0x23ec06e86bf02aa 0x22f2457c6bf115e 0x22bc0928a5905b2 0xb1458a89c491f7) (w 0xc0417f82a5058e 0x22bc47d81250262 0x135453a41318d7e 0x340d984d30646)) (q (w 0x3c16283010382 0x1d8c16c8798854b 0x1ea416c8772915f 0x19dc16c867a91f7) (w 0x2a665b481309213 0x1445808b331395 0x2a640308909120e 0x241e4f885df0d7e))) (q (q (w 0x24bc16382a5040d 0x1b42f88007001e 0x55448386bf1532 0x241c4fb81310242) (w 0xa9614683008263 0x2d32483c4bf0a55 0x21bc35f82ff16c6 0x21bc18082e70262)) (q (w 0x35421b49098262 0x272e0ec8184925f 0x1740c149f18dda 0x1bb44f8820b040e) (w 0xb145b189de93e3 0x27de17f8301058e 0x1afc098886f1212 0x1afe24185e88263)))))))) (q (q (q (q (q (q (q (w 0x77a54cc32507b5 0x65458a820d0062 0x6407a4ab98382 0x295630a8a549603) (w 0xc9a58ac5a90dc9 0xce45754b3387ae 0x71c1ac851896c7 0x120c37943598b9a)) (q (w 0x2da628584ee96cb 0x1afa566c6051599 0x183441d46bf8c0e 0x5a41804b6d8c0e) (w 0x1d6445b84450ec2 0x5a616f829905ae 0x1a725b7c3550a31 0x81a0b4c2df02d2))) (q (q (w 0x111435b4b7183d2 0x11443544b738886 0x48c093818296eb 0x2dcc5ba87f296ef) (w 0x2de61b2882e96eb 0x2dee21a834f1339 0x1ad25bec4450d61 0xc41034b7f888a)) (q (w 0x2e0e45083009703 0x5a60b48299160e 0x2e1616882cf13bd 0x8324e8c06b13a1) (w 0xa1c4ef4b819702 0x7141064b87851a 0x2e2e06989ba9713 0x2e3618f83771081)))) (q (q (q (w 0x158a5c7c50f1505 0x343324563844a 0x175a5c8c80d0012 0x24ea5c9c435069e) (w 0xb643cb493b80ce 0xa3c5284b958ec2 0x59c0bc8670972f 0x290e0ae8a429733)) (q (w 0x2e6e3b683bb0ebd 0xa725cec87b0c01 0x2e8615e8b9f8202 0x18025d1c0590ebd) (w 0x33446c4ba58a9e 0x132618984c8974f 0x2cba3dbc3110f6d 0x24241714ba98832))) (q (q (w 0x150626b854085c7 0x2c3a484cb991331 0x18244424999861e 0x275630289d4910b) (w 0x1cb2587c2cb166d 0x180c4c2472d801a 0x261e3028986930b 0x22da047c4a5011d)) (q (w 0x2dac4e34b3796ce 0x12a62548ada938f 0xcaa512c4a71449 0x116457e432b894e) (w 0x2ca61918b2895b7 0x2e4a0e8c61103a1 0x127c3914b6788b2 0x1c8e18489c8893f))))) (q (q (q (q (w 0x138a4c6c6131319 0x5c44fa44e385b2 0x111e2d784469393 0x283a4fac195171d) (w 0x6745144b6b8c06 0x230e30188c29453 0x17a2561c6111585 0x18345534b8f8c12)) (q (w 0x2e4e2528472954f 0x1d225ccc49d0971 0xb6454947498c0e 0xb5e16b86009527) (w 0x29aa0bdc17b0349 0x150c54e41a5895a 0x2a7630684ba94d7 0x21425d5c2db10cd))) (q (q (w 0x127425b48518b46 0x11d62d48474975b 0xda2396c1a10e59 0x11645a84369894a) (w 0xffe2ef83fe96a3 0x2cea0e8c4a103a1 0x12844cb4b3b8a9a 0x22060ce8880932f)) (q (w 0x2b0a271c61309c5 0x129c50d44a18942 0x2c0e3038b029587 0x24da553c177154d) (w 0x182416b493780da 0x11b6252846c85af 0x295a252c6131755 0x57436e4a578c2a)))) (q (q (q (w 0x29263c18a489757 0x1a725d7c4871309 0x12ec0ba8bb19706 0x2c1c0b485ff0be6) (w 0xb8439b80610cee 0x2ece16f8299116e 0x1b0451d8aa90ec5 0x12d425d8bb102d6)) (q (w 0x5a42ff85f31766 0xb7c14c88b7160e 0x2aa64ad82fa82d3 0x271a5d8c3bb02d1) (w 0x82c0f68b8913f2 0x2ec43b6856b0ada 0xa641708737160e 0x2ec60b483b505be))) (q (q (w 0x55a5d9c4e9168d 0x2ec43af815916b2 0xed416f8299116e 0x22dc0b48a6702d2) (w 0x5a616f82e10532 0xb7e2ff85f31499 0xb863f183bd0d25 0x81c5c081ed03bd)) (q (w 0x135426b856894cf 0x2ec61d384f496b3 0x2ed61d783611725 0x29fa5dbc16b0d89) (w 0x2bdc28c4bb9806a 0x19c4c5451989de 0x2eee0f782fe95ef 0xaf43a4c5890e91)))))) (q (q (q (q (q (w 0x2efe2438986977b 0x2e4a196c32d0a01 0x1ac31b450187ca 0x2f065c282fc9727) (w 0x2064004800d0cc5 0x2be657c84f49787 0x1fd25e2c329152d 0x2f263f88bc78b12)) (q (w 0x1b9a5e5c3650a59 0x7a5e6c1690262 0xb8c5e64bcf86ba 0x13e1ca804e85c7) (w 0x132e10684cb0761 0x2f3616382c51389 0x40c5e8c4870e29 0x2f561df89d497a7))) (q (q (w 0x206440a85891039 0x22ec2c489a897af 0x2f5c004800d0cc6 0x24006818897af) (w 0x340c14bd989a6 0x1046208859897b7 0x2f7634783bf0fbd 0x2f7e41a85891061)) (q (w 0x1f7436b8a251051 0x2f8637e88350ffe 0x2f8e36d84871005 0x12f25f2c5890ee1) (w 0x120c4c344bd8832 0x2fa624881d097cf 0x2f525f5c2c3130d 0x5ac16f4bed844a)))) (q (q (q (w 0x2fbe10d867085bf 0x2fc60188039075d 0x175a5f9c12b14fd 0x142c2e88bf58e7a) (w 0x16242f34bf7851a 0x25525fcc5330c0a 0xa342e8495584f6 0x2fec1438bd897f7)) (q (w 0x4c434f4bfb8ba2 0x3434c4bfd82d2 0x6125ffc6ad0012 0x2438c4c01801a) (w 0xa7a601c7d7001a 0x153c40f4c0582d2 0x1ca40124c078aa6 0x302608086ce8e53))) (q (q (w 0x1fea588c5031621 0xb943ab4c0b8982 0x4346044c0d82d2 0x303e1b286bc9813) (w 0x2ace5598b591389 0x30460d181cb040d 0x1aa2609c5ad1045 0x99a60ac0cb0182)) (q (w 0x1daa60bc22d0b52 0x180260cc757039e 0x5ac3364c1b8c1a 0xa40264c1d82de) (w 0x26aa026c14d028e 0x82a4d5c1690b52 0x43435d4c1f83be 0x30c3b04c21820a))))) (q (q (q (q (w 0x2f2a061cc150d3a 0x7fa60ac54f039e 0x240084c2382d2 0x309e1e884b4984b) (w 0x2024004800d0c81 0x26a600689a89853 0x1802615c0531845 0x110c1b44c2d87a2)) (q (w 0x153c0e78c2a985f 0x12be25783a29857 0xa72618c0cb04d1 0x10544444c3382d2) (w 0x9d40b082f2986b 0x30e60678184986f 0x24fa61dc50b0e75 0x125a49fc55500b2))) (q (q (w 0x30f60a38143008e 0x30fe2d485af0fe1 0x30ca589c5871625 0x13542e74c418202) (w 0x20f43d144d989b2 0x153c3ed4c43939e 0x4c43bd4c458aaa 0x1841054c4782d2)) (q (w 0x312e244863e9893 0x22a215fc2bf0581 0x190a160c1570222 0x312a626c48d0912) (w 0x19542624c4b891a 0x13f627e8642898b 0xf142b083470975 0x14622b0c5f70bea)))) (q (q (q (w 0x18722fbc4ef1712 0x2ad2138c27904e2 0xd8435e42798226 0x313e01e81428cab) (w 0x55a628c10f11ed 0x1ac1054c5380c2 0x27f608889fc98ab 0xbca62bc3730f6d)) (q (w 0xeba62cc5e90b6e 0x185a62dc05f06e6 0x5a43004c5d8212 0x318628185d098bf) (w 0xbca5b4c1af16d1 0xad43048c6382d2 0x22540f68a8298cb 0x136c3f7891718cf))) (q (q (w 0x25762a1895c98d3 0x1824635c1691859 0x175c2c98a2898db 0x237448b8c611506) (w 0x1fac0b382f304da 0x1ec42a1854b0fde 0x1e5c15a860902d2 0x97414e4c6f8fda)) (q (w 0x31bc4498c5f04bb 0x176c3f288b5021a 0xad4304876102d2 0x1bc2637c6f10f2e) (w 0x2c82638c7971126 0x1fbc48b85d71116 0x1fa43f685430a96 0x1aa446e826d0f62))))))) (q (q (q (q (q (q (w 0x1e5c3be8c7104ea 0x31bc61f8c6d0ec2 0x222e3be87970ec2 0x5a414e80ff1149) (w 0x1aa462886cc853b 0x1a0c454817302da 0xcfa0b6c06100ce 0x9dc6324173819a)) (q (w 0x1b2458985e8914b 0xbcc13688dd0906 0x1b32589c7970c12 0x26c45481710222) (w 0x2c4c0b6815902ae 0x1f943cb82b502d2 0x2c4e445877d0bb6 0x31be3f585510539))) (q (q (w 0x295c3f785470539 0xad43f2848318de 0x1f4403688b8853b 0xf4414e87ed0a9a) (w 0x9d435483d105ae 0x30fc3cb8c6511ba 0xa763b087f1045a 0xa740b68b0502ad)) (q (w 0x222c58987f1045a 0x1d840b48797056a 0xd04391416d8efa 0x12dc25c837d0802) (w 0x22a4044896108de 0x17ec2f787e700d6 0x1c6a14ec483021a 0xa2c38d42d785a2)))) (q (q (q (w 0x17ee17f830105a2 0x222e3f585ad18bd 0x81a2fdcb1d0bf5 0x132c2b648b98346) (w 0x12e410583b518d2 0x1f442f78483053a 0x1fbc2a587eb0a9a 0xb5a14ec7ed0a86)) (q (w 0x132e17f89f9054a 0x14c42998a910fdd 0x168c2d682450fd6 0xd8c1a083b510f6) (w 0x258425b84b90c02 0x1f9c3d786070906 0x1fb4086829d0ec2 0x15c42ed87e5116a))) (q (q (w 0xa76378877d02d2 0x17ec18089c112d1 0x8b4619436385fe 0x17ec5cf86cc8fcf) (w 0xf4450848b582d2 0x150c3f64a1182d2 0xb5e16782d69523 0x2a54582c26d0601)) (q (w 0x8b437888b50186 0x1d843f88c3f0ec2 0x9b44dc48b58efa 0x1b342fd80c305f6) (w 0x5a445a82ad057a 0x1d843f88c3f0de2 0x30e0b6829d0efa 0x58c36685fb0d51))))) (q (q (q (q (w 0x15343f6429d82ba 0xa7437845fb8fa2 0x174a061c0c302da 0x17ea14ec595050e) (w 0x245a1b1c36300da 0x1fb42b482970a96 0x1c6c0f481ed05f6 0xe446645fb8fde)) (q (w 0x66c54181df09d2 0x82c10681af0bf6 0x152c3e887eb00da 0xd8c3f787ed0a9a) (w 0xd8e061816d1522 0x17ee61f8a110ef9 0x1b43e884ab16ad 0x1b344ff89c1090e))) (q (q (w 0x1fb455c82d70e36 0x17ec3be85db0fca 0xd8c17f830113f2 0x30e061816d0ec2) (w 0x5b634181750d51 0xb5e5908aaf064d 0x29ea1b1c1691741 0xbd2251c6070946)) (q (w 0x17ee0b484ab8c2a 0x1f463f5854b0fd9 0x31aa12ec25d05e5 0x14ec1d748b58a86) (w 0x41b5453b9082 0x30e06187f48003 0x22121b5c5130bb1 0x153c3f645138432)))) (q (q (q (w 0x18240b48afa8bb3 0x105451449b9856a 0x245c6308a830bae 0x28463f587b10fde) (w 0x1d0a514c5331829 0x21ec3008a7b8bb2 0x1e5c30480c302d2 0x2a461e887f50efa)) (q (w 0x1fd2445c6091115 0x7f2540c1691502 0x7f60b4866704c2 0x66c1eb82d70525) (w 0x27d4541856d071a 0x1fbc48b8683112a 0x7f410c82171422 0x2a0461f87ed039e))) (q (q (w 0x2a4453d888b09b6 0x1df43d887e907a2 0x1fd406187430ec2 0xe4419342d78f2e) (w 0xa6a333c56b1296 0x30c53d429b82d2 0x1fd43038b9c9117 0x222c3be816907a2)) (q (w 0x41e0838c5c9117 0x1f9a48bc1cf0fd9 0x1802508c2bd0202 0xbf253dc1690bb2) (w 0x132c4ff4a81850e 0x222c16b877d0bb6 0x1d0c48b8c048997 0x30c3be84cb156e)))))) (q (q (q (q (q (w 0x5a45d242d785ae 0x181c61f8a7a8997 0x1d843be82d707a2 0x30e3fa80c30e86) (w 0x199a16bc63b0985 0x185456e44c38826 0x199e24189848c77 0x114e312864f08a5)) (q (w 0x15ac2b6853d162d 0x193e1ea8b328a7b 0x114041488b8a7a 0x27fe5c08a5a922f) (w 0x296e28283d70ad9 0x207a53dc2b51809 0xbca439c873128a 0x15343ef4a9184ee))) (q (q (w 0x24143d44add9056 0x2c4e13b86c095f7 0x2c5e41d84831005 0x15e2599c6c90ec5) (w 0xc242154b9d8b12 0x108c2374b9f860a 0xac0a54423896e 0x2e8616186ca88df)) (q (w 0x25625d2c1d11051 0x7c444a4c5d8b5e 0x31be2a187fe98d3 0x1f72638c24d0ba5) (w 0x1db2639c54d0a86 0x7263ac7690a06 0xeec346401d86ba 0x13ca1aecb4f0d02)))) (q (q (q (w 0x16ac3b44b4f8a16 0x143c2b64c778b5e 0x82a63dc3d318f3 0x2e8c3724c7d83a6) (w 0x263c13e869c9747 0x263c4e986a084fb 0x31fe2a686b093a7 0x246004c818d4e)) (q (w 0x32c0474c018342 0x256613b89589907 0x219a642c32906d1 0x108c300486784ee) (w 0x26a640a89a88847 0x12e2532c21914c9 0x11f45344c8786ba 0x15542a487dc9913))) (q (q (w 0x1a4413b86769917 0x14d601c8534991b 0x2e62647cac30df5 0x120c3424b998906) (w 0xe2c1ed4c918d26 0x1c0a1edcaf30ad6 0x122c3214b6596ca 0x2a44380448b891e)) (q (w 0x434211448f8dca 0xa7c0fc88b08847 0x7e630082b5021a 0xa7e26884cd0b81) (w 0x134636085a30db5 0x1d8a458c5030bad 0x79a3f2c7e50196 0x79e2f285e90702))))) (q (q (q (q (w 0x2a46189830d09d9 0x1b22649c4831175 0xed40434c958886 0x326615f8c4c992f) (w 0x245a612c00d1849 0x1b243b94c9b87a6 0x327e0868756993b 0x512650c0470289)) (q (w 0x24fa651c493016a 0x183c433426184c2 0x219e01e807e8c1f 0x329636583650da9) (w 0x329e0b881790cdd 0x32a614485950ba5 0x185413b84430b8d 0x32b62d38ac29957))) (q (q (w 0x32be16682cb13bd 0x32c63ed85330fb9 0x1b6a659c83f0289 0x9dc3f04b139626) (w 0x237c3fa4cb58ebe 0x1fac2d6876091bf 0x12140e847eb98ee 0x24006865e98ef)) (q (w 0x5460888150996f 0x32e6004800d0ca5 0x199265dc1710d95 0x7c45414cbd8222) (w 0x120c3fe4cbf8ad2 0x7bc0a24cc1905e 0x23941414cc385a6 0x3316487860091cb)))) (q (q (q (w 0x1e62663c5950ba1 0x5743624cc9811e 0x29f60e78a7c9997 0x15a2666c4f71675) (w 0xd844b04ccf83e2 0x334e08d88bc99a3 0x2400685a90ca1 0x2c5437f4cd594c6)) (q (w 0x16a42d2876899af 0x3364609876e99b3 0x336e0ae86c29827 0x2f0a66ecac31005) (w 0xa141458b5b0b46 0x200c2d1876299bf 0x5740b2866e99c3 0x2fbe5f786fc99c7))) (q (q (w 0x339630886071069 0x20a25d5cbab0e05 0x20ea673c789039e 0x19c2674c7730b46) (w 0x1e225b0cce316c2 0x169440f41ab8356 0x1f7410d868099d7 0x4c4606872899db)) (q (w 0x1d5c2d1878c981b 0x33c615e8c0499df 0x128a523c165148d 0x5dc3d14cf382ca) (w 0x58c3504cf58d66 0x5dc34b4cf782ce 0x168c4194cf982ce 0x16b43574cfb8eda)))))))))) (q (q (q (q (q (w 0x2438e4cfd8d3a 0x57434a4cff801a 0x5ac35d4d0182c6 0x32e2680cd010d2e) (w 0x11443f04cb99022 0x4343c64d038d4e 0x1fe467f4d059006 0x341e3438c2499ff)) (q (w 0x307434a81750cdd 0x2ffc0b58cb68cdf 0x342624886da983b 0x342e41a84910dad) (w 0x1ffa684cd091075 0x5d434b4d0d83a2 0x58c3364d0f82ca 0x1b2a687cd0f0ce2))) (q (q (w 0x1b5a688c6a702d6 0x1b42689c6b302d6 0x307660e8bff02d6 0x34563f18cb10bd5) (w 0x50c0a4841b0175 0x11e623c872c8837 0x33fa68bc2cf1351 0x275268cc2d1059e)) (q (w 0x86c4ea4d1b8792 0x120c0e84d1d8792 0x34860868aa09a3f 0xb4417c4d238906) (w 0x260c4c888c09a4b 0x10e2693c3d31323 0xe2c24b4d298b22 0x34b619284689a57)))) (q (q (q (w 0x34be2ce859f1045 0x20da32bc2d10cad 0x47423d4d318b4a 0x1f7c1de868e9a67) (w 0x34de1d2847a9a6b 0x34a619a87091a51 0x34e63c781cf105d 0x2a3c57e8c571181)) (q (w 0x2b7c2c8885b16de 0x146426d83350e12 0x164626d8d288a33 0x216e6978d311049) (w 0x10e257ec1d11061 0x6845ed4b6f866a 0xc3c42f4bdb8012 0x315e19a89d710bf))) (q (q (w 0x34a60ca85071505 0x3092502c4311409 0x5946718687163a 0x338e32b82f8984b) (w 0x264a42fc85f0765 0x264e418882917be 0x32da5efc9870df9 0x11143f746d18da2)) (q (w 0x261c3ff4cb78d66 0x2df65be87ec9a5f 0x1df2698c11111cd 0x27ba222c69f088a) (w 0x16c51e49ef80b6 0x333e66782fe947b 0x7a69dc02f0265 0x7e03e808306ae))))) (q (q (q (q (w 0x2f3a1abc11102a9 0x7cc0274bcf8392 0x7ce0368b92809f 0x1c425c9c1f71885) (w 0xa3c66f471181a2 0xa860b482a09887 0x2b3a382c4d90e09 0x16bc6184acf894e)) (q (w 0x2fde0cb8bf69863 0x32aa61bc2d9186d 0x2d644a14cab8b46 0x2cb61918b2c9287) (w 0x2552196c4cd0659 0x18442b049558b46 0x291e24e8a468ac3 0x29920fec5f503f9))) (q (q (w 0x12b45204a658aaa 0x127624e8a42895b 0x1712307c2e50c1d 0x15540ff45c58c1a) (w 0x290630185c283ff 0x14f20bfc17f0455 0x674445422b833a 0x222e2cf85c68a7b)) (q (w 0x264a521c5ed18b1 0xb8c24749938b3e 0xee614f83b8891f 0x30c22ffc5ff1819) (w 0x5a460b4c0d85ce 0x129e2538b56982f 0x2992596c3531659 0x5a453e46138c26)))) (q (q (q (w 0xb7616e863a94cb 0x290a261cb590985 0xc8454c463b8bf2 0x20cc4c988209487) (w 0x29f60f68c009327 0x1a2a54cc21b17a9 0x2d5e0e78ce70436 0x11ea5eac2bd175d)) (q (w 0xb144d44c31881a 0xb3c17c4c59858e 0x1b4c08287fa99bf 0x1df6221877c99cf) (w 0x208a69ec443011d 0x209a411c82b0a96 0x1fd269fc82f0a96 0xf243454d418886))) (q (q (w 0x26d65c089b49a87 0x1e126a2c1c513fd 0x1b526a3c7870a96 0x1ff26a4c6d30a96) (w 0x32426a5c7fb0a96 0x71428c4d4d8792 0x146656f88450b22 0x1f622c8ca2919fd)) (q (w 0x46c1554a298a9a 0x20cc22187ee9a9f 0x354e3be878c9aa3 0x1bca6aac4851005) (w 0x7fa6abcc211812 0x5780ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,54837267154132689459542323985201561671),(2,15089733908562725388294),(4,1026919682631073931),(6,1026919682631073939),(8,80274013634576),(13,7822338328240803946633),(14,128104380104841),(15,756688310013902988),(18,95663820357678),(38,66498447197157976588845200),(39,130302598029450),(43,2914864813214439653393),(55,7674777888649368551568),(71,517963990832963606),(74,990895282651816076),(87,64383048328715367900954771),(94,121508719665298),(97,14362820694),(131,117570471193471488694116358),(143,86322065391674),(151,981886983952629915),(152,1531967),(159,126458200129735),(168,716158662482206859),(180,516155),(182,963853892805378081),(185,716158662683549838),(189,2089335797133173826439968242941962),(191,2028404386284037923462673126735878),(193,106663836270730),(194,106664104706186),(195,106664641618058),(196,15234908298),(198,2150183021712667094620374800023562),(199,106663970488458),(200,106664238923914),(201,106664775794826),(208,107214464712872),(210,4353827965996116467737),(213,8855274904080005603375),(214,10847144907794660253702),(216,11678318759),(217,15436415143),(218,15436464295),(232,62128581632032),(237,102266259734699),(238,95669055742090),(239,102266125508746),(243,174245343403991477236379598329606440550466),(249,932341339932188702),(252,174245343444511726067505434725850502397983),(254,309520977762821076142776508458),(271,123616834470152191827386402),(277,9187564032779745771693),(279,11289920813158069854226),(280,11289920815357093109778),(282,9003105606938620502163),(283,102266662445202),(284,133053390684339),(285,133052988022930),(290,174245343485126068015606331356558073069634),(302,2596443078644095970021955156049946),(304,35968457975834282608156703),(312,123617129618052973334986786),(316,932347937874485393),(318,136349642924089),(333,32989308665898),(334,1121529912375124149),(335,576527280676577368),(336,32438948806682),(338,16711688361),(351,123617277192009961460531234),(352,7895922622209901838422),(362,869296995013304476),(363,213862125977699),(366,35738154893343),(367,562998336161030169),(368,113259362353233),(369,1294399),(395,14794739153262386675778),(405,4243215057748501389391),(406,297137347494716228791800496162),(411,117661570236615),(412,126457663258823),(413,68916704736828746720600217),(415,716158662482223246),(422,8966153565948462940307),(427,87421711728779),(428,131957033476281),(430,131955220938833),(433,562982392370028573),(436,517963990832963654),(437,9187577545777181294761),(442,113263389532298),(443,119860459298954),(444,119860593516682),(475,1089990971155439762),(476,174245177351918909838624457204208132227138),(488,95),(493,1085497267401113744),(499,12470404365078758055954),(500,977351493252546591),(508,1089990970954121427),(509,981902380739747986),(510,1089988771796639890),(511,968382784086392978),(514,9187564043226314367183),(520,134706416476340),(525,56826155056903920744022156),(527,73752592536779443454320793),(529,21269879230375591687409443985720344607),(532,1040450275608486035),(546,963872585039945786),(547,4722911482202070376473),(553,2434136767347830231678982132613144),(560,1040449725315375251),(561,14563532854),(563,936862535235526815),(566,517964540790104138),(567,66497856824778177679360139),(570,75264192533101615365374007),(572,6789212565475876470904),(581,15052993575241854238749),(583,74959230563730791508213790),(588,14832844956),(589,508958440845213713),(590,576510785988321309),(591,47833453879321),(592,64878769987646),(593,562999986569347103),(594,508942495779250208),(595,481935743771074586),(596,562999986703556637),(597,292768064666468384),(598,4353827965996116664351),(599,4058639521273291726862),(600,508963937799643153),(606,5050926655077383331691285249196232),(609,1085489020795486402),(610,222109000056931),(611,1884387),(612,1982691),(613,4722897966455855734831),(615,13429734148749316948012),(616,136349911801884),(620,16711983320),(625,4169256924873861890073),(637,7969961822627082592394),(638,1010195646232350740450671951938),(639,13282160193960348811304),(640,517963990765748250),(644,1121523315976626377),(646,75264524628591471295561922),(649,4612194960923368480800),(650,1080992019110232232),(651,1117020816129196200),(652,74962330121229603585056975),(655,38690238436165147829960747),(663,4058765635257266298927),(666,130305953980587),(669,8855432564711244300430),(670,9187564032778806075537),(671,16108069036),(672,15906611372),(688,535990485312413728),(689,38689795687284129957158929),(691,596757225045801650684908077250),(700,4353954082180255375410),(711,13724918087124272185396),(712,36225114144769767848094665902962204719),(716,134706416484532),(717,136355885252788),(728,117572463712091412198244406),(730,1121523315305160857),(733,9187564043225576104141),(734,38690238458672699398389817),(735,2454451369739659004851612786491424),(738,545000433883217976),(748,117655193960495),(760,118210050646163),(763,74962256293718159898493070),(765,292766965087731744),(767,1425471),(775,4464621008333423632416),(777,508966136822898735),(779,14351864145614343323654),(780,1035945575932575886),(781,14315123789751604543522),(782,15089887040847405711394),(785,14499591230488700059682),(786,14499591248083033849922),(787,118479158076802384079274038),(788,10603733055),(789,3186983),(790,14905428604010761609222),(791,1121523315976560841),(792,3186995),(795,86871217618974),(796,2028448957264014187361744988487686),(797,37783396511001936975593504),(798,14647165200672710262850),(799,14942313105852063088706),(800,126453636218982),(801,15052993570294320398402),(803,1089984367642452046),(805,3187027),(807,8892357580805304238225),(808,133050705985650),(809,131951194357872),(810,914281307998478367),(811,8412584596254762442891),(813,4722929496600915484731),(815,85771705991196),(817,136349240868984),(818,9799024746),(819,563016481593057340),(820,544971292731129894),(821,4612167936026263920666),(823,85772108693537),(825,62127709175822),(826,4353949547791886106646),(844,83572682735640),(862,414381198463688735),(863,68727262109756),(868,68725584363552),(872,810742502202245148),(880,396364600662482975),(881,1121528813870399686),(898,1121523865262686420),(900,125908511481958),(902,102264380407866),(904,968361341193633816),(906,517964540790104090),(908,113259496685646),(909,963869287847886934),(910,119856566452314),(911,7822338331541016559754),(913,282280555275775397087943393298),(915,6161707950666083065870),(916,102266259095598),(918,1026919683100868776),(920,12953395353),(922,98967590600828),(925,1121523865061171369),(926,134706416525492),(927,9187568547375093317812),(928,8523422700980246069390),(931,1121523863249158325),(932,563016481592803357),(933,118209916428351),(934,113810125013137),(935,75263602093183217221468220),(937,117659421818943),(958,963872582959571002),(974,864790096045736000),(987,116009685147786),(1000,126458199400534),(1010,981902372550991895),(1011,517946946456313882),(1013,15436791927),(1041,133056342933615),(1054,864786795631353905),(1055,1026942225639678146),(1056,113813011112078),(1057,131956831797359),(1058,1040455773166624934),(1059,1117019161626460249),(1060,1117024659184681049),(1061,932357836364963985),(1062,316946804609817446646217383953),(1063,8412692696941886718105),(1064,571996609764109536384279568406),(1065,12886327359),(1066,576509136184016927),(1067,48383880863775),(1068,3948026620722459328591),(1069,136355684073591),(1070,1026940026280878283),(1071,8412692695292820635790),(1072,8412670175645416308881),(1073,68916594069877852527411339),(1074,13825335350),(1075,7674552679528794251400),(1076,1080983767806247005),(1077,113257147187247),(1078,508958440845156369),(1079,12886196287),(1080,12482781247),(1081,16108011631),(1082,1044962121573064870),(1083,136353335009399),(1084,16643973207),(1085,16644751479),(1086,15436030071),(1087,16644882551),(1088,1117025214578606253),(1089,8043712770668483002454),(1090,562985691509030944),(1091,1085487370924056774),(1092,136355885252793),(1093,4722911475606074622008),(1094,118211527385238),(1095,102266997989522),(1096,38690238206454625577926688),(1097,562985691509096479),(1098,136905372827879),(1099,1121523864993988761),(1100,4722659249833994616863),(1101,87421711769654),(1102,118208171548814),(1103,118208171557017),(1104,12416393279),(1105,716157013415608374),(1106,4612230989720387510304),(1107,113811198828698),(1108,117657543196758),(1109,12483674175),(1110,716152614698319918),(1111,119859653066815),(1112,1121528813870317752),(1113,576511335207272479),(1114,576525631073640507),(1115,12483543103),(1116,11745443879),(1117,9799024764),(1118,105562915291200),(1119,837756952402681914),(1120,1040449725382910154),(1121,4612231017210325770269),(1122,68312241840519033654427750),(1123,117657945956491),(1124,13282155690358707970088),(1125,113808983597131),(1126,932356186829086879),(1127,986406526565638286),(1128,35667554709024130031992854),(1129,136353267245134),(1130,117660630048832),(1131,117658348347422),(1132,9799024694),(1133,96218878427275),(1134,1117010368217661497),(1135,14362312823),(1136,136353803870262),(1137,1121530462063755417),(1138,2434136759790973803798492227059736),(1139,113810125045899),(1140,7121294494496553648182),(1141,113811198918815),(1142,14315123807345938333762),(1143,136350046019614),(1144,118211795427475),(1145,96217939001483),(1146,3948013102774872055822),(1147,87421510426771),(1148,102815008759955),(1149,12885917759),(1150,132505044328590),(1151,102815008776282),(1152,788217356300238987),(1153,14430003350),(1154,8043645175991202480160),(1155,1022377595801264170),(1156,105563720646689),(1157,932341340804694166),(1158,1117025761380720704),(1159,136352327721024),(1160,120410952949907),(1161,1121524408642306150),(1162,136354006221005),(1163,936843840786145422),(1164,1085494517078286505),(1165,8154433764214355206280),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,85766269542459),(1170,864793938631483456),(1171,85769021038653),(1172,927847088032440384),(1173,15503745190),(1174,4722659247634971361311),(1175,7969961829221736317074),(1176,1121528813870399654),(1177,118208171581587),(1178,8043712772873949134986),(1179,8043712770123626700938),(1180,38688024583653881232490513),(1181,102816082550923),(1182,113812004266123),(1183,355810761995763743),(1184,66528238559257),(1185,1117025214578606248),(1186,16107036775),(1187,16711983288),(1188,113812742332555),(1189,16175014089),(1190,8855414550312466382990),(1191,16107552879),(1192,106115422945461),(1193,131955691233424),(1194,4464503913093844484121),(1195,4611978786491785805853),(1196,36574359866792833389576223),(1197,136351858401432),(1198,563012083009732650),(1199,132503567696041),(1200,68725584248858),(1201,4722929496602325114971),(1202,4243246592293017018410),(1203,87421711728787),(1204,851282596570955932),(1205,132506722099345),(1206,15906472108),(1207,4722929492202868924445),(1208,33249407921889691792883726),(1209,8043748777478558138458),(1210,106115355795602),(1211,128108541427911),(1212,8596759265629327753272),(1213,1116979576859156510),(1214,119308287082633),(1215,1116998267818156087),(1216,932356186829086859),(1217,8523377664984039940300),(1218,563016481593065532),(1219,563012083009683516),(1220,4612231018861203963954),(1221,87421711663243),(1222,4612194960923368357905),(1223,1116976274834137143),(1224,8892371094903124000975),(1225,9150675063626592550962),(1226,132506722107501),(1227,62128313196576),(1228,1026942225639629000),(1229,35667111987164711735386134),(1230,69521204589670402503540930),(1231,8892357580805304344770),(1232,7600896314770914394139),(1233,66499000698578074529382538),(1234,119861129699418),(1235,38689795687281930933755921),(1236,1089970077414260850),(1237,517946396499173414),(1238,7084261359569871495198),(1239,6161743979463571816470),(1240,1116999922856960055),(1241,4353949569234174959671),(1242,103916332507302),(1243,4353683833214512390169),(1244,833234654902837280),(1245,873794544776364170),(1246,5571448169104933314598),(1247,113812541137055),(1248,103915594293390),(1249,111612175433867),(1250,1026919682832433320),(1251,837768498281513023),(1252,563001636373930013),(1253,873801143792525458),(1254,8596759265629327523896),(1255,1080943079768596527),(1256,114363102257291),(1257,1116998270905163831),(1258,563012083009585200),(1259,1040449725315760270),(1260,127008761233582),(1261,7084252354570109820987),(1262,8412710712439907877058),(1263,810742502202261534),(1264,936862535503962271),(1265,119859250413631),(1266,788217355763310608),(1267,118211594494102),(1268,120407194804371),(1269,4612231018861204095058),(1270,9187568547375831777492),(1271,120407194738827),(1272,6899870500373379817502),(1273,75264635363109006095352008),(1274,16712081577),(1275,869297544165048350),(1276,1581237),(1277,1121529363693240532),(1278,87421711687819),(1279,102266326843558),(1280,6936818043812565958802),(1281,1572993),(1282,119310837670039),(1283,113810125013131),(1284,1094495120471548054),(1285,136905573990569),(1286,4611978784842115702810),(1287,4722911481653858385982),(1288,4612203964823819771933),(1289,563014831990071358),(1290,270248416054075421),(1291,4464404833902378024992),(1292,4353940568632795340862),(1293,4722897966455855898686),(1294,563012083009732682),(1295,136905372786896),(1296,106664104779922),(1297,563016479981961241),(1298,4612167953620597465117),(1299,571997214079711165617330774162),(1300,1035941171442835558),(1301,75264155684704447117074579),(1302,4722911483302722863129),(1303,531472589483401241),(1304,7674746346957826039948),(1305,1040449725517127830),(1306,576508586428203033),(1307,114363102093451),(1308,936862535235395729),(1309,120407194837134),(1310,111611101716619),(1311,4058707078016749789201),(1312,4612231018861271253048),(1313,117112015798416),(1314,35667554925223303713710150),(1315,562999987106209809),(1316,837768498281513018),(1317,4722861935459813539895),(1318,4722929484506018873373),(1319,102815008792718),(1320,106115422945437),(1321,6825984441038381629580),(1322,292768064666533913),(1323,75264524642037391272976416),(1324,102815008776246),(1325,132506654941329),(1326,4612095881731566354463),(1327,123615100291544634567647238),(1328,6825871834553210798184),(1329,98967590600758),(1330,3948013091778883608607),(1331,130304611573926),(1332,977351494192562208),(1333,563012083009781840),(1334,50583642456138),(1335,2515308503280075497729613917339700),(1336,4722875441310759321679),(1337,1121523315976634537),(1338,70126220951341723301773506),(1339,1121530463808970968),(1340,576529477887787088),(1341,562985691508981786),(1342,1067478468093370536),(1343,873794546387083410),(1344,136902151209141),(1345,16175136940),(1346,1121530461929537689),(1347,3468402267055859392541),(1348,126455582638248),(1349,4722789871818059030559),(1350,12952510521),(1351,1040450275608510671),(1352,15571148995),(1353,4722659247085215547417),(1354,4353683833214512390166),(1355,531473140380385302),(1356,4612194984014454841361),(1357,576529477887787040),(1358,544987237864570912),(1359,7084337941660231131200),(1360,50583642456090),(1361,981899081869263046),(1362,4722861930511541452855),(1363,544971293200973849),(1364,1116998823077847192),(1365,779209056929824904),(1366,4722789871817454780433),(1367,9187573055923462799573),(1368,12953428125),(1369,1085466477786890286),(1370,113810125045905),(1371,1581117),(1372,102266997956777),(1373,8892267462627630481468),(1374,3468402267056396263453),(1375,38690238431651101231513651),(1376,16107036726),(1377,4722897966455654572094),(1378,6936818043812565958807),(1379,2271889873848535090615370251567138),(1380,103916332540050),(1381,864793943463911488),(1382,563013732679901244),(1383,481935193277063238),(1384,12953542829),(1385,8966158069548157419667),(1386,50033282474013),(1387,616566985868164851538708725954),(1388,869298643206905910),(1389,9187568546825404866761),(1390,133054732320879),(1391,1044962122311327951),(1392,4722875438011351556121),(1393,972895731106177177),(1394,136905372786893),(1395,1085485721589465289),(1396,118761684885575),(1397,8929206035155875692742),(1398,1085494518957662409),(1399,132505110683753),(1400,896281202871492633),(1401,16175169737),(1402,986375739837407374),(1403,96217939026059),(1404,1040455773099507878),(1405,981890277789138976),(1406,8929305058264329347104),(1407,106115490029721),(1408,7969898747490334834833),(1409,563001635836788765),(1410,1581113),(1411,12886425663),(1412,9187568547375831777481),(1413,8412710713539151020189),(1414,16711688345),(1415,990894734506696851),(1416,9187564043226314031272),(1417,1116978473857392668),(1418,86869405491230),(1419,136354072559709),(1420,9187505488733838868674),(1421,119302380855327),(1422,106115020071065),(1423,70126220951343373106135234),(1424,9187505488733100589209),(1425,4722897968105123176495),(1426,127008760971335),(1427,75264561580636860640370904),(1428,1121529364297220297),(1429,1094493471136465043),(1430,136905439715529),(1431,134706416484541),(1432,4722789871817522159633),(1433,981853444149526560),(1434,1121515068766748853),(1435,837765747757408319),(1436,10671538203),(1437,563012083009781839),(1438,113811198886033),(1439,132505111470253),(1440,1103514963841392824),(1441,102266997989527),(1442,1049453072588349580),(1443,15638249639),(1444,62128581705807),(1445,127005338452137),(1446,869298644482064438),(1447,1121523314097201318),(1448,9187568539678377894089),(1449,14631010397),(1450,1040455773166624942),(1451,72542412014223955658661931),(1452,1974501),(1453,869296444452053046),(1454,69823878752919380542677186),(1455,517963990765379610),(1456,86871888756769),(1457,599232500292505206097327014088),(1458,119857371389982),(1459,1121514518809747640),(1460,1121523315976298665),(1461,4612231017211601076286),(1462,2031745),(1463,1040450275608486038),(1464,103915594293414),(1465,136349643120727),(1466,136353804386393),(1467,986394982230515867),(1468,68175828475979),(1469,70428415467721786926940354),(1470,117657945587801),(1471,1089954680358510679),(1472,11745411211),(1473,12953264191),(1474,7121294485151041167390),(1475,9187347845151808798750),(1476,128104850071694),(1477,64986920929204273545330826),(1478,981898531710288010),(1479,563013731270271036),(1480,98967590600810),(1481,1080969473349263407),(1482,117660629778495),(1483,1121502422637977753),(1484,576529477887721504),(1485,131955220422710),(1486,37783396506510983476994098),(1487,531476438915244054),(1488,7600761188634916823101),(1489,927828388281180175),(1490,1080922190859853856),(1491,716156463526002742),(1492,134706416558269),(1493,86871888592929),(1494,576511335945928736),(1495,4612231017210325729309),(1496,8523413690482456576143),(1497,15637995687),(1498,62871780211568413543907354),(1499,864776894657339417),(1500,873794545380376715),(1501,12953428109),(1502,563016481592795165),(1503,4612194984015260254237),(1504,7121271967152904314910),(1505,1116991675178483832),(1506,896281202939060246),(1507,963836848563445846),(1508,1089988765688963158),(1509,4058770143805837008938),(1510,8412584596256037658792),(1511,15637610633),(1512,4612203982418153283610),(1513,4612203982418153299997),(1514,4612231017210325721117),(1515,9150675030637351862389),(1516,124806650757288),(1517,1026919682631073959),(1518,8929151952371149840465),(1519,72541378911013826168586270),(1520,8855419053359653683312),(1521,9150566931049000927325),(1522,1116961434917298230),(1523,563012083009675324),(1524,563012081130143773),(1525,4612194984015327404061),(1526,4612194984014454988817),(1527,8855148803289835233310),(1528,114363102224523),(1529,8080547705428576125083),(1530,9187582063672540201140),(1531,1121529363625943209),(1532,4612231017211802509372),(1533,9187577554575019221164),(1534,10201063448),(1535,810742502202212376),(1536,1026919682631098536),(1537,927840490828922958),(1538,32989308600346),(1539,15435948079),(1540,981870484633411611),(1541,8486484121854260568154),(1542,391843957598109727),(1543,3948017612972643278879),(1544,11744403495),(1545,16242229367),(1546,3984978655114472939567),(1547,517946396499173398),(1548,102258205646891),(1549,545000433480613950),(1550,6641602578040793268257),(1551,837765749502230666),(1552,711654509138894875),(1553,4058549434985549742094),(1554,58337017233056073467043871),(1555,70374918914128),(1556,1035926881885814886),(1557,3947868970543292342289),(1558,70376663924798),(1559,544998782938046534),(1560,8117553800061904306330),(1561,32989308665882),(1562,136355885293753),(1563,4722659249834464370713),(1564,7932973744041330139274),(1565,1121523315305357481),(1566,65894279435247594815783057),(1567,133055269232695),(1568,270248416590946333),(1569,869296444452053111),(1570,13825335343),(1571,13825065023),(1572,96218677239953),(1573,14942425704639981224002),(1574,15053106169082238533698),(1575,6936682921528617214091),(1576,87421711753363),(1577,96217939001489),(1578,113811198918795),(1579,69823878775441777262977166),(1580,8929093430319905046642),(1581,986402681496150155),(1582,391843957598208031),(1583,576525630872207419),(1584,1121530463808970936),(1585,4722659249834733010976),(1586,562985691509096480),(1587,1121528813937549483),(1588,1121528813870096557),(1589,70376663924795),(1590,563014831989858363),(1591,1080983764786307162),(1592,1121515066820567219),(1593,131955220668523),(1594,1121524407836917814),(1595,508956790973792285),(1596,136905372598441),(1597,1121528812259319953),(1598,102816082665614),(1599,83570333442072),(1600,113259899117592),(1601,4243161012903638130719),(1602,896279553872953431),(1603,72543149884024840212152352),(1604,995414823251197984),(1605,131955220668463),(1606,1116971876787626000),(1607,47757292772735511156998174),(1608,119856431865872),(1609,80273610612827),(1610,563016479982411808),(1611,79723989368913),(1612,2535548816574497813508442351271970),(1613,8892262983769162653838),(1614,50033685086240),(1615,837719562094108699),(1616,8117490716677812420753),(1617,8080633257327412322444),(1618,927827291252809756),(1619,85771571175457),(1620,1121529912375025817),(1621,544992735355478071),(1622,38689869460740280534294590),(1623,6973711525362110013470),(1624,1080977168656080974),(1625,564566249851460306447029665932),(1626,1117005962520567865),(1627,1080981568514555993),(1628,1080962878159519856),(1629,927827290380312609),(1630,716158662817759338),(1631,16175136957),(1632,14630600797),(1633,544751652698615851515485831316),(1634,74960484942352545051312190),(1635,1121529913448792245),(1636,65893541236683935987531798),(1637,864776894657339423),(1638,1049407440238239823),(1639,132506721984685),(1640,111608819572762),(1641,7084391983756851953728),(1642,8929251051358054056055),(1643,133051511136286),(1644,15436013683),(1645,837755296490463263),(1646,614084150665624593343284109374),(1647,106115221594269),(1648,136354072551514),(1649,8412584593505983373451),(1650,1966209),(1651,8486484144393913065499),(1652,16644014199),(1653,126451824091242),(1654,8855364976073895190575),(1655,136351925067834),(1656,562982391833141274),(1657,562999986569338897),(1658,1080969473886650401),(1659,105563317084191),(1660,86871619674145),(1661,136355548946544),(1662,126454038716440),(1663,981883686357368922),(1664,86871888822305),(1665,1117005967486820430),(1666,9150566947541339070491),(1667,810742502202146832),(1668,136349911810141),(1669,131951865233501),(1670,8855418990682926866464),(1671,86871620321313),(1672,927827295346475041),(1673,1080949682677350433),(1674,8855364967278741930044),(1675,73147133381172415805235314),(1676,8043649714780571410522),(1677,563012083009323025),(1678,563012083009314833),(1679,563012081935835168),(1680,414381199000559647),(1681,562999986703786015),(1682,106115221528733),(1683,8892371094903123992721),(1684,16175128745),(1685,121510666338513),(1686,1117012018358452376),(1687,72543592520302671315025980),(1688,113810125070475),(1689,8117553796212875042955),(1690,1089984369185931345),(1691,66499000698579723998519450),(1692,102262903267371),(1693,8043618171440365453455),(1694,544998782938046486),(1695,15436054639),(1696,117656066662489),(1697,79172421369937),(1698,1049440979504169129),(1699,126456320352314),(1700,126454307086364),(1701,126458467835994),(1702,981863891188031569),(1703,6936818042713054355595),(1704,1117024663345430617),(1705,1117010367815032890),(1706,1117012562409136157),(1707,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577883,get4 s2577883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a0ffc4f91115 0x1ba227cc20b03d6 0x19ea445ccf719f2 0x5e44f24d5982ea) (w 0x5dc34f4d5b953e 0xad45534d5d8eea 0x358603081589abf 0x2f9a6b1c9fd0ca5)) (q (w 0x26fc4dd4d65856a 0x1b1408b8cd29acf 0x2b2e56586e902ba 0x334e09081130cbd) (w 0x3ca6accd590d41 0x332c3744d698156 0x12ec2af82f69997 0x59c35d455f8c02))) (q (q (w 0x1bba665cccb02e2 0x1be26b5c79502ce 0x3ca6b6c79f02ce 0x18da4bec0f712fa) (w 0x2b2c08b8d6f82ce 0x35bc45e4d719996 0x35ce00c807e9adf 0x216a6bac5df1005)) (q (w 0x30d42c2485b8bba 0x1e7c2a587a0986b 0x35e602e820a9aef 0x35ee320854b0cc9) (w 0xd7a514ca29103d 0xeaa00dc5110036 0x18a43ba435f933e 0x15443ed451182d2)))) (q (q (q (w 0x1bea314ca290a96 0x19b2514c6f90a96 0x334a336c17902ee 0x2b2e565812502e2) (w 0x35c6665811b1ae1 0x19ea6bec1710cbd 0x35fe65386c502de 0x359a62dc3d318b5)) (q (w 0xcc1d84d6780da 0x236e46d80089b03 0x360e188830d0869 0x21126c2c5410ad5) (w 0xcd421484fb0312 0x1c04d89a28853 0x361e0608c169347 0x1d5a25ec4bd13e5))) (q (q (w 0x36263b98677131a 0x2caa6c5c0d11ac1 0x223c2c24b2b81a6 0x223e2c983ed0ba6) (w 0x1d7c33b84b10ed9 0x36362818b1e8963 0x26aa6c7c9f51621 0xa4c2eb49ab8346)) (q (w 0x29dc53985030b2e 0x103c20c858494e7 0x48409286529b23 0x365611286789b27) (w 0xc0417f895b12d1 0x36660628c169b2f 0x22426cdc2b5130d 0x168c3b54d9d84ea))))) (q (q (q (q (w 0xf442d18c5e9b3f 0x1f8c69c805698bf 0xaf436d40578d26 0x368e25387869b43) (w 0x1b024e9c9d30eb1 0x19ae3b9876b0cd6 0x36960c381891b21 0x369e63985471051)) (q (w 0x13ea697cd2f0ff9 0x299c2b54da99766 0x1f8c60788049b57 0x20ca6d6c703105e) (w 0x1bea6d7c6030c0a 0x36c637986ef159e 0x1394447809d1b21 0x10dc21a85dd0b9e))) (q (q (w 0x323c377409d881e 0x168c561488f8de6 0x1d642d6879e991f 0x21661e888589b67) (w 0x198a695ca431a55 0x226c332871d191e 0x2b8c0aa83f70222 0xad455d4c8f81a2)) (q (w 0x1e9c51686a09577 0x2aec516c90f13a6 0xe442b54c8f991e 0x287c5bd840f092e) (w 0x36165588d849b6b 0x5a46478abb0f29 0x36146da84f716da 0x323e24c847d0ada)))) (q (q (q (w 0x27f421b80d31b49 0xe2c24b8a43081e 0x2cc2647c499191e 0x2cc61e887a91406) (w 0x2cc4558854107b5 0x126423e869305c2 0x27f459588ba85c3 0x126464782e107b7)) (q (w 0xad465a82dc85c3 0x18a452587d89663 0x5a43af8b31143e 0x280c377879507a2) (w 0xad435e848e9497 0x5a42a68365198a 0x2aec3d04b3187a2 0x286c3fe4b319662))) (q (q (w 0x5a45988c8f99c2 0x11f45258db507a2 0x24245018d2b0ada 0x1c046af86969663) (w 0x1ba234bc1690dd2 0xb845984cc5910a 0x2cc669584991b0a 0x1a4c2a68365147d)) (q (w 0x1c0c41787e3100a 0x2cc61e882e11662 0x28b415a827d05b9 0x2f3c03f46978d2e) (w 0x93c61e8135005e 0x174c1c9829304a2 0xfdc207857f092e 0x1a5c50f850f16f6)))))) (q (q (q (q (q (w 0x280c59884990bba 0x1a5e2b684f705c2 0x28b637482b5091d 0x1ca46bc8da9040d) (w 0x168c60281f90396 0x1dac3d0882d056a 0x280c0b4810d181e 0x9dc44941f987a2)) (q (w 0x7e43b188030f32 0x7e650185dd145a 0xa245c8885919fd 0x103c2bf853d0ba6) (w 0x287c2878b7b07be 0x15b4525869703f2 0x7e659882e108fa 0x323a34bc4a30fa5))) (q (q (w 0x2746d886970946 0x106421a899d0652 0xe2c1eb8497081e 0xb840b481f9076a) (w 0x2761e88a031662 0x1e820fccabb0dd1 0x59c3cc469782ce 0x292e34b8c0f145b)) (q (w 0x7e66b58a0303f2 0x2aee170809d08fa 0x10d41948a4b1b61 0xed41c58497081e) (w 0x11f404e8d6b1576 0x364438f409d85c2 0x24579872d0716 0x71c6c2800d17b2)))) (q (q (q (w 0x2d644fc85411506 0x36b2207cab10602 0x11f4170840f013a 0xad468a409d8932) (w 0x292e50182e18f2a 0x194a55dc3d1190d 0x292c55d89fd03a2 0x5e43404abb9406)) (q (w 0x261c3464af38f2a 0x20f2598c2b502f2 0x22f44ea811111e6 0x1a2a41ecb310f46) (w 0x20f43d08b3182f2 0x366c332483d86ba 0x20f44fe8653117a 0x126423e8b2b1576))) (q (q (w 0xf4425c483d813a 0x22460b488909577 0xeec5bdcc0f0df9 0x2e946868bcf9576) (w 0x2f7a525ca031496 0x1ba25d2c2b502ce 0x2e961b28ba50d7a 0x1bea5efca2d0de5)) (q (w 0x2e965d286978d2e 0x20f45258d6b17be 0x1c0a41ec09d08fa 0x5e40b3869307b6) (w 0x20d43d483bb1576 0x11f4501883d0fc6 0x27521edc09d0932 0x23cc1ae872919da))))) (q (q (q (q (w 0x1f7438c811113fa 0xd7241ec3d10fb6 0x12e2525c3bb1ac6 0x12e2643c3d10c0e) (w 0x2cac41e86071496 0x2a02525c3d10bba 0x30ec6018c8f859e 0x16b42d187d90fc2)) (q (w 0x31cc3008ab10ebe 0xf440b487db0c0e 0x2f3e23e8bce8c03 0x2f3c3ff83bb190d) (w 0x128a5e7c60708fa 0x1bec3fe88290776 0x11f45258601179e 0x2cac41e46018932))) (q (q (w 0xa2c48d4a4b8bba 0x2ac4601891b802e 0x5943538681163a 0x292e52586ef02c6) (w 0x1a3406881750d65 0x194c08889fd02aa 0x2ade55b8986979f 0x1a2c06881750d61)) (q (w 0x199408889fd02aa 0x321e5958bcf156e 0xd9455b86bd0df9 0x33b455b87fe99db) (w 0x2ac448d8b9099db 0x594358868b163a 0x321c67686fb02c6 0x126423e86011496)))) (q (q (q (w 0x22b410d80568c03 0x22ec4fe898b0d26 0x1c0a02bc5dd1656 0x20d41b280570d7a) (w 0x180441787e3100a 0x11f40b4809d07b6 0x27f438640578932 0xef40bc8aba813b)) (q (w 0x1774595809c87b7 0x1e1450f878c813b 0x2b0c3ab85ad0b46 0x14440b38abb076a) (w 0xf6c33c809d0dce 0x1dfc24c847d0eea 0x1e3c30387870ef6 0x126420785dd00ae))) (q (q (w 0x261c1778774813b 0xeec55d8ab713aa 0x1e3c303809d0f12 0x11f402b877b0f0e) (w 0xf4454340578bba 0x20146078702813b 0x33f40bb8db287b7 0x1e840bb86b0881f)) (q (w 0x18061e88a688a23 0x104c24b838b0985 0x1f8a525c0571237 0x12da170ca0305c2) (w 0xad46974a6987a2 0x19cc5e74a878f32 0x5640aa8051021e 0x29c467a4bcf81a2))))))) (q (q (q (q (q (q (w 0x2f3e1e88365179e 0x27f406889670cc9 0x5e40bb868b0d62 0x18045438bcf0f42) (w 0x29c441a4bcf887a 0x11f452582e1179e 0x280c02b8499087a 0x7e45344bcf87a2)) (q (w 0x18020fcc43d1406 0x7e43d4870302ce 0x104c24b838b08fa 0x7e65e78a0300ae) (w 0x18065438ba514d1 0xb8430083db105d 0x11f45018bcf03f2 0x12da0fcc057087a))) (q (q (w 0x20f2170c3d119ca 0x11a40688155021e 0x323c1528c0287b7 0x104c3f183db1562) (w 0x2c743988cb887b7 0xa9465c46019562 0x18042348c8f107b 0x20b2300c3bb1562)) (q (w 0x180425a4a879b3e 0x11f448d8ce507b6 0xc7c24c843d0bba 0x7e402b8413092e) (w 0x11f417043db87a2 0x5c04342e1887a 0x2ac458e8c03096b 0x5940b186810d4e)))) (q (q (q (w 0xe2c24c86ef05c2 0xb8620984970726 0x32221c9cb7b0ffd 0x29c41c9460187a2) (w 0x1174543439387a2 0x20a40b184a10d62 0x11f430083930df6 0x33941708169087a)) (q (w 0x15c0fc83db1496 0x544087870c83f3 0x5e4068867902aa 0x126425b87751aba) (w 0x182402b843d08fa 0x17740fc878f0eea 0x11f454542e187a2 0x1dd43048057087a))) (q (q (w 0xb840fc86e70f1e 0x130a170c3d10bba 0x17743c18393907e 0xf6c55b878887b7) (w 0x17743c3878f08fa 0x15e0fc805705c2 0x125a0fcc27b10a1 0x15e02b831d0636)) (q (w 0x1e82170c3d11559 0x1f4a1edc7950a9a 0xb72261c7fd0a9a 0xb761e884b70b7a) (w 0x1e7a25bc26d0e9d 0xbfa2dec7950aa2 0x27e4614460195b2 0x27d455886010b5a))))) (q (q (q (q (w 0x246e2d687628e9f 0x292e3d3859f0f3d 0x29c66398da70fb5 0x1d7a545c9fd0cc9) (w 0x1daa556c7d90b5a 0x27ca55bc81f0b5a 0x129c33249f389b2 0x20842d6876c96f7)) (q (w 0x2f3e2d68676974b 0x2ac43988b1d0e69 0x1f4c1dd87fe98e7 0x32265588c28990f) (w 0x34366478ced854a 0x1dca48dc91b0ff5 0x33c07a4d158b5a 0xacc6314d2b8156))) (q (q (w 0x1bbc1dd86fc98c7 0x357602e8d6e9a5f 0x1e526acc66d1ab1 0x2e843f14cbb9976) (w 0x14cc30285e49743 0x28fe1e88a3e9abf 0x46c08b818514fd 0x3616089889e9ac7)) (q (w 0x2d3a6c8c6070fc5 0x45c38c4b4f835e 0xa2c5284d9b8236 0x367e072814294a3) (w 0x306a6d2c2251259 0x5c436b4c1b87a2 0x36b60b387009b53 0x50a6d8c1670dc9)))) (q (q (q (w 0x16a441b4db38236 0x16743b84db58b46 0x20b26dbcdb50ede 0x20ba6dcc7e10a9a) (w 0x12e26ddc7e30a9a 0xf4423883d10736 0x10961e884248737 0x21b225cc3d10975)) (q (w 0xf4423844bb87a2 0x10ae1e8842a88e3 0x11ca213c3d1084d 0xf442df447387a2) (w 0xe7e1e8839e8b7f 0xe721d0c3d10741 0xf441d1439d87a2 0x126e1e8849a8747))) (q (q (w 0x2a92436c3d116d5 0xf445074aa587a2 0x295e1e88a56941f 0x92581c3d11605) (w 0xf444e4402587a2 0x2c8e1e88b229393 0x2a7255ec3d11579 0xf443944a9d87a2)) (q (w 0x132e1e884ca8e53 0x2e7a211c3d10845 0xf4450d4b6b87a2 0x28661e88a189437) (w 0x157a526c3d11499 0x140c5fa43d187a2 0x152c616455f98c2 0x2fd63038838973f)))))) (q (q (q (q (q (w 0x1cea6dec36108e1 0xa1c59a473b8a1e 0xa3439f873a966b 0x8da0cbc1970a1e) (w 0xbec1248479058e 0x1b8c1868d8c88f3 0xd94243809c8a1f 0x1dac512875e813b)) (q (w 0x1b8e36087630ee6 0x1cee36982bd0f09 0x271239fc1031541 0x81a512c28d050e) (w 0x251c5e64d8d968e 0xdb44604dbf85f6 0x13dc0d184f29b83 0x132427d88449b87))) (q (q (w 0x1f1c40a836d1632 0x36943474dc5866a 0x2764233806519ae 0x5dc13a88310992) (w 0x315c42e86b50b76 0x205422a845d1632 0xcd46da85ed0f8e 0x270a42ecc13187e)) (q (w 0x10a426489d90066 0x30fc19a885d0f8e 0xdcc6e2485d9826 0x28ac6df85e09387) (w 0x194426489d916d2 0x236a515c9c3066a 0xc9c4ec8b69166a 0xdbc01984c91632)))) (q (q (q (w 0x1e944e18b511456 0x36d43e3881510ba 0x21766098c3f066a 0xf3441884bb0d1d) (w 0x117458c835f0d6a 0x1f1c40a843d08aa 0x217446083351b6a 0x2d5225dcc3f1826)) (q (w 0x12ec21489810992 0x30fc3e3833510ba 0x98425244bb9826 0x2f744d342618432) (w 0x12ec2fa85ed0d1e 0x21765868db4894b 0x9724d3c4911071 0x20e212ec5f90bda))) (q (q (w 0x21743d285f912ae 0x361436c49c38db2 0x221417a878b0586 0x89417ac5f90bda) (w 0x28ae61f885d0f4a 0x30fc42e82f50f49 0x8646b0802485eb 0x17e4515868f05ea)) (q (w 0x30fc068885d0f4a 0x22c4129841085eb 0xbd44188a2b94ee 0x30fc22e8c1315c6) (w 0xbc10442f59b6a 0x53405181e90ca2 0x17403e4209828a 0x2f7604c80eb0ca2))))) (q (q (q (q (w 0x2f74104847d1575 0xbdc112868f008a 0x17b44e185cf1766 0x941dd8c3f08ba) (w 0x1f7c42e87a504c2 0x335413685f90976 0x20c440a8db50522 0x304c61f845d1456)) (q (w 0x104417a8cd71b6a 0x2ecc5c086508413 0x82407b85d50132 0x98401284390822) (w 0x117421b8a2b1062 0x1e946da8c13187e 0x1f7c17a8cd710ba 0x174a104c5f90976))) (q (q (w 0x82414480f704b2 0x8266da8c3f08ba 0x17562fc85ed05e5 0xad436c8d4f0f15) (w 0x36ca4e1c2ad0586 0xad436c878b0086 0x33542ea82ad0586 0x9b4144829101ca)) (q (w 0x21743d28db5102a 0x30fc10480cf0ca2 0x270c6388ac48087 0x1b643c581d90236) (w 0x175615682c3056a 0x1f7a4e1c03d0289 0x2bf25eec4bb17d2 0x12ec3ef8c131162)))) (q (q (q (w 0x36d461f845d0086 0x514071807c95fb 0x2262638c03d00ba 0x474638868f044a) (w 0x2bf423e84831002 0x942ea8bdd0db2 0x10c458883104c2 0x17b410480cf0ca2)) (q (w 0x12ec3ef8c130bf2 0x1e946da8c3f08ba 0x20e417a8cd710ba 0x28c01786508087) (w 0x344571815902aa 0x8266da8c3f08ba 0x10c104816719ad 0x20e2021c85d0f4a))) (q (q (w 0x2aec42b844f1932 0x84c2b68c37076a 0x984418892d0a06 0x17b439587c51026) (w 0x12ec3ef8c131b6a 0x10c35a816104ea 0xc9c2648a728413 0x22542b6838d1632)) (q (w 0x1f1c40a850314b6 0x10c1758c3f1b6a 0x17b41f442139826 0x98602186b502c2) (w 0x5842fc85ed05ed 0xfa6448878a85eb 0x17b415f8c4d1575 0xeec2f68c371072)))))))) (q (q (q (q (q (q (q (w 0xbd439581610446 0x10c35a82751062 0x204c3e284bb0fbe 0x12e402186b5089e) (w 0x17b410988310776 0x1ad40b084bb0fbe 0xa4a109ccd70086 0x22c45a7822384a6)) (q (w 0xe84130832914ee 0x34d402a8da51062 0x82401282130d1e 0x17b4175827502c2) (w 0x304c6da85f50bf2 0x1ad466b84bb0fbe 0x132427642098086 0x17d41de83a10652))) (q (q (w 0x36d428184bb0fbe 0x12ec3ef80551826 0x98663482fe8427 0xc9c58c8b3519aa) (w 0x1a3c2b68a5b07aa 0x205428181970426 0x304c61f8db50f8e 0x27b419283d8832f)) (q (w 0x12ec1ec4213965a 0x335c10487a5032e 0x1a3c028801e857f 0x1924322800085eb) (w 0x120c227863d0c4a 0xe7c0e884b90912 0x17d42f68b3b0742 0xdec1c782f502c6)))) (q (q (q (w 0x2cb410984f7057e 0x1f144098815076a 0x12ec3ef85af0b5a 0x65c41880430d6a) (w 0x304c6da8c3b19ae 0x641c82090f4a 0x84e5188b451611 0xa1c59a8b410ba5)) (q (w 0x20541098bbb19aa 0x304c6da8c3b0086 0x82400087a50d1e 0x421e8ae08003) (w 0x1ad425d87df0bda 0x1e940cb88310086 0x3352000ccd70412 0x269c36c8ab1191e))) (q (q (w 0x36d440a8b4f03a2 0x57c1d083291826 0xefc02a80430d6a 0x1e940cb88310002) (w 0x1f7c2fa8cd70412 0x370c49f415f8976 0x57c3a8821b094a 0x1541df83a10652)) (q (w 0x65c418800100ea 0x304c2fa82090f4a 0x666b84bb0fbe 0x255c3c58a4f0db1) (w 0x17e42f682751122 0x15600080430d6a 0x57e2fc85ed1099 0x269c25d81d10fbd))))) (q (q (q (q (w 0x8265588cd4832f 0x323c609881517ee 0x65e6da81970db2 0x9403080551071) (w 0x57c34785f909c6 0x1ad400081970f4a 0xa9410440558086 0x1e940b586d9191e)) (q (w 0x36d440a805502ee 0x2a0a02ac0430d6a 0x304c0afc50304c2 0x65e6da80551062) (w 0x20c4104c48314ad 0x5dc6098db500aa 0x10c35a81970f4a 0x177c1f440559072))) (q (q (w 0x17b441c80551002 0x65c3d2817704ea 0xec2021c0430d6a 0x120c607405580be) (w 0x84e1dd83a0832f 0x18e2130c3b50971 0x28ca045c4090116 0x17b453442bf87ea)) (q (w 0xe86089815485eb 0x1dba0dec1bd0659 0x43c32840438086 0xf660a88155065b) (w 0x309a1f4c05b0ca1 0x15246164409876a 0x5e41ec868e894b 0x59c37f81710db2)))) (q (q (q (w 0x138e0218c2c8977 0x12ec06689fd0ca1 0x1bfc35a86d90d1e 0x59c0bb817102f2) (w 0x306c58688368977 0x15542ff85d58086 0x5d43a887df0d6a 0x262c347806700d2)) (q (w 0x189625d87a513fa 0x194231cc0cd0ca1 0x26542f5463d8c4a 0x9ec2e3840909ee) (w 0x181c25088371062 0xb3c4d48839054a 0x10c17f82ad05a2 0x1f7c030875105ca))) (q (q (w 0x268c4004409956a 0x51402388390906 0x55c5bf840908fa 0x26c3f8876f156a) (w 0x18f4069809f0126 0x18e435a81750d1e 0x102625d87a50c4a 0x1292312ca530601)) (q (w 0xa431244a58c22 0x18e402d81570c23 0x5ac0b786b50d1e 0x12ec3d284090db2) (w 0x5c0738ce28813 0x205401e802f00fa 0x189634786b50f4a 0x1f7a31cc2851351)))))) (q (q (q (q (q (w 0xa2c31c463d8942 0x26c31286508c73 0x18e418046258db2 0x192641f80fc8c8b) (w 0x1141688d9f1a49 0x1a3c36c86250c8a 0x58c0b2815d0d6a 0x12ec3d284090dfe)) (q (w 0x20c41e6863c8813 0x5a41a9864f064e 0x5c3c580fb010e 0x2d405989a914a2) (w 0x18e402187c7102a 0x5c68b40fb9562 0x18e407d80f30286 0x4f417c40fb9562))) (q (q (w 0x337c4d4413d8c72 0x4f4312c0f3002e 0x1b64558863901f6 0x1bfc0b2815d0d1e) (w 0x102425d87a502aa 0x4f631c862481f7 0x18e409e813905f1 0x3d441f8086827b)) (q (w 0x1b64558813c8c4b 0x1e940b2815d0d1e 0x4f607d84090976 0xcb60ac802f0659) (w 0x5a43a885550ba9 0xfa43ef81210f16 0x5bc3478d6100c6 0x1bfc0ac832d0db2)))) (q (q (q (w 0x12ec3d280fb027a 0xf6436c40fb8812 0x5d40b586ff0d1e 0x102407d86b502c6) (w 0x4f62aa8c2c81f7 0x219a196c0670415 0x1c5dc43d980be 0x514076808687d3)) (q (w 0x4440a24409808e 0xb6c50c44bb807a 0x80c0d3817e8bab 0x30ac108821514ca) (w 0x73c2a7816900a6 0x69e4118c2c82ff 0xeca2eac5490ba9 0x1916102863d926a))) (q (q (w 0x1a3e3cc8baf0d89 0x1dd2395c3290855 0x2a723e2c1690262 0x34c45e47df876a) (w 0x21361168c5c9027 0xa8242ec1ef010d 0xb4027486781fe 0x3002027c3af0102)) (q (w 0x2a42040c2910512 0x9f44e948918a06 0x24fe3f387589133 0x1ec24abc275182d) (w 0x226460b49959b06 0x274e5b183f8934f 0x140c4f6ca9114e9 0x28c608684729433))))) (q (q (q (q (w 0x36f2528ca031859 0x214c0124a53820a 0x29ce5838a5094b7 0x13b2549c1611525) (w 0x303253aca750696 0x32d43ca4ae184ee 0x273613d89cc95fb 0x21be501886f1859)) (q (w 0x2f32584c3d30ad5 0x5ac3544b358e62 0x22a25a0c6cd0516 0x1e5a5a2c9fd11f2) (w 0x2d143784b6382e2 0x2d160bb81670d52 0xbfc18082c91681 0x30c56889f90e36))) (q (q (w 0x1b325b1cb631683 0x30c3cb8b63168a 0x5cc1604b419682 0x5bc36681650de2) (w 0x5ce5a0816d0d06 0x30c160c2c91401 0x5cc454802f0062 0x5943788c51163a)) (q (w 0x5e43cb816f0d9a 0x5b65a0816d0d06 0x1fd20b9c87b1859 0x153451f46838c0a) (w 0x1e465948a986ca 0x2d06283856c947f 0xf5602383d5010d 0x1daa5a2c0ab0289)))) (q (q (q (w 0x1d1a5b1c7ed0b5e 0x13942e74747849e 0x2ee61438cc6975f 0x2eee16282c70e35) (w 0x30c3b085dd187d 0x173c11185d68ec3 0x2f762a18c2c8447 0x1d4c609c7611859)) (q (w 0xec41b68b5c8ea7 0x8ea5aec861075e 0x15146164c1b814a 0x1fb42a18c12987f) (w 0x304c09880c29827 0xe9c27846838d06 0x141c0d7820d0ada 0x2b1a38dc71b0a0f))) (q (q (w 0x66c54141bb8376 0x74c1d3820a958f 0x140c276871b143e 0x2c7c563871b8fe6) (w 0x1fcc28187b114ee 0x2ca438d8ad69827 0x1fcc3d885cb04a6 0x22c4563873c84a7)) (q (w 0x140c0618c1304a6 0x94e34187ef0fe6 0x16cc3b088dd0b85 0xbea39ec6030e37) (w 0x1cf446ecbbb14c2 0x30c3fa86030ec2 0x13b41d38a748e7b 0x2d2c39e84f70ada))))))) (q (q (q (q (q (q (w 0x1a0c3f787b10416 0x13dc46e871a8e7b 0x1cf40e98d291506 0x1d8412986031792) (w 0x1fd434187ef0186 0x74c4bc8a8284a7 0x2a0a39ec7f50c06 0x23765448d8d032a)) (q (w 0xab416487490d99 0x237439e826d05f6 0x1a0c3f780c30ec2 0x13dc38d473d8fea) (w 0x1fbc06181d31506 0x23743fa86030d06 0x1fc439e86830fde 0x1f44616471b84a6))) (q (q (w 0x1d8439eca03172a 0x2eec17d4a6184a6 0x1fa40e989f5144a 0x1fcc53088dd91ba) (w 0x1a0c3f780c30e36 0x2374061471b84a6 0x1fcc39e86830fde 0x1fd4129871b0b12)) (q (w 0x94e26487f10ec2 0x1d4a341c277142d 0x94c3a185d904a6 0x17662a78c2c84a7) (w 0x177412986070fe9 0x15345e542538186 0x17ac28e84708e37 0xb3416589c48e7b)))) (q (q (q (w 0x12c625887588e87 0x1d4e0b481310ead 0x8041018b570355 0x10fc22086428357) (w 0x1d863038a4c8403 0x30b246ec2eb14a1 0x46c3294a618aa2 0xf7c5364ad7822e)) (q (w 0x20bc24386d4972b 0x2a5c3f286f29777 0x9dc3ba436986d2 0x4343c447e58f1a) (w 0x147c14d4bc98ffe 0x304e2d48c6a8a3f 0xf72302c605187d 0xabc10f435386a6))) (q (q (w 0x30fe2218a68855f 0x1d043f84c718fe2 0x326640a80bf0196 0x30b2659c0cb0855) (w 0x9d44db4cb595ba 0x3dc1ad89dc998f 0x45c0a1435b81e6 0x337e33987e293bb)) (q (w 0x338e37c81630d5d 0x1e5a68bc2ad0d7d 0xb6c3e247979992 0x270a16dca03185a) (w 0x332666589090236 0x30b201fc03f003d 0x181c3814d358c52 0x367e45487949a9f))))) (q (q (q (q (w 0x1f0a211c4830845 0x252c2324da59122 0x36ce63088b1082a 0x36d60a782e31859) (w 0x36f609381230e19 0x56404d83e91375 0x36fe03689bf114e 0xa9c1054dc385c6)) (q (w 0x229c04d81589b8b 0x17743234dc780da 0x311e6e18c468c8f 0xb940b481310e71) (w 0x12443b94739988e 0x1ce639c8752988f 0x30b26e1cb5314d1 0xc3c1d94dc98e72))) (q (q (w 0xe0c1d84dcb861a 0x15cc35f43838766 0x120c0868c331a42 0x373e22184b89b9b) (w 0x171253ec4d714f9 0x1540374dd18886 0x27a44f7866480ab 0x369e1cc8da680df)) (q (w 0x334a000c5a90001 0x2c1f44cd3824a 0xcb60ea832c87d3 0x1ce227dcd8309f5) (w 0x16744c448f591ea 0x2d5e14c8b569313 0xe4a659c5af1965 0x65401f439396b2)))) (q (q (q (w 0x26766c1899c807f 0x80a58fca91163d 0x27c4d1420385d2 0xb9e173826885d3) (w 0x29d24d1c5a71859 0x5f40c64a759522 0x6ee26681ba831b 0x6a266c5ab14c1)) (q (w 0xb8c447401b8642 0x147e2f7851e8b57 0xda2306c60d1499 0x18541e843698842) (w 0x13e60ca84f887a3 0x12f21cdc5ef0735 0x185416e44bd89b2 0x7fe30581fe85bb))) (q (q (w 0x6a2afc19b0abd 0x169c1b4401b87ae 0xf5e02c802486d3 0x92305c5031505) (w 0x26b4372488f91d6 0x29361ef8cb2935b 0xbfa2c0c5810869 0x9c20d4a619382)) (q (w 0x1c041f289888837 0x1c9c0124dd38de6 0x3756634860a8e4f 0x2f865a981d117c1) (w 0x5326ebc0450295 0x4be09a812f0052 0x6c2661ccc3028d 0x168c61641b19a52)))))) (q (q (q (q (q (w 0x1b9c66287029bb3 0x1f4c086877a998b 0x2f3c3444ddb8dde 0x37760178134979f) (w 0x2012173c0c105cd 0x20d466f8b7996f2 0x34544134cdf8fc6 0x377e0a48cca9a2b)) (q (w 0x1c026d6cdad0f4d 0x1f943ab49ad935a 0x1e8c13b88328fcb 0x9841cb4de18eda) (w 0x379620a859a9bc7 0x1e163ab85ad0f09 0x1ba437e82250ce1 0x33c6b44671998a))) (q (q (w 0x34ae4278d2a998b 0x345a6f3c4830fc5 0x10f43644d178b0e 0x37ae06780a69bd3) (w 0x248c36182c30f1d 0x4be09781469247 0x22f26f3cde70fa5 0x29426f6c1270246)) (q (w 0x37b40ab4a518f8a 0x15143cf4ded80da 0x20fc2b34def8f46 0xeec3ca45678826) (w 0xeec3c44df18f46 0x37d61dd8c269be7 0x6326fbc35d0971 0x30cc14d802303c6)))) (q (q (q (w 0x267c6c08ae68047 0x13f42e3418d865e 0xbc424684b3043e 0x2b342c6858b130e) (w 0x1b7c37582e30df6 0x1bf43748a030dea 0x1c044778a8303c7 0x6541368291038e)) (q (w 0x26b40f142f18e06 0x1be45a78b410e02 0x1bc446b8a3f099a 0x35a466280fd140a) (w 0x1bb437b82e305e2 0x45c50180170e06 0x1bbc3988ccb0156 0x27c46e281e380ca))) (q (q (w 0x34bc4ea42f1855a 0x78c177856b0dfa 0x1bec39886e90e06 0x1e402e863700ca) (w 0x2ac0a381430a82 0x65402e8d710c6e 0x51a03cc7311996 0x45c05581c10c92)) (q (w 0x1bb437b89f1041a 0xbc403c8017010a 0x340203cc7311996 0x222a0f1c88b0592) (w 0x50a0f1c1e305fe 0x76401e82ab0496 0xb1c4ef424b8236 0xbbe39882ff058a))))) (q (q (q (q (w 0x332a03cc07903c5 0x2772178c1e305de 0x27c402284cd8156 0x1bf227eccaf13be) (w 0x16ac4bd8b091abe 0x335c20c825b0512 0x2c3c1198c3d0a82 0x1bfc37d8703022e)) (q (w 0x66c2ef8b650bba 0xbbc50186370166 0x161c6af424b8496 0x78c12584fc85df) (w 0x1e603c82f1195e 0x2c9a0f1c5c90b09 0x15b2125c5030ace 0x150c3c342f192f2))) (q (q (w 0x153436a44198f12 0x40c61086c289fb 0x1b2a2b3cc090efe 0x2a343f344fd89fa) (w 0xdec18b458b982e 0x1aac13a87988b1b 0x192601983968b57 0x158a36fcc9f0ec5)) (q (w 0xcc21443bf877e 0x15a2b1c8c10762 0x5e434846f18bb6 0x16a42ee80428deb) (w 0x23be2b88b2891af 0x10da4a8c28712a1 0x132a4bcc3ed08ae 0x17920fec1cf03fa)))) (q (q (q (w 0x5c435045e58c0e 0xd1404549d58d2a 0x277606788bc8117 0x314c62480cd1441) (w 0x110c21349f19ac2 0x55408788bc9443 0x760e4801c959b 0x5220e4c4430fbd)) (q (w 0x1c01e80bb04aa 0x1f7e1cc8dc88177 0x2faa573c4431539 0xd545514b0f8922) (w 0x2c9e22184249547 0xb4a594c5dd0991 0x267c4434b4190ba 0x7d41c8814897d7))) (q (q (w 0x181c41741f58096 0x2a0c5a38b809813 0x2a240f481df1843 0xea61ec2fb13ea) (w 0x28dc1b7804117e2 0x10f417a403b80be 0x327e4f7865e85eb 0x6ca2f1c5e314d1)) (q (w 0x19436541c38386 0x33162a186d4995f 0x156e303855b0bd5 0x36dc281855f1505) (w 0x189a2afc57119b2 0x16cc26d8db30842 0x27d414080dd1512 0x157c31981cb0b66))))))))) (q (q (q (q (q (q (q (q (w 0x176c3b1428184da 0x16dc2f3852108e6 0x8bc04882810ee2 0x1db4318855f0086) (w 0x894136861b0c46 0xbcc0e6823d0442 0x1c1c6028c33110a 0xad449c80250eca)) (q (w 0x9743048c6b02d2 0x73615a860918d6 0x10a110c0d30cc5 0x1d02117c5a90bb6) (w 0x129c416423d80c6 0x44408786628503 0xa0614087e088e7 0x11cc01b8be313ae))) (q (q (w 0x55c0ac80ff0442 0x33a42d1822f19c2 0x11ce2d7825310fe 0x1a41108ad30cc5) (w 0x17b458b82e08a43 0x21fc23985210fc2 0x16bc12985a90086 0x227a2afc22f0b46)) (q (w 0x11c435b85b781fe 0xd942af8b1702ea 0x21fc23985210fc2 0x16bc12985a90086) (w 0x8bc67085a3105a 0x10ec19483a28abf 0x16c110866307ee 0x17d42af86910443)))) (q (q (q (w 0x14843f0836500a2 0x16a4021887f08e6 0x168c41685af04a6 0x8821d1c22f19c2) (w 0x1f841b280510bea 0x10c43f84730a42 0x20b42d782530b52 0x8862d1822f19c2)) (q (w 0x11ce2d183a30e01 0x148634582250f41 0x34c38881750021 0x155c1ae839e8abf) (w 0x2c621cfc3990bea 0x16bc1298b5915ca 0x2bb2304c3a31122 0x224457283270afa))) (q (q (w 0xd2c2c08aec8c47 0x188a2c0c56d064e 0x18245578a7709b2 0x10c2d782530746) (w 0x160453b43a38b52 0x2d645728b19155e 0x24c22c0c5031122 0x19ea304cbdb17b2)) (q (w 0x94a311c7991b3e 0x189e02185af0b02 0xad412e46338b52 0xd944b08ce884bb) (w 0x43467085a3105a 0x168c319870119c2 0xe0c19349398746 0x24e6117893895a7))))) (q (q (q (q (w 0x24e43f08de9151d 0x33842d782530b46 0x2bb63198ce9045e 0x1a446938b170501) (w 0x16bc1298aed02ca 0x1c041178ce1021a 0xa061d185a30c66 0xcd41af83611461)) (q (w 0xf7c1f689390fc2 0x94c1178ce10502 0x1c042d480430b5e 0x18cc40c87cb0746) (w 0x117457142818b46 0x5740b586f919fa 0x21fc2d782530b5a 0x174c5a185848747))) (q (q (w 0x1be40bf80249273 0x246c034806b156e 0xec2ed83af179e 0x10c2fc83cb06de) (w 0xa0440387b90b52 0x10da0bfc0210b5a 0x14341f685931272 0x5fc576cb19098e)) (q (w 0x16a402185af04a6 0x16b43dd88090532 0x2bb20bfc28110fe 0x8d2576c7bb1012) (w 0x31e4614423587ee 0x8aa11ac2351687 0x2bb419283cb0f76 0x94c14c887f0b5a)))) (q (q (q (w 0xa042d480430b5e 0x8d42ca8b429867 0xf2c26386411866 0x94c2d6817f15da) (w 0xa642d480430b5e 0x33f20bfc28110fe 0x9b414482b514aa 0x165414e85d30f3e)) (q (w 0x209c2fc8c791852 0x16b443f85a90086 0x343436942358502 0x21fc1d18a55881e) (w 0x2a6c48d43a38b5a 0x209c21e85ed0bb6 0xa042d685a90086 0x16bc129845d0746))) (q (q (w 0xbd21d1c28110fe 0xe8c1f9891b0906 0x8d42d48043104e 0x16b414085af04a6) (w 0x5ac3a786d285eb 0x33f417a83a3881e 0x16bc129823508ba 0x8d62d6828110fe)) (q (w 0x94c3dd84550455 0x16b4140887f0b5e 0xe8c67e422b846a 0x190217ac87f0b5a) (w 0x1a2436983a382a2 0x2c343cf817902e2 0x16b459582f501a2 0x16a402185af04a6)))))) (q (q (q (q (q (w 0x3494369474f90fe 0x338c6b6815d051e 0x21fc115874f0df2 0x8ae11a85ad0502) (w 0x1e7a3a7cb0d10fd 0x209c115874f04ba 0x246a3a7c2810b5a 0x1d3c0868aed8bb6)) (q (w 0x16a402185ad0df2 0x16dc550474f8502 0x28241ef891b0906 0x11743a780d115c6) (w 0x21fc41385af04a6 0xa042d685a90086 0x17e42f68d9c8b6f 0x33f411585ad104e))) (q (q (w 0x2ada115c2810b6e 0x5fc3ec8483094e 0x16de14085ad104e 0x1e7c2db8ab119cd) (w 0x16b4117891b0456 0x2672115c2350502 0x8d6190845507da 0x5e417a8b0d0f3d)) (q (w 0x120c55d887f0b5a 0x2f3c1da85ed104e 0x21fc0bf82350c9e 0x16bc12985a90086) (w 0x16b43dd88090456 0x10c1408aed0502 0x196c3cf417f8b52 0x246c24185ad0bda)))) (q (q (q (w 0x209c6768587045e 0x16a402185950b5a 0x1cec2f4422b90fe 0xa642f685870456) (w 0x8bc413891b0906 0xa3c471422b8b5a 0x5ac0b88cfd0f3e 0x94c2d686d303a2)) (q (w 0x21fc0bf8ba50b5e 0xa06117891b0906 0xbd614e8a0b1911 0x2cac06883a30d11) (w 0x1e7c6b6840f02f2 0x209c115828105ea 0x16a402185af04a6 0x7442d687d910fe))) (q (q (w 0x5fc5d288270906 0x8bc2d687d91236 0x8bc53c891a8457 0x5fc5d283bb087a) (w 0x16b411585ed0fb2 0x16b40b58a548457 0x94c43f845d19fa 0x8ac68a42818b5e)) (q (w 0x10f41408a9a8457 0x209c117891b0bda 0xcbc55142818b5a 0xa044f985cf063e) (w 0x21fc0bf85af04a6 0x258a115c22b045e 0x246c0bf8ba50bda 0x8ac2c38827045e))))) (q (q (q (q (w 0x2aea115cab70b5a 0x34c51942818bda 0x2d5417ac5830312 0x1c2442f806900da) (w 0x17b46e143a3866a 0x16de2f68df6881f 0x11541d1817f087a 0x10c115814f08e6)) (q (w 0x16b42d782530b52 0x78e0f184ec8747 0x6241d189fd1b85 0x94c069843d0bda) (w 0x16a402185db0b5e 0x142c2e684788747 0x168c1d184ed03c6 0x10c115814f08e6))) (q (q (w 0x34c218842f0b52 0x13d20f1c5af04a6 0x8dc2c2842d0306 0x240c0aa8111021e) (w 0xfdc050858488f3 0x5540ac802f0266 0x176c14c84790a17 0x16a4021822b03c6)) (q (w 0xc0223cc5af04a6 0x53c23984790b96 0x1654647850a88f3 0x11cc14c85db08f2) (w 0x16a402181e3029e 0x10ea23cc5af04a6 0x103a272c4e50b06 0x2fec558850b887a)))) (q (q (q (w 0x11e427285db0afa 0x8ac0a7847303c6 0x16bc12985a90086 0x315c03482f483c7) (w 0x27f46fb42f589a6 0x10f40bf85ed0312 0x115417a85db0a16 0x94c115814f08e6)) (q (w 0x11e62d480430b5e 0x5442dbc17f0b6d 0xbd42ed850b087a 0x8ac0a7847308aa) (w 0x16a402185af04a6 0x7c46f143a38746 0x5140a480b105a6 0xa642f685b7008e))) (q (q (w 0xde402b81e3087a 0x176c285810f0746 0xbd418984d31632 0x8ac0a7847308aa) (w 0x10c2d7825308f2 0x1846fb43138b52 0x233c087840e86f3 0x94c069843d02b6)) (q (w 0x34c51983790b5e 0x16a402185ed07ee 0x94c21e822b02fe 0x1b462b43798b5e) (w 0x359445d43a38e12 0x194c332871d117a 0xe8c20785b713fa 0x10c2d683790bb6))))))) (q (q (q (q (q (q (w 0x10f4115817f0b52 0x94c0a7847308aa 0x22f21bcc1e30b5e 0x259c45d86530a26) (w 0x103c4fe89d9140a 0x78c21e822b02fe 0x17e41bc80250626 0x8ac2ed837916aa)) (q (w 0x94c2d480430626 0xde45aa8df70b5e 0x8ac0bf85ed0626 0x78e2d78253087a) (w 0x1844fe8b8b02b1 0xcd43848ad28627 0x1841b2839e86f3 0x103e4dd871d00a2))) (q (q (w 0x19c0e8898b16a5 0x78c5958995081e 0x16bc12985a90086 0x27444a98378881f) (w 0x379c189842900d6 0x25bc365431396a6 0x17b44e8835d13fa 0x26ea1aec3b502fe)) (q (w 0xa041e4835d13ca 0x16b4299840f0626 0x78c595899502fe 0x176c0a784730a12) (w 0x94c2d480430456 0xfb41bc42818b5e 0x165446d4313951e 0x13645b484371272)))) (q (q (q (w 0x1f741b28b9500ce 0x194c24180670626 0x5fc2d682810ffe 0x176c2848b2b132a) (w 0x94c2d480430532 0x11cc0f1822b0b5e 0x9440a54281829e 0x31dc4c586dc86bb)) (q (w 0x22ec45683130fc6 0x16b41408835100a 0x176c0fb8b2b02fe 0x8ac0a784730a12) (w 0x16bc12981e3132a 0x1f6a140c5a90086 0x1994033831303a2 0x16b414088291982))) (q (q (w 0x14240bf89951656 0x94c2d480430bb6 0x11cc0f1822b0b5e 0x2ebc21a4281829e) (w 0x11cc14085830afa 0x10c0f1822b029e 0xa062d782530b52 0x3201fc05b007d)) (q (w 0x88a189c2cf05a2 0x4c4583440f940a 0x142e479870c88f3 0x2922289c3b515dd) (w 0x323c5b485b79562 0x7a46348d8c8b97 0x1e242e7c2ff0b9b 0x1e1c39c84f71676))))) (q (q (q (q (w 0x17fc1468287138e 0x1e222fcc16908f2 0x11142fc8ccf1bea 0x228414389c70906) (w 0xb8c2f9828d0e96 0x17e623c873902d2 0x17e432dc30108f1 0x2ae44fc82968bf3)) (q (w 0x17e423c88a10bfe 0x196e09885f98cb6 0xbfa369cad11505 0xcd4322473b966a) (w 0x71c4e24645908a 0x2d6418089f915a2 0x173c51246d38da6 0x30b22e7c30116b2))) (q (q (w 0x150c0b485571b5e 0x2b0a3a7c78d105a 0x48432848a18cb6 0x200432d8838919f) (w 0x24e60b4878b0bbe 0x110c3b044e389c6 0x30b42a7882a92c7 0x138a4b3c9390086)) (q (w 0x259c3a8496f97ea 0x373c3f8475197ea 0x32d449e875092cf 0x28265fa89390086) (w 0x2a9c35a80cf18e1 0x1e942418a57106e 0xab462c88391002 0x2d2c04d82ab0bbe)))) (q (q (q (w 0x150c4188651030e 0x24e43e384e31046 0x138e4158bf50ea2 0x1fc461f860b106d) (w 0x177c40086450906 0x208c2a188311072 0x20ac2648bf515ba 0x1d4407d84e303a6)) (q (w 0x2fd449c8c2d1412 0x141c41844e38086 0x20ac56e89a90a86 0x141e3a881d30992) (w 0x1ad44a084510bc5 0x1dbc5128639106e 0xab415a87a505f6 0x2fd43a88815180a))) (q (q (w 0x182e53d87a48bc7 0x1b622f1cab10bc5 0x69a2f1c5e319e2 0x69e5fa89390086) (w 0x178e41c85e30c15 0x208a305c1951a89 0xa2445845078a0e 0x10f45bf8443106e)) (q (w 0xecc01c863c8c73 0x186401c8b8c9353 0x140c6334a09827e 0x8345d983b094ab) (w 0x10a41c3884e94f3 0x29ee5d98b470756 0x229a54dc2bf0ca1 0x72c07d85e301fe)))))) (q (q (q (q (q (w 0x242a551c75111d6 0x1d44271893b119e 0x29e653c856c919f 0x2b744678aa30f15) (w 0x275c06d48cf92de 0x2a8e003806b0072 0x2ac0f481eb0285 0x1b64551865103be)) (q (w 0x138c3c585e30202 0x208c46786ff01f6 0x72c4b7875115ba 0x14141e7856e89c7) (w 0x4340a588011616 0x178c0f481ed03d6 0x1f1c40a878b03be 0x31c20f5c1cb01f6))) (q (q (w 0x200432288370906 0x7ac2ef883914aa 0x1bfc5fa80fb0156 0x20ac2a18831119e) (w 0x2b7441186510992 0x20020f5c75112de 0xf3e46786ff0e7e 0xf3c54d89630fe1)) (q (w 0x29541ef8491106e 0x8cc05680a71072 0x150c41880fb0a0e 0x208c32884e31056) (w 0x7ac36c896f15ba 0x1e2c08085e2815b 0x3ec0f586d9015a 0x2b60e588cf0dfe)))) (q (q (q (w 0xca464c8639152d 0x1d041d9876f0fe2 0x2e040358039144e 0x205427180ad000e) (w 0x1bfc3a880430f8e 0x20c44118add119e 0x2b64b7882b0a86 0x1d041d98af10fe1)) (q (w 0x205403580391546 0x233c37f87510086 0x7ae4b7882315ba 0x9865fa80fb04c1) (w 0xec4194849f0edd 0xf3e4b786b515ba 0xca427889cd0edd 0x20dc1e78205034a))) (q (q (w 0x10c5bf8261143e 0x132446786ff17ea 0x1ad441585431062 0x6963a8896f1046) (w 0x2a6c3b780bf03f1 0xcd42028645106e 0x1ad40f581a50fe2 0x208c2648939015a)) (q (w 0x150c418875115ba 0xbea056c96f1056 0x1e9441b81a59baa 0x9a4136827504f6) (w 0x1bfc49c80430182 0xe9c27641eb919e 0x259a130ca1f0a06 0x20541da899f11e2))))) (q (q (q (q (w 0xf3e5fa80fb0f8e 0x32ac6068b050f49 0x15aa24fc8cf0dfe 0x205424f87f114f6) (w 0x13dc3b781a30f8e 0x13241308837079e 0x68c3b781eb0d6a 0x81c62a86510416)) (q (w 0x150c41888230ea2 0x7ae4b78add1056 0x1fc419484430959 0x10c0f58adf09da) (w 0x20dc3b788cf0dfe 0x20c43a8820b04c2 0x2b74411882b0a86 0x2b4021c96f0992))) (q (q (w 0x20e431c86c8815b 0x1e2c09585071002 0x1fc402181cb0bc6 0x1d441f4865108c2) (w 0x69c05680ff01f6 0x25bc41585431062 0x30da021c96f15ba 0xb4a056c2eb1406)) (q (w 0x106c0ab40fb98d2 0x162430185c0834f 0xf3e2ed804283d7 0x106e65f8aa91505) (w 0x158a0c6c3210319 0x16a4616449f866a 0xad425b8c64895b 0x138e2a786b0896f)))) (q (q (q (w 0x26c34c45058d36 0x2bdc629806102b2 0x43c0c245078a0a 0x120447645e38222) (w 0x24cc34c460388fe 0xbac16d463993fa 0x2ee05d84ba8ca3 0x1a7431c8aa50d51)) (q (w 0x141c67c861517fa 0x19b467c82eb13aa 0x141e2d48c6c8977 0x271230ac2a517fd) (w 0x1a6c18089f91572 0x434f86b10996 0x181c2ed85df1562 0x1a7435686390d72))) (q (q (w 0x12b2000c4bb0d42 0x155435c80430c0e 0x23cc353869b0bb6 0x28ec08a869900d2) (w 0x1a740008d0f1222 0x244434c400197fa 0x4680866f13de 0x12b630386b88003)) (q (w 0x1a9c4eb8cfd18d5 0x176e02d86b1094e 0x176c2718a7f0d35 0x3fc09280350d3e) (w 0x1a6402d8a3d02ae 0x1aac24284ad0d4a 0x19cc1b286b089c7 0x1a74591817f0d66)))))))) (q (q (q (q (q (q (q (w 0x1a9c2aa8051095a 0x56403080630d36 0x138c2f880d30d3e 0x435586951a02) (w 0x2ac46478bfe8003 0x317c35b44e3854a 0x12b434e800109c6 0x19da271c4bb0d42)) (q (w 0xb843af45db8936 0x594348466d8cee 0x9b462e469b8e02 0x1acc062876c8d4b) (w 0x1ad604788028d53 0x30a236cc6071a71 0x15c42f046ff9336 0x1cfe30387348bc3))) (q (q (w 0x280c56889f512a2 0x1b6636c8ce516da 0x209a3a8c5dd0085 0x181c349476f8c0e) (w 0x1e2e162873e8d27 0x1e2a3d2c6070ee5 0x241a3c5ca03058e 0x7c439f47c78a62)) (q (w 0x36443498c7b1612 0x2db46a7805900a6 0x1a4e303878e80a7 0x2db46948c690e7d) (w 0x1fc64fa8b6c8e7f 0x301407f89bd02a9 0x17cc2f6830104da 0x1fc43c586930352)))) (q (q (q (w 0x1b643d28a03055a 0x140c3a3873e8f17 0x1cfe5b6878b0ede 0x140c6c78bb90991) (w 0x1cfc17f8a028f17 0xa3c17384ac8e7f 0x353c2f682fb04da 0x2db43d281a90e7e)) (q (w 0x181c36e42e79406 0x363c3e38568895b 0x80a2f6c5ef0a06 0xb9c0d485ef00a6) (w 0x30245b685ed0ede 0x353c3d281f70db2 0x285425640538e7e 0x280c16282cf0d26))) (q (q (w 0x1dbc1738053055a 0x2db439f8d4f0bda 0x14e0fb86d91812 0x145c190834f17d5) (w 0x80e54887ba8353 0x2a22029c05319c9 0xbfc4fa8a2518d2 0x2d645b68a030602)) (q (w 0x17cc029802519ca 0xbfc0f48a2485cf 0x2d641738b6d0602 0x17cc02980251406) (w 0x5ce0b9805399ca 0xb9e4198bdd1059 0x30b41a7c54b1059 0x12b602983990e72))))) (q (q (q (q (w 0x1d422f6c4db10b6 0x209423087f316be 0x4ac36d88030bda 0x12a22f6c0ff022e) (w 0x20ec4018be3157e 0x1b6c0d1826b0bbe 0x17740218743040e 0x1dc4105806d0e02)) (q (w 0xab41cc87391032 0x22e413545ef80a6 0x89c3b883990e72 0x29fa2f7c5ef0556) (w 0x17be3e585ef0bda 0x81c0e28a8305cd 0x14c1cc8739032a 0xb9e02987de838b))) (q (q (w 0x1adc478899f1321 0x17bc06580c10fe6 0x1dc417385431066 0x177c0e287cb1032) (w 0x7162568825105a 0x17b40e288a70e01 0x71462a8662838b 0xb9e2ee8db6838b)) (q (w 0x14c61641c5838a 0x17b602988a0895b 0x20b402888f51ae9 0x17be17180610d22) (w 0x1dc423985df19b9 0x1f840a785ef105a 0x286a2f9c05300da 0xb9c256460780a6)))) (q (q (q (w 0x10a349cdb90bde 0x2e7c412434d869a 0x1b6606587708d6f 0x1b643f988450d6d) (w 0x17cc38085ef105a 0xb9c34981c5040a 0x1ade02985dd0992 0x200c1f28b250855)) (q (w 0x10c2ef88450fe6 0x20b4173854b104a 0x71410285dd0992 0xb9c61686930d6e) (w 0x21ba173c0530bde 0x14c63545dd923a 0x1ade029873c8bdf 0x340209ec0530279))) (q (q (w 0x1b660a78cf71562 0x1a6239ec4bb0d41 0x17e43c7473f82ea 0x277a2fcc16913c6) (w 0x14c552476f984a 0x5341c7804c8f4b 0x1f9a1c7c251049e 0x14c6da47c7856a)) (q (w 0x8b413780228fbf 0x14c17040238372 0xb860ae8b028373 0x1fc61b98b0b1a65) (w 0x22d23f9c0531825 0x2efc368480180a6 0x1d7c250876c902b 0x20ae0298dd89047)))))) (q (q (q (q (q (w 0x10a1f9c3f30085 0x161402145958b2a 0x16662b885988b0b 0x10a264c5710991) (w 0x15f402145838b06 0xbde02982f68afb 0x12e211dc5710475 0x14c53444b980a6)) (q (w 0x171e02985c69063 0x170a2e0c0530b81 0xfb402145c380a6 0xfe62b883f887db) (w 0x10a1fec57107f9 0x15fc02143f787ee 0x17ae02985ea8aff 0x2aea2f3c0530bcd))) (q (q (w 0x14c613483780a6 0x17a602985e89073 0x10a11cc5710471 0x14c17945938b26) (w 0x1596029856485e7 0x243242dc0531165 0x14c496486f8ae2 0x22ce2b889fa9143)) (q (w 0x2baa42ac05310a9 0x2abc02148b58ae2 0x233e0298ac29173 0x283a223c053088d) (w 0x14c12248ed80a6 0x23d62b88b2c848b 0x2d42483c57115b5 0x14c5d6490d8ae2)))) (q (q (q (w 0x24e62b88b2e925b 0x2ea21dcc0530771 0x14c59149678ae2 0x266e2b88bd692df) (w 0x132a4e6c57117ed 0x14c24744cb80a6 0x1276029849c891f 0x79a14fc053053d)) (q (w 0x15c466a41e780a6 0x14662b8851893ab 0x10a4c9c5711325 0x15c46db49e3986a) (w 0x15e02b804293f7 0x12f2501cb2b0085 0x15c451544bd8ae2 0x268e02989a2941f))) (q (q (w 0x274a50ac0531525 0xa7402149d38ae2 0x10462b88410853b 0x28d250dc05318c5) (w 0x14c6564a2b80a6 0x28ee0298c3e946b 0xeda211c0530845 0x14c69a43b78ae2)) (q (w 0x1bc63788042947b 0xefa178c05305e1 0x14c5cc43bf80a6 0x92e2b8824a94d3) (w 0x10a17ac2f50085 0x25e402144e589ca 0x15c62b88c1a92f3 0x7f22c0c5810085))))) (q (q (q (q (w 0x8d402141fd80a6 0x176602985d8846b 0x19b225bc053096d 0x32a4021405380a6) (w 0x19b6646867a8087 0x554031810f1afd 0x1b43a0467b82b2 0x22bc32d88fa94f7)) (q (w 0xb6616c87c4915f 0x1dca3e2c19512bd 0x12b247dc7630cb6 0x23643a8895f8b52) (w 0x29c409888f30be2 0x29c42564a918da6 0x1ff432d882e9527 0x229e4538a909537))) (q (q (w 0x29642d485ed1175 0x359c38c866511fe 0x1d444538121024a 0x2a4666c84ac914f) (w 0x1904551c5ad0959 0x229c16c8606954b 0x17c43328d670e32 0x29c42818628914f)) (q (w 0x2aa621e85c6954f 0x6e2453c8d7114d 0x17c446c41b98906 0x1c6a453c93b114e) (w 0xed441b4aaf8a66 0x359c01c88ea9577 0x1e1a55fc06d13ae 0x2402561c77b0a9a)))) (q (q (q (w 0x16a416c83e9137a 0xd447949bd8346 0x26f603389bd041e 0x151c45382eb14e5) (w 0x240406882750d66 0xbac4de82750d4e 0x1a7a480c90101a2 0xb6405f80d111a2)) (q (w 0x9d40d181590b52 0xbac03389bd09de 0xd448048d1914e 0x9ac0d1820f108a) (w 0x19c468822d0a06 0x9d444c86990d3e 0xbac06880d3017e 0x1a662d488a710e2))) (q (q (w 0x1a644de8c170e19 0x229c17580d3017e 0x11be01a846e8d33 0x1f6a468c4631345) (w 0x240631487d912ca 0x14ae38d8c0b0a55 0x1d2c45382fb10a5 0x110c401485385c6)) (q (w 0x72c298852a92cb 0x76c610853e8a57 0x7b429585df03be 0x14c40e589010c52) (w 0x26f64e9899c8a57 0x274e2ef8a9b1055 0x1b2417f845d0a21 0x274c41689bd087a))))))) (q (q (q (q (q (w 0x20bc15386290ed6 0xc7c29585df0ffa 0x26f60f6896d064a 0x20b42c380810ba5) (w 0x2df466084430bca 0x26f43f6832b087a 0x135c2ef882f0ffa 0x14c40e5890103da)) (q (w 0xff2195c52b103e 0x15044b6847b064a 0x240601a800703da 0x33ac19585ef0f0d) (w 0x20b2195c6290a56 0x13243b58d8f13a6 0x2a6c0ec8025188a 0xcac0f685e10a7e))) (q (q (w 0x26f6058814a8a57 0x1b4c3d082771481 0x24c427b882d0b12 0x20bc29f84c909de) (w 0x7740ef876b0b52 0x274e195852b03da 0x16244de8bbb0bc9 0x60c52a8a7d105a)) (q (w 0x20bc1ca89d3035e 0xa9c2a0896d0a7e 0x14ac0ef81dd0552 0xcac0f685310ffa) (w 0x2624416452b8f7e 0x1dac116882f14aa 0x14fc01a847b07be 0x177c0ef87870a82)))) (q (q (q (w 0xcac29a81ed0a56 0x36e4636878c8a57 0xad42f349d393f6 0x16242e182eb0fca) (w 0x12b24e9c9fb13a6 0x27ec43889d31b76 0x1e3c6dd85ee90e3 0x170c54685e693a7)) (q (w 0x2a364fd84ac94e7 0x36e43af822d1311 0x29ca54dca8d0a9a 0x2a6c3c687750b12) (w 0xab43a44a7393f6 0x1e3457b82fb0d86 0x5a445b874b160e 0x13dc43889d314e6))) (q (q (w 0xf7c52a89fb1506 0x150429f890108f6 0xcac29a85310bc2 0x7b40ed80350a56) (w 0x1dec38d877e8a6b 0x9462284ac8e93 0x6c44fd8af910a6 0xa9c19584c91b1e)) (q (w 0x7b429a853f03b2 0x17f42a780248363 0x9432d87448a6b 0x295454645fd8eaa) (w 0x1d160f6853f0656 0x36e42c48afd1481 0x14ac3a28dbb0a9a 0x2a0c27b8a5513f6))))) (q (q (q (w 0x1d160f6853f0656 0x36ec6dc858905e1 0x191c2c48b7885e3 0x200a2e1c5df0b86) (w 0x14b42e187e10e36 0x1d1417d826d05e2 0x177c29581cb0a62 0x13dc52a89fb071a)) (q (w 0x25b429f832b1506 0x7b40d881df054e 0x7b40d881df0262 0xbc63a487868363) (w 0x1e843ca809d0d89 0x2eec38d86ca8657 0x248c2f5852b890e 0x94423782f10656))) (w 0x2ae453e824f0a82 0xf3c0f681df03b6 0x14c40e581b10ea2 0x657))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7932802596809591758872),(2,15089733908562725388294),(4,1026919682631073931),(6,1026919682631073939),(8,80274013634576),(13,596752388456989396940082192529),(14,15637545097),(15,756688310013902988),(17,19109802622433807865576990167013924910),(18,11677450286),(29,936862535705043083),(31,779210156911239307),(33,1121515066619011186),(38,66498447197157976588845200),(39,71636529590032336279421064),(41,927820694249979936),(42,7674777888649368551563),(43,995415378846400626),(55,986375739837390954),(60,6899870500373311791134),(64,9187505471138766872729),(69,136128400686889749762659555718424179056646),(71,517963990832963606),(74,990895282651816076),(78,4612167953620597694493),(86,292766964819157017),(87,64383048328715367900954771),(93,544757696220778661555605741707),(94,121508719665298),(97,14362820694),(125,75264524642091273853288628),(131,117570471193471488694116358),(143,86322065391674),(151,544759510679549846363074363538),(152,1531967),(158,64876488146991),(159,126458200129735),(168,716158662482206859),(175,136905372786881),(180,516155),(182,14362001441),(185,136353804042302),(189,2089335797133173826439968242941962),(191,132499137585207),(193,106663836270730),(194,106664104706186),(195,106664641618058),(196,15234908298),(198,72846193315466752160186507),(199,106663970488458),(200,106664238923914),(201,106664775794826),(203,4612167953620597694495),(208,107214464712872),(210,1121528813870129336),(211,465519862299957406928664150155),(212,5030634339232965340198051218210984),(213,594267439220752335483579973646),(214,10847144907794660253702),(216,130305953718387),(217,15436415143),(218,15436464295),(220,562999986502238225),(221,277330306866150144393750085666),(222,297137347494716231541116469282),(225,15436406921),(226,9150517408498885935224),(228,114907085987872),(230,309518259229280469214449319953),(232,62128581632032),(237,102266259734699),(238,95669055742090),(239,102266125508746),(241,8006603065755599036448),(243,20771540470983943131799324541116284994),(245,4612231018861204144216),(249,932341339932188702),(250,7564011842070027411610),(252,571996609764109536384212213782),(254,37782879758955350617096239),(255,544997684231733304),(256,15052993573043837698114),(257,15570853990),(260,75264524642054433636098080),(265,508967236334567438),(271,123616834470152191827386402),(272,1116980128494051383),(273,9187523502581048737944),(277,126451823632439),(279,14697816119),(280,11289920815357093109778),(282,9187514494833447780466),(283,102266662445202),(284,102266662445171),(285,98968060182643),(286,69823878766430176404488337),(290,20771621605574722358532351492748804162),(293,616566985868173862585851461747),(297,1753174),(302,37783322480813119646203930),(304,9187564043226314301583),(312,123617129618052973334986786),(316,932347937874485393),(318,136349642924089),(320,6457076563563996700704),(333,32989308665898),(334,1121515067424546930),(335,66528373153880),(336,32438948806682),(338,16711688361),(343,1012669107979486760398422941730),(351,8523382168583599734931),(352,58337570689430827004280978),(362,869296995013304476),(363,213862125977699),(364,12885418039),(365,105561036013615),(366,37783396389389903293841439),(367,562998336161030169),(368,68724845699101),(369,1294399),(371,1116995523670302840),(372,8117553794013985955987),(375,1103450635766685788),(376,8043708259922432442410),(377,292768064666533920),(378,571996912696964135681015406706),(379,292768064398032928),(393,8412584596254762442899),(395,14794739153262386675778),(405,71636455735517991693951067),(406,96218878566539),(411,117661570236615),(412,126457663258823),(413,68916704736828746720600217),(415,716158662482223246),(422,8486470661086043594866),(423,136347495817319),(425,1080983221607956624),(427,87421711728779),(428,131957033476281),(429,564567458592812495182448738452),(430,66497856887841766803456140),(431,72846193301955953345216706),(433,562982392370028573),(436,8043492048106313932870),(437,9187577545777181294761),(442,113263389532298),(443,119860459298954),(444,571993285735001815661434486886),(449,113813212414094),(455,66498631651092863611281552),(457,132505983983810),(461,4095591565562319470618),(462,495439944778072134),(463,5313198283711717130254),(464,102815008792726),(465,571993890308614609263431770214),(475,981904029939548275),(476,20605488398416545376658199142807961666),(479,4169459615996299452433),(487,1794162),(488,35667481039144724510212128),(490,1085480220675416200),(491,783669770032766991),(492,7674777866107433869448),(493,113262583472192),(499,12470404365078758055954),(500,11745321099),(502,118211795902578),(505,120410953375858),(507,118211661160562),(508,981902380739747955),(509,981902380739747986),(510,963886882650996851),(511,968382784086392978),(514,9187564043226314367183),(516,544759209186050273497125691537),(519,616564264862611905650470617239),(520,134704335847539),(524,131953878491194),(525,1117025214309867672),(527,73752592536779443454320793),(529,309518258639083739698625249311),(530,531473140380483654),(531,531473140380483606),(532,8523368657784717983882),(533,531472590289027094),(546,963872585039945786),(547,544999332425162777),(553,2434136767347830231678982132613144),(560,1040449725315375251),(561,14563532854),(563,936862535235526815),(566,517964540790104138),(567,8117414163180929843339),(568,50583642390554),(569,136347428249630),(570,75264192533101615365374007),(572,1572927),(581,15052993575241854238749),(583,9150296665039216836638),(588,14832844956),(589,62128312811537),(590,50033684897821),(591,8523368657784785199298),(592,64878769987646),(593,562999986569347103),(594,64878769848367),(595,481935743771074586),(596,562999986703556637),(597,292768064666468384),(598,7919747134),(599,4058639521273291726862),(600,8855365002466603892790),(602,936841641494454412),(603,75263601827451043970506784),(604,5906235424),(605,83567246057496),(606,75264487744115471537471603),(609,119860592762970),(610,222109000056931),(611,1884387),(612,1859699),(613,64878367170607),(614,6936818031167041331340),(615,13429734148749316948012),(616,136349911801884),(620,16711983320),(625,64985371267567148912091160),(626,8597223194671573024882),(636,788225052747374734),(637,972895730300936330),(638,113260167553052),(639,13282160193960348811304),(640,517963990765748250),(642,95667713073176),(643,4612203992862037598263),(644,1121523315976626377),(645,6862977012776253407290),(646,75264524628591471295561922),(647,75264524642109967430238414),(648,105563317682209),(649,132498466873425),(650,1080992019110232232),(651,1117020816129196200),(652,74962256293718162583183475),(655,37783212007540648862769202),(656,864770300876505137),(661,62265435657313733168554026),(663,4058765635257266298927),(666,11677851755),(669,8855432564711244300430),(670,9187564032778806075537),(671,16108069036),(672,15906611372),(685,4612194986214350618673),(687,7932816107058651807777),(688,535990485312413728),(689,69823436044572960352682178),(690,508967238012370992),(691,8043618172539943247899),(696,116010557792371),(700,4353954082180255375410),(702,16443531378),(703,16443400306),(704,1121528813870309490),(705,15235440754),(706,1099002567986659442),(709,7120961158848318750742),(710,14795212040019890470978),(711,13724918087124272185396),(712,36225114144769767848094665902962204719),(713,136905641074802),(714,136905640812658),(716,134704402956403),(717,136355885252788),(725,8043645190834743615543),(728,117572463712091412198244406),(730,1121523315305160857),(731,7121280980949899911226),(733,9187564043225576104141),(734,1035941176878686272),(735,299615645720110159724353552416),(736,545000433883349080),(738,545000433883217976),(739,545000433077911608),(741,616563963368999740045729701946),(742,9187564044323342639277),(743,1121528814004347055),(746,64878769872943),(748,64878367195183),(749,648580474654343200),(750,1080969474289352734),(752,14631256179),(753,873792346625646747),(754,68727262249052),(755,68727262249020),(756,68727262117948),(757,68726725247036),(758,563014831788744783),(759,7919747131),(760,118210050646163),(761,9150427329908194795640),(763,74962256293718159898493070),(764,14631256127),(765,292766965087731744),(766,14631157806),(767,1425471),(768,106114147655734),(769,14315123812294747291714),(770,563014832191496254),(771,64878367334462),(772,75264524642111064458494120),(773,128105588318377),(774,563016479780634653),(775,4464621008333423632416),(776,58336389976202473488105611),(777,508966136822898735),(778,9187347842403029680152),(779,14351864145614343323654),(780,1035945575932575886),(781,14315123789751604543522),(782,15089887040847405711394),(785,65894058092325958830260255),(786,4624936617768492625358866500124808),(787,9187564043219132891191),(788,15436726383),(789,3186983),(790,14905428604010761609222),(791,1121523315976560841),(792,3186995),(793,1121528813869522999),(795,86871217618974),(796,7932816110357723619352),(797,37783396511001936975593504),(798,981898531508961418),(799,14942313105852063088706),(800,126453636218982),(801,15052993570294320398402),(802,571996610502402717420214378634),(804,71334740861516985543000203),(805,3187027),(807,8892357580805304238225),(808,64878568546351),(809,131951194357872),(810,914281307998478367),(811,8412584596254762442891),(813,8389353535),(815,85771705991196),(817,136349240868984),(818,9799024746),(819,563016481593057340),(820,544971292731129894),(821,702593981087080474),(822,1116998270368292880),(823,85772108693537),(824,72542633564358456723636254),(825,62127709175822),(826,4353949547791886106646),(829,7637816825065451446305),(833,4464404833902378016800),(839,539799891323714469535376998460),(841,9150512904899258343544),(843,105563720335393),(844,4685796232327512740683547532599351),(845,1116979578671136801),(850,833213763510747167),(852,1080947480969535511),(858,74961444137018329305636886),(859,37783027522077269000945690),(862,414381198463688735),(863,68727262109756),(868,68725584363552),(872,810742502202245148),(873,132504104689839),(876,95117956620319),(879,981886976972283931),(880,396364600662482975),(881,981897978933854239),(888,121510464962674),(890,1116971880478679073),(895,38218956138447141398966247841295884310),(898,1121523865262686420),(900,125908511481958),(902,102264380407866),(904,968361341193633816),(906,517964540790104090),(908,113259496685646),(909,486447589735653418),(910,119856566452314),(911,7822338331541016559754),(913,282280555275775397087943393298),(915,6420219099265995505678),(916,12483674158),(917,896281202871910422),(918,1026919683100868776),(920,12953395353),(922,98967590600828),(924,639039),(925,1026926830463344793),(926,105563317084184),(927,684627416970436625),(928,8523422700980246069390),(929,8412566580757211185309),(931,136904768463029),(933,118209916428351),(934,113810125013137),(935,9150422798818159280241),(936,1532018),(937,516150),(944,68725382578205),(951,477899263172476097389095157793),(958,963872582959571002),(962,126456320417850),(965,9187564043224099496110),(971,65894353240215193989414934),(974,864790096045736000),(978,60478978506807),(987,116009685147786),(994,16174751913),(995,4612203968122623287322),(1000,126458199400534),(1007,7919747103),(1010,1116998273186873401),(1011,517946946456313882),(1013,15436791927),(1016,564566854351322172346376364171),(1017,63229301055543),(1024,64878770217019),(1033,7932964730244871307328),(1034,3651259630811455218102576257654844),(1041,1080977168185933878),(1045,66527835963447),(1048,6174736416),(1051,6174670880),(1052,6174736464),(1054,9187559518732878708848),(1055,1026942225639678146),(1056,113813011112078),(1057,131956831797359),(1058,1040455773166624934),(1059,1117019161626460249),(1060,1117024659184681049),(1061,932357836364963985),(1062,4243142982560129671199),(1063,8412692696941886718105),(1064,571996609764109536384279568406),(1066,48383880593439),(1067,48383880863775),(1068,481935743771099215),(1069,50582903848991),(1070,936852637952909448),(1071,8412692695292820635790),(1072,8412670175645416308881),(1073,68916594069877852527411339),(1074,13825335350),(1075,85216110985258),(1076,1080983767806247005),(1077,113257147187247),(1078,563016481593212990),(1079,1116998268691046464),(1081,16108011631),(1082,1044962121573064870),(1083,136353335009399),(1084,16643973207),(1085,16644751479),(1086,15436030071),(1087,16644882551),(1088,1117025214578606253),(1089,8043712770668483002454),(1090,562985691509030944),(1091,1085487370924056774),(1092,136355885252793),(1093,105563720712225),(1094,118211527385238),(1095,932338592024870958),(1096,136905372786883),(1097,562985691509096479),(1098,136905372827879),(1099,1121523864993988761),(1100,136352327991353),(1101,87421711769654),(1102,118208171548814),(1103,118208171557017),(1104,292764765326147615),(1105,716157013415608374),(1106,4612230989720387510304),(1107,118210050777247),(1108,481935193209561105),(1109,12483674175),(1110,716152614698319918),(1111,14631305279),(1112,1121528813870317752),(1113,1121523865061326963),(1114,8043753311868605218931),(1115,12483543103),(1116,9187564043225643262066),(1117,9799024764),(1118,105562915291200),(1119,837756952402681914),(1120,1040449725382910154),(1121,4612231017210325770269),(1122,68312241840519033654427750),(1123,117657945956491),(1124,13282155690358707970088),(1125,113808983597131),(1126,932356186829086879),(1127,531483586009358398),(1128,977344346896973878),(1129,136353267245134),(1130,117660630048832),(1131,12550332471),(1132,9799024694),(1133,8412526041763025109131),(1134,64878568546366),(1135,14362312823),(1136,136353803870262),(1137,1121530462063755417),(1138,2434136759790973803798492227059736),(1139,113810125045899),(1140,7121294494496553648182),(1141,113811198918815),(1142,66528171900990),(1143,1121528812863561843),(1144,118211795427475),(1145,96217939001483),(1146,136903225057395),(1147,87421510426771),(1148,102815008759955),(1149,14630248502),(1150,132505044328590),(1151,102815008776282),(1153,14430003350),(1154,8043645175991202480160),(1155,9187519000082476769395),(1156,105563720646689),(1157,932341340804694166),(1158,9187460451637516640371),(1159,136352327721024),(1160,120410952949907),(1161,1121524408642306150),(1162,136354006221005),(1163,936843840786145422),(1164,1085494517078286505),(1165,126458467901530),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,102265050898493),(1170,864793938631483456),(1171,85769021038653),(1172,927847088032440384),(1173,15503745190),(1174,50583642505248),(1175,7969961829221736317074),(1176,1121528813870399654),(1177,118208171581587),(1178,8043712772873949134986),(1179,8043712770123626700938),(1180,134704403030131),(1181,102816082550923),(1182,113812004266123),(1183,7084067673450014531610),(1184,66528238559257),(1185,1117025214578606248),(1186,16107036775),(1187,16711983288),(1188,113812742332555),(1189,16175014089),(1190,8855414550312466382990),(1191,16107552879),(1192,136902151200949),(1193,131955691233424),(1194,4464503913093844484121),(1195,4243043903368260165654),(1196,36574359866792833389576223),(1197,136351858401432),(1198,563012083009732650),(1199,63229301080119),(1200,68725584248858),(1201,563016479713525789),(1202,1117012560395837527),(1203,134705007009907),(1204,851282596570955932),(1205,132506722099345),(1206,15906472108),(1207,64878568497199),(1208,33249407921889691792883726),(1209,8043748777478558138458),(1210,106115355795602),(1211,128108541427911),(1212,968391028141899890),(1213,1116979576859156510),(1214,6789158507985220305040),(1215,1116998267818156087),(1216,932356186829086859),(1217,8523377664984039940300),(1218,563016481593065532),(1219,563012083009683516),(1220,563016481592983602),(1221,87421711663243),(1222,4612194960923368357905),(1223,1116976274834137143),(1224,8892371094903124000975),(1225,9150666050922062151730),(1226,14497112150),(1227,62128313196576),(1228,1026942225639629000),(1229,9150395803062139527283),(1230,8486475169637500305608),(1231,8892357580805304344770),(1232,7600896314770914394139),(1233,63229301284926),(1234,119861129699418),(1235,74960485050441682538389526),(1236,981898531509198990),(1237,752164363649351735),(1238,1116998271307816990),(1239,6161743979463571816470),(1240,1116999922856960055),(1241,4353949569234174959671),(1242,103916332507302),(1243,4353683833214512390169),(1244,833234654902837280),(1245,873794544776364170),(1246,66497856869814173953056908),(1247,113812541137055),(1248,103915594293390),(1249,8117274542246028517515),(1250,1026919682832433320),(1251,837768498281513023),(1252,68725382848541),(1253,873801143792525458),(1254,1121523313761656947),(1255,1080943079768596527),(1256,114363102257291),(1258,8412526040113757479027),(1259,1040449725315760270),(1260,127008761233582),(1261,7084252354570109820987),(1262,7932964726946336424000),(1263,810742502202261534),(1264,936862535503962271),(1265,74961739721824905826025586),(1266,788217355763310608),(1267,118211594494102),(1268,120407194804371),(1269,4612231018861204095058),(1270,8560329705974331457736),(1271,120407194738827),(1272,873794545648869521),(1273,9187577558973267247304),(1274,16712081577),(1275,869297544165048350),(1276,1581237),(1277,16643973235),(1278,87421711687819),(1279,102266326843558),(1280,6936818043812565958802),(1281,972895727683526770),(1282,119310837670039),(1283,113810125013131),(1284,69521278372141447976935566),(1285,136905573990569),(1286,4611978784842115702810),(1287,9187564043225643245683),(1288,4612203964823819771933),(1289,563014831990071358),(1290,292764215570325529),(1291,4464404833902378024992),(1292,75264524642109967228846280),(1293,292766415130460189),(1294,563012083009732682),(1295,136905372786896),(1296,545000431937011734),(1297,563016479981961241),(1298,9187505475537685831852),(1299,571997214079711165617330774162),(1300,126454441304094),(1301,47834124779545),(1302,981890277923102751),(1303,531472589483401241),(1304,409872651033993247),(1305,1040449725517127830),(1306,4243233072146943696958),(1307,114363102093451),(1308,936862535235395729),(1309,66526628208672),(1310,126457662586942),(1311,4624926718783162830414067023356047),(1313,117112015798416),(1314,35667554925223303713710150),(1315,562999987106209809),(1316,837768498281513018),(1317,1117019164310954048),(1318,950307354829053983),(1319,102815008792718),(1320,105561036013632),(1321,914281307998478365),(1322,136905372786859),(1323,9187564043217320550432),(1324,102815008776246),(1325,12886327342),(1326,4612095881731566354463),(1327,123615100291544634567647238),(1328,106114617548942),(1329,98967590600758),(1330,3948013091778883608607),(1331,130304611573926),(1332,68725584298016),(1333,563012083009781840),(1334,50583642456138),(1335,2515308503280075497729613917339700),(1336,16107815023),(1338,8560329705974331482318),(1339,1121530463808970968),(1340,1085481873298546830),(1341,69823878766430177478303894),(1342,130304208887976),(1343,873794546387083410),(1344,136902151209141),(1345,16175136940),(1346,1121530461929537689),(1347,16643973226),(1348,126455582638248),(1349,716158662213771370),(1350,136347160264766),(1351,1040450275608510671),(1352,126451555614782),(1353,131955220725822),(1354,4353683833214512390166),(1355,531473140380385302),(1356,4612194984014454841361),(1358,66526359715872),(1359,7084337941660231131200),(1360,50583642456090),(1361,60480052248631),(1362,8486159875325674635319),(1363,136904835711087),(1364,977347647512576056),(1365,779209056929824904),(1366,126457662595150),(1367,4612194984015260409898),(1368,12953428125),(1369,1085466477786890286),(1370,113810125045905),(1371,15436013674),(1372,102266997956777),(1373,14026506272),(1374,414381199000559645),(1375,8523364149784896331922),(1376,16107036726),(1377,113262180819002),(1378,6936818043812565958807),(1379,16175136949),(1380,103916332540050),(1381,864793943463911457),(1382,7084265882966949969984),(1383,481935193277063238),(1384,12953542829),(1386,50033282474013),(1387,1080966725443477616),(1388,869298643206905910),(1391,1044962122311327951),(1392,4464503914743111925791),(1393,972895731106177177),(1394,136905372786893),(1395,66526292607008),(1396,118761684885575),(1401,927847086018904097),(1402,986375739837407374),(1403,96217939026059),(1404,1040455773099507878),(1405,981890277789138976),(1407,106115490029721),(1408,7969898747490334834833),(1409,68724845707293),(1412,132506990534801),(1413,8412710713539151020189),(1414,16711688345),(1415,563012083009462301),(1416,9187564043226314031272),(1417,1116978473857392668),(1418,86869405491230),(1419,136354072559709),(1420,9187505488733838868674),(1421,119302380855327),(1422,106115020071065),(1423,8560329705974532849870),(1424,9187505488733100589209),(1426,127008760971335),(1427,545000431937011782),(1428,1859771),(1432,79171951271969),(1433,981853444149526560),(1435,837765747757408319),(1436,10671538203),(1437,563012083009781839),(1438,113811198886033),(1439,132505111470253),(1440,62871227020967617787732104),(1442,8117274542246364078220),(1444,62128581705807),(1445,127005338452137),(1446,869298644482064438),(1447,1121523314097250473),(1449,14631010397),(1450,1040455773166624942),(1451,8855085706165807865899),(1452,1974501),(1453,869296444452053046),(1454,571997215002192502084613578894),(1456,86871888756769),(1457,14362271850),(1458,119857371389982),(1459,1121514518809747640),(1460,1121523315976298665),(1461,64877025058838),(1463,1040450275608486038),(1464,103915594293414),(1465,136349643120727),(1466,136353804386393),(1467,986394982230515867),(1468,119855089573963),(1469,5387070816855408631834),(1470,117657945587801),(1472,11745411211),(1473,12953264191),(1474,7121294485151041167390),(1475,9187347845151808798750),(1476,128104850071694),(1479,563013731270271036),(1480,98967590600810),(1481,1080969473349263407),(1483,1121502422637977753),(1485,131955220422710),(1486,37783396506510983476994098),(1488,927827290380312637),(1489,927828388281180175),(1491,716156463526002742),(1493,86871888592929),(1496,8523413690482456576143),(1497,15637995687),(1498,62871780211568413543907354),(1499,864776894657339417),(1502,563016481592795165),(1504,7121271967152904314910),(1505,1116991675178483832),(1506,896281202939060246),(1507,963836848563445846),(1508,8855419042361449373723),(1509,4058770143805837008938),(1510,8412584596256037658792),(1511,126453501845520),(1512,4612203982418153283610),(1513,4612203982418153299997),(1514,4612231017210325721117),(1516,124806650757288),(1517,1026919682631073959),(1519,981890282486972449),(1520,72543592885122282973421600),(1522,1116961434917298230),(1523,563012083009675324),(1524,563012081130143773),(1526,4612194984014454988817),(1527,8855148803289835233310),(1528,114363102224523),(1529,8080547705428576125083),(1532,4612231017211802509372),(1535,810742502202212376),(1536,1026919682631098536),(1537,927840490828922958),(1538,32989308600346),(1539,15435948079),(1542,391843957598109727),(1543,3948017612972643278879),(1544,11744403495),(1546,3984978655114472939567),(1547,517946396499173398),(1548,102258205646891),(1550,6641602578040793268257),(1551,837765749502230666),(1552,1085493965778944139),(1553,4058549434985549742094),(1557,3947868970543292342289),(1559,544998782938046534),(1560,8117553800061904306330),(1564,7932973744041330139274),(1565,1121523315305357481),(1566,75264524637588223780389039),(1568,270248416590946333),(1569,869296444452053111),(1570,13825335343),(1571,6241566749),(1572,96218677239953),(1573,14942425704639981224002),(1574,15053106169082238533698),(1575,6936682921528617214091),(1576,87421711753363),(1577,96217939001489),(1578,113811198918795),(1581,1085487920612253835),(1582,391843957598208031),(1584,1121530463808970936),(1586,562985691509096480),(1588,1121528813870096557),(1591,1080983764786307162),(1593,106113409425532),(1594,1121524407836917814),(1596,136905372598441),(1597,1121528812259319953),(1598,102816082665614),(1599,83570333442072),(1600,113259899117592),(1601,4243161012903638130719),(1602,896279553872953431),(1603,1080983771161509969),(1605,131955220668463),(1607,136902151151773),(1608,119856431865872),(1609,80273610612827),(1610,563016479982411808),(1611,79723989368913),(1613,8892262983769162653838),(1614,50033685086240),(1615,8080390062397241565212),(1616,8117490716677812420753),(1617,8080633257327412322444),(1618,927827291252809756),(1619,85771571175457),(1623,6457063067064403083292),(1624,1080977168656080974),(1625,391858252256043039),(1627,1080981568514555993),(1628,1080962878159519856),(1629,927847086824210465),(1630,716158662817759338),(1631,16175136957),(1632,14630600797),(1633,66498004466297406351425684),(1634,85769491177500),(1635,4353724365611158724633),(1636,66498004470788910746787873),(1637,105563720744993),(1638,1049407440238239823),(1639,132506721984685),(1640,111608819572762),(1641,102815008776220),(1644,15436013683),(1645,837755296490463263),(1647,1080983771161788430),(1648,136354072551514),(1652,16644014199),(1655,136351925067834),(1657,562999986569338897),(1658,1080969473886650401),(1661,136355548946544),(1663,981883686357368922),(1664,86871888822305),(1665,1117005967486820430),(1666,9150566947541339070491),(1667,810742502202146832),(1668,136349911810141),(1669,131951865233501),(1671,86871620321313),(1672,927827295346475041),(1673,1080949682677350433),(1674,15436054647),(1675,134702859001947),(1676,8043649714780571410522),(1677,563012083009323025),(1678,563012083009314833),(1679,563012081935835168),(1680,414381199000559647),(1681,562999986703786015),(1682,106115221528733),(1683,8892371094903123992721),(1684,16175128745),(1685,564565645204083058395279679624),(1686,1117012018358452376),(1688,113810125070475),(1691,66499000698579723998519450),(1693,8043618171440365453455),(1694,544998782938046486),(1695,15436054639),(1696,117656066662489),(1697,79172421369937),(1699,126456320352314),(1700,126454307086364),(1701,126458467835994),(1702,981863891188031569),(1704,1117024663345430617),(1705,1117010367815032890),(1706,1117012562409136157),(1707,981871590654828571),(1708,105563317993505),(1709,7084337941660231131169),(1710,58034896413577013934284833),(1711,563013732679901276),(1712,96217938968721),(1713,873801143792410779),(1714,4612194984015260295227),(1715,932341340804628618),(1717,927847086958428193),(1718,1035933478015516705),(1719,864777999672754209),(1720,864793943396802593),(1721,7674750842310646415500),(1723,126456723005504),(1724,96218677125259),(1725,126453636218991),(1726,702641815480180769),(1727,105563586428961),(1729,14497276099),(1730,968376734893449369),(1731,4243016880121228550169),(1732,6862837375893064040480),(1733,968370137823649937),(1734,128108541108394),(1735,1121528813870399662),(1737,1080966725577695344),(1738,6862837375893064073265),(1739,1116998822943490200),(1740,4243142982560129671193),(1741,927844338112880718),(1744,9150287690829337698363),(1745,6862603176618752426010),(1746,136904701403248),(1747,16107036751),(1748,1080949679992610849),(1749,1085481871889260710),(1750,1116998271308333089),(1752,86865781112865),(1756,136353267253359),(1757,13825441903),(1758,986390583647100986),(1759,13892968607),(1760,8523382168583667310797),(1763,113811198828691),(1765,13893132430),(1766,4612203982416341590047),(1768,545000433883209784),(1769,614084151772451754113384202270),(1771,66497856833785376934101137),(1773,8043708259925788049435),(1774,8043618172539877081231),(1775,66498004475292510776819745),(1776,1117024661869035577),(1778,136355885293748),(1779,119860592615502),(1780,119305400967200),(1781,64987511238522682488291475),(1782,8080606254972510920768),(1783,1080990367291924544),(1784,1080977173152145472),(1785,1080966170586767418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577883 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c55e8ca514d9 0x14ac5c084e70b0a 0xcac6108aff0836 0x14fc0e5853105e2) (w 0x25b41928889079e 0x1504128846f048e 0x2ae453e824f03be 0x6c43a881ed03b6)) (q (w 0x20bc38d87e285e3 0xbc60e5853105e2 0x130c3bf8ce10bdd 0x1d441e782f10657) (w 0xf3c19542f18362 0x12b2195c1b10ea2 0x106e3a883cf0bf2 0x106c5438bcb11a5))) (q (q (w 0xad417d83da8837 0x36ec24185eb055a 0x72c298841b1586 0xcac0d882f10ea2) (w 0x31843a3835c85e3 0x6cc533432b8a06 0x1d7c04e86c10656 0x15040bf87730ed6)) (q (w 0x16540ef802b006a 0x1d440ed8c7914fa 0x14fc178896d071a 0x1e1201ac1b103da) (w 0xbc43a8803514aa 0xd60d881ed0a7e 0x7b429f8a5505e1 0x1d442fc8035147a)))) (q (q (q (w 0x12b201ac1b1079e 0x1dfc3b181db82fe 0x14fc2fc80350986 0x7b40d88751079e) (w 0x352c5228882806b 0x17aa0d8c3290ffa 0x35243698d770586 0x26f45a984ad1a7e)) (q (w 0x1ce42988c7914fa 0x6141ca85410732 0x77466c82a70552 0x2fc40ef85df0ea2) (w 0x7b44b6831b0796 0x230c6bb42f1806a 0x33642568d3f1a92 0x10dc44c8aa88657))) (q (q (w 0x52c04c80930156 0xb9c0e382fb0656 0x33640d882f10352 0xe6439c813f0842) (w 0xd7c1ca831f0a82 0xc6c0c284d7064a 0xa9c3a885df0552 0xebc54184f703be)) (q (w 0xf2c5f881dd070e 0x6a60f6803512da 0x1fd45e384870bc9 0x6c63a88c2f0d9a) (w 0x20142c48b530bc9 0xb9c53e89bd0362 0x6a43228a551a52 0x177c3a882a70992))))) (q (q (q (q (w 0x77419481850552 0x2fc41af83af03be 0xc6c1e58387072a 0x135c2a0896d064a) (w 0x14fc01a81ed0a62 0x31bc3fe403583da 0x25409a81488353 0x2c642c6864c826b)) (q (w 0x14520d8c0c307ce 0x21cc25641c78c16 0x7b63a588b683bb 0x1bea178c1770975) (w 0x12b2195c6d502ba 0x253c256435d88c6 0xe564d18252871b 0x179a20dc43d1061))) (q (q (w 0x311c418446f8a62 0x10f422e869d02d6 0x1d4c1ae44d78d82 0x17ba1aec4d713f6) (w 0x34b226bc75713f6 0x27bc46c44e7863e 0x1d4c468451593d2 0xd761ae852b84a6)) (q (w 0x12b2296c5df0ead 0x3b403f453f8ea6 0x3b623e841a80ff 0x1a743ac828f05f9) (w 0x2b622a0c16302ce 0x1d6433b8141096a 0x59c0b285410d3a 0x1b941ae80ed02c6)))) (q (q (q (w 0x2a343b3875d107e 0x1802076c75308c6 0x5060bb8759054a 0x6bc1aec0610419) (w 0x16365588b5a8a83 0x165649989fd11b1 0x2e9a2e1c16f0ced 0x594372460b93fa)) (q (w 0x191e0bc87588c8b 0x18c2b58c8b0e6d 0xbfc04181f100c2 0x1261808b5b0092) (w 0x2c340788ae310f5 0x1a7417f885d0602 0x1b940b7867702d6 0xc02326c6c102ba))) (q (q (w 0x554051864d16b6 0x5ac34e8ba711b2 0x1936360815d0dca 0x193402d80410105) (w 0x57437280490a7e 0x5ac34e816f0cee 0x19ac39b40418d82 0x21ec4748d8b020a)) (q (w 0x1d8c586830105fe 0x19dc0ae86e50a2a 0x1b040b5869d02de 0x1041e6864f1046) (w 0x1d9c192816f0cee 0x10636087530eba 0x151c2a4888f0ebd 0xf4c43587368093)))))) (q (q (q (q (q (w 0x12b4024876d1892 0xc0417f8b5b03d2 0x1d3441140498ea6 0x21740f880e70ad6) (w 0x1d4c18082ff16b6 0x41433540498092 0x228c02d81328a7f 0x2d3444e884f1406)) (q (w 0xbfc4fd887b10f2 0x14540248b0d0e62 0x106020875d0ece 0x1b04020816b0d39) (w 0x1b92020c6c10b86 0x106360804102ba 0x12618080f1010d 0x1b0402081710eb1))) (q (q (w 0x3c605588d88083 0x1d6228ac041007a 0x2e9c6d885c38602 0xf428a864d81e6) (w 0x226c0ab45158082 0x1f2335c7591b62 0x16c46c45158a2a 0x1c6e3988ad88d9b)) (q (w 0x1b346d8875905f2 0x1d1602085150156 0x1d26017809b11b1 0x36c0a280ed0de1) (w 0x16c01e805f005e 0x3f4079864d000e 0x3b63a285150082 0xa2c56c86250299)))) (q (q (q (w 0x3a4020875d0ece 0x24cc36640f381de 0x3cc3ac8db100fa 0x1d743b3884f008e) (w 0x2d0228ac0ed0082 0x54c0a18a3f049e 0x3bc07483a1021e 0x1043ae87671b62)) (q (w 0x1f2074c75901da 0x1d640748db10d9a 0x11c590817281d3 0x1d4c3ae876701d2) (w 0x3a628a84630082 0x3a45ad804501e5 0x3d2074c0ed0082 0xf40748ba701e2))) (q (q (w 0x2d6c3ac8db10082 0x3be0768041008a 0x3ce020860b1b61 0x2b6403e87490285) (w 0xe8607280410516 0x3b41d080f30eb1 0x5646d840ef81de 0x1b346d840f381de)) (q (w 0x3bc07a80ab01e6 0x3b2074c04101d2 0x10407487590b1a 0x23641b8839681d3) (w 0x2d405581f1064e 0x120c0a281490ec6 0x1dcc3ae876708fa 0x15c0a240ed8082))))) (q (q (q (q (w 0x36c436683cf0156 0xab456c89850eb2 0x7d2077c0410ee6 0x2ac19388d90062) (w 0x1d743b38143016a 0x3bc48a40318082 0x3dc0a280ef86b6 0x1b3406680ab00c6)) (q (w 0x2b643ac82951b62 0x1d9c0cd80ed0062 0xc63b880410eba 0x18c06680ef01ed) (w 0x11f43ac8db10d9a 0x50c0a2824f059e 0x1d9c0188a630166 0xc63b880410eba))) (q (q (w 0x1d6456c858d05f1 0x104018889b1b62 0x1dc03d80170032 0x226c47b403181d2) (w 0x2c343ac8db10d9a 0x19aa018c0410062 0x3a400b804115b2 0x313c5d340778062)) (q (w 0x10444d815301c6 0xc603b803101d2 0x36c43ac807705fd 0x191c33b40318062) (w 0x1c6c0a140778062 0x1b94088898b004e 0x19dc020807702ca 0x1b9462888d90062)))) (q (q (q (w 0xc433b804102ca 0x1de02080f1004f 0x170c01881790ced 0x1dc088815501ca) (w 0x19dc32280270082 0x129439b40278062 0x1d4c0ff87690a82 0x1dc42ca887b16ea)) (q (w 0xbfc56c830104da 0x1b940ba86770282 0x1a740bb875902c6 0x1db2018c041004e) (w 0x2b6418080310f8a 0x5dc3ac804105fe 0x1d8a018c0270d3a 0x140c2584041879e))) (q (q (w 0xe1c1d6407789ee 0x25ac5848bb312da 0x1ee032820d07a6 0x13f2074c17f19dd) (w 0x3be26180ed890a 0x12b2078c3b51071 0x13dc2e340f3980e 0x50637a87a681eb)) (q (w 0x1b9a0fac47d1061 0x1b0c3bf877d093a 0xa560ea8c5483ff 0xd6e0ca81d31511) (w 0xe8636d81051005 0x28aa252c5390bd5 0x152c25644b1876a 0x2c6b744fd8ed2))))))) (q (q (q (q (q (q (w 0x14e60078d2a8a2b 0x1636142828b0011 0x19922e1c15d0cbd 0x42305c70d0996) (w 0x14d416d464582ca 0x193639889de8c8f 0x12b2335c5430d61 0x27f445e469d8a6a)) (q (w 0x5d434346f59266 0x5dc5db46878d5a 0x5bc368471b8e7a 0x5bc33c47379a0e) (w 0x170c37647458d86 0x29422e1c00b001e 0x1d263ac85a90a8e 0x1d5a3a5c3b510a9))) (q (q (w 0xed425c47558bde 0x27ec58c82528efb 0x12b43b3875d0b4e 0x208e47d87f588c6) (w 0x208c3fa81690a59 0x1fd65aa8cd88a5b 0x1db2411c5df1155 0x214e3af83bb15ca)) (q (w 0x217608c811d11b1 0x21ae018843d1939 0x12e41da8dc110a5 0x10f4018852d0a56) (w 0x12b4435876319b2 0x1d4c546875308c6 0x10341fc452b88c6 0x14b62a3878887f3)))) (q (q (q (w 0xc8e19184d513d9 0x111a172c2e511f5 0x16242e244d58b12 0x214e2a3876c8ea7) (w 0xed4489856d1069 0x21c6364883490d7 0x22f243ccd7d1179 0xc8a441c01102f2)) (q (w 0x110c6dc44d389a6 0x17dc0368af89113 0x223e2a184ac8bef 0x1d263ca87490f45) (w 0x140433283650e31 0x140607f812111fe 0x1aca451c08f0351 0x156c417466b8cd6))) (q (q (w 0x371c6b348c38a86 0x2f32474c93b11a3 0x23ee5ac82ff1a52 0x27340d784c90bed) (w 0x27145ec83228bef 0xb1447d88e90bee 0x2e7438e432385fe 0x2be22fbc8ad0bbe)) (q (w 0x17da47dc8e90992 0x140415582270466 0x2fb46d245f78b4e 0x2a7c38c81830cca) (w 0x17cc11988ad13ca 0x19c28085f70556 0xefa2f9c253040a 0x36943e7867f0a66))))) (q (q (q (q (w 0x16aa2fbc7ad0f7e 0x2fc0668269011e 0xfe42fb8183014e 0x1d1c2e98077087a) (w 0x169c0d1850114e2 0x177c457825504a6 0x93c12b8c610492 0x93c12b8c610e92)) (q (w 0x95634787a880ef 0x36ec26180ed1309 0x1dc34984ad055a 0x17cc3a185df115e) (w 0x94c2d384d317b6 0x19c03088fb035e 0x22ba033c32311d2 0x3b64d180778bbe))) (q (q (w 0x15d41f285df0985 0x36ec2c4851b0b4e 0x36ec2c485e71b72 0x22242e244d39b72) (w 0x25fc6dc85890b4e 0x3b46dd84d30ed6 0xe52076c25311d2 0x15345d0407780ee)) (q (w 0x1dc1ed8a4f124e 0xc8c03388e901da 0x286428788ee80cf 0x132403b8a7101db) (w 0x19e19188e900ce 0x19c03bc5df0bf9 0x1e3426a869e80cf 0x27a4285432382d2)))) (q (q (q (w 0x248c4ed87a8872b 0x13565ac881089a7 0x177c3fc865b1039 0x2fe2280c1690f06) (w 0x1404256450b855a 0x143e2d487668a03 0x146e13b844307a1 0x203440885430a01)) (q (w 0xf3c3fc450196b2 0x2d6440889870906 0x6643ce8735056a 0x20343c1819d033e) (w 0x1d422bac5010a1e 0x140628085750a1e 0x120c408843d1691 0x1fe431984d90fae))) (q (q (w 0x1fa440c88090e12 0x16bc2d185ad079e 0x66439a87670b52 0x12b4287c19f033a) (w 0x6640cf819d138e 0x15d42a184d48aeb 0x9e437b44d5901a 0x58c3438c1d0fae)) (q (w 0x10f435686c90942 0x266c26c8947051e 0x120c5ac88111abe 0x1d443fc880d0cb6) (w 0x140428784d50bbe 0x67c0ce81990e6a 0x6764a489368333 0x35ba0cfc2c905fd)))))) (q (q (q (q (q (w 0xeca26ac90900be 0x218c1af44d98e56 0xeb20c6c199031a 0x15921d6c05f10c2) (w 0x3cc012450189ee 0xeb60cc83ac81e7 0x20ea287c5350cc9 0x248c3ba45759a82)) (q (w 0x27c06d44d389a6 0x17ce42184ac8b57 0x1edc4228cd903b9 0xfcc26483990e72) (w 0xc4421983eb06be 0x12b20eec1990b56 0x7744c0894f0fea 0xc441cc873906be))) (q (q (w 0xfcc26483eb0866 0x12b20eec1990b56 0x27c1cc87391af6 0x1edc2fbc84519b2) (w 0xfcc26481dd06e6 0x2a8c37c41dd8b56 0xe6439c8a290dca 0xc44217842887e7)) (q (w 0xd542c18ade8c67 0xc441f684db06f2 0x1c9c28084f286ab 0x1440f9802517de) (w 0x218448e86fd06aa 0xe6439c83ed133e 0x10bc2b183b5013e 0x16ac18883f30866)))) (q (q (q (w 0x26a462a43558332 0x13ec5aa81f309e7 0xfcc1aa84c9108a 0x16ac219842f013e) (w 0x28c43c741f383ba 0x1ac2794355900a 0x13ce2648b5507e7 0x13ec27983f30369)) (q (w 0x7742d5842f0866 0x1ac4d4820e836b 0x10cc1cc873901e6 0x6d44228cd903ba) (w 0x26ca107c4c90b56 0x1994320870d0982 0x27c1ef820f11b2 0x16ac0da884519b2))) (q (q (w 0x6d42fb420f8992 0x3ca279c5ab0992 0x336410784f3127a 0x1ce426481b5108a) (w 0x1d440dac5ab0732 0x1e14690891a841f 0x13cc55d856289e7 0x174a279c31107be)) (q (w 0x1e64280c28f0afe 0x21844028c91131a 0x246c3ff8ce10ac6 0xc441f6818d0efe) (w 0x83c04f80d509e6 0x10cc0ee81f3036a 0x158e0cc85ab085e 0x86c15082630ced))))) (q (q (q (q (w 0x86e2fa856516ae 0x1db4414826314c9 0x68c43a84f70436 0x1ce44eb80510356) (w 0x345408685f50732 0xd844c080250906 0x6ae1cc87391462 0xeb210dc4830f1d)) (q (w 0x86c51881ab06c2 0xfb40c683df0ac6 0x6d410784f30622 0x10bc21981dd03e6) (w 0x120c68a41ab8b56 0x6ac1da849f1236 0x7cc107831109e6 0x16ac217843303ba))) (q (q (w 0x6a451884188357 0x1ce44c08361095a 0xc440c683df0732 0x83c0d5838d07da) (w 0x7cc0ee83990e72 0x10cc0da83ed031a 0xe320d5c3110b56 0x7741cc873907e6)) (q (w 0x10cc0da83ed031a 0xc9a0c6c3110b56 0xeb41b7802d1ae6 0xb60cc886100be) (w 0x1a6a0eec22b0f09 0x24240c685a30a02 0x3540d58031005a 0x10cc217809f0622)))) (q (q (q (w 0xb62d581b507da 0x1ce446c8d7b1549 0xb4319809f0732 0x10cc4a4402d8b56) (w 0xfec1fe83ce831b 0x1b1458187a88357 0x35e04f80d6836b 0xfea0f9c8f316a9)) (q (w 0x284a107c32506da 0x10a44b988bb1af6 0x27c18883990e72 0x10cc4a4842f005a) (w 0x86e01680d708ee 0x252421481dd11b1 0x22d404f83110ea2 0x11dc016842f0866))) (q (q (w 0x336210dc0d70436 0x7cc016426383e6 0x7cc10580f283e7 0x1a401b803904c6) (w 0xc941f683770992 0xe6439c84770436 0x239a01cc0d7005a 0x3441078377006e)) (q (w 0xde04f802d0072 0x236433285af0d39 0x94c01b83731ace 0xe6439c803901a2) (w 0x276201bc02d013e 0x13241ef80bf0e56 0x1b426c403984a6 0xf7c05f82530072)))))))) (q (q (q (q (q (q (q (w 0xe61e78037005a 0x35e21988cd16a9 0x132401b802d0072 0x10cc09f4039879e) (w 0xb403683b31082 0x10cc2158252827f 0x7ce1ef80bf0652 0x1ce401c813f01e5)) (q (w 0x94a01cc0370732 0xe42d38cd901ae 0xdc01683cf0992 0x1a455d83ae8073) (w 0x16bc3b988d90906 0x10cc12981f3134a 0xe401b802d013e 0xecc03481888073))) (q (q (w 0xe4466809f13b2 0x236206bc02d006e 0x35c32085531546 0xe44668025013e) (w 0xe6439c802d006e 0xe403483b281af 0xde06b802d006e 0xe6439c850f0959)) (q (w 0xe604f802d1ace 0x16bc2d688c502d9 0x27c6b381890072 0xe601b8031005a) (w 0xb401c818d118d 0xe40f9894881af 0x35c06882530b5e 0xb601b8031005a)))) (q (q (q (w 0x217a01bc48f0dd1 0xe60cc843108ae 0x1fec3448cf3104d 0x128c3b940d78df2) (w 0x3ce37280310ec6 0xc0209fc4c70b09 0x35417f82d10b1a 0x66432b418d8332)) (q (w 0x83e454869083e7 0x1c64171813d0049 0x236414786630b46 0x66455889c48437) (w 0x98c0c6821a84c7 0x211437f421b850a 0x2d6c5ed8bd901b6 0xa1413680bf1886))) (q (q (w 0x360c0c843778332 0xfce60b877e875b 0x98c0128ab106ed 0x86e17182850436) (w 0xdde3fe8cc11259 0x213a193c199064d 0x66451343fb8332 0x10a60cc885e87fb)) (q (w 0x22006c1990019 0x66428640098332 0x10c60cc8b18885f 0x2c2a219c199107d) (w 0x66459044778332 0xcee0cc833a891f 0x1cb2263c1990e81 0x6644cf44d98332))))) (q (q (q (q (w 0x14060cc899889e7 0x3002286c1991389 0x6644ea450f8332 0xd7e0cc835e8ac7) (w 0x2022bfc19911b5 0x66432740818332 0x16ae0cc86248b07 0x1d0a2fbc1991449)) (q (w 0x66443046258332 0x193e0cc8bda8c67 0x92a32bc19916b9 0x66439d424b8332) (w 0x18260cc86088cb7 0x8f2189c1990625 0x6643f8423d8332 0x1a3e0cc8a7a8d0f))) (q (q (w 0x14e20d8c1990361 0x6642c645398332 0xc0455c850c8333 0x1a4e558858d93f2) (w 0x6ca34dc17f0bdd 0x38234ec9f514aa 0x22e1bf80df0116 0x1932356c5350df5)) (q (w 0x1b9a326cab1163a 0xc2c4f546f793ee 0x1d443e686f98612 0x1b4c58846ff8b46) (w 0x1f2469487510992 0x14d429746ff8dfe 0x1ddc18583070e52 0x1c2651887b28a5f)))) (q (q (q (w 0x83434e8b270f91 0xc24182806d11d6 0x1c9e0658b6a8d3b 0x5fc34e87298dd6) (w 0xe1c1fd469d8eee 0xe1e24f88c10ad6 0xb6547802d16dd 0x127e34780d3157d)) (q (w 0x31a43e6860d0f91 0x27e4349850d0d8e 0x10f419a891905fe 0x183634e87af005a) (w 0x1834349815d0d8d 0x1a743d7849f0dd6 0x183430387aa8c1b 0x1ddc0b4817f0a5e))) (q (q (w 0x76c3bb460d8dfe 0x235c30341db8a9a 0x1eac30682d903b6 0xb663238a5a83b7) (w 0x16ec323c4310059 0x16bc3e487af0d3b 0x1f22363c3030b46 0x31f403346f98df2)) (q (w 0x108439386eb00da 0x7dc3a881db0d8e 0x1ebc20286f88dff 0x76c36387cd0dfe) (w 0x183416c87510992 0x56216cc1db0d8e 0xb64297806d017e 0x76c3638b6b03b6)))))) (q (q (q (q (q (w 0x10160ed86c70e52 0xfec1e58dc10e11 0xb41848303060e 0x6ec2e387c88607) (w 0x8a4116821d0b02 0x1946638a150cfa 0x136c2ab83150e26 0xb421e86c70a5e)) (q (w 0x1ebc18186a304ea 0x76c16c8777080a 0xec20ddc60d0f22 0x10f419a81bb0e96) (w 0xc0c3518161005a 0xb643bb84050f5e 0x586306879103b6 0x1ebc0b0849f0dd5))) (q (q (w 0x76c16c852f080a 0x1cc458e826282c3 0x5860b087bc8377 0x13841ce85130a51) (w 0x152c1858307060a 0x1ef40b087b90b5a 0x152c39c8aa283b7 0x76c0b087b90f7a)) (q (w 0xc2c1838a1c82c3 0x1ef43e681610f82 0x76e24182dc82c3 0x12da114c47d1071) (w 0x5843ad42d9887a 0xace1598c4082c3 0xb7601684331181 0x832181c42d066d)))) (q (q (q (w 0x160c2b54305835e 0x18dc4dd83d6860f 0xd32184c0510e32 0xc2e1fb843b065e) (w 0x20c2057c3ef015d 0x18c027431588a2 0xcde0078514809f 0xd363c981790cfd)) (q (w 0x29ba1d8c8e11939 0xf5e0b0848108fe 0x10160fb894f0ca1 0xd0421f858f03cd) (w 0x58424188370d92 0xb422a83788683 0x1734667437989b6 0xc043e289c7052e))) (q (q (w 0x4c45c182ff13f2 0xb9617285fc896f 0x2cda25bc4b70bfd 0x144e45b889d13d2) (w 0xc841f584151339 0x11640e343219272 0xe6419085d30ba2 0x20da0e3c1ed0e72)) (q (w 0x1b0c1dd849102d6 0x1e2439c81c70b96 0x144c34f878f096e 0x13240b485df1046) (w 0x1e342c485e6838f 0xab43c38533038e 0x177c3c784b70f12 0x177c0f682fd02d2))))) (q (q (q (q (w 0xb920f6c5f9038f 0x71c0f682e3114e 0x94c191878e838f 0x7b60b48757038e) (w 0x5a434f844505bd 0x271c17f82d10d86 0x1e3c0f68287051a 0x71e18081c702d2)) (q (w 0x17e40e38dbd0729 0x4c417181691156 0x17e20b4c7510263 0x4c60b48131079e) (w 0x11e203bc8a700ed 0x5a651a81318262 0x12b20e3c131119d 0x4c43d241ed8262))) (q (q (w 0xb8e221885485bf 0xb9650f8a431165 0x99a190c1311521 0x10f407a42678262) (w 0xe5649a89d68647 0x10563d181670df9 0x1116016845d0a31 0x116653882bf10e5)) (q (w 0x1bf423cca111069 0x4ac08c87890dae 0x7b2091c76d0246 0x48c1e7412b8aa6) (w 0x12de117876c8247 0x16bc0f18a030fdd 0x14a609889a28a27 0x12dc3ee8da703d9)))) (q (q (q (w 0xd0c114847a8a5f 0xca421884e106da 0x10ec4c9843d0362 0x11ac4078089086e) (w 0x15dc2bd84030842 0x20a415f88210982 0x48c2978459044e 0x1c0078187014a)) (q (w 0x2960b084b7079e 0x1bf406589af13fd 0x1db411c81310336 0x12dc26580251216) (w 0x3c0c38227079e 0x14bc4148789000e 0x4c405287ef0246 0x12dc2658828814b))) (q (q (w 0x6c609880250f12 0x137c0d184f11041 0x15ec135801d097e 0x109c194843d01f2) (w 0x12dc09880cb1966 0x1fbc04c83df079e 0x48c48586fd07ea 0x32dc213401d813e)) (q (w 0x1a9400e40f98fde 0x32c1ef84b701f2 0x27c091890b0dfa 0x21ca00ec3f50fde) (w 0xfc400e80650cae 0x26bc106401d801e 0x8b400e84ac813f 0x1db41e784b70f12))))))) (q (q (q (q (q (q (w 0xe3200ec5df0262 0x76098801d096e 0x242c03680bf013d 0x8b40d88123096e) (w 0x27e09883cf0f12 0x11ec1b6848f0ba5 0x147c317858708ee 0x9b46f084ad10e6)) (q (w 0x20d43d182b51052 0x132460b81310f12 0x1aca07cc789045a 0x3c05f80f912ae) (w 0x743d183cf096e 0x361a07cc7890246 0x2ac359822984ea 0xf3c3d180f9014e))) (q (q (w 0x29404f86fd0f12 0xf3a07cc123003a 0x1acc0608789182e 0x7405280a70156) (w 0x8e604f86fd0246 0x9ec4198d251079 0x2ac359823904da 0x7409180a70162)) (q (w 0x82a052c0f9014a 0xdb421884350752 0x349423b81df08f6 0x36413d883316ce) (w 0x74003800f0d66 0x6c407c809f0246 0xc4a00ec26d014a 0x74058c2fd0e62)))) (q (q (q (w 0x2fc60b80f904da 0x763c483cf014a 0x1e22052c87303d9 0x1bf400e86d708f2) (w 0x177c3b683cf013e 0x32e204fc52f003b 0x54a07cc28b050a 0x1174501412380c6)) (q (w 0x6c60a784730b52 0x23dc087809f10d1 0x16bc2f787888473 0x1d34346438d929e) (w 0x25ba22cc6d702de 0x227403680251086 0x11846c987890262 0x1db43f781b111ee))) (q (q (w 0xed452989e088f3 0x1e243ff838d106e 0x1db436b809f1b26 0x334087845908f2) (w 0x1e9211cc8f70472 0x2a4a1c6c13114e2 0x1fbc0d884598262 0x8e611c876d071a)) (q (w 0x1aa43f78cb7152d 0x24dc19483350fde 0x8e404f800714e2 0xe364a788730bea) (w 0x12de0988479895a 0x1fba25fc5a90a25 0x1db425b85af1266 0x344c25f81ec896f))))) (q (q (q (q (w 0xe3411c84b70eda 0x1e2446b84788473 0x8e63b681310472 0x2b21c6c1310d05) (w 0x17ba23cc789056a 0x8b413344b790e6 0x13062d48789097f 0x137e3ff84831069)) (q (w 0x1984267818b0681 0x91431f851d0cba 0x20d44b084ad06fa 0x20c442d8441087e) (w 0x16bc3ff880f09be 0x4c40b085b30fde 0x1b5c14780b08317 0x58c0ae87a30d66))) (q (q (w 0x1db404f818b02ce 0xf5a058c2390dfa 0x171441886c9047e 0x1b8442a8c5d067a) (w 0xc4c17f418b8b5e 0x127436b83010516 0x27c3ff80b11aa2 0x62a1a0c2390dfa)) (q (w 0x203c3d18de102ce 0x62a24ec8330eda 0xd04359816304f6 0x2c44198d51093a) (w 0x27c3ff880f0fde 0x2c63b682390dfa 0x1b2411f834307ad 0x99c2e285c71062)))) (q (q (q (w 0x27c26f434190aa 0x212c2f943439062 0x25402b85011466 0x11c04f89e719f6) (w 0x10dc1fd81650d1a 0x2c400783f7019e 0x57436b81630d66 0x4c41a182390dfa)) (q (w 0xb4407c830087af 0x1e8c35986d707ae 0xd0c0b3816302ba 0x10da07cc2390dfa) (w 0x10f44248343819e 0x3e605883f701f2 0x216c391837d08e1 0x112c22784831542))) (q (q (w 0x33c359883502c6 0x203c044843d086e 0x108411c86fd0ffe 0xdf604f80b107ee) (w 0xd0a1ebc16310e1 0xdf41eb86b308ba 0x1ffc05883f701f2 0x2c611c86fd013e)) (q (w 0x12aa07cc13105ed 0x4c413442398262 0xbce09882f284d3 0x99217bc1310b7d) (w 0x4c413542658262 0xdf60988a1684d7 0x12821ebc13110d9 0x584002444b8262)))))) (q (q (q (q (q (w 0xc5e0b08316800b 0x190a227c1610c7d 0x58430b447182c2 0x12ae09888ec8943) (w 0x92122c1610489 0x58452f40258262 0xee60b083b8895b 0x21420bdc16102f5)) (q (w 0x4c44aa44cf8262 0x13860b08c4a89bf 0x41a278c1611899 0x584245410782c2) (w 0x79e0b081e68917 0xf42289c1310c0d 0x4c40fc43d18262 0x147609888dc83f3))) (q (q (w 0x802229c16108a5 0x4c4302420182c2 0x108e09884228a5f 0x20aa2c7c1311479) (w 0x4c42ec45bf8262 0x4f6098813c8b97 0x146a2e6c1610c05 0x4c427e451b8262)) (q (w 0x5ce098817289fb 0x223a2ecc13112e1 0x58404545f38262 0x586098895e8117) (w 0x2a32184c1310611 0x361437e41318262 0x1e8c6d48cf502ce 0x1ac20280248bf3)))) (q (q (q (w 0x131c51983f70ca6 0x1ac329440599f6 0x17fe14c80c28bfb 0x6322b3c14f0acd) (w 0x151c1df418d800e 0x180e5658d70877f 0x9aa302c5a11ba1 0x66c1c746078b5e)) (q (w 0x132e2d484ca871f 0x69a28dc5a10a35 0xedc51941a7800e 0x14d40f643b7805a) (w 0x185e60381ec8c1b 0x186231fc5290185 0x6540d9464386e6 0x194649f87748367))) (q (q (w 0x2e045d98a830149 0xf3c66c820b03aa 0x1ac1b989d71302 0x1db46c4875883ab) (w 0x1b0417087728cbb 0x198648e81ec85c3 0x2b0233ac0cb0ce9 0x11ea33ec91d0196)) (q (w 0x1c4a9853b0356 0xdcc035853b875e 0x163233fc3e903aa 0x2a0a341c5df052a) (w 0x1c02351cb811766 0x15d4065822d1312 0x109421588e11aa6 0x109650782530b4e))))) (q (q (q (q (w 0xa541b986a31301 0x10ae2198c30852b 0x55c00f8ca31995 0x11dc05c89c28867) (w 0x2dc07b40b98016 0x9b447980db003e 0x2e426981b505e6 0x2104319842b0866)) (q (w 0x1a0c2ef83af076a 0x1c5c083fd035e 0x82c01581d50c32 0x2c035837307d2) (w 0x94a015c2950cfe 0xdcc29d40b78a52 0x36e19083ce8173 0x1e843c388a51059))) (q (q (w 0x94a0dac82f0ed6 0x169c43b8cd906f2 0x944eb861683ab 0x21041d981d50056) (w 0xa5600583cf06e6 0x6ac321842b0849 0x1c1ef82950172 0xecc19483af0bbe)) (q (w 0x2e600583cf06e6 0x1e1c37d8a110da9 0x6ae29a882f0ed6 0x2e4343829583da) (w 0xecc0ea85df0056 0x2c1e783731082 0x7540f640b982ae 0x316c4a783730766)))) (q (q (q (w 0x2e6005802b0172 0x2e20eac1610061 0x2e61e783731082 0x1fac01586170049) (w 0x2d543fa8616884b 0xf3c01580250992 0xb563e282d48867 0x1a1a212c4330849)) (q (w 0x6ac3b586fb149a 0xcc419485290a6a 0xf3c264842513b2 0x1a4015800b0bbe) (w 0x2e621982530172 0x17ba0d5ccd9079d 0xac14a43318a6a 0x169c093812d023a))) (q (q (w 0x10944eb8253079e 0x2e605c802f06e6 0x12e41da80f50ad9 0xa562d281ec825b) (w 0x2eac0b38c730f51 0xdce38181630d72 0x9dc2e2857304cd 0x10966dd81ec84cf)) (q (w 0x7b2172c50305c9 0x31140f644338aa2 0x186605f826a8a77 0x16a4321c94503d9) (w 0x9d406084c08cff 0x28c429382a08983 0x19fe33f88208a4f 0x19fc2228a710a39))))))))) (q (q (q (q (q (q (q (q (w 0x130435984c90b52 0x1e241168c5d0186 0x12042b98aa08983 0x128418b82310216) (w 0x2a430f86210c62 0xd24009808d0816 0x8fc0b180e101be 0x26dc4a085c704d2)) (q (w 0x1aba046c4510182 0x42054c68902ea 0x27e428640df8e7e 0x18403686808217) (w 0x371c6988d668463 0x341a1a4c681047f 0x2a40d78ab113f2 0x356433783490aa2))) (q (q (w 0x55a054c17501ba 0x82c4fc87930bc6 0x5dc1ed434980c2 0x70418043998732) (w 0x5dc1a4839904c6 0x5ac2a686d50152 0x3746df8d1084c7 0x7042fb82968693)) (q (w 0x18427c830113f2 0x371c69888bc8733 0x98c1a483990f2a 0x2a60bb80dd0152) (w 0x2a40ba82310419 0x98c2a6868a84c7 0x2a60ba80a906ba 0x98e10680651241)))) (q (q (q (w 0x247c17f81af1709 0x6bc27c810a8693 0x28a41a4806501ba 0x222c6878d0104c6) (w 0x2a60b180dd0152 0xa5a0d7c28d0c11 0xc044fc81af1a52 0x6be4a780dd1562)) (q (w 0x2ad41e9813b0105 0x210c3ec82ff00c6 0x942a98555035e 0x14d40b586d5035f) (w 0x14440b180a90d5a 0x1a2c054853501ba 0x2a60ba80a90a6a 0x2a43588c510cc9))) (q (q (w 0x34c446885351a62 0x2c743988c0284c7 0x6ec01285551562 0x2a41318c81052f) (w 0x2c74398876e84c7 0x341a1a4cd0f1562 0x59458e8ab10e62 0x343c32682631a1e)) (q (w 0x8c4530416584c6 0x8c634585350a9a 0x14d42a688eb0d95 0x7a4118816f0daa) (w 0x1cc4142873705fe 0xc040b28b610cde 0x8c666286d682cb 0x242457b8c510021))))) (q (q (q (q (w 0x33433d42639afe 0x35fc4848d310022 0x98c01285550d02 0x98e0b280a90e7a) (w 0x2b321ccc67b1179 0x35fc484892915ee 0x102c50383988817 0x2bdc49443999212)) (q (w 0xe6406688bd1a62 0x24246bf826302f2 0x98e05481650e7a 0x1b9a1ccc3f9014d) (w 0x1ea21fcc77502ce 0x3f2205c70302ce 0xc207ec291091e 0xf46b744a18fe6))) (q (q (w 0x24246ae8ccb0106 0x13e648485150b06 0x16142cd8aaf1b49 0x66c6e582370e32) (w 0x77c332871d040a 0xf3c45d89d909ea 0xc3418881890396 0x1bb211bc185063a)) (q (w 0x219c05f80cb02b6 0x16a40e581a304d6 0x13d2188c185045a 0x6140c48311061a) (w 0xc4638688d9046e 0x61418882051255 0x68c30c89028623 0x276418880c309ea)))) (q (q (q (w 0xc340c485a9045a 0x6143ae81850e1a 0x4f438c4237846e 0xc762ef82368623) (w 0x1c643a885a9038d 0x13d433282051b96 0x614186818913b2 0xc7438e88d9046e)) (q (w 0xc760658d3c846f 0x1d722cdc5ef0e19 0x8dc38685ef0456 0x1f2a0c2c751030a) (w 0x35ec0c245e395ce 0x8dc6bd4185846e 0x190414a81848c33 0x8320c2c619046e))) (q (q (w 0x7b20d9c1df0366 0x2f140fc42378fd6 0x7e62d480c50992 0x9a40d180f509dd) (w 0x3d613d84c90b52 0x1e3a30cc7531b75 0x13dc45384ef1356 0x16a41eb85c70e06)) (q (w 0x211415f818289df 0x240c27786190056 0x132407a80bf0182 0x7e4129827b0b52) (w 0x3d600781848057 0x265c12083470379 0x29da0dec23901f2 0x1ffa0fccae50862)))))) (q (q (q (q (q (w 0xdf21a3c7d30a8e 0x3044150437d856a 0x8b43f087950cd2 0x68c13244ef8ebe) (w 0x72c17d820704da 0x8b43f382a1055a 0x9561c6825484cb 0x18663cc810d0ee9)) (q (w 0xc230fc9851b59 0x336c37346218fce 0x193605481ec8c63 0x19a60b1803108e6) (w 0x27f445d84830e39 0x327a33dc9331922 0x9e42cd467f9222 0x2e1a2cdcd311266))) (q (q (w 0xa945e046839562 0x58c341cd010d06 0x4ec4b446878cd2 0xc0417f801f03de) (w 0xa640318157054a 0x24cc69880108277 0x22fc36146a58cde 0x18c09d815719a6)) (q (w 0x5ac0ba86870d4a 0x254460e413b8cd2 0x1a1e15286c315a2 0x143c52481130581) (w 0x1a1c64789331562 0x44e33482a502d6 0x5fc65c89870cc9 0x5841e7867b03da)))) (q (q (q (w 0x2ac417f82ad1176 0x24cc4fe8c8f054a 0x1c7433d8b7a8583 0xb04018467b9266) (w 0x19a408981750152 0x56402886728d0f 0xa400f467381a6 0x19cc32f805b02ae)) (q (w 0x5fc36b86d506ca 0x344433f86cf0c9a 0xc415281130d0e 0x7e09d866902d6) (w 0xa60ac898b0abd 0xd941cf85810d19 0x2f3c1e786850d16 0x27d468341138b52))) (q (q (w 0x112c340439f9562 0x44c647839f0d1a 0x4ec340802900a2 0x5d4334801f0cde) (w 0x161c2f3401f8062 0x19a400f86828227 0x323c680401f82c6 0x3404558801f0c2a)) (q (w 0x5d64ad8d248277 0x31fc2828b3d0d4d 0x1a7c5ff84e30382 0xc0417f82c9059e) (w 0x340409d8175003e 0x4337413b9a1e 0xb4401781a68003 0x24cc1528bff01be))))) (q (q (q (q (w 0x464786390052 0x7b2014c01f0276 0x59401480df88e6 0x4ec0a780010c72) (w 0xc2000c031003e 0x1cc40d0401f8b7e 0x2014cb1d1562 0x223438f413b8e62)) (q (w 0x1f40428199008e 0x2d407580e51556 0x1cd2072c2f9025e 0x3920bac2cf05a2) (w 0x52409a8095005e 0xbe41428cff008a 0xa41b984831a32 0xa623e813b0002))) (q (q (w 0xa3c5e1899b0b89 0x12cc2d4830104da 0xbfc16782d1079e 0x4ec00080310052) (w 0x2c344c28bc28053 0xb3c1688175079e 0xa409d8001055a 0x86c180409585fe)) (q (w 0x4d66908a4881cb 0x37945e189850b09 0x4d41ef843708ba 0x2b240ba8bd901ca) (w 0xb445c283131a32 0x25417f82ad059e 0x67c09d80010052 0x1b440ae89de8053)))) (q (q (q (w 0x1bf45848920812b 0x18c419589870bde 0x7c45d586bb0922 0xa3c04a847315a2) (w 0xab400080310516 0x396180802905fe 0x238a04ac7310129 0x7b4268828f0226)) (q (w 0x2eac19585430a66 0x57436b82ad0002 0x44e07282ff0052 0x1f7a09acad10129) (w 0xeb46bc813b8a6a 0x3a42c1845711e2 0xc4586832b0ad6 0x44c09a80e50b86))) (q (q (w 0xbfc0f881e90002 0xa400080950052 0xa414283008053 0x1a6c37340298002) (w 0x131c01c802c812b 0x3c32286ec8073 0x98c0f640e58016 0x4d61a48b608227)) (q (w 0xccc19340298052 0x666398800c82eb 0x1d407f867b0265 0x7b45868472833f) (w 0x22740318c45029e 0x6860688d61004a 0x25f2024c0f10091 0x7b2078c2fd0272))))))) (q (q (q (q (q (q (w 0x59439b80f11886 0x22740178199031e 0x34448181a1113e 0x4e601880010052) (w 0xbd40398b7105fd 0x37944f1813f09d6 0x280c180843b08ba 0x4e40c883f70142)) (q (w 0x227401780310342 0x3444818979113e 0x4e64fc80010052 0x5961d483a7072d) (w 0x10f45a9804900e5 0x362c3f387448093 0x7c40f781650092 0x3fc44e802f055a))) (q (q (w 0xc04145800d0be2 0x10dc018813913f2 0x240c47883270876 0x28c24c80d113ce) (w 0x24440008c51113e 0x1c72024c2ff0052 0x5962c4802f0d7e 0x594094811512d1)) (q (w 0x198c0c882ff055a 0xa3c48180491176 0x227401780d10602 0x4e40008029113e) (w 0xa60ee81ec8003 0x36b2024c20d0049 0x44844129803e 0x1a5c28581488273)))) (q (q (q (w 0x2424665803d023a 0xfd408c847a82cb 0x3ac64b8a6a8333 0x117445988e309ee) (w 0xc1c20a81651b5a 0x2cc49c82d303e2 0x1a5c4e18ca30292 0x14546b7803d023a)) (q (w 0x332c44583cf0332 0x92075c0011212 0x151c2aa841509f2 0x124c0008d6b03da) (w 0x332c6b780eb0172 0x16a401841498002 0x35bc05c86f10292 0x2c020a4c0eb0002))) (q (q (w 0x33c055847707f6 0x12540a4800f0343 0x2424665888b01d6 0x3ae000840b0002) (w 0x328c193801900f9 0x222c01e803306e2 0xc3c00089091996 0x52624a81a080fb)) (q (w 0x5240a382491985 0x35bc05583f51bd6 0x2424665888b00fa 0x35ba03ec30f0002) (w 0x3ac03e811d0232 0x9203ec0011996 0x16a46b081230622 0xf3c01880110e22))))) (q (q (q (q (w 0x445e817902ee 0x4f2075c07d1222 0x5440188af30b52 0x2e400080d1079e) (w 0x58208ecaf7004a 0xc41e7873d0152 0x1f400080eb023a 0x54c02d887881d7)) (q (w 0x3ac38d8d7f01a2 0x3ae03e89110002 0x3ac093811510f1 0x1f6000807d1222) (w 0xc4075c1b103d9 0x940318cbb0aaa 0x1c6c0688d7f1ac2 0x56403e80010266))) (q (q (w 0x476000871b01a2 0x32ec2aa80eb10f1 0x9408e81230062 0x1c6c0688d7f1ac2) (w 0x16c0ac40eb8002 0x1c6c0688d7f01d6 0x10f401640eb8002 0x48e29d8024823b)) (q (w 0x12ec01284cb12f1 0x22fc0bb8d5b0cca 0x55437a81591266 0x52607580310002) (w 0x406882f11025 0x68617886f482f3 0x3ac4fe81790291 0x6c64fe81788293)))) (q (q (q (w 0x22fc01285530bdd 0xcfc6b3864103ba 0xc40a8823d02a6 0x2ea031c1b100c6) (w 0xe2c04140bb8222 0x16c01e80bb092e 0x68205dc0d102f2 0x2d120a9c0eb0002)) (q (w 0x8840f64179821e 0x30140e786648343 0x445e88bb056a 0x11c0bc8d61004a) (w 0x11c0bc870d02a2 0x182a0bccb3902a2 0x5e402b89330b52 0xc40a98d61004a))) (q (q (w 0x52403180bb02a2 0xa20a9c0eb00fa 0x240c19d83270666 0xbc46b080250aaa) (w 0x449988bd0e32 0x2ec0a880630062 0x54c075807d0292 0x4499888280c7)) (q (w 0x46ac80d106ae 0x92031c0eb00c6 0x6142aa80bb9892 0x1d3c41d40eb8e32) (w 0x54656786968293 0x270a0a9c5470955 0xed40a84179816a 0x46b5807d17be)))))) (q (q (q (q (q (w 0x10520a8c32900c6 0x16fc6d641858a8e 0x6c6000888b08ba 0x160c0c280630062) (w 0x115c0c2cd6b1212 0x70600080631116 0x59c5b288590df5 0xf7c6b5807d17be)) (q (w 0x18c19b81c1086a 0x7b20e0c1510002 0xcdc0c241ef90fe 0x102a0c2c00100c6) (w 0x1ba45ef83f91a46 0x1f400080630382 0x5440c2843507be 0xab4000865082a3))) (q (q (w 0x1ba403e8619025e 0x61600080631996 0x61423e84a70d2d 0x1ba403e861917be) (w 0x35ac47880630002 0x4665888b016a 0x345c20f418580c6 0xfb4478812f0816)) (q (w 0x115c05a818500ae 0x332c5ef81c102a2 0x18c03e80011116 0x5462a281ec825f) (w 0x1052013c5ad004d 0xb46b6802702a2 0x4fa013c0011116 0x9a09fc3ed0b26)))) (q (q (q (w 0xcdc1e683d307f6 0x18c000888b1212 0x1940124027825e 0x15b45c48516825f) (w 0x154c20a802500ca 0xfdc21b41518a8a 0x4e40a881ec830b 0x35b46d6859f004e)) (q (w 0x35ba0a8c00100c6 0xc7c00c83d90a72 0x4e40008ccb02a2 0x44458063004e) (w 0x1874238413980c6 0x35b42cf843282a3 0x4e46b580011b5a 0x21a09cc00100c6))) (q (q (w 0x70601e80e381c6 0x102c4f982ef0829 0x5c00c80091936 0x222c02f83d90d2e) (w 0x6623e89091996 0x646b780cf0309 0x222c22e80570086 0xa2400640438002)) (q (w 0x2ac47880f70a7a 0x238a02fc45d019e 0xec21785970512 0x31ec02f8d6f0032) (w 0x2424665890d097a 0x4445845d066e 0x15440ea40198086 0x10c00c803b9ad6))))) (q (q (q (q (w 0x35b200cc0011ada 0x328201dc0010076 0x23c421b83270146 0x20a021c0cf0156) (w 0x17e6b784d5007a 0x332c01d890d0086 0x222c22e83371212 0x9c09c80010032)) (q (w 0x332a01dc07d00c6 0x10a02fc90900be 0x20a0c2c0cf0616 0xf44e1821b9bba) (w 0xce41a880868443 0xf411081c10872 0xec0c28d6f00be 0x2424665807d0032))) (q (q (w 0x9c445845d066e 0x6609c800100c6 0xc42d481c70d2d 0x46b5807d17be) (w 0x13dc2e0403b80c6 0x17e2ce843d0ade 0x1052043c5470361 0x35ac018808700be)) (q (w 0x36b4205858905ba 0xec02b405f8002 0x1f4193838505ba 0xee00c88f1001e) (w 0x7a043c45b1601 0x36b46b586970a9a 0x10c0a2845d08c2 0x21c193803b008e)))) (q (q (q (w 0x33c00780630002 0x2424055801911e2 0x466580630002 0x35e4012401f80c6) (w 0x15c31083f88077 0x400c807d005a 0xad45ef810d00c6 0x18c03e840b07f2)) (q (w 0x141c01840438002 0x102c1fc80431242 0x6403e802d00ae 0x1282021c00100c6) (w 0xfe402b804307b6 0x64016800100fa 0x86c0a2404380c6 0x35bc01e807d004e))) (q (q (w 0x18c4848ccb003e 0x38a043c0430002 0x7c6b7803d004e 0x466580871212) (w 0x192404140e380c6 0xc9c25a800903e2 0x9c07184390666 0xf400c8421132a)) (q (w 0x10c484801f1ade 0x332c04380b50166 0x377a043c0630002 0xf402180870436) (w 0x466589091ade 0x7c013806300fa 0x5346ee807e8087 0x1fe4848ccb1bbe)))))))) (q (q (q (q (q (q (w 0x115c193839100bd 0x117419b845b0a02 0x140416e80570002 0x116c00c802700fe) (w 0x35bc01e833700fa 0x10c4848ccb003e 0x102a00cc00100c6 0x1a5a02fc47d130a)) (q (w 0x17c1cb8531182a 0x2424665803d07f2 0x17c02b840880bf 0x1746ee8d6b004a) (w 0x2f7c01384d50066 0x115c22d832700fa 0x35bc22e8dad066e 0x10c4848ccb003e))) (q (q (w 0x64156800100c6 0x24246b7803d0106 0x18c000801f1996 0x4031888b004e) (w 0x50a00fc7510033 0x2802013c0b30596 0x13346b7811b03ae 0x640cd8045059a)) (q (w 0x44848ccb1116 0x640138a008087 0x1765fc869680af 0xfec6d683d50bf2) (w 0x5c00f833708ba 0x242444580430012 0x332c00c840b055a 0x282c6d6405f8002)))) (q (q (q (w 0xf542fc801f00ba 0x10c004888b002e 0x640008ccb1212 0x7c20583250b32) (w 0x2d4664405d8002 0x332c44589670b32 0x3f423e861e80c7 0x222c00b83371992)) (q (w 0xd2c25a407d9212 0x102c03e80b5064e 0x15c156805f00ba 0x7c00380430012) (w 0x332c08d80271212 0x419b80191116 0x26142418bde80ff 0x42fc801f02ca))) (q (q (w 0xa441b540838032 0x1fc00d80831b5a 0x1f405a80bd064e 0x102c02f805d00c6) (w 0xcdc4848057055a 0x9c0048007003e 0x44458ccb0236 0x7a00dc0430032)) (q (w 0x9434b854f03aa 0x400c801b03b2 0x3400b85aa8037 0x33c0558027028a) (w 0x6400d8d6f022e 0xcdc4848ccb1116 0x2ba00dc0430002 0x5c193800d0466))))) (q (q (q (q (w 0x45c06780ab1602 0x11c6b783fb0a72 0xcdc021801b007a 0x44458ccb1212) (w 0x180c0aa40178032 0x5c000871b01a2 0x5dc37a401b8032 0x6c6c2873d1ab2)) (q (w 0x60008019002e 0x3ac46c88d703d9 0x5e4fe85f104f2 0x314c0d782c10341) (w 0x24cc38688d900ea 0x67a00cc9fd0e22 0x6e4fe8933022a 0x1c645aa822b0b35))) (q (q (w 0x1c3446c858d0036 0x27f455889330312 0x359c07540198032 0x24cc3888019035e) (w 0x67c38c401993fa 0x640aa874d022a 0x190200cc93313fa 0x2d54012822b0256)) (q (w 0x62438688d91ace 0x86444288ba8037 0x2364000817f0ca6 0x3ac01281ed0e1a) (w 0x27f400c86f50036 0xa040f6401f9266 0x1c3400d80eb003e 0x449989fd11b2)))) (q (q (q (w 0x78c3af4017802e 0x334545401b8ef6 0x43c332401f82aa 0x1b5400fc01f0222) (w 0x1a5c2888b3102e2 0x1cc45c840278f42 0xbfc01382cf05a2 0x1934358403d804e)) (q (w 0xf60008b63007a 0x16c0ab861102b1 0x5bc34580270656 0xf436a816b0d62) (w 0x1d346b081228087 0x2d8c0218665019a 0x1a2c0b586b10002 0xf436a832b02de))) (q (q (w 0x1d34073804e807b 0x311418083d31612 0x4ca021c025129e 0x358432d83e9019a) (w 0x1bc0f6804318a6 0x2c34543401f803e 0x199200fc01f0087 0x1f6c66089e90172)) (q (w 0xf425c8831077a 0x22c200fc01f0d16 0x1fb4221882d051e 0x10f46228c07005a) (w 0xa9412b8b90808f 0x1992027c2fd0ba6 0x2b8c44f802f0146 0x20b422187ed113a)))))) (q (q (q (q (q (w 0x7e00f843d161a 0x7b2017c3cf0ff9 0x10c0f64057954e 0x176369802480b7) (w 0x17e58684ab1059 0x1e1c031c10104c9 0x940dd86d50da6 0x1dac603887300df)) (q (w 0x17c021801f0df6 0x31140378a7080eb 0x1dac02f8075005a 0x17e021801f0df6) (w 0x1dac0dd80630da9 0x18e021801f0df6 0x945aa813d0fb5 0x18e264804300c6))) (q (q (w 0x18c3c385df06ed 0x18e02f843d007a 0x2cfc39889f91721 0x10f401e84b9076a) (w 0x17e02f87bf07f6 0x207c02f89450955 0x17e586882d00c6 0xf441883cf1981)) (q (w 0x2a2401a894280c7 0x18a037c1bb05aa 0x17c3a8406380be 0x11c037802480eb) (w 0x10c031807503da 0x190c40f4047961a 0x622023c0470086 0x350c5344063819e)))) (q (q (q (w 0x29c401c8065105e 0x11c01e8829129e 0x1a2c523882e80df 0x1bec0168d27087a) (w 0x11e02387fd003e 0xe6c01281bb01dd 0x1bc02387db188a 0x16c1e787fd021a)) (q (w 0x17c00f86fb007a 0x11e02f87510f0e 0x1ff401e86c9105d 0x128c2ac85e480b7) (w 0x1d443c3405f8bde 0x20a4417805f00df 0x174c66088b10b0e 0x10f4221882d051e))) (q (q (w 0x7c37d803d00b6 0x1ff402387ed0086 0x216c29781e680bf 0x20b414785d30b0e) (w 0x10f421f84430882 0x202c02d882f1982 0x11c3f68043007a 0x17c40f801f0df6)) (q (w 0x20b45cb86d480bf 0x23c55084430206 0x1bec3b580cb1982 0x1ff402f83e5003e) (w 0x348203ac0470fda 0xf9403a87871982 0x11c3f687fd00be 0xc5a02fc01f0df6))))) (q (q (w 0x239431a82bb094a 0x90c2f440758506 0x10fc22080750482 0x9ac51d8831036e) (w 0x202c392822d182e 0x20bc06e82eb007a 0x1bec3b580cb0f0e 0x10c02387ed003e)) (q (w 0x1dac426878680eb 0x11c3f6801f0df6 0x2a5c19e84b880fb 0x1fe24684f10402) (w 0x110c4168ab1009d 0x10c00a8a97087a 0x1dac02387ed0196 0x27c01f0df6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(2,1841990940500246534),(4,98967590600843),(6,98967590600851),(8,80274013634576),(11,118208171581585),(12,7932969248688442679441),(13,65591826610408950914990112),(14,1080984320984899696),(15,106113543643242),(17,19109802622433807865576990167013924910),(18,1425454),(19,12885770273),(20,126456320344119),(21,571994493295375012531790077977),(22,127008090284239),(23,7651278938),(24,442401),(26,1941675),(27,9150449838553838125086),(28,1040449725315358862),(29,93468220284974),(30,868385),(31,779210156911239307),(32,7651147830),(33,106113140711530),(35,118210453250154),(36,11141234734),(38,66498447197157976588845200),(39,58337459905374244045119495),(41,927820694249979936),(42,7674777888649368551563),(43,136904835711094),(45,14630600792),(46,132504104689710),(47,119859720691818),(49,1022435323181981834),(51,69823362131476081516896302),(55,7651278906),(58,7121280966102935748700),(59,118210050646062),(60,6899870500373311791134),(61,1085481321395224721),(62,7121280966102935748664),(63,1010196855342615273970715590678),(64,1121498023584948377),(69,1115163859590176713656726126375146872920686598),(70,164716273731138326809206290220923505311769),(71,517963990832963606),(74,8892168399927495811102),(78,4612167953620597694493),(79,131956093378672),(82,16108011638),(84,7449354265),(86,292766964819157017),(88,1080944732324888602),(91,14362239086),(92,14698537099),(93,93469159858222),(97,14362820694),(107,8486484145496243617872),(109,15436832878),(111,136346824269854),(114,107212988088353),(116,1117025211222253623),(118,75264524642109967228846195),(120,477900471950672218183424983184),(121,119857371283510),(122,13087629450),(124,35737886392352),(125,75264524642091273853288628),(131,14351832620417824284678),(133,106114617540776),(137,9664643105),(142,127008023109721),(143,86322065391674),(148,1116998271308251169),(150,8891875643960007786528),(151,113809185431598),(152,16643940462),(154,106113476460577),(157,95665431339039),(159,9187514494833447551090),(160,1116998270368808993),(164,1116994970223296625),(168,247613398103517349159771635746),(169,66528171925583),(175,136905372786881),(176,7718420535),(180,517972787127312463),(182,14362001441),(185,16644751470),(186,8523364152535621886146),(188,66498779098929819039178891),(189,255045873156951779398740230154),(191,132499137585207),(193,106663836270730),(195,106664641618058),(196,15234908298),(197,20106885878557183034589500497415372831),(198,869281600038428811),(199,106663970488458),(200,106664238923914),(201,106664775794826),(203,4612167953620597694495),(204,8117553798961654112403),(206,981898531509231775),(210,1121528813870129336),(211,56826155065912769400471691),(212,131956025974874),(213,15436832887),(214,10847144907794660253702),(217,8486340039655828865162),(218,1116998273187266592),(220,562999986502238225),(221,106114617417881),(222,19940712109057189505523366729491955744),(225,15436406921),(226,9150517408498885935224),(228,114907085987872),(230,309518259229280469214449319953),(232,62128581632032),(234,7718420513),(237,37783396384886303666470943),(238,126456320417847),(239,102266125508746),(241,8006603065755599036448),(245,4612231018861204144216),(246,966766),(247,16644882542),(249,869298643206905995),(250,14831779872),(252,9187577559523090161858),(254,37782879758955350617096239),(255,65894353213217240289058874),(256,1837523629521952844),(257,15570853990),(260,75264524642054433636098080),(263,74958714018891022446747679),(265,508967236334567438),(271,123616834470152191827386402),(273,9187523502581048737944),(276,4243043903368260214809),(279,14697816119),(280,131951865225244),(282,9187514494833447780466),(283,15436791918),(284,35738154827808),(285,98968060182643),(287,113811198828701),(290,2535598340524258100406781188079688),(293,75264524642107217510154355),(297,1753174),(298,539799891323696451834641571872),(302,37783322480813119646203930),(304,9187564043226314301583),(305,9664585761),(306,58337127688319637930827802),(307,299617157061888157440742449174),(308,531455546046595094),(309,531454995955236886),(312,123617129618052973334986786),(318,136349642924089),(320,6457076563563996700704),(330,7718420583),(331,927847636647747695),(333,32989308665898),(334,1121515067424546930),(335,66528373153880),(336,32438948806682),(338,16711688361),(343,1012669107979486760398422941730),(345,292766414727798813),(351,8523382168583599734931),(363,213862125977699),(364,75260244371409191861444640),(365,105561036013615),(367,7382687799),(368,85767276118047),(369,544983389036609567),(370,75264524642104469133328499),(371,1116995523670302840),(372,8117553794013985955987),(377,35738154893344),(378,571996912696964135681015406706),(379,36574175502943134731862048),(385,977397131442192583),(386,127005338443918),(388,7600932343567262760975),(394,66526627758105),(398,4464630029828477083679),(400,15435980910),(401,1049458018310078520),(403,116561924391106),(406,96218878566539),(408,95665431339067),(416,164716274015114354155855420957685876776982),(417,972895731106128019),(419,1080983771161682010),(422,107215269789729),(423,136347495817319),(425,1080983221607956624),(426,8043618153843279872031),(428,131957033476281),(429,126456387985581),(430,96218408804497),(431,8892285520462017511618),(433,562982392370028573),(436,8043492048106313932870),(442,113263389532298),(444,75264155635160452699799694),(446,4612230989720387518496),(449,113813212414094),(451,72846303995931744575963289),(454,544971293066715168),(455,8117508746471296704656),(457,132505983983810),(458,69823509831548704830636170),(460,4422102624257213091369524367876211),(462,495439944778072134),(464,9150566931048664883227),(465,571993890308614609263431770214),(472,1117010361439404064),(475,69823509831548701609443443),(476,2515318408009832199299096575049800),(479,508966136822898705),(487,1794162),(488,4353940556536221204512),(491,68727597850734),(493,113262583472192),(499,12470404365078758055954),(505,65893319875756148904091670),(509,977399330331181209),(510,69822624230189585816412306),(511,968382784086392978),(514,5030631862747870362694993734139969),(519,616564264862611905650470617239),(520,134704335847539),(522,1080969474289303585),(524,131953878491194),(525,14563377184),(529,37782990556528776617132063),(530,13825441910),(531,531473140380483606),(532,977397681265098894),(533,66196695470210570413162650),(535,9187564032779678744770),(536,1121515618656944322),(546,72544072590571531473723507),(547,544999332425162777),(549,7919771727),(551,1824012830304206920),(553,297135835857889432578000748568),(556,16107815030),(560,1040449725315375251),(561,14563532854),(563,936862535235526815),(566,517964540790104138),(567,130300517449788),(568,1837523629186318408),(569,136347428249630),(570,75264192533101615365374007),(571,995415927595483293),(572,594267438519785069531676008473),(581,1837523629790265373),(583,1121515617918664857),(589,62128312811537),(590,5030631850957116951275068013076511),(591,1040449725315539103),(593,562999986569347103),(596,562999986703556637),(597,8121114734),(598,15089702383366206349318),(599,4058639521273291726862),(600,114904803835929),(603,131956831338555),(604,5906235424),(605,83567246057496),(607,4353949547791953354774),(608,594267438150850188057552281631),(609,119860592762970),(610,222109000056931),(611,1040449725315334286),(612,1859699),(615,69823804902845401987997718),(617,105565599793213),(619,1116994969887686710),(620,98968060395688),(623,544983387358937113),(624,1824026575273435208),(626,8597223194671573024882),(627,136354006147224),(631,614080526249596687218874212378),(633,1085484072456282306),(637,972895730300936330),(638,126451756916790),(639,13282160193960348811304),(644,1121523315976626377),(646,98967791960232),(647,98967590625448),(649,7919722575),(652,74962256293718162583183475),(653,4464621020428722692128),(654,7919747137),(655,37783212007540648862769202),(656,864770300876505137),(659,274855030844705861381560459290),(660,7718420567),(661,14563565622),(662,1080966172600033338),(666,11677851755),(669,13825392687),(670,9187564032778806075537),(671,5755794011002688102429),(672,1040427732532715665),(685,4612194986214350618673),(688,535990485312413728),(689,810742502201942131),(690,508967238012370992),(691,981886983817388059),(696,116010557792371),(698,136353804157017),(700,4353954082180255375410),(702,16443531378),(703,810744151469572235),(704,1121528813870309490),(706,1099002567986659442),(709,7120961158848318750742),(710,106115355762860),(711,15436726390),(712,36225114144769767848094665902962204719),(713,136905641074802),(714,968361341596344374),(728,117572463712091412198244406),(730,1121523315305160857),(731,7121280980949899911226),(733,9187564043225576104141),(734,1035941176878686272),(736,545000433883349080),(738,545000433883217976),(739,545000433077911608),(741,7919722543),(742,1747451637243011144),(743,1121528814004347055),(746,64878769872943),(748,4058765613814977445902),(749,648580474654343200),(750,1080969474289352734),(752,14631256179),(753,1116999915810717728),(757,68726725247036),(758,563014831788744783),(759,7919747131),(760,118210050646163),(761,7919771755),(763,1121502422503907500),(765,292766965087731744),(766,8855369496720516964464),(767,14362001467),(768,106114147655734),(770,66528238821432),(771,391843407506751510),(772,9187564043223227007144),(774,11677909099),(775,4464621008333423632416),(777,508966136822898735),(779,15436005423),(781,14315123789751604543522),(782,15089887040847405711394),(785,65894058092325958830260255),(786,851283145655648413),(787,9187564043219132891191),(788,15436726383),(789,3186983),(790,14905428604010761609222),(791,1121523315976560841),(793,954878033860771985),(795,86871217618974),(797,37783396511001936975593504),(798,981898531508961418),(799,117660227362926),(803,9187518998432672481474),(805,3187027),(807,98967590600871),(809,131951194357872),(810,914281307998478367),(811,69823546711526053099217038),(814,8855301948773285412896),(815,85771705991196),(816,131951999500318),(818,9799024746),(819,563016481593057340),(821,131951596789784),(822,1116998270368292880),(824,72542633564358456723636254),(826,35667554821614120716255263),(830,1080950779437309975),(839,8523364149784896331926),(841,106115355762845),(843,105563720335393),(844,4685796232327512740683547532599351),(846,9187564043225576104130),(849,1085476923348713611),(858,74961444137018329305636886),(859,37783027522077269000945690),(862,414381198463688735),(868,68725584363552),(870,716152614832693302),(873,132504104689839),(876,95117956620319),(879,981886976972283931),(880,396364600662482975),(881,981897978933854239),(891,869290945953611806),(898,1121523865262686420),(902,102264380407866),(906,517964540790104090),(908,113259496685646),(913,282280555275775397087943393298),(922,98967590600828),(933,114904870944799),(936,1532018),(937,4612231018861204013112),(938,102262501130294),(944,68725382578205),(958,14026473504),(962,126456320417850),(965,9187564043224099496110),(971,65894353240215193989414934),(995,4612203968122623287322),(1000,126458199400534),(1010,1116998273186873401),(1011,517946946456313882),(1013,15436791927),(1024,64878770217019),(1034,3651259630811455218102576257654844),(1048,6174736416),(1051,6174670880),(1058,1040455773166624934),(1059,1117019161626460249),(1062,4243142982560129671199),(1065,131948845064246),(1066,48383880593439),(1067,48383880863775),(1069,50582903848991),(1070,120407060602934),(1074,13825335350),(1077,1121464484453204049),(1079,1116998268691046464),(1081,16108011631),(1083,136353335009399),(1085,16644751479),(1086,15436030071),(1087,16644882551),(1088,1117025214578606253),(1090,562985691509030944),(1091,1085487370924056774),(1096,136905372786883),(1097,562985691509096479),(1098,136905372827879),(1099,1121523864993988761),(1100,136352327991353),(1101,87421711769654),(1102,118208171548814),(1103,118208171557017),(1104,292764765326147615),(1105,72543592475268873796116502),(1106,4612230989720387510304),(1108,481935193209561105),(1112,1121528813870317752),(1113,1121523865061326963),(1114,8043753311868605218931),(1116,9187564043225643262066),(1117,9799024764),(1118,105562915291200),(1120,1040449725382910154),(1121,508967786962714673),(1123,117657945956491),(1124,13282155690358707970088),(1125,113808983597131),(1128,113811198828682),(1129,136353267245134),(1130,117660630048832),(1132,9799024694),(1135,14362312823),(1136,136353803870262),(1141,113811198918815),(1145,96217939001483),(1146,136903225057395),(1148,102815008759955),(1150,132505044328590),(1151,102815008776282),(1153,14430003350),(1154,8043645175991202480160),(1155,9187519000082476769395),(1156,105563720646689),(1157,932341340804694166),(1159,136352327721024),(1163,936843840786145422),(1165,126458467901530),(1166,131951999442974),(1168,113260301770782),(1170,864793938631483456),(1171,85769021038653),(1174,50583642505248),(1175,7969961829221736317074),(1176,1121528813870399654),(1177,118208171581587),(1179,8043712770123626700938),(1182,113812004266123),(1184,66528238559257),(1188,113812742332555),(1189,16175014089),(1190,8855414550312466382990),(1191,16107552879),(1192,136902151200949),(1196,36574359866792833389576223),(1198,563012083009732650),(1200,68725584248858),(1201,563016479713525789),(1202,1117012560395837527),(1204,851282596570955932),(1205,132506722099345),(1210,106115355795602),(1211,128108541427911),(1213,1116979576859156510),(1215,1116998267818156087),(1217,8523377664984039940300),(1223,1116976274834137143),(1224,8892371094903124000975),(1226,14497112150),(1227,62128313196576),(1232,7600896314770914394139),(1234,119861129699418),(1235,74960485050441682538389526),(1236,981898531509198990),(1238,1116998271307816990),(1240,1116999922856960055),(1242,103916332507302),(1244,833234654902837280),(1245,873794544776364170),(1247,113812541137055),(1248,103915594293390),(1252,68725382848541),(1253,873801143792525458),(1254,1121523313761656947),(1255,1080943079768596527),(1256,114363102257291),(1259,1040449725315760270),(1262,7932964726946336424000),(1265,74961739721824905826025586),(1268,120407194804371),(1272,873794545648869521),(1274,16712081577),(1276,1581237),(1277,16643973235),(1280,6936818043812565958802),(1281,972895727683526770),(1282,119310837670039),(1284,69521278372141447976935566),(1286,4611978784842115702810),(1290,292764215570325529),(1292,75264524642109967228846280),(1293,292766415130460189),(1294,563012083009732682),(1295,136905372786896),(1296,545000431937011734),(1297,563016479981961241),(1300,126454441304094),(1302,981890277923102751),(1303,531472589483401241),(1304,409872651033993247),(1305,1040449725517127830),(1307,114363102093451),(1308,936862535235395729),(1309,66526628208672),(1315,562999987106209809),(1317,1117019164310954048),(1318,950307354829053983),(1322,136905372786859),(1323,9187564043217320550432),(1324,102815008776246),(1326,4612095881731566354463),(1328,106114617548942),(1329,98967590600758),(1331,130304611573926),(1332,68725584298016),(1336,16107815023),(1338,8560329705974331482318),(1339,1121530463808970968),(1340,1085481873298546830),(1342,130304208887976),(1343,873794546387083410),(1344,136902151209141),(1345,16175136940),(1346,1121530461929537689),(1347,16643973226),(1348,126455582638248),(1354,4353683833214512390166),(1355,531473140380385302),(1356,4612194984014454841361),(1358,66526359715872),(1360,50583642456090),(1363,136904835711087),(1366,126457662595150),(1368,12953428125),(1369,1085466477786890286),(1370,113810125045905),(1371,15436013674),(1372,102266997956777),(1373,14026506272),(1376,16107036726),(1377,113262180819002),(1378,6936818043812565958807),(1379,16175136949),(1386,50033282474013),(1387,1080966725443477616),(1388,869298643206905910),(1391,1044962122311327951),(1392,4464503914743111925791),(1394,136905372786893),(1395,66526292607008),(1396,118761684885575),(1402,986375739837407374),(1403,96217939026059),(1405,981890277789138976),(1414,16711688345),(1415,563012083009462301),(1417,1116978473857392668),(1418,86869405491230),(1419,136354072559709),(1421,119302380855327),(1423,8560329705974532849870),(1426,127008760971335),(1428,1859771),(1433,981853444149526560),(1437,563012083009781839),(1445,127005338452137),(1447,1121523314097250473),(1449,14631010397),(1450,1040455773166624942),(1456,86871888756769),(1457,14362271850),(1458,119857371389982),(1460,1121523315976298665),(1465,136349643120727),(1466,136353804386393),(1467,986394982230515867),(1468,119855089573963),(1470,117657945587801),(1474,7121294485151041167390),(1479,563013731270271036),(1480,98967590600810),(1481,1080969473349263407),(1485,131955220422710),(1488,927827290380312637),(1489,927828388281180175),(1496,8523413690482456576143),(1497,15637995687),(1498,62871780211568413543907354),(1502,563016481592795165),(1508,8855419042361449373723),(1512,4612203982418153283610),(1513,4612203982418153299997),(1514,4612231017210325721117),(1520,72543592885122282973421600),(1522,1116961434917298230),(1523,563012083009675324),(1524,563012081130143773),(1529,8080547705428576125083),(1535,810742502202212376),(1537,927840490828922958),(1538,32989308600346),(1539,15435948079),(1542,391843957598109727),(1543,3948017612972643278879),(1547,517946396499173398),(1548,102258205646891),(1551,837765749502230666),(1553,4058549434985549742094),(1557,3947868970543292342289),(1564,7932973744041330139274),(1565,1121523315305357481),(1566,75264524637588223780389039),(1570,13825335343),(1576,87421711753363),(1582,391843957598208031),(1584,1121530463808970936),(1586,562985691509096480),(1588,1121528813870096557),(1594,1121524407836917814),(1596,136905372598441),(1600,113259899117592),(1601,4243161012903638130719),(1602,896279553872953431),(1603,1080983771161509969),(1607,136902151151773),(1609,80273610612827),(1610,563016479982411808),(1619,85771571175457),(1623,6457063067064403083292),(1624,1080977168656080974),(1625,391858252256043039),(1628,1080962878159519856),(1629,927847086824210465),(1630,716158662817759338),(1631,16175136957),(1632,14630600797),(1635,4353724365611158724633),(1637,105563720744993),(1638,1049407440238239823),(1639,132506721984685),(1640,111608819572762),(1644,15436013683),(1647,1080983771161788430),(1648,136354072551514),(1652,16644014199),(1655,136351925067834),(1661,136355548946544),(1663,981883686357368922),(1665,1117005967486820430),(1666,9150566947541339070491),(1668,136349911810141),(1669,131951865233501),(1674,15436054647),(1677,563012083009323025),(1678,563012083009314833),(1679,563012081935835168),(1684,16175128745),(1688,113810125070475),(1691,66499000698579723998519450),(1693,8043618171440365453455),(1695,15436054639),(1699,126456320352314),(1700,126454307086364),(1701,126458467835994),(1702,981863891188031569),(1704,1117024663345430617),(1705,1117010367815032890),(1706,1117012562409136157),(1707,981871590654828571),(1708,105563317993505),(1709,7084337941660231131169),(1713,873801143792410779),(1714,4612194984015260295227),(1715,932341340804628618),(1717,927847086958428193),(1718,1035933478015516705),(1723,126456723005504),(1725,126453636218991),(1727,105563586428961),(1729,14497276099),(1734,128108541108394),(1735,1121528813870399662),(1738,6862837375893064073265),(1739,1116998822943490200),(1740,4243142982560129671193),(1741,927844338112880718),(1744,9150287690829337698363),(1745,6862603176618752426010),(1746,136904701403248),(1748,1080949679992610849),(1749,1085481871889260710),(1756,136353267253359),(1757,13825441903),(1759,13892968607),(1760,8523382168583667310797),(1765,13893132430),(1766,4612203982416341590047),(1769,614084151772451754113384202270),(1771,66497856833785376934101137),(1773,8043708259925788049435),(1776,1117024661869035577),(1779,119860592615502),(1780,119305400967200),(1782,8080606254972510920768),(1783,1080990367291924544),(1784,1080977173152145472),(1785,1080966170586767418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577883 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c15d82b70c39 0x6dc03f804f095a 0x1d403e826d04d6 0x8b441783630daa) (w 0xf440587250f0e 0x11c3f680cb0086 0x177c00f86fb0ed6 0x7e02f83cf00be)) (q (w 0x10e1fa80d3086d 0x1c1433280b900ad 0xf3c2d4892f07d6 0x2ac454140478ed6) (w 0x29e2027ca71154e 0x21cc0cc83a9074a 0x13c197802d08ee 0x11c1fa843503da))) (q (q (w 0x1efc37d83630daa 0x1e1c116882f0b52 0x20b42ef876b079e 0x7c5be86b108a2) (w 0x49c4794047887a 0x2df402380430cca 0x82a023c01f087a 0x1b52027ca5504c2)) (q (w 0x177c01e87610d26 0x16c023c047105e 0x15a453e8a8880af 0x17842e78581053a) (w 0x16e41689f50da6 0x2df4358845108b2 0x11c02b843d003e 0x17c01680a480bf)))) (q (q (q (w 0x10f45be845100b6 0x11c00f86b100ae 0xd8446087da80af 0x128c35e83b50776) (w 0xa040bf86fb1052 0x1d443c3882f1982 0x15c2d48ab716c6 0x1dac01e80470ffa)) (q (w 0xed46e08cc0808f 0x191c21e88310972 0x15e01e87bf005a 0x9402b8ab70c2d) (w 0x2d8c0f64057808e 0x12c450f405b80ae 0xf402d894f180e 0x15c3f68047004a))) (q (q (w 0x14ec02bc01f0d62 0x1dac1178047004a 0x16a40bf806e80b7 0x330441b405f8ed6) (w 0xf402f88290776 0x16e02d80570fb6 0x17e0f98111034d 0x15c622805b03d9)) (q (w 0x22a02bc047004a 0x9a454e88310026 0x4e228827b01c2 0x113c32c88c903d9) (w 0xd141bf8407037e 0x2a7441889410b8e 0x202c228827b01c2 0x2a1c0238025007a))))) (q (q (q (q (w 0x7c3588057105a 0x32f40aa405b8ed6 0x3043f686fb1266 0x1b5402d80bf018a) (w 0x16e00f86b10ed6 0x1ac402b83151059 0x20ba00fc03d003e 0x7e02d801f0922)) (q (w 0xf41e8812d1051 0x16e2d4801f0f42 0x22c2037c1d30049 0x2d3c01240759372) (w 0x23c1f9876280fb 0x21e15885fa8107 0x7fc37381370119 0x22e3ab870b0f02))) (q (q (w 0x19642ae84dd09fd 0xf84240844f0772 0xcf421388310d92 0x1d8c3728a2f10aa) (w 0x23613d827f0eca 0x1b02057c29f0681 0x5a43f040b397a6 0x1c0a05ec803105a)) (q (w 0x7b2062c92107ae 0x21940f640cd9242 0x386133842681bb 0x9a2071c08f0efd) (w 0x1b2438140e78346 0x3be105802481d7 0x2212011c2ed0045 0x32c07040fd843e)))) (q (q (q (w 0x1e5c07086b4821f 0x110c2a1882c8223 0x173455041159aa2 0x11041f2810d102e) (w 0x48e2ff89650886 0x49e08a867d1145 0x1daa095c34f1049 0x5a43b141338a96)) (q (w 0x2cc3b141378ed6 0x4e668d86768167 0x4f63b685450ed1 0x7b20a1c1e90a19) (w 0x7fc3c641458832 0x5ae13b818a82cb 0x5be41a8543105d 0x1d7c3608be90ed9))) (q (q (w 0x61616f80c282e3 0x205a0c5c4430dc1 0xb7c0b6419f853e 0x69e07486de8343) (w 0x6be3c784831b45 0x33a415a84830c75 0x6bc0d8c90f0ee2 0x4a40f680e9034e)) (q (w 0x33840f64129829e 0x1f1c41d41298252 0x69e08687a70ee2 0x6d20d7c4d305e5) (w 0x53c34b81290a9a 0x2012094c1290a9a 0x47406141bf914a 0x1d7c45287e2823b)))))) (q (q (q (q (q (w 0x7063ca877b0fc2 0xd841da8c850755 0x71e1f28a310972 0x376c62284ef0049) (w 0x74e094814f0ef6 0x3041e583fb0d3d 0xb419a84cf1322 0x79e3ab878d0ef2)) (q (w 0x32c3c68d5301c1 0x1d5c3f281e70186 0x4c40e985f50eea 0x10f442a40e18992) (w 0xb44c881e7876a 0x20b4116852683d3 0x7c61f2810d0ee2 0x30c0f88443038d))) (q (q (w 0x4c40e980e103d2 0x74e6a986c881c3 0x1daa0f4c1831089 0x7020c5c82d0316) (w 0x74c3c741c18252 0x7c66f4878e83a7 0x28cc0678c930d79 0xdbc1b08a3107be)) (q (w 0xb44c188c109ce 0x7c4016843d0e96 0x1dca0f8c1c1005a 0x5ae40d857502d6) (w 0xd8435e8b1712c2 0x20ea0f9c10d0756 0x1adc211416b82d6 0x1b220ffc10d162e)))) (q (q (q (w 0xad40ff88a511c2 0x7cc194818b02d6 0x1ea464a87a68317 0x7c40e980c30316) (w 0x5aa0c5c0e10382 0xb8c3d3416b8946 0x30c0c583b502d6 0x28ca070c0e103e2)) (q (w 0x2d5451883df00c6 0x230402a84e706c2 0xcd4016814f1306 0x15ac2c4846e80ab) (w 0xc8c56f4063856a 0x6fc3b1416b805a 0x3843bf87991006 0x62e0a78d6a81c3))) (q (q (w 0xf4c032891700f5 0x332c013813b037f 0x4484818b10f6 0x9e0a7812901c2) (w 0x27ec3bd844b0f11 0x20cc2a385ee81c3 0x3784260412993f6 0x54c09dc0270eda)) (q (w 0x3e2094c0270252 0x1f1c3f140f9844a 0x38408681290ebe 0xd1c0f640e1804e) (w 0x38601389fb01c2 0x4a621e802d1aa5 0x54e21e849b0d21 0x110c0e0c02d0185))))) (q (q (q (q (w 0x7c61e881d3887a 0x17bc0f9c7e507a1 0x38405b802d087a 0x7ca105c13b13f6) (w 0xb5c09141f38252 0x30c1f28c830af6 0x48e3b8822d13f6 0x27ec09d81a703e5)) (q (w 0x2b9c06141a781c2 0x19b429583c9005a 0x4741e8421b84ee 0x3e433b851b023b) (w 0x3da07cc9fb0436 0x2fc31986c1016a 0xf940478bb515aa 0x14ac01c80c311c2))) (q (q (w 0x434136827704fa 0x2fc25f408f9b96 0x2d601684c70a56 0x2d4061844307a1) (w 0x69c07c8065011e 0x82c2a4802503e6 0x23e4fd80e10276 0x1d8c28d82770239)) (q (w 0x9c04788030ffe 0x23e0b389fb01c2 0x17bc05ac5430f41 0x21bc3d1877501c3) (w 0x7b2047c027011e 0x3de0138a7119f6 0x3e61dd81bd0ac9 0x4761dd8b1710b5)))) (q (q (q (w 0xabc238413b91a6 0x16e422682f705e6 0x216c42a847f0902 0x168c3b287070bea) (w 0x234c67783bb0276 0x9c07b845919c2 0xe5400380d481ef 0xe603284c70072)) (q (w 0x33ec0a985a30bb5 0x79c02a413b887a 0x21dc0a7813b0072 0x33bc670887b005a) (w 0x80202ac0f7004e 0x23841e8413b8c3a 0x154013814482a7 0x2bc05f8404834f))) (q (q (w 0x1db4419802d087a 0x30c6a8849c815f 0x23c0138de1015e 0x20b2047c05501ee) (w 0x2b042f740af9002 0x10f41e881bd84ee 0x146c0a941e7805a 0x2bc0f380c3037a)) (q (w 0x15407b8027011e 0x6a428e408f834e 0x1560138055011e 0x1dd43d1890f01c1) (w 0x303202ac02700aa 0x59c02a408f8346 0x16842f987a0815f 0x5b405787a70f46))))))) (q (q (q (q (q (q (w 0x9e01380550002 0x147202ac54701f1 0x21c02a40af8a8e 0x21e269838c80ab) (w 0x4c2070c8530ebd 0x224c6dd40f794e2 0x36e4561886504ee 0xf6c0f640f98262)) (q (w 0x5aa07cc0f910de 0x1674016852b04ee 0x69e0f5878e82a7 0xafc05f80cf134d) (w 0x1f2c05c88450306 0x14dc09d40cf8ee2 0x4ee41b85eb0702 0x78410e807b0d21))) (q (q (w 0x1fc09d883080f7 0x1cbc40b807b0c3a 0x20ec15a80cb105a 0x8e43b8826f04e6) (w 0x32c60b883b056a 0x1dc429a80cf0186 0x17d4264878d105a 0x1ee01380f90262)) (q (w 0x4a43f287530f1d 0x1ec07c81310bea 0x6f6426876a819f 0x9dc3b981c900c5) (w 0x1ec06781530186 0x1dca031c4c901f2 0x18c221837d021e 0x1ec06781530186)))) (q (q (q (w 0x3e409885f50992 0x20b42a1883280c7 0x150c00e865280f7 0x1ec13b81bd003b) (w 0x2b0428c84190186 0x2e4264813100c6 0x12aa031c02701f2 0x59c031407b8a86)) (q (w 0xafc4ee889880c7 0x21bc3d380b902d6 0xae4138848a819f 0x215419e87e71476) (w 0x110c080884d0dc2 0x20c423e8146821f 0x2ac08c8443055a 0x1c3c3cd810f0d8a))) (q (q (w 0x1624116851e8157 0x11ec1948a4c821f 0xc941b6849506be 0x1e9c0558898828f) (w 0x1ea40878c5d0eb2 0x4c445e80cf0186 0x2e42648759045a 0x1e9c3ba802701f2)) (q (w 0xcc2055c0630f42 0x2ac6658909037e 0x1e843ba80f9029e 0x1e8a055c06310de) (w 0x1e9c3d080ab00f6 0x9e01383cf00c6 0x18e6f082770291 0x1da203dc4fd0ed5))))) (q (q (q (q (w 0x32c51040ab8266 0x3e645280aa819f 0x28da087cdef03d9 0x9c0f7413389e6) (w 0x54c0138d4682a7 0x9c69f8152837b 0x9c07c812a8393 0x3e60de81c902a6)) (q (w 0x120c25188cb0d79 0x1dd46bb85ee837b 0x3e601380f91496 0x70c042416782ce) (w 0xf4c0128065041a 0x37bc2de85531212 0x3e40b3879f02a6 0x287c013c14f004e))) (q (q (w 0x16042be8a74810b 0x1784042850314ee 0x2141da8b1b004e 0x3e62b181ec810b) (w 0x20c20a9c1610a55 0x5843ab41678b9a 0x7266f9877a8387 0x7b20f0c9a5015d)) (q (w 0x4341dd883504ba 0x1f8c086825c83cf 0x321c0e481e703da 0x2ba41ce41e79736) (w 0x215421e8b7906aa 0x237c05741eb8946 0x20d43f184a303d6 0x114a0f5c1e70946)))) (q (q (q (w 0x215c15a80ad0ac2 0x14cc41b848d0912 0x9c2d980af0ffa 0x10843bf87ff0fee) (w 0x20143ff81e10ec6 0x2140f381eb0fa6 0x2b601a856a810b 0x7b2057c78503d9)) (q (w 0x65c68a41e19236 0x2bc2f78ab7155a 0x10da042c08503c2 0x2b940fc84310822) (w 0x14ac03a8772832f 0x70c013816100eb 0x360c22e80d48387 0x36a0f0c00f1206))) (q (q (w 0x1520e1c0850386 0x5e41ba41e7844a 0x10dc23d82e901aa 0x5e623b832707d6) (w 0x5e41928ccd1165 0x14243b582e110ba 0x2e6c0f386770992 0x1c1c29587730eda)) (q (w 0x2142d9875f0eae 0x9c0f084db0386 0x1cca0bcc161029e 0x5f40c0872512ba) (w 0x36c0bc863e82fb 0xf3c0424179810a 0x216a0c0c179010b 0x303c64341c396a6)))))) (q (q (q (q (q (w 0x14345588b530386 0x53c5f04047808e 0x2e442c88cb88387 0x16466f81c31562) (w 0x5fc14e8047004a 0x1b2464340479876 0x12e44cb886b0972 0x11c21e817f09b6)) (q (w 0x20c46588244808f 0x128c24183c1078a 0x1f4c3ea87e30fba 0x11e0bf85b3008e) (w 0x120c2c081c9106d 0x7b202cc78f0efe 0x11e0c28059008e 0x168c469811d19f5))) (q (q (w 0x11e0f6804701d2 0x1661da8a1f1735 0x33a208ec14f01e6 0x7c607817f8906) (w 0x1d5c3af8763023a 0x11c3ab85ef008e 0x1b0208ec161008f 0x16442d84850c02)) (q (w 0x1d8c29584d71876 0x5d2023c047023a 0x47621b843907d6 0x5d60b083cf008d) (w 0x2cec63a41c389ae 0x1dac382877309ee 0x1d7408e832509b6 0x124442d41c98ebe)))) (q (q (q (w 0xba41c4814a83cf 0x63446c80930332 0x1b0442e8ad908ee 0x13243b9850903ce) (w 0x30ec02c875d029e 0x14ac02381c90a56 0xf3c31f81750386 0x6240f44047808e)) (q (w 0x5d66e5837880b3 0x6261478ad905f9 0x636295802d0c7d 0x20c20ccc04702c2) (w 0x5fe016843d02fe 0x5cc1e787630bde 0x70e3ab8199008e 0xf3a0e4c5931509))) (q (q (w 0x108c3b941e78332 0x79c3b180c30eae 0x16c41e2816683d3 0x16ec2f7876d10aa) (w 0xf3c323843d0ec6 0x16cc0f48421005a 0x1d743b287570386 0x59e0cc804709b6)) (q (w 0x5cc0f6817f19c1 0x59a0b9c04703ce 0x13842624167830a 0x1ffc40283c5143a) (w 0x22402c417f8fee 0x206c41a83c50e46 0x5fc364847f1462 0x23041b0803300ae))))) (q (q (q (q (w 0x136c25c8831076a 0x10f421081e70332 0xe0c2dd837b005a 0x53c0b981e10c8e) (w 0xce0238167066a 0xcc3bf86c90f1d 0x79c0b3802d087a 0x2f943b94033808e)) (q (w 0xed42b684f70b82 0xcc2fa8ac10972 0x18b2023c8e10ee2 0xcf400a837f089e) (w 0x2a5c25c883107c6 0xbea044c427033e 0x68c00f8535136a 0x17d462e826d0cea))) (q (q (w 0x11c11680c30066 0x59e0d18674808f 0x1702023c047079d 0x68c27b826b0ae6) (w 0x2b9c1da8dab0ada 0x17d422180cb084e 0x14d420c875702e7 0xf3c06180330f0e)) (q (w 0x162023c0470f1a 0x5fe05c82bf1206 0x9ac11681a70f19 0x68c27b817f017e) (w 0x17d4264884515be 0x11c0168463087a 0x36e2023c3cf0066 0x2194622802502e6)))) (q (q (q (w 0x5ce023803314e2 0x2a5433a81b70111 0x30a044c22d0196 0x14b43bd417382e6) (w 0x4761fd811c82ff 0x1f8c5de82970d95 0x1d7c3f080c10d4e 0xcc6228024830b)) (q (w 0x26820cfc0470333 0xac2c586a70376 0xcc1e78185033e 0x11c3f0875f029e) (w 0x1c6401080048057 0x10dc1bd83f508e2 0x2fc06380c9023a 0x1638b87ad0faa))) (q (q (w 0x67c0dd89a10b15 0x340c2268449000a 0x1d7c3f0802b087a 0x53c02383cf02e6) (w 0x862a6801e800b 0x11c01080050ef5 0xc7441940058066 0x110c09140218ffe)) (q (w 0x150c2a4808912ca 0x17d40618ac10042 0x230403283528043 0x1462015c02d13ae) (w 0xcc26d80210992 0x860198419000a 0x6a40b781150d91 0x11e01980050186)))))))) (q (q (q (q (q (q (q (w 0x2534044c0b10bf9 0x7c01c810d0a86 0xb419a894f0352 0x14019814f008e) (w 0x8601984190042 0x1d5c47081c70ec5 0x9ec04140478186 0x43422181bb0d56)) (q (w 0x32c2c58d050ace 0x2c629a801e8107 0xcc00280470106 0x4a407140838186) (w 0x30c02380cb0106 0x1df44c84047800a 0x11a2041c02d087a 0x240c20684f3070e))) (q (q (w 0x31e016894b1466 0x11c01080050105 0x4560588032808f 0x1408ec3b10ec5) (w 0xca41da88868247 0x8400286e110aa 0x7fc0dd8da082e7 0x25942218b730aea)) (q (w 0x48c08a801f02e6 0x22a08ac0c3000a 0x14d40dd869f011a 0x4a40b280cb0f0e) (w 0x4543c6877f0eae 0xcc2fa814f0186 0x840418047000a 0x288c3534021800a)))) (q (q (q (w 0x1b2c15e86b6808f 0x153424180470376 0x2b0c00f8dbb021a 0x311401284c31b72) (w 0x1600280330042 0x14019801d00ad 0x17840198a710172 0x13240278d8e803b)) (q (w 0x13e448869c8043 0x66400280210039 0x69466785f68107 0x1400e85030106) (w 0x20e4a78032803b 0x15c2a180890379 0x10641e781a9021a 0x74002808302de))) (q (q (w 0x20e0198a710066 0x3ca02bc53500ad 0x22541da8a67011e 0x69450f83cf04da) (w 0x53c02780c300ae 0x14041801d0066 0x36ec25184c280af 0x15c50f83cf076a)) (q (w 0xcc002801d0106 0x7600081a0800b 0x15e00280338062 0xcc041c5350079) (w 0x32bc4e04033800a 0x25a45b0815d0a9a 0xc0417f8693007a 0x140a780570066))))) (q (q (q (q (w 0xce4398320800b 0x15e002887301b5 0x1b22044c005096d 0x3cc1e283c1048a) (w 0x53c3b984830a66 0x1d8c3b68765003e 0x21f43b485a500ae 0xf9a02bc0050112)) (q (w 0x2262bd85770806 0x14439802900ad 0x15c000823680af 0x2ffa02bc00510e6) (w 0xa3c14682870db2 0x14190408b8602 0x23e0028028811b 0x4c1368c3d0255))) (q (q (w 0x143908807152a 0x4241168cd90182 0x4046a481bb0d5e 0x7c046854b000a) (w 0x1466c826500ae 0x4e0028cd900f6 0x15ac2b680351b19 0x152c1e780d7076a)) (q (w 0x7c002814f011e 0x15a2009c01300ae 0x27d454485cf006a 0x4c05581ed10fe) (w 0x18a2009c057000a 0x4040468d49037e 0x1466c8265000a 0x2ac14a8768811b)))) (q (q (q (w 0x236002808d0183 0x35e1e9806514f1 0x1406b8629011d 0x30f429e85f681e7) (w 0x35c43f87eb046a 0x18a4079875d03da 0x14009808d01ae 0x14d4047401380ae)) (q (w 0x1406d86de811b 0x542047c08d0a6a 0x100415b83c3078e 0x30145348211042a) (w 0x19dc6158a471542 0x1c1c3b28025039e 0x33441d740db8906 0x3ce0288ba307a6))) (q (q (w 0x1764048836702f5 0x79415b82a112c2 0x3cc6118aa1180a 0x1d8c3b9848301b6) (w 0x1d9404781ed0356 0x14d40e7808d0ed2 0x53c00f8013004a 0x2a22009c057000a)) (q (w 0xbfc4fc8ab90286 0x7b202bc0050602 0x143f580570106 0x2ba009c0130002) (w 0x1600280131a8e 0xa2009c13d03d9 0x298460f40578c52 0x93c2bf408d80ca)))))) (q (q (q (q (q (w 0x19404682ff1572 0x162032c0250602 0x10344a4843b01a6 0xb419a8b5505ea) (w 0x1407586f280b3 0x162046c02d087a 0xc941e7808d0746 0x16a40618647005a)) (q (w 0x77423985ad0b5e 0x2344058408d800a 0x1aec4b180c2811f 0x9b45c2870102d6) (w 0xc0417f84c90042 0x28a448e8d29079e 0x14381808d03da 0x2340f680b9011e))) (q (q (w 0x246221892c8043 0x1aec24286b70e05 0x2ae41568b851aae 0x7c29a830105fe) (w 0x1bcc373808d03da 0x42a057c0050042 0x2c60368a61060a 0x23cc51b8b531575)) (q (w 0x7c04785351a62 0x2bc010808d03da 0x14ac2d381c08043 0x7b40d583cf011b) (w 0x1437280b9011e 0x14fc36040af8042 0xcd40ce805881b7 0x146df86e480b3)))) (q (q (q (w 0x19dc44d8ab481d7 0x3ac01280db1a3a 0x1d5c3b6876b0ee6 0x36e3b180050dca) (w 0x143728a0311b1 0x4ca075c7631bd2 0x1a44ba8157027e 0x21fc3b980eb000e)) (q (w 0x1b94060807b0fd6 0x8405780db000a 0x234306801e80d3 0x1437280690162) (w 0x333c531408d8042 0x7b443d878b0a06 0x164694876b0a6a 0x36c03480b1011a))) (q (q (w 0x1401086e5015e 0x1c642aa8ab28043 0x1660c781910326 0x1f4c3f08de70121) (w 0x2361fa834280d3 0x2462d4802108b1 0x332057c5a90b1d 0x130a058c5a9000a)) (q (w 0x1646dd8bd513d2 0x1a4c1968d970d96 0x153429a8db90b1a 0x57c05881611586) (w 0x24400f8021015e 0x24600280de80b3 0x1641e740af94e2 0x1bf45b281d08163))))) (q (q (q (q (w 0x3c206dc0050dde 0x3ae147889f01a2 0x1c6468e803f0d01 0x280c0128c03161a) (w 0x6c140829d054a 0x30c3bd87dd0fc6 0xa94075401b8b5e 0x4654c8010807f)) (q (w 0x4401282810b6d 0x323c152805f1176 0x16bc06189330032 0x1ffc0dc868c8023) (w 0x6401f8011106a 0x742008c5af0186 0x27436b401996a6 0x643c488350ffe))) (q (q (w 0x36c22c801b0022 0x16401080b1015e 0x248404a4011803e 0x34ec44e4019800a) (w 0x278c501401b913e 0x6c27280a30142 0xbfc65f889f01a2 0x130c02386930602)) (q (w 0x153429a8db91b76 0x6600c80910c52 0x30c0f6854d00d1 0x7c00284730032) (w 0x640af80568033 0x16401080110162 0x6668f87628023 0x6e66c815f13f5)))) (q (q (q (w 0x298c0c4805f0321 0x30c4e68c8f1266 0x7b466c85a713f6 0x219400286e502e2) (w 0xfe00887730042 0x219401f801b03d9 0x6200dc0210022 0x1d7c3b68773079e)) (q (w 0x4401080dc807f 0x1b942ca8052808f 0x2743604057800a 0x1d5c43d805700b3) (w 0x1d8c241801f0ebe 0x14c2ca805880af 0x120c02b815f0fd6 0x1dcc02383cf0ec6))) (q (q (w 0x1d7c00f801b007e 0x8400886e50eae 0x78c4ca4011800a 0x23c0f6401b8b5e) (w 0x1bb43bc801b0016 0x7a010c011000a 0x6c01087ad0a26 0x1400886ed0ef2)) (q (w 0x10f401688468037 0x77451481ec8043 0x845ba403f800a 0x11e0fb80728043) (w 0x92029c2070049 0x184012405783b2 0x17e102802480b3 0x92030c06b0049))))))) (q (q (q (q (q (q (w 0x24f4012406980da 0x1b60fb894e80d7 0x92039c9c10049 0x2744012408f87fa) (w 0x25649b80248123 0x2d52050c9bb0049 0x26fc01240af83ee 0x34653f80248163)) (q (w 0x9206dc90b0049 0x2fcc01240dd88ce 0x3c60fb8d8e81d7 0x92079cd630049) (w 0x3634012410196d2 0x42e19680248213 0x9208ac6250049 0x2d2c01241239512))) (q (q (w 0x4f653080248267 0x9203cc0790049 0xa0401241439bda 0x5464758024829f) (w 0x920aec9f10049 0xb9c012415f95ee 0x5ae0e2802482cb 0x920b9c9cb0049)) (q (w 0x1a64012417b8d1e 0x6262a08024830b 0x920ccc35b0049 0x356c012419d9ace) (w 0x68637b8024833f 0x920d2c49f0049 0x1a8c01241a7860a 0x6ce0d980248357)))) (q (q (q (w 0x20a0dbc23f0049 0x35c012408383ee 0x6e61ae802481af 0x9201cc0390049) (w 0x36fc012402b8056 0x960df80248377 0x5b207ac00b01e9 0x19409a416d8002)) (q (w 0x6ec2d7858e80cb 0x172c00d816d007e 0x6c0b685af003e 0x27e409e864e807f) (w 0x4d60c480590372 0xb7c00280651241 0x44a002c01b02da 0x5b42d78005026a))) (q (q (w 0x72002c03f0036 0x1600d80050106 0x143ae80310021 0x460d18606800b) (w 0x43a00dc9ad18c9 0x28201fc00503ba 0x5746538c51033e 0x1b72032c1770976)) (q (w 0xd32050c2771436 0x19603280f50176 0x366205dcc511afd 0x156c44240f584ea) (w 0x120c16c86c8821f 0x4d60db86c48227 0x3192011c0231109 0x50c374413d84ea))))) (q (q (q (q (w 0x57c62888ba8287 0x200c1d087148313 0x6f61f28cb28373 0x6fe2eb843d06d1) (w 0xaa0e0c6130ef5 0x19c2015c647061e 0xa2430441c3800a 0x224424788b10b6a)) (q (w 0x117419288b2838b 0x1b720e2c503038a 0x5fc0c041c78566 0x2320bfc0050eea) (w 0x16a4052408d88ba 0x2474663866a839f 0x16a4222817500d2 0x5d62648a710c5e))) (q (q (w 0x76620c8ad50461 0x1640cf80bb1ab1 0x2d605a87a280b3 0x3f411c807f1185) (w 0x16a40be85431016 0x2ee15a82f304de 0x27e05c809f0ca5 0x19f452e81a90176)) (q (w 0x2474013817504a6 0x8b40b78a71039e 0x140b080b50832 0x8c4248810e8177) (w 0x3f653882b5036e 0x6dc0d483e503b1 0x5d412980fd013e 0x5bc05d8c6500c6)))) (q (q (q (w 0x1405a85a914e2 0x73c0b08419045a 0x36a40db84148177 0x2d4538803d0a86) (w 0x2ec0b0800501fb 0x5d603681ec8177 0x19e205dc5a90176 0x365450a417d877e)) (q (w 0x1154214869f025e 0x5fc016833508ba 0x33bc3c480050eea 0x5143c285af04a6) (w 0xcd41c1802a833f 0xf3c3bf402b80d2 0x5f20eccbe7039f 0x1dec0ec84d3002e))) (q (q (w 0x2ec0cf86e70056 0x1e3c29980050eea 0x94c67787870f12 0xae0a287850b5e) (w 0x143ba81dd0ba9 0x10f4364877e82fb 0x16bc129802d079e 0x2ec0be817f0baa)) (q (w 0x1dd43c4802b0f1e 0xbd4057417d800a 0x5fe323802d064a 0x16bc3c282530382) (w 0x1e340be86e70baa 0x2ec3c7860f0a66 0x143ba87870ef2 0x122015c02b0f12)))))) (q (q (q (q (q (w 0x512073c0bf01ce 0xae015816d0b5e 0x37e002802701bd 0x29c40c0414590e6) (w 0x1174016417d800a 0x7607e801c833f 0x1e9c0a181d315f5 0x70600280270287)) (q (w 0x9c23981f10291 0x1b240d44149800a 0x20cc06f81d3079e 0x7040318149106a) (w 0x1401384730176 0x29c406f4063828a 0x11cc0ba406380c6 0x18c0a2c005004e))) (q (q (w 0x164073815880c7 0x3f40f64059800a 0x18c002802708e6 0x23540f64063828a) (w 0x10f448240018002 0x1e62073c02d079e 0x39c6f883cf14d2 0x1ea401f81ed11aa)) (q (w 0x400280bb016a 0x292000c005016a 0x5bc0f6403f83ba 0x2d609e86b0814b) (w 0xac0008c650149 0x4bc0e4865681cf 0x3f4290888481fb 0x29c400280e704da)))) (q (q (q (w 0x2940f685430f7e 0xac0318001007e 0x330408740e78176 0x2d207ec543056a) (w 0x7b42a180fd01ce 0x2d60158001014a 0x1ada073c09f14e1 0x39c0d48bc90906)) (q (w 0x401580a5056a 0x39e05a882903da 0x1ada07ec4790d65 0xad436b8d0b020a) (w 0x1bf404f81a9036e 0x29c405a882901ce 0x401580a503da 0x230432a8684813f))) (q (q (w 0x12e41da83c91a9a 0xb41e78039087a 0x2ec0028181066a 0x94c2fa803f0002) (w 0xac04f814f0b5e 0xf3c01c81c2814b 0x94c01f80bb066a 0xac04f814f0b5e)) (q (w 0x7441e78b648073 0x2ec05280390dde 0xe604f802b029e 0x1bf40c0819f01f9) (w 0x16bc1298039106a 0xfc04f85f5029e 0x4031802b000a 0xe403680288073))))) (q (q (q (q (w 0x27e0ba8038807f 0x5fc35c8a150e05 0x1f8a052c7cf033e 0x2ec39980a500aa) (w 0x136c03185b30056 0xe40008219007e 0x221404f85af04a6 0xe4000802b0432)) (q (w 0x1acc23c86fc80ab 0x18c05d819f02fe 0x18e41a87c30002 0x1b5c04e83cf0ffd) (w 0x1f740be86fd002e 0xb6c2d7825300c6 0x20d441481fd139e 0x2ec002803f00aa))) (q (q (w 0xe403680010056 0x140ba801c8003 0x6000816d0b5e 0x28e200ec0690091) (w 0xae4b583d312ee 0x1a405c8af50339 0xfe0c2817a8073 0xe436d8d550371)) (q (w 0x319469f4055836e 0x18e6a380051aee 0x8e603880b0045 0x27611685250535) (w 0x22403f813b152d 0x6b400180151b9a 0x186c30e862b0c96 0x5610e88848007)))) (q (q (q (w 0xe116825f0005 0x9ac06481071419 0x27400a861b0006 0x152c39088070d12) (w 0x8b415a8c070046 0x122001c27304de 0xed406e856d1766 0x6dc6a48491106e)) (q (w 0x18c0018a2900d2 0x35dc6a3800101ae 0x301c0ee8d3f000a 0x1aba001c0290c52) (w 0x98c3dd8d6d02ba 0x20c6bb854b02ee 0x14001803d0052 0x31e405681228007))) (q (q (w 0x26c40ae8140802b 0x8e02c8277131e 0x1401381bb1451 0x1660148629180e) (w 0x48a031c003079d 0x43460281cb13ea 0x34fc15a80631a96 0x1640028d771a8e)) (q (w 0x18e0008029180e 0x6cc09f84f30121 0xad414d82271412 0x146bb8d471a7e) (w 0x5444d481cb0162 0x301c1e7862900d2 0xc02c80010052 0xe01480631452))))))))) (q (q (q (q (q (q (q (q (w 0x407480050045 0xa636481ce8047 0x37c001862703d9 0x19202cc1610002) (w 0x2ef409a406382be 0x1ea43d386e90a9e 0x1643ba87a107b6 0x1d4a032c005004e)) (q (w 0x1e3c3c687e50252 0x1642fa80031586 0x6dc050407f800a 0x2266dd883b0e06) (w 0x26b413b803f1b71 0x9c02c800318ca 0x36e201fc4c9000a 0x26b413b898f00aa))) (q (q (w 0x22401f825318ca 0x194002802700b2 0x25fc1be403f80fe 0xfc2a7882f105a) (w 0x164002806500fe 0x98c0ae86a0807f 0x1563c986e90152 0x242466580251241)) (q (w 0x20c02a80230106 0x164000803f0047 0xf6a012c005004e 0x9c02c80030286) (w 0xa43c7403f800a 0x1640018ac30252 0x6240434025804a 0x68c00e4029800a)))) (q (q (q (w 0x94c01486b909be 0x36ec41d8703034a 0x1401380590006 0x9c00d401d807e) (w 0xfc012801d000a 0xa64528db88037 0xad409d4055834a 0x205c3978d091392)) (q (w 0x9bc139897f1626 0x94c0db8c6504ee 0xfc012801d00aa 0x6c002800300b2) (w 0xfc012801d0052 0x153c0da401b80b2 0x8c00280590036 0x1401380590002))) (q (q (w 0x8b400889308037 0x94c37480cb0992 0xed450f4011809e 0xf3c3cc401d8946) (w 0x1ea43748011003a 0x400d80050eea 0xfc469b40118006 0x51c217856d003b)) (q (w 0x11ac05c811f0e1a 0x140c276804f04a6 0x3694264862f0496 0xc00085570036) (w 0x11b429184748047 0x1dfc21e848307ca 0x1b9c065802301c6 0x94c02c87870f1e))))) (q (q (q (q (w 0xc00d8503009e 0x59c49840238002 0x7427940258992 0x1bcc05c86370232) (w 0x8c01287030412 0x13c12980590bea 0x92c28184ed0022 0x287c2ab8da50c5e)) (q (w 0x4001801b0992 0x8e2488a56803b 0xc000878f0d86 0x71c38140258036) (w 0x9b424788b08053 0x36941b182f30d2a 0x8c35d403f8aae 0x8b401480f5007e))) (q (q (w 0xf2c00e84d3004a 0x13c1298005143e 0x4400180010036 0xa4c0ca804c803b) (w 0xc000838f01f6 0x9b40d780050036 0x104c22f841718c2 0xf2c27988b90b26)) (q (w 0x35c008801d143e 0x155c00d8da5000a 0x532008c0030002 0x22cc6348045083a) (w 0x11740e28a7705ca 0x23c01d401d8a06 0x7414482e50cbe 0x320444b845d011a)))) (q (q (q (w 0x1324114893101da 0x6c28185571b4a 0xf6c49080010006 0xf3c02c8ac3000a) (w 0x295c261847d0922 0x446dd83db0412 0x1640018001000a 0xe9421540118036)) (q (w 0x2ddc50f822308ca 0x178449884ed0072 0x155c6d280050992 0xc0d38503009e) (w 0x400d806911fa 0x2542758048803b 0x562011c0690006 0x91c2c28023118e))) (q (q (w 0x117c2068c610526 0x287c27988b90b26 0x1a40d3801d079e 0x155c6d28005009e) (w 0x76001801b0002 0x3b45bb818502a9 0x130c1e784c91262 0x746dd83db0412)) (q (w 0x369402c80050022 0x4001801b0aae 0x35c00e89088023 0x760088001000a) (w 0xf6c6b580631975 0x4401e854d003a 0xba008c059000a 0x1e8441782090992)))))) (q (q (q (q (q (w 0x442a7808301e2 0x400d8059000a 0x336400980018006 0x1dac6b287728007) (w 0x1db4008c3cf0ec6 0x400287590eae 0x2da001c0030027 0xc295802d1582)) (q (w 0x44c3b940038002 0x4002865c8037 0xe0018012803b 0x1b7a009c0010181) (w 0x4c3b981cd079e 0x1d6400180d70cee 0x2ac3b58757000a 0x6ac0ef40238002))) (q (q (w 0x44c3b140259102 0x1d643ab87730053 0x26a401a8025000a 0x4c1e7815100d2) (w 0xc00080230dca 0x2b540db86c08047 0xdf2012c76307ca 0x9401c87731132)) (q (w 0x1dc4295802d0186 0x1d5c03a80270dca 0x400280030eb2 0x82402040258046) (w 0x1b22017c773004f 0x43b8877303a6 0xf3c3b187730412 0x143ac8023004a)))) (q (q (q (w 0x401880030002 0x1da42a981ee8047 0x1d52012c0230002 0x63401240398002) (w 0x96011854f0002 0x1d8a01fc5cb0045 0xfc020c3cf0362 0x143ab876b004a)) (q (w 0x9600080310002 0x301201fc54f0641 0x1dcc1e782b50dbe 0x1d5c0028759007e) (w 0x43b580231832 0x11626480f0807f 0x1d64011803f005e 0x940008031000a))) (q (q (w 0xbe00086e50006 0x221410b802b0ced 0x1dcc05c80288057 0x14ac0218028807f) (w 0xf3c21e8b328053 0xfc46c80291406 0x11401340298ee6 0x1d5c3b980290056)) (q (w 0x8c00080050eb2 0xc40128003005e 0x38404240038002 0x5e2011c7590dca) (w 0x143ac86e501c2 0x8a012c0030002 0x940018001000a 0x400287588047))))) (q (q (q (q (w 0x7400b8170804b 0x8c00180010ee6 0xc00080e10c7e 0x40088756803b) (w 0x43b68025003a 0xc2008c0010062 0x43ab401d8002 0x8c03a80248047)) (q (w 0x12aa008c0110002 0xc000877110ca 0x962aa81308047 0x8c00e80110025) (w 0x2192009c3cf0023 0x10401c80010006 0x4400080050eae 0x1d6400d80010062))) (q (q (w 0x1d8c0188757000a 0xa64000c0010026 0x162ef80008007 0x2008c1630115) (w 0xb1400040138466 0x7616580008037 0x2011c1250001 0xaa400040278236)) (q (w 0xae09080008053 0x2017c1170001 0x1d4400040318556 0xfe15380008073) (w 0x2020c06f0001 0xb1c000404380ae 0x1361518000808b 0x2027c1d70001)))) (q (q (q (w 0x23e40004055859a 0x166001811e80af 0x2031c8ff0001 0x2494000406580d6) (w 0x1be52c800080d7 0x203ac3ff0001 0x2804000407f958a 0x21e2f88000810b)) (q (w 0x2044cb290001 0x366c000408b81d6 0x23e0798000811b 0x2048c1150001) (w 0x1e4000409595ae 0x17602e800080f3 0x204ec9510001 0x5ac000409f82ca))) (q (q (w 0x2960b980008143 0x2054c1990001 0x19c000407780ee 0x4400181a08003) (w 0x162401c40039212 0xce01980388023 0x86358854b0041 0x15ac05283ef09e5)) (q (w 0x19e61c8035086e 0x19c05481091505 0x1f4421e84510042 0x35dc13b86050b8a) (w 0x4ac69f805d0b12 0xcc0f6887f00ca 0xe443f807b10fe 0x120c55d80148043))))))) (q (q (q (q (q (q (w 0xe41908d4b1a7e 0x5600280330042 0x35c00a805d1211 0xc8401c40158066) (w 0x6ec00ac0150c52 0x18c2f687188043 0x163a019c02b0046 0x5403b87eb0042)) (q (w 0x1e642f687a8802b 0x1dca010c7a10f2a 0x1d8c3b5875f0bda 0x27ec09381ec80c7) (w 0x14264851904a6 0x19e07b8039002a 0x114327407b8072 0x6f4560401b8036))) (q (q (w 0x19f430340a98352 0x1ea055c1ed1582 0x17c4d440ad80ba 0x26a205ac335108a) (w 0x2ec205cc04909d2 0x2a0c2b580b900be 0x132400280350082 0x7b205dc01500f6)) (q (w 0x4dc3af40c19b72 0x1ea433387988187 0x1d8a06ec38d0193 0x32406e877303b6) (w 0x3764fd84248193 0xed40988a690985 0x1401a80dd0ad6 0x200a01ac0bb00f6)))) (q (q (q (w 0x20ec41687e10bda 0x1e640b487948177 0x144c5d040dd8f42 0x28b206fc255124e) (w 0x35c0c5800502d2 0x17401e890900f2 0x1ec01a803d82da 0x2fc44c84ce806b)) (q (w 0x6c1e580c707f6 0xb442289910a56 0x132409980a1066a 0xab40644079802a) (w 0x27ec03c80370182 0x12a201bc05d055a 0x1ea4362879900d6 0x1dca03cc38d000a))) (q (q (w 0x1e600280790166 0x25ec35d8487171d 0x2ce37486f30e06 0x2cc03c80a10179) (w 0x17401b82530122 0x4cc0188005055a 0xde01a801500f6 0x540328187018d)) (q (w 0x1c41c98dd680f3 0x1c04b80ef086e 0x8ec2b884d900fe 0x1e82003c0150266) (w 0x2fc54a40718c46 0x1d613b81ab00ea 0x1d7c3b188a90ced 0xec03880750ed6))))) (q (q (q (q (w 0x200c10787e080e3 0xec4fd8071105a 0xec06287008077 0x1c0cd80130326) (w 0x1403c804d044e 0x1ec01b8035015a 0x18c06f80ba800f 0x27ec03c80070042)) (q (w 0x1ec01b80ad000a 0x1d6403580ce800f 0xec570811c8077 0x14c0d1825313f6) (w 0x374c381403b8142 0xee12982270076 0x1c0c35d82c30165 0x2564061404d8dd2))) (q (q (w 0x1bcc4bd857880d7 0xec05e80dd00d6 0x2b4002800704a6 0xd44fd8037044e) (w 0x1e01c807b007a 0x7b40b78bd10351 0xde0148006806b 0x32c088871512c9)) (q (w 0x94c4fd8b53023a 0x23c230805d009a 0x22c00a80ff01a2 0xee003803700ce) (w 0x17401082770259 0x28c04d8437087a 0x2b84066403d81a2 0xf4129805d0042)))) (q (q (q (w 0x3bc0d1809f00c6 0x27ec01b800700a6 0x86002803b00ce 0x174665802f01a1) (w 0xdc003802100ce 0x6fc12940078072 0x3641cc82228043 0xca4010808104a2)) (q (w 0x4c02180b90c7a 0x404287803f1502 0x1c00280b50082 0x7b2010c4c9002a) (w 0x169c33085a70152 0x8402f84f50652 0x132400280b504a6 0x26412d4021802a))) (q (q (w 0x4c21c843b0b92 0x40428784ed016e 0x1c01f80410992 0x10b40534037802a) (w 0x17442eb8259163e 0x143c009803709d2 0x5400384c90202 0x22d405b40378082)) (q (w 0x29c400284ed0b92 0x40428785970042 0x1c02080150992 0x13a450285d68077) (w 0xdc049825b0076 0x404287803f0026 0x1c02080150992 0x14a201bc02114e2)))))) (q (q (q (q (q (w 0xd6421c403b94e2 0xc0c459403d89da 0x29c1f7803d09d2 0xd6427d403d920e) (w 0x13a4207404d89da 0xec129803d009a 0x10c01b808104a2 0xfc54080050026)) (q (w 0x5426481010a1e 0xde01080070082 0xf62d486e31629 0x16a43b682130ebd) (w 0x124194805108b2 0x84538803709ea 0x8600a84c9014a 0xd201bc03b04a5))) (q (q (w 0x116201dc5a70206 0xa4010403f807a 0xedc22280d48043 0x1cc03081908053) (w 0x1cd440a8cfe8087 0x2440218cb91722 0x840998085055a 0x8c2021c015000a)) (q (w 0x1940c9403b8076 0x15c451940438086 0x3402a803100fe 0x2aa024c33500fa) (w 0x1dca026c0530346 0x1463b6876b0272 0xc411385a70099 0x12412981330122)))) (q (q (q (w 0x10c0108015000e 0x1765a9841a8093 0x6a202fc015005a 0x6c2ee81ed0076) (w 0x89c026401b8b4e 0x169c029801b0062 0x84099805f04a6 0x6e0028049002a)) (q (w 0x93c12b805d0ba5 0x6c0098031003a 0x1401080070086 0x21402a80f88027) (w 0x12c0fa814a8037 0x1c21b8431087a 0x15c404b80b700aa 0x3402a803100fe))) (q (q (w 0x5453881330036 0x7b2006c0130042 0x3401f401b807a 0x174a006c013000a) (w 0xc4126824702a6 0x345388007003a 0x4c01f80130042 0x16a42f9400d800a)) (q (w 0x9c04a88d90cca 0xa2009c00d005e 0xd4118401d88c2 0x94c2d381ed0b4e) (w 0x13240028013003a 0x4e00680ff002a 0xc241b28b25095d 0x2340c186370cca))))) (q (q (q (q (w 0x54017802700b2 0x4c2648a710036 0x3ba006c00d000a 0x11640038003025e) (w 0x84006816d0b4e 0x26c06840038072 0x98450c819700fe 0x287c63480ef11ea)) (q (w 0x132452a89f50c12 0x2b1c006c0150072 0x5400380030a06 0x36c039807e8007) (w 0x8c0c8400780d2 0xda009c0030056 0x104009800700ee 0xc03b80010336))) (q (q (w 0x320200dc039002a 0x36ec2c4844700ae 0x1c12984ab10ca 0x104077809f0336) (w 0x340c880770002 0x40cd810b0026 0x6c0018077002a 0x336430b80018072)) (q (w 0x22840fd82688007 0x16a429d8000800f 0x16a40ba8000801b 0x1e844bf80068027) (w 0x3c42d481ed0a9e 0x2bc12980cb0026 0x4001800d0992 0x362e5801e800f)))) (q (q (q (w 0x1e00380010b52 0x1c37d854f02c1 0x1400c40078002 0x4e3af87730eda) (w 0x132400980f10049 0x1c00180010ebe 0x169c2e5876a8027 0x14ac009802d04a6)) (q (w 0xe0008003000e 0xc000808303a9 0x1db4587876a8007 0x16a43ac86c10ee6) (w 0xc129801703da 0x58446c40078a52 0x4023815b01a6 0x16a402840138006))) (q (q (w 0x1c0008b9303da 0x2003c00100da 0x1324190801581e2 0x311400bc131000e) (w 0x2bc60340198002 0x6400b80010992 0x20b4221805a8033 0x301c3b5801512fe)) (q (w 0x1c00c82530992 0x1e00080170a9e 0x564e6809d0a1d 0x5e0ab81610d99) (w 0x21200ac04f0029 0x2200cc19b008a 0x273400a8019013a 0x311400b80130262)))))))) (q (q (q (q (w 0xc8400380030002 0xc0438001188a 0x260008c45016e 0x16a439a8033003d) (w 0x1bc0c781930322 0x240158023000e 0x2bc19040038006 0x400f854f0992)) (q (w 0x2001c003000e 0xc12985a7001a 0xc64000c039000e 0x1e18680008007) (w 0x2004c00b0001 0xc3c000400b801e 0x3e18d8000801b 0xe2009c5290071))) (q (q (w 0x169c01c40158b4a 0x26546f487ce802f 0x400287b502da 0x1efc2a680058026) (w 0x7b2009c0010f5a 0x2bc3dd8553002a 0x22400080130f62 0x42a787be8033)) (q (w 0x5e00c801703da 0x5c00080b10025 0x1c1d980128033 0x1c1d5401b801a) (w 0x4ba003c00d0026 0x3600d8013002e 0x170200bc3b5000d 0x13dc3e587cf0022)))) (q (q (w 0xb456f8891087a 0x4c1ee81ed1af6 0x2404480070002 0xc007800d0016) (w 0x140c4fd80388023 0x4400a82030f76 0x34000800707ba 0x178a008c003001e)) (q (w 0x1ec40028d7b1122 0x5c1ee80e50022 0x3400580090002 0x1c00780030032) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h48 h67 h80 h88 h91 h95 h112 h117 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577883 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4130,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1154 u151 151),(R u34 Z2119 34),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨(R Z402 u88 88),Z1418,(R u48 Z2331 48),Z3906⟩,⟨Z621,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z2671,Z3979⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z2946,Z4057⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,Z1199,Z2170,Z3417⟩,⟨(R u65 Z449 65),(R (R Z1473 u61 61) u157 157),(R u63 (R u48 Z2390 48) 63),Z3925⟩,⟨Z656,(R u98 Z1736 98),Z2710,Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1983 u167 167),(R u63 Z3024 63),(R Z4074 u117 117)⟩⟩,⟨⟨Z277,(R u18 Z1299 18),(R u48 Z2228 48),Z3639⟩,⟨Z518,Z1515,Z2499,(R Z3944 u91 91)⟩,⟨Z717,(R u34 Z1810 34),(R (R Z2804 u117 117) u126 126),Z4022⟩,⟨(R u82 Z998 82),(R u48 Z2025 48),(R Z3092 u188 188),Z4095⟩⟩,⟨⟨Z334,Z1350,Z2269,Z3848⟩,⟨(R Z590 u140 140),(R u63 Z1568 63),(R Z2615 u179 179),Z3962⟩,⟨Z783,Z1852,(R Z2880 u184 184),(R Z4039 u91 91)⟩,⟨Z1076,Z2065,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1178 u88 88) u119 119),(R u34 Z2135 34),(R u63 Z3268 63)⟩,⟨Z406,Z1436,(R u48 Z2341 48),Z3912⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2681,(R Z3984 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),Z2966,Z4061⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4158 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,(R Z2195 u171 171),Z3496⟩,⟨(R Z484 u2 2),(R u125 Z1493 125),(R u63 Z2398 63),Z3929⟩,⟨Z660,Z1746,(R (R Z2721 u61 61) u181 181),Z4010⟩,⟨Z935,Z1997,(R u63 Z3031 63),(R Z4078 u126 126)⟩⟩,⟨⟨Z289,(R u82 Z1319 82),(R u48 Z2235 48),Z3665⟩,⟨Z529,Z1529,(R Z2539 u117 117),Z3948⟩,⟨(R Z721 u80 80),(R u34 Z1815 34),(R u63 Z2815 63),Z4027⟩,⟨(R u82 Z1012 82),(R u48 Z2031 48),Z3111,Z4099⟩⟩,⟨⟨Z341,(R Z1366 u155 155),(R Z2275 u112 112),Z3866⟩,⟨Z601,(R u63 Z1573 63),Z2630,Z3966⟩,⟨Z788,Z1874,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4044 u91 91)⟩,⟨(R u82 Z1107 82),Z2088,(R (R Z3200 u61 61) u190 190),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4146,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1185,(R u98 Z2151 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u1 Z426 1),Z1440,(R u48 Z2345 48),Z3916⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),Z2692,Z3988⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z2990,Z4065⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1260,Z2205,Z3553⟩,⟨Z491,Z1502,(R u48 Z2440 48),(R Z3935 u117 117)⟩,⟨Z668,Z1778,Z2753,Z4014⟩,⟨(R (R Z964 u67 67) u91 91),(R (R Z2009 u111 111) u119 119),Z3042,Z4082⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R u48 Z2242 48),Z3756⟩,⟨Z545,Z1540,(R u34 (R u18 Z2561 18) 34),Z3954⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1829 98),(R u63 Z2823 63),Z4031⟩,⟨Z1046,Z2044,(R (R Z3119 u123 123) u128 128),Z4103⟩⟩,⟨⟨(R Z348 u67 67),Z1398,(R (R Z2300 u61 61) u173 173),Z3897⟩,⟨Z611,(R Z1628 u160 160),(R Z2643 u119 119),Z3970⟩,⟨(R u48 Z793 48),Z1887,Z2912,(R Z4048 u91 91)⟩,⟨(R u82 Z1120 82),Z2097,(R u63 Z3235 63),Z4121⟩⟩⟩,⟨⟨⟨⟨Z185,Z4150,Z185,Z185⟩,Z1191,(R u98 Z2160 98),Z3318⟩,⟨(R u65 Z441 65),Z1447,(R (R Z2378 u112 112) u126 126),Z3921⟩,⟨Z651,(R u98 Z1730 98),Z2699,Z3994⟩,⟨(R u82 Z909 82),Z1958,(R Z3016 u126 126),Z4069⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4166 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1283 u91 91),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z504,Z1508,(R (R u48 Z2459 48) u176 176),(R Z3939 u126 126)⟩,⟨Z703,(R Z1795 u67 67),Z2773,Z4018⟩,⟨(R u18 Z981 18),(R u48 Z2016 48),Z3081,Z4091⟩⟩,⟨⟨Z320,(R u82 Z1334 82),Z2257,Z3799⟩,⟨(R (R Z563 u67 67) u91 91),(R u63 Z1560 63),(R u98 (R u82 Z2587 82) 98),Z3958⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2862,(R Z4035 u91 91)⟩,⟨Z1063,(R Z2058 u112 112),(R Z3123 u128 128),Z4108⟩⟩,⟨⟨Z383,Z1403,(R u125 Z2322 125),Z3902⟩,⟨Z615,(R (R (R Z1653 u80 80) u88 88) u95 95),Z2652,Z3975⟩,⟨(R u48 Z797 48),(R Z1904 u117 117),(R (R Z2935 u61 61) u185 185),Z4052⟩,⟨Z1133,Z2111,(R u63 Z3243 63),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1155 u151 151),(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨(R (R Z403 u80 80) u88 88),Z1420,(R u48 Z2332 48),Z3907⟩,⟨Z622,Z1659,Z2678,(R Z3980 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R u125 Z2955 125),Z4058⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1200,Z2173,Z3488⟩,⟨(R u65 Z450 65),(R u125 Z1480 125),(R u63 (R u48 Z2392 48) 63),Z3926⟩,⟨Z657,(R u98 Z1737 98),Z2712,Z4006⟩,⟨Z917,(R Z1984 u167 167),(R u63 Z3025 63),Z4075⟩⟩,⟨⟨Z281,(R u18 Z1303 18),(R u48 Z2229 48),Z3641⟩,⟨Z519,Z1516,Z2511,Z3945⟩,⟨(R Z718 u80 80),(R u34 Z1811 34),(R u63 Z2808 63),Z4023⟩,⟨(R u82 Z999 82),(R u48 Z2026 48),(R Z3093 u188 188),Z4096⟩⟩,⟨⟨Z335,Z1356,(R Z2270 u112 112),Z3850⟩,⟨Z593,(R u63 Z1569 63),(R Z2620 u179 179),Z3963⟩,⟨(R u48 Z784 48),Z1860,(R Z2883 u184 184),(R Z4040 u91 91)⟩,⟨(R u18 Z1077 18),Z2067,Z3196,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4143 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2137 34),(R u63 Z3269 63)⟩,⟨(R u1 Z411 1),Z1437,(R u48 Z2342 48),(R Z3913 u117 117)⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2682,Z3985⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),Z2977,Z4062⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4159 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1247,(R Z2196 u171 171),Z3498⟩,⟨Z486,(R Z1494 u95 95),(R u63 Z2399 63),Z3930⟩,⟨Z663,Z1763,(R (R Z2722 u61 61) u181 181),Z4011⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),(R u63 Z3035 63),Z4079⟩⟩,⟨⟨Z293,(R u82 Z1322 82),(R u48 Z2236 48),Z3697⟩,⟨Z531,Z1532,(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨Z722,(R u98 Z1826 98),(R u63 Z2817 63),Z4028⟩,⟨Z1023,Z2040,Z3113,Z4100⟩⟩,⟨⟨Z342,(R Z1367 u155 155),Z2276,Z3868⟩,⟨Z605,Z1606,Z2636,Z3967⟩,⟨(R u48 Z790 48),Z1877,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u82 Z1108 82),Z2091,(R (R Z3201 u61 61) u190 190),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R u98 Z2154 98),(R u63 Z3273 63)⟩,⟨(R u65 Z434 65),(R Z1441 u91 91),Z2362,(R Z3917 u126 126)⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),Z2693,Z3989⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),Z2994,Z4066⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,Z2211,Z3582⟩,⟨Z497,Z1503,(R u48 Z2448 48),Z3936⟩,⟨Z669,Z1780,Z2755,(R Z4015 u126 126)⟩,⟨(R (R Z967 u67 67) u91 91),(R (R Z2010 u111 111) u119 119),Z3071,Z4083⟩⟩,⟨⟨Z308,(R u82 Z1329 82),Z2247,Z3765⟩,⟨Z551,(R Z1548 u126 126),(R u98 (R u82 Z2577 82) 98),Z3955⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1836 98),(R u63 Z2824 63),Z4032⟩,⟨Z1051,Z2047,(R (R Z3120 u123 123) u128 128),Z4104⟩⟩,⟨⟨(R Z349 u67 67),Z1399,(R (R Z2302 u61 61) u173 173),Z3899⟩,⟨(R Z612 u80 80),(R Z1629 u160 160),(R (R Z2645 u119 119) u123 123),Z3971⟩,⟨Z794,Z1893,Z2922,(R (R Z4049 u91 91) u126 126)⟩,⟨(R u82 Z1121 82),Z2102,(R u63 Z3236 63),Z4122⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4151 u126 126),Z186,Z186⟩,Z1192,(R u98 Z2161 98),Z3327⟩,⟨(R u65 Z443 65),(R (R Z1469 u61 61) u157 157),(R (R Z2379 u112 112) u126 126),Z3922⟩,⟨Z652,(R u98 Z1731 98),Z2701,Z3996⟩,⟨(R u82 Z910 82),Z1961,(R Z3017 u126 126),Z4071⟩⟩,⟨⟨⟨Z244,(R Z4167 u126 126),Z244,Z244⟩,(R Z1285 u91 91),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R Z509 u66 66),Z1509,(R (R u48 Z2460 48) u176 176),Z3940⟩,⟨Z705,(R Z1796 u67 67),Z2776,Z4019⟩,⟨(R u18 Z983 18),(R u48 Z2019 48),Z3085,Z4092⟩⟩,⟨⟨Z328,Z1337,Z2258,Z3800⟩,⟨(R (R Z564 u67 67) u91 91),(R u63 Z1562 63),Z2594,Z3959⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),Z2863,(R Z4036 u91 91)⟩,⟨(R Z1071 u117 117),(R Z2059 u112 112),(R u127 (R u125 Z3162 125) 127),(R Z4109 u117 117)⟩⟩,⟨⟨Z386,Z1404,(R Z2324 u111 111),Z3903⟩,⟨(R Z616 u80 80),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2653,(R Z3976 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R (R Z2938 u61 61) u185 185),Z4053⟩,⟨Z1136,Z2112,(R u63 Z3244 63),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4132 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,(R u34 Z2131 34),(R u63 Z3266 63)⟩,⟨(R (R Z404 u80 80) u88 88),Z1432,(R u48 Z2333 48),Z3908⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2679,Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R Z2962 u123 123),Z4059⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1202,(R Z2191 u171 171),Z3489⟩,⟨(R u65 Z452 65),Z1481,(R u63 Z2394 63),Z3927⟩,⟨Z658,(R u98 Z1739 98),Z2713,(R Z4007 u117 117)⟩,⟨Z924,Z1985,(R u63 Z3029 63),Z4076⟩⟩,⟨⟨Z287,(R u18 Z1306 18),(R u48 Z2230 48),Z3644⟩,⟨Z522,Z1527,Z2512,Z3946⟩,⟨(R Z719 u80 80),(R u34 Z1812 34),(R u63 Z2811 63),Z4024⟩,⟨(R u82 Z1000 82),(R u48 Z2028 48),(R Z3094 u188 188),Z4097⟩⟩,⟨⟨Z336,(R Z1363 u155 155),(R Z2271 u112 112),Z3852⟩,⟨Z594,(R u63 Z1571 63),Z2623,(R Z3964 u91 91)⟩,⟨(R u48 Z786 48),Z1866,(R Z2884 u184 184),(R Z4042 u91 91)⟩,⟨(R u18 Z1087 18),Z2076,(R (R Z3198 u61 61) u190 190),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2145 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u1 Z414 1),Z1438,(R u48 Z2343 48),Z3914⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),Z2690,Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z2978,Z4063⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4160 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1248,Z2198,Z3505⟩,⟨Z488,Z1500,(R u63 Z2401 63),Z3933⟩,⟨Z664,Z1770,(R (R Z2724 u61 61) u181 181),Z4012⟩,⟨Z940,(R Z2006 u111 111),(R u63 Z3036 63),Z4080⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u48 Z2240 48),Z3703⟩,⟨Z539,Z1534,(R u34 (R u18 Z2557 18) 34),Z3950⟩,⟨(R Z723 u80 80),(R u98 Z1827 98),(R u63 Z2820 63),(R Z4029 u117 117)⟩,⟨Z1032,Z2041,Z3117,(R Z4101 u126 126)⟩⟩,⟨⟨Z346,Z1394,(R (R Z2297 u61 61) u173 173),Z3895⟩,⟨Z606,Z1617,(R (R Z2641 u119 119) u123 123),Z3968⟩,⟨Z791,Z1880,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z4046 u91 91)⟩,⟨(R u82 Z1109 82),Z2093,(R u63 Z3233 63),(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,(R u98 Z2157 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z437 65),(R Z1442 u91 91),Z2364,Z3918⟩,⟨Z648,(R u34 Z1714 34),Z2696,Z3992⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z2995,Z4067⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4164 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3585⟩,⟨Z498,Z1504,(R (R u48 Z2456 48) u176 176),Z3937⟩,⟨Z670,Z1789,Z2761,(R Z4016 u126 126)⟩,⟨(R (R Z969 u67 67) u91 91),Z2011,Z3074,Z4084⟩⟩,⟨⟨Z309,(R u82 Z1331 82),Z2252,Z3773⟩,⟨(R (R Z559 u67 67) u91 91),(R Z1551 u126 126),(R u98 (R u82 Z2583 82) 98),(R Z3956 u117 117)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1837 98),(R u63 Z2826 63),(R Z4033 u126 126)⟩,⟨Z1052,Z2053,(R Z3121 u123 123),Z4106⟩⟩,⟨⟨Z353,Z1400,(R u125 Z2308 125),Z3900⟩,⟨(R Z613 u80 80),(R Z1630 u160 160),(R (R Z2646 u119 119) u123 123),Z3973⟩,⟨(R u48 Z795 48),(R Z1901 u117 117),(R (R Z2933 u61 61) u185 185),Z4050⟩,⟨(R Z1126 u88 88),Z2103,(R u63 Z3241 63),(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4152 u126 126),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1196,(R u98 Z2163 98),Z3328⟩,⟨(R u65 Z446 65),(R (R Z1470 u61 61) u157 157),(R u63 (R u48 Z2385 48) 63),(R Z3923 u91 91)⟩,⟨Z653,(R u98 Z1732 98),Z2703,Z3998⟩,⟨(R u82 Z912 82),(R Z1979 u167 167),(R u63 Z3019 63),Z4072⟩⟩,⟨⟨Z275,(R u18 Z1290 18),Z2223,Z3635⟩,⟨(R Z510 u66 66),Z1510,(R (R u48 Z2461 48) u176 176),Z3942⟩,⟨Z714,(R u34 Z1800 34),Z2795,Z4020⟩,⟨(R u18 Z985 18),(R u48 Z2020 48),Z3087,(R Z4093 u117 117)⟩⟩,⟨⟨Z329,Z1345,Z2259,Z3816⟩,⟨Z565,(R u63 Z1563 63),Z2600,(R Z3960 u126 126)⟩,⟨(R u48 Z781 48),(R u98 Z1841 98),Z2865,(R Z4037 u91 91)⟩,⟨(R Z1072 u117 117),(R Z2063 u112 112),(R u127 (R u125 Z3163 125) 127),Z4110⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z1413,Z2329,Z3904⟩,⟨(R Z617 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2664,Z3977⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R u125 Z2943 125),Z4054⟩,⟨(R Z1151 u151 151),Z2114,(R u63 Z3245 63),(R Z4128 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2134 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R (R Z405 u80 80) u88 88),Z1433,Z2339,Z3911⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2680,(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z2965,(R Z4060 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4157 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,(R Z2193 u171 171),Z3491⟩,⟨Z455,(R u125 Z1482 125),(R u63 Z2396 63),Z3928⟩,⟨Z659,(R u98 (R Z1745 u66 66) 98),Z2716,(R Z4008 u117 117)⟩,⟨Z934,Z1991,(R u63 Z3030 63),Z4077⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2233,Z3661⟩,⟨Z524,Z1528,(R Z2537 u117 117),Z3947⟩,⟨(R Z720 u80 80),(R u34 Z1813 34),(R u63 Z2814 63),Z4026⟩,⟨(R u82 Z1011 82),(R u48 Z2029 48),(R Z3096 u188 188),Z4098⟩⟩,⟨⟨Z340,(R Z1364 u155 155),(R Z2274 u112 112),Z3854⟩,⟨Z599,(R u63 Z1572 63),Z2624,Z3965⟩,⟨(R u48 Z787 48),Z1872,(R (R Z2906 u119 119) u128 128),(R Z4043 u91 91)⟩,⟨(R u18 Z1094 18),Z2086,(R (R Z3199 u61 61) u190 190),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3271 63)⟩,⟨(R u1 Z424 1),Z1439,(R u48 Z2344 48),Z3915⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),Z2691,Z3987⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z2989,(R Z4064 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4161 u117 117) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1259,Z2200,Z3521⟩,⟨Z489,Z1501,(R u63 Z2402 63),Z3934⟩,⟨Z667,Z1777,(R (R Z2726 u61 61) u181 181),Z4013⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u63 Z3037 63),Z4081⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R u48 Z2241 48),Z3726⟩,⟨Z542,Z1538,(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨Z724,(R u98 Z1828 98),(R u63 Z2821 63),Z4030⟩,⟨Z1038,Z2043,(R (R Z3118 u123 123) u128 128),(R Z4102 u126 126)⟩⟩,⟨⟨(R Z347 u67 67),Z1395,(R (R Z2299 u61 61) u173 173),Z3896⟩,⟨Z607,Z1620,(R (R Z2642 u119 119) u123 123),Z3969⟩,⟨(R u48 Z792 48),Z1882,(R (R Z2911 u88 88) u128 128),(R Z4047 u91 91)⟩,⟨(R u82 Z1119 82),Z2094,(R u63 Z3234 63),Z4120⟩⟩⟩,⟨⟨⟨⟨Z184,Z4149,Z184,Z184⟩,Z1190,(R u98 Z2158 98),Z3317⟩,⟨(R u65 Z440 65),(R Z1444 u91 91),(R (R Z2376 u112 112) u126 126),Z3919⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2697,Z3993⟩,⟨(R u82 Z907 82),Z1955,Z3007,Z4068⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1282 u91 91),(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨Z501,Z1507,(R (R u48 Z2458 48) u176 176),Z3938⟩,⟨Z671,(R Z1794 u67 67),Z2762,(R Z4017 u91 91)⟩,⟨(R u18 Z972 18),(R u48 Z2013 48),Z3075,Z4090⟩⟩,⟨⟨Z310,(R u82 Z1332 82),Z2253,Z3794⟩,⟨(R (R Z562 u67 67) u91 91),(R u63 Z1557 63),(R u98 (R u82 Z2586 82) 98),Z3957⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2859,(R Z4034 u91 91)⟩,⟨Z1057,Z2056,(R (R Z3122 u123 123) u128 128),Z4107⟩⟩,⟨⟨Z380,Z1401,(R u125 Z2319 125),(R Z3901 u91 91)⟩,⟨(R Z614 u80 80),(R Z1631 u160 160),Z2647,Z3974⟩,⟨(R u48 Z796 48),(R Z1903 u117 117),(R (R Z2934 u61 61) u185 185),Z4051⟩,⟨Z1129,Z2106,(R u63 Z3242 63),Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4153 u117 117),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1197,Z2166,Z3412⟩,⟨(R u65 Z447 65),(R (R Z1471 u61 61) u157 157),(R u63 (R u48 Z2388 48) 63),Z3924⟩,⟨Z654,(R u98 Z1735 98),Z2704,Z4004⟩,⟨(R u82 Z914 82),(R Z1982 u167 167),(R u63 Z3023 63),Z4073⟩⟩,⟨⟨Z276,(R u18 Z1297 18),(R u48 Z2224 48),Z3637⟩,⟨Z512,Z1513,Z2488,Z3943⟩,⟨Z716,(R u34 Z1802 34),(R (R Z2801 u117 117) u126 126),Z4021⟩,⟨(R u18 Z986 18),Z2021,Z3091,(R Z4094 u117 117)⟩⟩,⟨⟨Z330,Z1349,Z2265,Z3823⟩,⟨(R Z588 u140 140),(R u63 Z1566 63),Z2606,Z3961⟩,⟨Z782,Z1850,Z2869,(R Z4038 u91 91)⟩,⟨(R Z1074 u117 117),Z2064,(R u127 (R u125 Z3166 125) 127),Z4111⟩⟩,⟨⟨(R Z401 u80 80),Z1414,(R u48 Z2330 48),Z3905⟩,⟨Z618,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z2670,Z3978⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R u125 Z2944 125),Z4055⟩,⟨(R Z1153 u151 151),Z2115,(R u63 Z3246 63),Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
