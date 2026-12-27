import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2546734 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1876080) (lf 155659) (lf 155659)) (lf 3825541159) (lf 62127843385361) (lf 3506479)) (node (lf 3154370575) (lf 102816619602099) (lf 136904298930389) (lf 3211625)) (node (lf 118208171532423) (lf 864792845495992488) (lf 15906660555) (lf 16912449560)) (node (lf 18144022437905) (lf 581699) (lf 136905641107641) (lf 1876014))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 10994520700901422022666) (lf 14430134419) (lf 3408193)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 2072789) (lf 3424633)) (node (lf 32437673631771) (lf 103366643826842) (lf 62129722695761) (lf 138548935098396)) (node (lf 88521357631633) (lf 6912925767) (lf 1711436585663037500) (lf 136351656640566))) (node (node (lf 1812062219) (lf 15906218155) (lf 1745045) (lf 3440975)) (node (lf 12013723795) (lf 1396146674501730326) (lf 193520556703776) (lf 9663963152)) (node (lf 12550660251) (lf 106115557187741) (lf 63228563054643) (lf 138549069316126)) (node (lf 352291) (lf 15638143177) (lf 3514795) (lf 12885729344))) (node (node (lf 86321394720907) (lf 62125695688749) (lf 48934106603545) (lf 3408225)) (node (lf 47830433718291) (lf 66524279136281) (lf 2007269) (lf 10603446296)) (node (lf 1288047087694594062) (lf 9298023808193998979228) (lf 136905641320661) (lf 1335398)) (node (lf 1876141) (lf 15906513101) (lf 3178789) (lf 15369683030)))) (node (node (node (node (lf 1335431) (lf 16644874360) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 114912656949392) (lf 3326259)) (node (lf 86871083442314) (lf 102816619585683) (lf 1117012018962530504) (lf 3285391)) (node (lf 963857191810515078) (lf 4094124083) (lf 1859755) (lf 100066027552796)) (node (lf 53328528793617) (lf 696397) (lf 136905573990584) (lf 16643981358))) (node (node (lf 11208417415) (lf 12550758539) (lf 1744981) (lf 3522881)) (node (lf 1812111379) (lf 12416622771) (lf 2072733) (lf 3539321)) (node (lf 87421711769739) (lf 1548349) (lf 1657386792527921232) (lf 100066161770526)) (node (lf 123705863954577) (lf 14362935495) (lf 16980484285) (lf 117660227125306))) (node (node (lf 5033385995) (lf 12684992653) (lf 1540279456911474758) (lf 3162451)) (node (lf 14161436819) (lf 100617327796375) (lf 15101206689) (lf 102264245534736)) (node (lf 1286173) (lf 103916399599773) (lf 134156727894226) (lf 12215148598)) (node (lf 1400995) (lf 1663051) (lf 3424537) (lf 133053792796736))) (node (node (lf 1171471) (lf 62126769446959) (lf 48934106505241) (lf 3514795)) (node (lf 47830433718279) (lf 66524816023593) (lf 1612345298024710182) (lf 12214255640)) (node (lf 88521357582479) (lf 1441187618913452064) (lf 139104933028021) (lf 16241680498)) (node (lf 30239724216359) (lf 15906480269) (lf 3309861) (lf 136353804124246)))) (node (node (node (node (lf 89070240874630) (lf 16241279078) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 63227757764691) (lf 3473719)) (node (lf 82209907429036952849072140) (lf 6863008549520194945170) (lf 1728667) (lf 3482023)) (node (lf 48929945346057) (lf 3959840795) (lf 1941613) (lf 117658213859356)) (node (lf 53328528777241) (lf 1876169) (lf 1024059) (lf 12214362166))) (node (node (lf 9740205152083120300038) (lf 7315234859) (lf 12544308436063486623764) (lf 3260741)) (node (lf 3422740499) (lf 12416622741) (lf 15101173917) (lf 3277179)) (node (lf 10537361555) (lf 35738221977629) (lf 1990771) (lf 117658348077086)) (node (lf 123708011454621) (lf 5973352521) (lf 3227907) (lf 12483084346))) (node (node (lf 10403045515) (lf 26941189316623) (lf 119311441748167) (lf 3391829)) (node (lf 46731190542357) (lf 101167352037526) (lf 133056209641634) (lf 123154966773776)) (node (lf 10805813403) (lf 139101174472885) (lf 133605831098546) (lf 12886237248)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3391773) (lf 15033172035))) (node (node (lf 2080514063) (lf 106114751733905) (lf 66526963769417) (lf 3260771)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 62129454243881) (lf 14362001432)) (node (lf 87971601793166) (lf 106115557171361) (lf 2039929) (lf 16912769148)) (node (lf 56628540137479) (lf 183623408467982) (lf 3227943) (lf 15033221216)))) (node (node (node (node (lf 2617368583) (lf 16643981424) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 12470512451469747699730) (lf 3522875)) (node (lf 97317584773263) (lf 3825639475) (lf 1843413) (lf 3309941)) (node (lf 84628054252200188107210760) (lf 103916399648923) (lf 16980484301) (lf 10469818396)) (node (lf 35736342700049) (lf 125358554317000) (lf 8389566573) (lf 15369420854))) (node (node (lf 109962438189190) (lf 7315234829) (lf 1777877) (lf 3195211)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 1135030265628426396) (lf 3383707)) (node (lf 102815008776339) (lf 68723839311901) (lf 64329148424243) (lf 10604036126)) (node (lf 1008911880453079196) (lf 14564270279) (lf 3326211) (lf 138550948364346))) (node (node (lf 13624500363) (lf 1360112928808026126) (lf 118761685827734) (lf 3490135)) (node (lf 116560313360530) (lf 31339772813337) (lf 958565) (lf 133050571571216)) (node (lf 1302559) (lf 139100905971869) (lf 68727597867093) (lf 15033172003)) (node (lf 1417385) (lf 7315496973) (lf 3440927) (lf 16643981379))) (node (node (lf 3154239499) (lf 32439284441139) (lf 136903762043093) (lf 3424615)) (node (lf 100615985488019) (lf 136902151184567) (lf 136904835670185) (lf 835608)) (node (lf 18144022470681) (lf 106115490054320) (lf 1693419988130267192) (lf 548910)) (node (lf 100066833784994) (lf 7583965257) (lf 3309867) (lf 138553498501216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 62128917192721) (lf 3522863)) (node (lf 87420906365067) (lf 133602945179827) (lf 136904298930377) (lf 3309929)) (node (lf 118209782210711) (lf 1116994424628740264) (lf 15906660523) (lf 86871887822876)) (node (lf 35736342749209) (lf 614467) (lf 136904835801273) (lf 835630))) (node (node (lf 10134610055) (lf 102815948431499) (lf 133605092909203) (lf 3440961)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 1745053) (lf 3449251)) (node (lf 10404224881745549475850) (lf 103366643761306) (lf 62129722695729) (lf 10603487262)) (node (lf 106113677910173) (lf 5839052807) (lf 16980549869) (lf 138550679928886))) (node (node (lf 2885804043) (lf 12685025453) (lf 1761367) (lf 3457359)) (node (lf 14161207443) (lf 1396146124410372118) (lf 1585320401054597152) (lf 10939924496)) (node (lf 12550627475) (lf 139101174472891) (lf 134706483716275) (lf 376867)) (node (lf 417827) (lf 14564270217) (lf 3547567) (lf 15369502784))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 66526963769431) (lf 3440993)) (node (lf 30238650343447) (lf 35737953542169) (lf 1612345848116297798) (lf 286744)) (node (lf 1288047087694561294) (lf 1581121) (lf 136905641320629) (lf 917539)) (node (lf 1876149) (lf 14027432077) (lf 3195173) (lf 14362132566)))) (node (node (node (node (lf 1204363) (lf 16912449637) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 123159329734800) (lf 3424565)) (node (lf 86871083442310) (lf 133603213631667) (lf 1117015867454570696) (lf 3375473)) (node (lf 963870386419851410) (lf 4094124075) (lf 1663147) (lf 102265050841116)) (node (lf 53330676293663) (lf 11953940565911115726914) (lf 136904768684216) (lf 16912449582))) (node (node (lf 13355901063) (lf 1417261) (lf 5973385299) (lf 3547567)) (node (lf 3422724115) (lf 12685058227) (lf 16980386005) (lf 3187075)) (node (lf 102815008792731) (lf 35738222026781) (lf 1657386792527921200) (lf 102265185058846)) (node (lf 123708011454623) (lf 13423403142) (lf 139104597409980) (lf 123157785346106))) (node (node (lf 5033517067) (lf 15906349229) (lf 1540279456911474710) (lf 3277139)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 123709555343520) (lf 105562780467216)) (node (lf 10478020867438799962132) (lf 139100906021037) (lf 134156727894194) (lf 12482723875)) (node (lf 1466531) (lf 1486229663507824650) (lf 3522841) (lf 136352327729216))) (node (node (lf 25839664226315) (lf 62125695688721) (lf 66526426882073) (lf 3539297)) (node (lf 47832447000599) (lf 66524816023577) (lf 1908841) (lf 12482723864)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 56628003282983) (lf 183623811153990) (lf 3326245) (lf 138552827412566)))) (node (node (node (node (lf 1105927) (lf 16643981414) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 47834460741651) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 8929043885775664726162) (lf 1663131) (lf 3506545)) (node (lf 48932092846089) (lf 3959775259) (lf 68727060930637) (lf 123155772080156)) (node (lf 35736342732817) (lf 1745101) (lf 942139) (lf 117659958689846))) (node (node (lf 92918464454791) (lf 4094042157) (lf 14564368595) (lf 3293509)) (node (lf 5570224147) (lf 16443187381) (lf 16980385949) (lf 3342715)) (node (lf 102814874558603) (lf 68723839311925) (lf 7852679267) (lf 123155906297886)) (node (lf 123708011454609) (lf 7047159881) (lf 3260675) (lf 12483166266))) (node (node (lf 11476787339) (lf 1360113478899417126) (lf 119311441748119) (lf 3359063)) (node (lf 46732801187861) (lf 100617260679318) (lf 827491) (lf 15369109520)) (node (lf 103914654638229) (lf 106115557073053) (lf 2007157) (lf 1335363)) (node (lf 1384611) (lf 5436448843) (lf 3522845) (lf 835651))) (node (node (lf 3154255887) (lf 105564995944616) (lf 53332287234073) (lf 3309923)) (node (lf 47830836371463) (lf 106115288719541) (lf 66528037642281) (lf 15033171992)) (node (lf 87971601760398) (lf 106115557105825) (lf 66528306077753) (lf 12214255662)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3162411) (lf 15033303136)))) (node (node (node (node (lf 2617434119) (lf 16912449648) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 14430150867) (lf 3277117)) (node (lf 6493974569610265067656) (lf 3557187605) (lf 1843405) (lf 3342709)) (node (lf 1269787) (lf 103916399583387) (lf 16980484269) (lf 10469900316)) (node (lf 53328528744465) (lf 1630279) (lf 8389566525) (lf 12214648886))) (node (node (lf 1138699) (lf 11879686315) (lf 16443449557) (lf 3244363)) (node (lf 10134659219) (lf 1499191) (lf 1843297) (lf 9663873040)) (node (lf 10671579283) (lf 95509714816837451367415836) (lf 7718330451) (lf 10604118046)) (node (lf 1008911880453062800) (lf 15638012103) (lf 3350935) (lf 12885450816))) (node (node (lf 15944059559947) (lf 1450033) (lf 118211594469526) (lf 3539287)) (node (lf 116560313417877) (lf 35737953558553) (lf 1876195) (lf 136349106503696)) (node (lf 18144022454287) (lf 139100905906333) (lf 68727597867061) (lf 15033720928)) (node (lf 1482921) (lf 14027432139) (lf 3473695) (lf 16912449603))) (node (node (lf 25840603750407) (lf 30240126951443) (lf 123709622509769) (lf 3457383)) (node (lf 118208171532435) (lf 136901614297257) (lf 128108407095464) (lf 917528)) (node (lf 18144022470673) (lf 106115490054304) (lf 1693419988130136120) (lf 14362001454)) (node (lf 92370185240710) (lf 7584096337) (lf 3359023) (lf 835685))))) (node (node (node (node (node (lf 1138823) (lf 16242221170) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 123709085556881) (lf 3277107)) (node (lf 87420906365063) (lf 102816485367955) (lf 1008925627905638600) (lf 3244397)) (node (lf 118209782145159) (lf 1116998273120764072) (lf 15906463915) (lf 10940022812)) (node (lf 53328528793625) (lf 680003) (lf 136905574121688) (lf 917550))) (node (node (lf 11208351879) (lf 12550774955) (lf 16309182611) (lf 3473729)) (node (lf 7674638256168252833928) (lf 7852236853) (lf 2072781) (lf 3473785)) (node (lf 10404224882845061103626) (lf 846779546229620890) (lf 62129722499121) (lf 10940039198)) (node (lf 123705863954589) (lf 6912794631) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 5033287691) (lf 11879686285) (lf 48934106587159) (lf 3490127)) (node (lf 12013756563) (lf 101717107957927) (lf 15101272273) (lf 9664053264)) (node (lf 12550627467) (lf 103916399665309) (lf 134706483585203) (lf 1335342)) (node (lf 811043) (lf 15638012041) (lf 3293449) (lf 12885737536))) (node (node (lf 918828891648401546) (lf 62125695688745) (lf 53332287348761) (lf 3473761)) (node (lf 47830836387863) (lf 66524816023605) (lf 1612345848116297766) (lf 1335320)) (node (lf 1288046537603203086) (lf 35738222010417) (lf 139104664576181) (lf 1335408)) (node (lf 1026919682631073954) (lf 1941709) (lf 3227941) (lf 14362214486)))) (node (node (node (node (lf 1335435) (lf 16913309820) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 123159329702032) (lf 3359031)) (node (lf 86871016292486) (lf 133602945163411) (lf 1117015867454554312) (lf 3441009)) (node (lf 963870385950048390) (lf 4094124059) (lf 15235375275) (lf 105563585773596)) (node (lf 18143888220177) (lf 1679561) (lf 1121530463204868280) (lf 102266795671606))) (node (node (lf 13356032135) (lf 3288703019) (lf 7852433491) (lf 3178821)) (node (lf 5570207763) (lf 16443154611) (lf 15101239453) (lf 3219847)) (node (lf 10671595675) (lf 68723839311931) (lf 1657386792527724592) (lf 105563719991326)) (node (lf 106113677893777) (lf 14362927238) (lf 3162371) (lf 12483076154))) (node (node (lf 9597722763) (lf 15906218125) (lf 1540279456911376406) (lf 3293523)) (node (lf 15944596496403) (lf 101167352135846) (lf 1859683) (lf 9664225296)) (node (lf 10478020867438799962124) (lf 139100906021021) (lf 134156727763122) (lf 12483584058)) (node (lf 1859747) (lf 1679563) (lf 3244315) (lf 138551351017536))) (node (node (lf 1140973575) (lf 62126769446929) (lf 66526963769429) (lf 3162467)) (node (lf 47830836371475) (lf 66524279021593) (lf 66528037642343) (lf 12885426200)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 56628540203047) (lf 183623811153934) (lf 3162407) (lf 15033213024)))) (node (node (node (node (lf 1006706695) (lf 16912449638) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 63227757748243) (lf 3522871)) (node (lf 97316511015053) (lf 8929061900174174208146) (lf 14161633435) (lf 3539313)) (node (lf 84626873552489231146975240) (lf 11584825526706189451290) (lf 68727060930605) (lf 10469810204)) (node (lf 53328528777233) (lf 1876173) (lf 207816020082746) (lf 123157516910646))) (node (node (lf 110510650499207) (lf 7315267629) (lf 1745107) (lf 3342661)) (node (lf 3422773267) (lf 12685058197) (lf 16980287645) (lf 3391869)) (node (lf 10537361547) (lf 35738221912093) (lf 7852679251) (lf 10604027934)) (node (lf 864779649745649808) (lf 7047028745) (lf 3285391) (lf 133053390143546))) (node (node (lf 13624270987) (lf 1360113478899417102) (lf 118761685926086) (lf 3424599)) (node (lf 99516339626131) (lf 1515577) (lf 860261) (lf 9664512016)) (node (lf 12684894365) (lf 139101174472877) (lf 66528306159701) (lf 14362001443)) (node (lf 1417379) (lf 7315497035) (lf 3359007) (lf 917571))) (node (node (lf 25840603750411) (lf 97318323159184) (lf 66526963769369) (lf 3342691)) (node (lf 47832447049751) (lf 136901614297269) (lf 108807751456828358694338600) (lf 827416)) (node (lf 87421510402190) (lf 106115288670369) (lf 66527500640313) (lf 12482723886)) (node (lf 88859811120682653817520134) (lf 6510223437) (lf 3195179) (lf 133055940280416)))) (node (node (node (node (lf 9597689991) (lf 136355683172466) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 16309199059) (lf 3350935)) (node (lf 7674566190327676371080) (lf 7852171315) (lf 2072801) (lf 3252619)) (node (lf 17044376608787) (lf 102816351084699) (lf 15906480301) (lf 133051376877596)) (node (lf 53330676293657) (lf 5839069255) (lf 8389500989) (lf 12214730806))) (node (node (lf 1006739467) (lf 12684992683) (lf 14564368533) (lf 3342667)) (node (lf 10403094675) (lf 1396146674501828646) (lf 193520556769360) (lf 85771570872336)) (node (lf 102815008776331) (lf 106115557187765) (lf 7718330419) (lf 133051511095326)) (node (lf 1335331) (lf 14564335817) (lf 3449251) (lf 117660629778496))) (node (node (lf 24740957921293) (lf 35737416622125) (lf 1777753) (lf 3318163)) (node (lf 1237015) (lf 66524816023607) (lf 1908965) (lf 138548129792016)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 112434676543674628493180980) (lf 1876131)) (node (lf 1876137) (lf 1679563) (lf 3490079) (lf 123159664394326))) (node (node (lf 2080497671) (lf 32439284424723) (lf 136904298930391) (lf 3506535)) (node (lf 118209782145171) (lf 136902151184565) (lf 1941731) (lf 16241279000)) (node (lf 35736342749213) (lf 106115489988768) (lf 1693419987324829752) (lf 15033172014)) (node (lf 100066766635142) (lf 6510223377) (lf 3440943) (lf 1876070))))) (node (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 123709085524113) (lf 3309875)) (node (lf 79174434898054) (lf 133603213615283) (lf 1117015867454570708) (lf 3342701)) (node (lf 819742003734659206) (lf 1531963) (lf 1859787) (lf 10469359644)) (node (lf 35736342749201) (lf 811075) (lf 136905574121656) (lf 16241279022))) (node (node (lf 13355835527) (lf 11611234443) (lf 1089988771796639890) (lf 3506497)) (node (lf 1204243) (lf 93091568025198314593337364) (lf 1679517) (lf 3506553)) (node (lf 87421711769747) (lf 102816283967642) (lf 62129454063665) (lf 10603577374)) (node (lf 106113677910161) (lf 118210990497927) (lf 16980549821) (lf 12482797626))) (node (node (lf 2885902347) (lf 15906250925) (lf 48934106488855) (lf 3539279)) (node (lf 14161240211) (lf 101717107957911) (lf 15101272225) (lf 100065222246416)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 133605898215603) (lf 12214255651)) (node (lf 1368227) (lf 8560262142083443769480) (lf 3522833) (lf 12885819456))) (node (node (lf 918828892453707914) (lf 35737416622097) (lf 66526426882121) (lf 3490145)) (node (lf 30238247673863) (lf 35737953443865) (lf 1612345848116068390) (lf 376856)) (node (lf 88521357615255) (lf 1441187618913452080) (lf 139104933028053) (lf 16241279011)) (node (lf 1368103) (lf 1679501) (lf 3260709) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 917606) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 1728595) (lf 3424567)) (node (lf 1187857) (lf 133603213598867) (lf 1728715) (lf 3457393)) (node (lf 31337759301641) (lf 3959840811) (lf 129757540335786) (lf 10469531676)) (node (lf 35736342732825) (lf 1745097) (lf 1024115) (lf 105565330604086))) (node (node (lf 7305658333200028598407) (lf 4094009387) (lf 7852433429) (lf 3227973)) (node (lf 1812127763) (lf 12685090997) (lf 16980385997) (lf 3244411)) (node (lf 102814874558611) (lf 68723570860061) (lf 1657386792259289136) (lf 10603749406)) (node (lf 123705863938193) (lf 1646665) (lf 3187075) (lf 15369453626))) (node (node (lf 10403029131) (lf 26941189349415) (lf 1540278906820018198) (lf 3342675)) (node (lf 29139004497941) (lf 101167352135830) (lf 13060808269526108487714) (lf 117657408552976)) (node (lf 10478020867438799912972) (lf 106115557138589) (lf 1099011914909499570) (lf 12885426211)) (node (lf 434221) (lf 1663115) (lf 3277083) (lf 14362001475))) (node (node (lf 25840603766799) (lf 106114751766673) (lf 53332287332377) (lf 3228003)) (node (lf 47832446984211) (lf 94298575369917379513745432) (lf 62129454243913) (lf 548888)) (node (lf 87971601793174) (lf 106115557171377) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 56628003266567) (lf 183623811121166) (lf 3211559) (lf 15369764960)))) (node (node (node (node (lf 1543626759) (lf 16241279088) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 12470512450370236071954) (lf 3211577)) (node (lf 88520417992841) (lf 1482805) (lf 14094516378) (lf 3277173)) (node (lf 84628054252200188107210772) (lf 103916399648939) (lf 13429788191944442740780) (lf 15369207836)) (node (lf 53330676293661) (lf 1876181) (lf 2072701) (lf 12214640694))) (node (node (lf 110512261177481) (lf 7315365933) (lf 16443416787) (lf 3162443)) (node (lf 5570256915) (lf 16443220149) (lf 16980222109) (lf 3416479)) (node (lf 12550643867) (lf 68723839311917) (lf 7852679219) (lf 15369224222)) (node (lf 1008894837821505680) (lf 14027399367) (lf 3293443) (lf 136351925076026))) (node (node (lf 11476885643) (lf 1360113478899384334) (lf 118761685926038) (lf 3473751)) (node (lf 116558702747794) (lf 35737953558581) (lf 893029) (lf 9664593936)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 66528306159669) (lf 14362632278)) (node (lf 1482915) (lf 7315529805) (lf 3408159) (lf 16241279043))) (node (node (lf 2080497675) (lf 1466419) (lf 123709622509781) (lf 3359079)) (node (lf 47832446984199) (lf 106115288719529) (lf 108807751488355205353373736) (lf 1875992)) (node (lf 1318945) (lf 869298094524989600) (lf 1693419988130267224) (lf 12885426222)) (node (lf 100616656707719) (lf 7583965261) (lf 3244331) (lf 136354475212896)))) (node (node (node (node (lf 10134560903) (lf 138554706460786) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 16309215443) (lf 3375425)) (node (lf 7674638247921714299016) (lf 4094107701) (lf 1843357) (lf 3375481)) (node (lf 17044376608779) (lf 103366643826858) (lf 1135037413527748780) (lf 136349911810076)) (node (lf 53330676293649) (lf 6912811079) (lf 68727329366077) (lf 133053121708086))) (node (node (lf 1812045835) (lf 11611234445) (lf 2007253) (lf 3359055)) (node (lf 10403111059) (lf 1396146674501828630) (lf 193520556769312) (lf 86871082516496)) (node (lf 10671579275) (lf 106115557187757) (lf 7718199347) (lf 136350046027806)) (node (lf 319523) (lf 15638077641) (lf 3482023) (lf 123158187999296))) (node (node (lf 42333143965709) (lf 26941189365777) (lf 66526426882133) (lf 3375457)) (node (lf 17044108140563) (lf 31339772715033) (lf 1941733) (lf 10469212184)) (node (lf 1288047087694594070) (lf 9298010295745849426076) (lf 139104933028083) (lf 835619)) (node (lf 1482925) (lf 1712333) (lf 3522847) (lf 14362124374))) (node (node (lf 3154239495) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3539303)) (node (lf 100615985488007) (lf 136902151184553) (lf 1941675) (lf 16643981336)) (node (lf 53328528793629) (lf 106115221553312) (lf 136905641238713) (lf 827438)) (node (lf 1384489) (lf 7583965201) (lf 3457327) (lf 917605))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df2411c41f08a9 0x145a412c6d104d6 0x9b43bb482789ae 0x9a4365482984d6) (w 0xfaa414c8290d8a 0xe1c271482b87f6 0x714272482d8702 0xef41cc482f837e)) (q (w 0x20ce414852e9063 0x19da41ac06f04a9 0x1ae42ea48378d72 0x57c41dc61f1073) (w 0x20fe35185fc907b 0x13b43fb48418cf2 0x11d437c48438fe2 0x211e35c861e908b))) (q (q (w 0x20643f984750df5 0x18a62e186289093 0x211640988450fe1 0x17741b685c10c4d) (w 0x213635186a09097 0x1a8c346484f8c46 0x214e29788518d42 0x17ea42ac3bd0919)) (q (w 0x1a8c33148578d72 0x216e26188598d42 0x13b42bb485d8af6 0x218641c865e90bf) (w 0x1ae434f486382c6 0x16f4350857a90cb 0x219e35c865e8d43 0x1b52434c8370d3d)))) (q (q (q (w 0x19ea435c80f0806 0x211c2fd486d8b7e 0x211e432860c8bf7 0x1a2a432c4750de1) (w 0x170c2ef486f8d72 0x179434e86848bbf 0x94a28bc1d10a2e 0x215c345487183da)) (q (w 0x21d623586f290e7 0x176a43bc26906d9 0x1c6a43cc5ff0d22 0x66c376487b8656) (w 0x20ce276883290fb 0x21fe26185750a5d 0x187c32f868b06da 0x72c14780109103))) (q (q (w 0x221608181749107 0x15ba443c2dd0579 0xef422c48898566 0x21e40b0488b876e) (w 0x6140718162911b 0x22461548290911f 0x224e11e82410b55 0x1f3244ac1ab02e5)) (q (w 0x153244bc7bf093a 0x20ec0b148998abe 0xd34190489b86d6 0x227e3ab8010913b) (w 0x189c450c6690ccd 0x190a452c4c11147 0x19a432248a78d22 0x183a454c6010c8b))))) (q (q (q (q (w 0x218426048ab8b7a 0x1eac1a687f8915b 0x22c6452836a915f 0x42459c7710021) (w 0x1d6c00847518ea2 0x1d363a680108eb7 0xdfc45ac24306bd 0x16ec31a48b786f6)) (q (w 0xe6245cc5eb0716 0x17fa255c4af0956 0x189412b84af8b7e 0x1d763ae80108bff) (w 0x22ee09d813f0021 0x15ea45ec6b90c19 0x22f430f48bf909e 0x184a461c2c11183))) (q (q (w 0x177416088c58b82 0x19563518654918f 0x232e22688c98bb2 0x1a7c329c6b90ca5) (w 0x175643785d4919b 0x1a52467c8ab0bb1 0xb0a468c52f0b86 0x196a469c5dd118a)) (q (w 0x1d2400848d58b86 0x235e2e186028e93 0x113446cc6550c81 0x1e4c16e87e891b7) (w 0x12941cc48dd8f7a 0x1e4c23187a091bf 0x194c32f48e18f2a 0x1ad635b86b491c7)))) (q (q (q (w 0x1fda2e0c5c10bb9 0x17763ca87bf05ba 0x74430b86ad0bc5 0x9fc2da860491cb) (w 0x1d5c0f245b58bce 0x18b41c546058fc2 0x137c27085aa8eaf 0x20343b881e491cf)) (q (w 0x7442dd85ea8ee3 0x17ae2af85888b77 0xc7a474c1450645 0x23ae19f83790476) (w 0x136c476c4e10a95 0x23c61a1832091df 0x4f40b88053064d 0x23d642b865e91e7))) (q (q (w 0x5d247bc8a306d5 0x108422b48f98282 0x71c0e582d291f7 0x23fe2af854a91fb) (w 0x5ba480c5ff06d5 0x241607c89038276 0x18fa483c13b0021 0x242e32f89098d72)) (q (w 0x19e4273490d87de 0x24462af8584921f 0xfbc489c8a70bb5 0x16f62de890e922b) (w 0x235630a88d50899 0x183a487c86d0cad 0x24540b1460f907e 0x232c0b1483f8e4e)))))) (q (q (q (q (q (w 0x245e3518640922b 0x164439e828b0e55 0x1c8248cc7410b1e 0x1c62196c32d0656) (w 0x1ed248dc7b10656 0x1e2a48ec71d0656 0x139a48fc7070672 0x212c0b1492189da)) (q (w 0xbc647282f09247 0x42472c7450021 0x13842a448fd91fa 0x21e40b1492589b6) (w 0x71c0fd492784ae 0x1ce409087189253 0x13842c3492b8f62 0x16fc347492d89ba))) (q (q (w 0x1e22498c52f125f 0x15f2499c77b08c6 0x77c181485190a2 0x99c1b6493583b2) (w 0x24e62078496926f 0xe62439c8730a55 0x9dc18f493b8836 0xabc1af493d843a)) (q (w 0x40407d8010927f 0xaa415783209283 0x25160a081709287 0x1bc24a3c1a302dd) (w 0x183c12c4949833a 0x253635585ac9297 0x253e0e880030bc2 0x15ea2aac5550af5)))) (q (q (q (w 0xb84379495188ea 0xb6c37849538fee 0x9542fd836a92ab 0x16bc2d6800292af) (w 0x16be09d875a8b5b 0x211e16088470af9 0x1bfa4acc4350971 0x7e24adc2db05ba)) (q (w 0xd7c1bc41f9838e 0x257e16e877692bb 0x18624b0c059092d 0xb842bd45c38b86) (w 0x254617089508c33 0x13a24b1c0dd02e9 0x136c268496583da 0x16fc30844d1839a))) (q (q (w 0x25a6276857c92cf 0x189231fc86f0c7d 0x1bc22dfc68f0b7e 0xb74396468f85c2) (w 0x25ae16d86f290df 0x95246fc4a111bd 0x108424b487390e6 0x230415f496d8286)) (q (w 0xc8a4b8c36912df 0x259c33d49738922 0x259e21b84268cf7 0xaf24bac141064d) (w 0x1aac324497783da 0x18de35586368c93 0x2924bcc1ab02dd 0x96c296497b8786))))) (q (q (q (q (w 0x1e1413386d692fb 0x25fa4c0c26912ff 0x194c345497f9052 0x261617087ca9307) (w 0x115c4c3c3b90755 0x107c24b498988b6 0x26360ec83609317 0xe624c7c6a30cf1)) (q (w 0xcbc38649918936 0xa4016845a865f 0x265621c83989327 0x11de23b847b0731) (w 0xb443c7499788ae 0xe624ccc2d505c2 0x764182499b8906 0x267e268850e933b))) (q (q (w 0x15b24d0c47708b1 0x268e2c2858b0566 0xc9a4d2c4991321 0x19ec16049a784ee) (w 0x85c27d467b89ce 0x162a4d4c5850b12 0xf3c24b49ab8426 0x180e4688602935b)) (q (w 0x2346167820b1251 0x5bc06289af85a6 0x1b9400849b181f2 0x26ce45582be8dcb) (w 0x26d61bf82af06f9 0x26de0ed81df04ea 0xe2c001894d0c59 0xa44155837a929b)))) (q (q (q (w 0x9f44a749b99122 0xadc2b749bb84f2 0x74c00849bd8b4e 0x26fe107830283a7) (w 0x268a4e0c37d06f6 0x5c24e1c58509c2 0x13342a549c58106 0x272614582d2938f)) (q (w 0x12244e5c3df0995 0xc9a244c38d0726 0xbdc1bd49cd8516 0xbcc0fd82cc939f) (w 0xcfc19141fb83b6 0x22e645c81d093a3 0x274e1bf824306f5 0x27563b982db0dcd))) (q (q (w 0x16124ebc1ed0df1 0x6a40b849d989f2 0xdc1cc49db8106 0x23dc25f49dd83ba) (w 0x277e20184c291ef 0x115a4f0c6690d25 0x10fc2a449e3883e 0x119425f49e5883a)) (q (w 0x13e423f858493cf 0x161410b858893d3 0x116c1dc8456842f 0x1dcc03786c693d7) (w 0x16d62da81d093db 0x205a4f7c29d0a6e 0x27a4f8c593083e 0x12fa4f9c3df07ce))))))) (q (q (q (q (q (q (w 0x46c0af89f590c2 0xf7424b49f79316 0x27ee072815e93f3 0x58a4fec28b0aa1) (w 0xda24ffc2bf119e 0x5041904a018672 0x281628683269407 0x12f2503c141092e)) (q (w 0xfec1f68a099216 0x113447184c29417 0x1206240899a941b 0x266e15682b7063d) (w 0x584507c8610985 0x284e090815e9423 0x13b423a885b0af9 0x39423288ca90b7))) (q (q (w 0x5ec36f4a1593f6 0x7401c4a178d76 0x199a050c0a50142 0xa2c2a549e193c2) (w 0x286e09681709433 0x28762c7841f0f0d 0xfaa50fc1850dcd 0x1962510c4c31216)) (q (w 0x288e15f88c5918a 0xafa512c277057d 0x177c4fd48cf919e 0x283c0af4a278cd6) (w 0x28ae1fd85289453 0x3d4465c8cb02bd 0x28be11489cc945b 0xdea518c27106fd)))) (q (q (q (w 0x287c3934a3386ae 0x28d604f86c4943f 0xe2a51bc4750dcd 0x285437346358c6a) (w 0x28e610a837e942b 0x13b427188690af9 0x183251dc7830f0a 0x674506460d90ce)) (q (w 0x1194373486781d6 0x19663348658947b 0x185251fc2291105 0xac22b46158c56) (w 0x28f43bd4a4188aa 0x28560bf8a149487 0x236e23580eb11b5 0x291629489e10979))) (q (q (w 0x291e52083ab08a9 0x2926016802b05a1 0x14b2525c2fb0b15 0xa44944a4d87f6) (w 0x1122527c2cd059e 0xfec1d085291306 0x294607a815e9307 0x18b2529c2eb0dcd)) (q (w 0x18b61c5866d0d56 0xb4252ac4ed09c5 0x19542254a57841e 0xbdc1664a598cc6) (w 0x297606182ce94b7 0x287a317c62f0715 0x27da4a0c7451282 0x22ec22d872701ba))))) (q (q (q (q (w 0x291c22e87450756 0x22ee50087768e8b 0x37407189c90ee5 0x1dd40a0872713ee) (w 0x11743a285911326 0x1e2c3738191148e 0xf3425388df0e0e 0x1d163c0839913f2)) (q (w 0x1d143be847d148d 0x27de28485508e8b 0x13ea50fc49b0ef9 0x28543934a5f841a) (w 0x1dec2c887750282 0x1e041cc89f90236 0xe6425387070742 0x1e0c3a2877b0f02))) (q (q (w 0x285603887268e8b 0x1e041cc8745143d 0x287e46f878a8e8b 0x138a3a2c7810e8a) (w 0x238c25e4a61899a 0xe2a531c44d11c7 0x19741cf86338c66 0x74426685e909c6)) (q (w 0x15642ad82030a92 0x217c2be852f0aa6 0x19a4353867d0d26 0x291425e85150cce) (w 0x11741cfc3fb09da 0x1d0c3bc877d148e 0xe641e887830efe 0x1d143c487850f02)))) (q (q (q (w 0x1544156856e94cb 0x264c1684a678a92 0xe6424d8a6494d3 0x24cc1cf4a658f02) (w 0x1de4532849b0efa 0xf443c1877f0e86 0x1e243c287810732 0x63c1b4439f8e8a)) (q (w 0xe7c50f43d185d6 0x21642bb439f8f02 0x16ac2a984bd0e8b 0x299648584c0943f) (w 0x176c0b04a6b87da 0xfbc321c6430d22 0x2434261469180e2 0x29b621c89a8921b))) (q (q (w 0x29b2537c145092d 0x29b61cf85610f02 0x1dda504ca091055 0x6145064a7186aa) (w 0x3d415f4a7381ca 0x29de21f839e94eb 0x12f253cc439073d 0x12643be893307f6)) (q (w 0x138c33b86b90cbe 0x1e143bd84ed0742 0x1e241cf8783148e 0x29dc2a484cd14da) (w 0x29543c2439f94f2 0x245c33c46778f06 0x1e1433b882b0cf3 0x245e1a083208d73)))))) (q (q (q (q (q (w 0xfec5044a6d8256 0x282624b83c90742 0x19a4353859910bd 0x199e52284bd0cce) (w 0x5ca334c3a11055 0x58253bc16f00a2 0xe6c1f74a7980e2 0x29f616d836c94f7)) (q (w 0xe7c3c0841d1321 0x2a0617c858894ff 0x7f214ac1cb0529 0x13842b541fd838e) (w 0x15b6270856c8ad7 0xa42149c1cb0525 0x138444442918396 0x15be270856e9113))) (q (q (w 0x147a27dc4dd09f5 0x72c448451f89be 0x25fe1b1897e9123 0x15724dec43f1379) (w 0xe0c1e5455d89b2 0x8860e082208797 0x13da27ac4d509e9 0x70c13f44f789aa)) (q (w 0x7ce0df81f284ff 0x105a20cc3850831 0x6fc0fa4417870a 0x133e0e284ce83eb) (w 0x241a541c68f0fd1 0x72c4dc49078eda 0x266617589989373 0x27ba0fdc1d703f5)))) (q (q (q (w 0x119443349ef89b2 0x16de2db800290cf 0xa2dcc5b90005 0x16cc00145b18b62) (w 0x16ce2f081d08007 0x7422f0c5e303a1 0x179c0e845e38bca 0x7462f481d08bcb)) (q (w 0xe2a153c60b054d 0x1944218438b8c62 0x179e35785948863 0x16522f4c6b10b29) (w 0x1adc2e845958d66 0x10c635b84308ba3 0xa9a2e4c6a30b91 0x18ac2e342a78d46))) (q (q (w 0x172e31585ca8b8f 0x19b22e9c62b0ba5 0x1aac2f6460b8d56 0x17ce35585f28bdb) (w 0x18e22fac6ad0be9 0x1ab42f0462b8d5a 0x18c634e866e8bc3 0x16c22f8c69d0be1)) (q (w 0x1a742f145b18d3a 0x18be34e862e8bc7 0xa31cc6890ce1 0x1a242f240038d12) (w 0xe2e344838a8bcb 0x19322e2c65d0b89 0x19742db464d8cba 0x18ce32e86328b6f))))) (q (q (q (q (w 0x16e2304c61d0c11 0x71c00845b98c3a 0x75e0eb8010838f 0x420e6c1cd0021) (w 0x72400841bd837a 0x72e0e580108393 0x420eac1d50021 0x1c94008461d8ea6)) (q (w 0x19763b080108ca3 0x42336c7690021 0x1c14008466f8eca 0x1a263b680108ce3) (w 0x792008c6c30021 0x340f240098012 0x3e00781e4801b 0x7962698387099d))) (q (q (w 0x27ba267c4e11379 0x117c319469d8386 0xb1c44846a388ce 0x3400481ca8d57) (w 0x1abe19583688d5b 0x26ba358c0230219 0x181a359c0070186 0x10dc2a846b78b6e)) (q (w 0x190c1f846c38a96 0xcde19b85ba8e0b 0x1c96414891f06d5 0x1d4e07f80f90399) (w 0x19d23b0c35306f9 0x213c2be47658b72 0x23923b6c36d0ed3 0x213e006800f0012)))) (q (q (q (w 0xfb24dec5df02c5 0x1c41ff86438c86 0x271e13b89c693df 0x2a1614680f9059d) (w 0x1a42543c2090599 0xe941f74a8982f6 0xe6c1f5406d80da 0xbf417f884e9517)) (q (w 0x294c1b64a8d8f02 0x2a2e5458454951f 0x112a548c0dd08b1 0x14442944a9381d6) (w 0x1a0e3198682952b 0x239254bc08502e5 0x2a6622b8a41017e 0x2a6e15f85390af5))) (q (q (w 0x2a7603480dd02e5 0x22e628a85131171 0x15cc1bf825b0a5d 0x90c13a457385aa) (w 0x15f254fc37f06f6 0x15dc345869f0ae6 0x3740b745738d3e 0xfbc54e844c9543)) (q (w 0xdb42df852e953b 0x2a9617b82749547 0x2a3a359c0c90d65 0x5dc0d887771052) (w 0x9c22d4a8f835e 0x213e3c0884e954f 0xe62554c19711ed 0x123225ac4b5096e)))))))) (q (q (q (q (q (q (q (w 0x6741b444b78726 0x2ab632686729557 0x15dc2be82a10ab9 0x2ac62b2854a955f) (w 0xfac02280170b71 0x2cc20b4ab387de 0x193a55ac449089a 0x113405984171566)) (q (w 0xebc1c54ab78892 0x2ad4207864b073e 0x1e1c3bc877f0892 0xfac02283ca8717) (w 0xee4246464b87de 0x153422d843b156b 0x4d425c4ab981fa 0x228c25f4abb9316))) (q (q (w 0xe3c55d4abd86d2 0x107c1cf83cf071a 0x2afe09a898a9577 0x1dd4560c1451359) (w 0x5040b74ac38b26 0x112429a885e958b 0x197c3318653109a 0xe843c283fb097a)) (q (w 0x24cc3bd87890f06 0x2acc31e4ac78f0e 0x2b2e29a844a9593 0x2b3606e85df02bd) (w 0x12fa567c3430645 0x10b442f4ad194b2 0x194c4268ab70892 0x12f432f86631212)))) (q (q (q (w 0xc82569c3a107f6 0x12e42678ad5826e 0xa2c1c6838f0a9a 0x1e2c2c88775073e) (w 0x2b4e569878495af 0x2b4a554c32b1551 0x24cc3c487430ef2 0x1dec3c18ac70a62)) (q (w 0x2b1e15b856e9267 0xe6c569c0dd08b5 0x2b6e155829295b3 0x2b7e1938add8646) (w 0x12da570c3fb0f09 0xe2455744b7871a 0x16ec343869b104e 0x15f411a82030542))) (q (q (w 0x24bc426852f10be 0x12f452286650cc6 0x22b40af468789da 0xfec51b8686955f) (w 0x164c2c887830f0a 0x7ca571c7430efe 0x287c2f6834312be 0x144410183a50b66)) (q (w 0x15f433b84e5046a 0x14cc2ab852f0a52 0x1dfc3c1885f09da 0xfec2c7878b0e86) (w 0x20dc497884d0f0a 0x12f432f86650cc6 0x8d651b878507f6 0x1e1a1d2c6151449))))) (q (q (q (q (w 0x1e245718775046a 0xe9c4418326846b 0x17b6170885a8aaf 0xe6c22d89410dce) (w 0x4dc4c583c90d72 0x1e0c53384b9099a 0xe7c55d838d071e 0x1e243c08ad70ee6)) (q (w 0x1e141fd841f0976 0x1d0c3bf86868d73 0x28dc3c2878307f6 0x8d429886b90b2e) (w 0x24cc3c48ae30eea 0x8a40998322846b 0x1ae606282ce8d0f 0x1122499c3a10891))) (q (q (w 0x1c943bb4941881e 0x1c1c48f83d08e4b 0x1ddc0c9872487a3 0x1b9a392c6c50e0e) (w 0x257e547877707a2 0x153e24885030a9d 0x1b9c354862907a1 0x20ca1e8c45d0afa)) (q (w 0xfcc20387250b7e 0x132c52983d08b7f 0x127c3c184ed0b7e 0x1ddc3c28a7f0f12) (w 0x299c329894087a3 0x28ec2be84cd0d3e 0x1e143c184ed0f02 0xf443c345bf8f12)))) (q (q (q (w 0x8d43be878b0b1e 0x504544872687a3 0x8941914a1f8236 0x2a7450a4a25867e) (w 0x15cc484865307de 0x101c36286e708d6 0x1df43c484cb07e6 0x2a1c4274573846a)) (q (w 0x274c3b9833d0516 0xb54170837b06fe 0x117437387890b7e 0x1e0c1d084ed0ae6) (w 0x1dd43bd878907a2 0x1e1c53f838f0b22 0x8d43be878b0b1e 0x144c29445738f0a))) (q (q (w 0x156442f45bf87ee 0x19cc2df86a30716 0xe84276867703ca 0x20dc426892f0f06) (w 0x187c31186250ca6 0x1e243bc877f12be 0x1df43c5858f0ef6 0xe2e2b98785046a)) (q (w 0x20fc351c3a10f05 0x1b14072807107fe 0x6ac0d987270dce 0x1e142b981770716) (w 0xe2e11a877d0ef6 0x15ce3c5858f0f0d 0x19da41fc1451531 0x299c22a84cd0736)))))) (q (q (q (q (q (w 0xe3c3c48781083e 0x257c30f88370cef 0x29fc23d83d10f0a 0x1df41c587890ae6) (w 0x287422a43d1846a 0x11ec3c584cb076e 0x1df41c5857314fe 0x263c33b495f846a)) (q (w 0x115c06e81630bb2 0x1c9c3628071083e 0x257c0bb81ab0366 0xf442b98a7f08f6) (w 0xe2e11a877d0716 0xe2a1e8c28b0599 0x8d611a877d093a 0xe2e25384a30731))) (q (q (w 0x128e32586370ead 0x13d22b9c3a708b1 0xbe41bc46778d06 0x239407d8a4292bf) (w 0x5bc0b880230106 0xb441548294942b 0x25045044a1d85a6 0x3ec47249418742)) (q (w 0x28de5618a4108ae 0x5d422c806914f5 0x290e2d483229477 0x40447282290a1e) (w 0x28dc24784211476 0x1dd40a0858f0f16 0x28f44a048e58b26 0x23924a0c6530ef6)))) (q (q (q (w 0x5043c2894108fe 0x164c3ba84d10f06 0x1e2c3c088df15c2 0x239648487870b1e) (w 0x5dc0ca8a150d89 0x239432f84c1097a 0x5042548ae10e0e 0x163c2c9878b0eea)) (q (w 0x1df43c382350e4e 0x1054076844e91cb 0x11fc23c83989283 0x10e41ef883088f3) (w 0xf242478a8a9063 0x28de2b68588942b 0x446049811102c5 0x294e2b482f50b0d))) (q (q (w 0x1ddc37388670ee5 0xa4a433ca8d05f6 0x29ee18f8323018a 0x1a4038809b0d89) (w 0x13ac29487849513 0x894433884e9517 0x162c2b485a30a1e 0x192c1ea8a8b0b0a)) (q (w 0x1dc03e85b90c7a 0xfac1f789410792 0x1e0c3a187790742 0x24bc32f86531212) (w 0x1c1c0bf84c10cca 0x219e11a8ae10952 0x1a403880671469 0x96c0b182250452))))) (q (q (q (q (w 0x144429780dd0a1e 0xefc545878508b2 0x28d627583bb078a 0x6e43b98a89111d) (w 0xbec10782150dce 0x8a44278a8d00ce 0x15a42d1850f044a 0x285451a85850b16)) (q (w 0x242449788670ef6 0x19ac32f86650bbe 0x2b84383817f0982 0x134446f84a50952) (w 0x23940ac877d0f02 0x163c3c585930eea 0x29ca433c2350f0e 0x11fc373877b0d46))) (q (q (w 0x219c22e88df15c2 0x1df4472858f0f16 0x219e3c382350f02 0x23961c783bf1345) (w 0x1e2a51ac5b90c79 0x219c3c3858f093a 0x2a2624d848090cf 0x15b2547c28905a5)) (q (w 0x76c2b64a9d856e 0xd6c4274ac389f6 0xeec22a4ad786b2 0x2b9620f839f15c7) (w 0x237a573c4250aa1 0x65c3bb4ae98f02 0x2b5c427870706aa 0x38c0af4ad7855e)))) (q (q (q (w 0x2bb6145832095d7 0x1e0420f8ae311bd 0x107c23f839e8f03 0x2822571c867046a) (w 0x1b9c53987270282 0x238c2244a0988ba 0x16443ba8a09081e 0xe8422e877d07f6)) (q (w 0x2826571877b0f06 0x2b8e2b182870a99 0x28263c58a090f09 0x282411a847f15d1) (w 0x18f41c4864a9413 0x24243298ab3156e 0x12f4531865f01c2 0x2b8437387830742))) (q (q (w 0x1d0c3bc8a090ef6 0x219c22e877d0a62 0x2ace25284789413 0x792570c1410645) (w 0x14342ab462d8c5a 0x2a64441898b0aa2 0x2aec520839f08aa 0x28d41e5439f883e)) (q (w 0x11400b83890826 0x20ac1f78ab70892 0x298c32f89090ca6 0x28f4286c3fb097a) (w 0x1a8c29887430ef2 0x16443ba839f0ef6 0x219c3be8a090f16 0x29c4427439f8f0a))))))) (q (q (q (q (q (q (w 0xca456b82af06d2 0x19ac28886290b56 0x28f416a84bd148a 0x1df41fd87810ef6) (w 0x16142758589042e 0xe7c4338a090abe 0x213a1cfc785046a 0x143c2a582250552)) (q (w 0xfac27183c9099a 0x1b122abc909106e 0x2a340d98a25143e 0x155c4978a948f03) (w 0x1ddc500861f0c4a 0x120c2c482d50f02 0x8d41cf886714fe 0x1334287455782ee))) (q (q (w 0x20dc1f584e30792 0xcfc1bc4a099212 0x28f61458a4e946b 0x28d43bb89d51401) (w 0x187c345852f04b6 0x291638381770f16 0x27c34a86290e49 0x9340348a8b146a)) (q (w 0x28241f78511048e 0x89451e8a451212 0x155c2b1857f109e 0x13e41e284eb0f16) (w 0x2b943bd83a10996 0xefc24f87070f06 0x8d44338a7f0906 0x11844a6424d873e)))) (q (q (q (w 0x139c020811d0032 0x20dc4fd8163089a 0x155e07288390ca6 0x280416a8a3d13a9) (w 0x1c9c37385570c3e 0x1b140d981a90eee 0x1c1c12683f707fe 0x1dec0bb849f0742)) (q (w 0x16443ba8ae50996 0x13ac27c83bf0f06 0xebc3a187790efe 0xe7c4338a7f0906) (w 0x262a126c78b046a 0x187c4848a15107e 0x1e040bb87771402 0xe6c1db87070996))) (q (q (w 0x120c20f8823093e 0xa9a41fc2d514fe 0x16e4069827b84f6 0x13c400c85e303e6) (w 0x17c40f284e309d2 0x128c31d863d0c62 0x168428985150c96 0x280431086230d6a)) (q (w 0x1c1c3c08777123e 0x1dfc2658177093e 0xebc29887430ef2 0x1e0c16a85850aa6) (w 0xfac1f78045106e 0x20fc3bd86a31212 0x120c2c585910eea 0x1e2c11a839f14fe))))) (q (q (q (q (w 0x5c2069c867049a 0x1c439381410992 0x1a406984070d8a 0x1dec351890907de) (w 0x162c2c88775107e 0x8d41cf8a7f0906 0x34e433824d0f16 0x127c38387811175)) (q (w 0x7ce16a84cb02ee 0x1c9450f8a251519 0x101c24f86c50e0e 0x1a8c069861f03e6) (w 0x9342c5883f0ef6 0x8d44338a7f0906 0xe7c3c585910eea 0x10408e876481a7))) (q (q (w 0x58c0af801903ca 0xe6c06e84e709c6 0x14c420f882308ae 0x1dec351855683e7) (w 0x1ad42d0852103e6 0x187c3108839106e 0x1b9c3bb891f1402 0x6a40d987070e4e)) (q (w 0x132c3628177093e 0x34c1f983f707fe 0x162c2a982d50f06 0x1de43bf824d0b0a) (w 0x29fc24183af0e86 0x1e2c11a839f10ce 0x182c2d940d38f0a 0x12741cf41f383ca)))) (q (q (q (w 0x84c27d40d381a6 0xe3c2b389a8846b 0xa9e28d85aa849b 0x14b21cfc4651525) (w 0x216425f44c993c2 0x155e1a1831e8a43 0x58a29cc539057d 0x6b41bd45f181ea)) (q (w 0x1b1617c837a8d47 0x2652383c41f0a91 0x514517472587ba 0x108c07e84568e87) (w 0x15862b085488ecb 0x1dd62128143092d 0xdf23bfc2ab0521 0xa3c19347818346))) (q (q (w 0x1e164f084c28f07 0x118c261483f8a52 0x1d163a284c2909f 0x100c4ef89e10a5d) (w 0x219e276852e90b3 0x162245dc0f902dd 0x120c255491f8ad2 0x38c4ff49d58996)) (q (w 0xdec21f8a9c93f7 0x96c1bc4a098b12 0x287e21d856c942b 0x13244ef4a458b0e) (w 0x79427144c98806 0xa406181c693bf 0x2a2e080817494e3 0x2a362d985f30441)))))) (q (q (q (q (q (w 0x2a4e2c881410f19 0x2a563d0846b0dd1 0xfba54cc2eb0f41 0x15c0e44abb9212) (w 0x2b960c886e895af 0xc9a574c18f0dd1 0x16443c64aef8452 0x11d41758abc95e3)) (q (w 0x2bd62fd825495e7 0x2bde25884ad0731 0x2be612e826303a1 0xc9a57dc141092d) (w 0x1d2257ec3230556 0x2bfe3cc800f001a 0x2bfa580c1370645 0x10cc2a44aff8012))) (q (q (w 0xd3419144338876 0x2c1607286e89607 0x24524c8c4391321 0x6940b8491581ca) (w 0xa1c18f4b078256 0x2c2e48583ec9613 0x121e243838f0915 0x1d82245c79915fd)) (q (w 0xa3c190476184de 0x2c361a7837a95ff 0x2c3e1a9834f0915 0x1db613484ed0ed9) (w 0x21a62be886909cd 0x2b9a333c4ed0ccd 0xdfa588c7491106 0x2c0864b13834e)))) (q (q (q (w 0x2c5e32f84be962b 0x1a6413f85910ab9 0x14a234cc29d0c0e 0x19141fb83eb07aa) (w 0x14a641b868b0cfa 0x163c3d5828b0fe9 0x2b0c4d44b198b22 0xab414949a39346)) (q (w 0x30401181ca9587 0x180e30182569637 0xc9a58ec2ab06c1 0x230c1b642c98592) (w 0x2c7e080875a9187 0xa42590c0c10395 0x2c8e2a88549055a 0x2622481c0fb1205))) (q (q (w 0x107c2a84b258842 0x15241568550964f 0x8bc4a74b29883e 0x2ca41488550845f) (w 0x27e44ca4b2b883e 0x230e16d88c2965b 0x16ba4b5c96b0f29 0xcf414945af827e)) (q (w 0x147a597c323064e 0x3ec0b74b3187ca 0x1bc407d86e49667 0x2cde09f8170966b) (w 0x76c1058295059d 0x1b2259cca1d1252 0x8744d34b3b84d6 0x20224d3c2530586))))) (q (q (q (q (w 0x9a453e4b3d925a 0x2cfe2fd825294fb 0x2d061e083bb08b1 0x2d0e30f88bd0579) (w 0x2a725a2c49508b5 0x9c4c34a9d8b4e 0x143a4c3c45b08ae 0x147a5a3c3cd07ca)) (q (w 0x9450e4b498496 0x9a44ab4b4b9672 0x4ec0618174969b 0x3fc07c889e969f) (w 0x2c560028b1496a3 0x29bc5a9c435084d 0xb3407f8b2096ab 0x7b43f84b5785a2))) (q (q (w 0x764104895c96b3 0xb3407f892903b6 0x1744a7495d859e 0xc5c148405b80b6) (w 0x16ac1ee82ab0a1e 0xc5c287405d8a32 0x25ca5adc5ab091e 0x22445ad84ff0b52)) (q (w 0x1741cc83c10b0e 0x157c2a585490192 0xd0c180405d8866 0x137c59e82910b56) (w 0x15c402e81e303ba 0x157c2a585490192 0x146c1a585aa80bb 0x224415484dd0d5a)))) (q (q (q (w 0x1742c482170b0a 0x157c2a585490192 0x137e1ff869080bb 0x1f12348c26910e5) (w 0x1a443de87bf1306 0x1cc04086be8d23 0x260e03489f310e7 0x1c4c3df83391699)) (q (w 0xe841f74b4d8ff2 0x14943de87c516b7 0x235c484825504d2 0x2d3425f866b0cbe) (w 0xf9c34880a502ee 0x103c4c5849b094e 0x84c4c184eb08ba 0xf041cc84fb0432))) (q (q (w 0x149626e85490866 0xba348c3fb0a5d 0x42e23e810b0752 0x1b441d4c3ff0a5d) (w 0x215c34586910216 0x1494044882904aa 0x297c275854b0192 0x86410980d31306)) (q (w 0x10cc1e0839909f6 0x1f92085c4dd0a92 0xb0c07a85259316 0x7b412c85fd1156) (w 0x42c3ce873b101e 0x152c13b80d31306 0x86426e84330732 0x42e1e084fb0426))))))))) (q (q (q (q (q (q (q (q (w 0x263c27383a10a49 0x1a44f945258bfa 0x1494129825912fe 0x1e743e3880f03da) (w 0x260e24d84848a4b 0x13741e083990202 0x126c2538b4c96bb 0x95442b868b0d22)) (q (w 0xe6427585251052 0x13ec109821909ba 0x5d404280690782 0x10cc5ae816f02ee) (w 0xde41e6810b01a6 0x8a418e8a3f062e 0xe642c1805d043a 0xa4410984dd0866))) (q (q (w 0x3241e084fb03b6 0x20fa085c54b0a92 0x2d643ca421987f6 0xfec58584c28a4b) (w 0xf045a383988b07 0x2452348c4dd0866 0x42c348483f8742 0x3ac46a82c28217)) (q (w 0x1bdc3f081ed0742 0x29fc4c887990ffa 0x152c22e82770906 0xe7a348c549083e) (w 0x1e6c37c80eb1446 0xe7a46ac7e30fe2 0x25dc069439f918a 0x1e74286879492ef)))) (q (q (q (w 0x18544bb87470f22 0x11741d084490cb6 0x28fe45084bc9447 0x1f744bb83fb0c26) (w 0x235451187930fca 0x9dc298841f0d22 0x161c16a845d081e 0x42e2a585490216)) (q (w 0xaa451282ff0d59 0x1cec090871a8d23 0xef424248d58f66 0x10cc2a4841f098a) (w 0x38c491410b8216 0x288e07a89fe92ef 0xfc253fc3fb07d9 0xc02585c80f0742))) (q (q (w 0x137415484950d22 0x25ca348c0c91122 0x894348850f0496 0x224415484dd0d5a) (w 0x42c2c482170b0a 0x42e2a585490192 0x1902348cb490645 0xe8433485bd8b7a)) (q (w 0x25ce040872c9123 0x20dc224853b09c5 0x19b229dc3a10ca6 0x2d36402800d0012) (w 0x1ebc00680090e99 0x4f41914b59801e 0x24006865096bb 0x2d7e39b800f0e6e))))) (q (q (q (q (w 0x16ac2b5c43f0ad5 0x34007875096c3 0x22225b1c7c30012 0x15ea5b2c54b0d86) (w 0x4f43a845218a42 0x32424b4b678272 0x1f141d087bc96d3 0x2db6157831e96d7)) (q (w 0x2dbe1a5851b16c1 0x29ea5b8c83709c9 0x3141694b738696 0x2db61548b6c96eb) (w 0x66c5bbc40310b5 0x2dee48483ec96f3 0x26225bec1271665 0x4e45994b7f8846))) (q (q (w 0x2e0608188fc9667 0x2e0e17e82ff0011 0x40c041808511f9 0x2e1e0138174970b) (w 0x5d25c4c2930641 0x2e365908b8b810e 0x2e225c3c101170d 0x14c1914b899286)) (q (w 0xc825c7c13d02e2 0x16aa58dc1711636 0xe843cd4b918abe 0x28c1f180669727) (w 0x147c28743e38136 0x1540298b47172b 0x2c6e5c78b1a972f 0x1b1a5c7c0551315)))) (q (q (q (w 0x1cc3634b99831a 0x2e7619e837a9737 0x1960ab83e700c9 0xdfa5cfc46514c5) (w 0x66c2644ba185fe 0x29040834ba388ea 0x2d0c1b34ba588ae 0x10142038398974f)) (q (w 0x1644112872a880b 0x16241e08a5e9753 0x297c2c54bab8b0e 0x2eac2b6843b071e) (w 0x102c1c6840c8877 0x103623a86e08817 0x14aa5d6c3fb0981 0x150c2684baf89da))) (q (q (w 0x112446c83ea8a87 0x2ec61a1837891b3 0x1b825d9c5930e79 0x2ede3948bb585b6) (w 0x2ee62b483470b55 0x2ec25ddc19d0dc1 0x6443704bbd85fe 0x22a412b4bbf8e06)) (q (w 0x2f0e2c887409783 0xbe451a4bc58e56 0x2f2617c82cc978f 0x2f2e3db846b0dd5) (w 0x2f36372846b0d11 0x2d5a5e7c2f90b15 0x118c43a4bd1838e 0x1bfc23287f690eb)))))) (q (q (q (q (q (w 0x21943ee4bd390ea 0x2f5617b837e90cb 0x2dd607c8b751175 0xab42a280c90529) (w 0x2f6649783a897af 0x2f6e5e988650fd1 0x126c22a83bb0731 0x291a5eec4990922)) (q (w 0x71a5efc4550776 0x30414a4be1801a 0x1b825f1c2d1059a 0x4e447e4be581d6) (w 0x2f9e0818885027a 0x162a575c17915d5 0xc825f4c4550776 0x12142c24beb850a))) (q (q (w 0xe44270839709ba 0xe041ce867697db 0xfec3ce467789aa 0x9bc138848a97df) (w 0x2fce23b84ca97e3 0x130a582cb050f25 0x65c4584bf587f6 0x11ec4c848b18656)) (q (w 0x2a7621f8a9c97ef 0x2d4252fc4dd14bd 0x21d44324b518206 0x1ab600786ac90cb) (w 0x2dba34cc5370d31 0x11fc5f4487583be 0x299e4928a6696df 0x29ca126c3970499)))) (q (q (q (w 0x24b45d54a7388ca 0x19de1d086769757 0x22a26bc4d71171 0x2bca044c089000a) (w 0x1cc1f7408b833a 0x1c8245cc3a107fa 0x2d62579c7f902fe 0x15bc2a54b598f5e)) (q (w 0x8c553456f8d86 0x1400381468d87 0x2fa607186ea954f 0xd3c06a812700c9) (w 0x1a44b140658016 0x258e49a837881ab 0x2fe6179835106f1 0x2a025fdc2f306f1))) (q (q (w 0xe842734bfd8902 0x30062c887ea97ff 0x300e14a80071251 0xb42602c3a11029) (w 0x49c45d4c078046 0x302e0c8870c9813 0xffc39981b30d7d 0x13b44104c0d87f6)) (q (w 0x1ae445d4c0f902a 0x68c51946b981f2 0x2c360d18b0c9823 0x1b425e8c0ff17a1) (w 0x66c3704c1387fe 0x13b42c3873e982b 0x13b440e4c1789d6 0x3c3444c199022))))) (q (q (q (q (w 0x306e4048009001a 0xc8260ec0bf020d 0xa2c5b24c1f817e 0x308e23586e09843) (w 0x2e561e7849b1729 0xf42200c40109ad 0x732612ca3d0412 0x136c004800d001e)) (q (w 0x30a614086ac984f 0x15b2615c00f038d 0xffc36c4437886e 0x17962f2861a985b) (w 0x268a30dca950f25 0x13b42bc49a3887e 0x50c5b48320985f 0x334067805a96d3))) (q (q (w 0x173a02dc14d0296 0x2902001c1250006 0x4742dc40cd883e 0x25f41bc4125823e) (w 0xc8c1a48c288b9f 0x9c4614497d864e 0xa2c18f4c3184de 0x30d611d837c9867)) (q (w 0xa2c1e88029059d 0x7dc61482ce986f 0x11f408440298052 0x116c1dc89949873) (w 0x30cc43a499588ae 0xc7a61dc33f044a 0x162261ec2770652 0x301a2b3c5670872)))) (q (q (q (w 0xa042b64c07804a 0x9ac35f4c3f8516 0x310e07e82ce9883 0x1cf24fbca7113ed) (w 0x8a44fb8a718b1e 0xbdc1a182cf0e82 0x27de19f833d16be 0xc9c05f81450ca1)) (q (w 0x7dc17b82cf13ee 0x27de19f833d16be 0x1d044fb83d114e1 0xcf45af82f70686) (w 0xd0c48c49f7867e 0x29145e749f793ee 0x311608282d0948b 0x2ada623c341177d))) (q (q (w 0x208c3984ab78742 0x13ac273839b0742 0x13bc2724c498b16 0x2c9c06784cd09ae) (w 0x2cb408d83190296 0x1cc420f847f0dc2 0x1c8c3978737156e 0xc6622e873d0652)) (q (w 0x16c406882d904f5 0x8842fb86e10bc6 0x95c129804300fe 0xc1c39a87230e5e) (w 0x52c05b841884f7 0x19cc068864d0862 0x139c0f283a10dc2 0xc6413d852309ca))))))) (q (q (q (q (q (q (w 0xfec0ff85990a2a 0x174c46b86630cc2 0x117432989090cd6 0xcf45af82ff1892) (w 0x2eb432f8837067e 0x163c39e872703da 0xd04381873b188e 0xd0c3a083290e66)) (q (w 0x305a068c9f70e52 0x34410c85a10aa6 0x2d7c17f8c4908ba 0x163c39e833f067a) (w 0x197c41b872703da 0x1ca45d686610d6a 0x1cec623832913ee 0x34639983430e82))) (q (q (w 0x1394238846d0c59 0x1cfc27686670b7e 0x199441b892f01a2 0x7b41fd8bad0cbe) (w 0x1cbc623858f0e4e 0xd0c3a087330e6a 0x1ce44fb87290e76 0x161c50f858a81a3)) (q (w 0x11ac075884684f7 0xd1c190431985c2 0x15c02c898a8833 0x110c0808b348863) (w 0x3e407f86e488e3 0x16fe2ff83668a47 0x1bdc006800f0dc9 0x722316c6f70012)))) (q (q (q (w 0x15ba330c00f0012 0x1c9e17c82f7184e 0x2d62420c84104ad 0x157c2c348478b26) (w 0x13de34184f693ef 0x2042341c3430b55 0x2cd63d88a1f8b26 0x305e3c685930f3d)) (q (w 0x311e07a80e30de1 0x19ea624c4a9036d 0x243ad467b83da 0x1bca625c00d001e) (w 0x31363688713031a 0x6560ca81910d75 0x1bac39580e50f51 0x2c166238b04989f))) (q (q (w 0x31460c081850da1 0x312a629c00d0021 0x23d412a4c4b8fde 0x3c004865c98ab) (w 0xdea62bc7fd001a 0xb8437c4c5986a2 0x2d360078b4c98b7 0x1bc62ec1ed124d)) (q (w 0x1b243d8872b01c6 0x22a41f64c5f8dd6 0x7b440948a984aa 0x27e44ca4c618f42) (w 0xf044114c63883e 0xef44114c658776 0x20443143b7876e 0x2041f84c67975a))))) (q (q (q (q (w 0x31ae07a82c098d3 0x1392636c1a706f9 0x31be2bc85338a66 0x221c2728553138d) (w 0x2134455898f0af2 0x31c61128c32938f 0xdaa639c02302dd 0x60c3794c7584d2)) (q (w 0xb6c0c1836898ef 0x31ee13e82c298f3 0x1efa63ec081124d 0x16443fc4c7f98ee) (w 0x1fe42c787f49903 0x1826304869a9907 0x1a6e27084dd0b09 0x26064c088290f8d))) (q (q (w 0x1ce2139c20f04e5 0x1532642c6f90306 0x25bc53e4c878516 0x9bc1be496f85b6) (w 0x26760ef899c9913 0x1cc2645c1ab02e1 0x156c0f94c8d80de 0x2aae1758aaa83e7)) (q (w 0x5ba199c333066d 0x2c6e09583379636 0x882647cbdb0af9 0x324612982570086) (w 0x227a649cb050e61 0x167c2954c95825e 0x60c378459f8af2 0x23a611488e8992f)))) (q (q (q (w 0x271264cc9490fb9 0x68c19b4c9b8252 0x153264ec3410256 0x4843884c9f884a) (w 0x12b625684049943 0x9b41d44ca38996 0x329e0cc86f0994b 0x1812654c18f0de1)) (q (w 0x1622655c34f06a6 0x132a656c56305fa 0x5e43784caf880a 0x66c3784cb18e22) (w 0xf40a64cb38d9e 0x176418489b2807b 0x187c63c414d82be 0x164c3f349b39072))) (q (q (w 0x32de16d8970996b 0x181265cc3fb10b5 0x146c5c84cbb86aa 0x32f630285930fce) (w 0xb0265fc51f133d 0x33060b980dd0d1e 0x24fa661c2fd06f5 0x1204265493f926a)) (q (w 0x132c2588480998b 0x300660087a8998f 0x94c664c2690fc9 0x332e0f6861f10ae) (w 0x221a666ccc906cd 0x187c66588bd061e 0x1ef43f488dd199a 0x27da46ec79303da)))))) (q (q (q (q (q (w 0x139466684eb05aa 0x17f442b898f0c3e 0x7b41878cc904a6 0x1f9c02e84cd0f26) (w 0x30043de88dd0b26 0x2e9a46ec7a90ef6 0x7b446e8cc912aa 0x1f8c3de877b0f26)) (q (w 0x1c442548c0091bb 0x1ef43d488dd0656 0x2e9e27687e491bb 0x1f9265dc3511975) (w 0x69c6604cc984c2 0x1d403587310d9e 0x9943f2406b80d2 0x5c664806b1376))) (q (q (w 0x1f7c3e7825904a6 0x1ae0f687e90eaa 0x11b431c86970ab9 0x13942bc857d03ca) (w 0x1a5e426898f08db 0x1ae0f6806b0581 0x22f4436869f08d9 0x1a5c2fe806b0c22)) (q (w 0x9e40f687e90b2e 0x164c5d3830f0d1e 0x1dec60087dd11ba 0x1ae3c987e90f52) (w 0x323a13ccc6d0d9d 0x7b415e88bd0d3e 0x1fa45d3877b0f26 0x96c12b406b80d6)))) (q (q (q (w 0x1e4c541806a88db 0x1d42db406b8fc6 0x32ec65e468f80f6 0x237a34bc2fd05fe) (w 0x2a0e2f589f70782 0x1ac2c987e70d2e 0x237460087a90fc2 0xa46064829080d7)) (q (w 0x1e4c34bc1ed0fc5 0x21e412a48dd8ef6 0x300424e806a974f 0x323e1418a4e80d7) (w 0x32f65d582ad0875 0x330615982af0b55 0x17ac4fb83c10469 0x27dc1e084b4846b))) (q (q (w 0xf042c444b58bd6 0x294c2b484fb1993 0x2ac61418ab09997 0x2eb225ac4b51969) (w 0x1a4e3498ccd9142 0x1fa42768ccf8a5e 0xfec3bd82690fc6 0x33343134cd18fca)) (q (w 0x12d266ac36b19a7 0x2294388836d05aa 0xfec6688cd50656 0x1f843bd87e504d2) (w 0x30043de87dd0f52 0x12d63de87dd1292 0xaae15582af0599 0x12d2452c28d15cd))))) (q (q (q (q (w 0x1cc225acc01093a 0x329c3de4949992e 0x325e2c787e695cf 0xbdc6558c890c09) (w 0x329e03584b505e6 0xdec1bf82711955 0x3222653c4b5194e 0xbcc17b86051976)) (q (w 0x32ea668c06b096a 0x33441bd837f04e2 0xb743844cbb896a 0x1ade35b827e99a3) (w 0x130a66bc5f10f1d 0x8f41b0486390c6 0x48a66cc321064e 0x962091c5b10b9a))) (q (q (w 0x21e60b185cd90f2 0x336e1c08385089d 0x2d60e180b50d6d 0x294235bc45d162d) (w 0xcea58bc0f5119e 0xe844b2433b8bca 0x15142a3810a8bcb 0xe6427c858a99bb)) (q (w 0xff41fd86d699bf 0x28d411d89d099c3 0x183630682be99c7 0x30fa672c24b1639) (w 0x11943764ce7887e 0xb6c075897099d3 0x10e41e0848499d7 0x25ba242c5890b0e)))) (q (q (q (w 0x2043944ced81d6 0x256c54c86e899df 0x256c4c286ec9533 0x110c5828be4930b) (w 0x33c62c7870097cb 0x58a679c58f0df9 0x33de0728cf58102 0x1dc267cccf30e01)) (q (w 0x343304cfb8b1e 0x2dc65b8865e8cc3 0x2d3267ec9251009 0x1cc4ab4b4d900a) (w 0x9a45264cff84ce 0x340e0e382cc9a03 0x2962682c0730d95 0x1a4c6804a59881e))) (q (q (w 0x2eb44f08a2a8d27 0x28ae134897293c3 0x206a667c3fb199d 0x21da683c71b0672) (w 0x221a684cbad1146 0x139a443c2590c1e 0x2f045ad48419082 0x8041784bc183da)) (q (w 0xdb412b8331066a 0xbc6300862706d6 0x136626c84d50aed 0x342e0f382d505a1) (w 0x31aa686c25706da 0x30a45274d0f9182 0x32560998c949a23 0x344e1b488771a0d)))))))) (q (q (q (q (q (q (q (w 0x34560068c290831 0x314e004800f18a5 0x345e36e858f0db1 0x206c68cc5910f65) (w 0x340e0e58d029a37 0x4be099812f0eb5 0x1622099c94b0585 0x2eb43ce494b987e)) (q (w 0x347645c8812987f 0x2ade4848653156d 0x13a25ffc1ed17fd 0xa1c1904d1f8742) (w 0x3346668871e9a43 0x348e24582dd1835 0x34004800f0ce1 0xd6c1ac8b589a4b))) (q (q (w 0x24007866e86b3 0x118c2864d27801a 0x374160450d8742 0x337e1268cde9a53) (w 0x161a695c2770585 0x34ac18f4d2d8ac6 0x2536208894c9a5f 0x1e92698c17f0e19)) (q (w 0x16443d24d338b26 0x34de11d86609a6b 0x58269ccb5b0e71 0x9c45ac4d3b8242) (w 0x1ec445c86c89a7b 0x1ecc61787b69a7f 0xd446134d418f62 0x34e43984d4386aa)))) (q (q (q (w 0x197c2ef890902c2 0x310439d4d398cd6 0x35162c888209883 0x2bcc3a04d478f6e) (w 0x76c0ef827495e7 0x352e040872a9a93 0x284a59dcb3b0f65 0x16443b84d4d82fe)) (q (w 0x164440f4d4f96b2 0x163c3da4d518b26 0x27ba3dacd510f72 0x1b7439087410242) (w 0x1ea24f7c5911036 0x32043d54ca19942 0x35461e781d29903 0x1cc439c850d0e7d))) (q (q (w 0x354e391872f0e76 0x1f1a644c33f1911 0x1bb26aac6fb033a 0x2eea6abc18b030a) (w 0x9bc3164bbb8316 0x35660c481850d76 0x5fe0c2817f0dbd 0x20046934bbf977e)) (q (w 0x33dc1fd8a0e9a4f 0xfec0908a10941f 0x1b7c37d86eb0102 0x1ecc2c988169423) (w 0x357665a87a89ab7 0x24546afc3a1101d 0x30ea507c081141e 0xbdc1798b5f05f2))))) (q (q (q (q (w 0x358e5d9872a9ac3 0x354e39585931aa5 0x21626b2c4750f6d 0x171c0884d6789da) (w 0x9bc63641118bbe 0x35ae33085569ad3 0x35be4738d6d9852 0x314a518c1a71461)) (q (w 0x66c35e46d38da6 0x35a20cac1950dbe 0x13b43e24c5386aa 0x1c0423a88209ae3) (w 0x35966b286ea9ae7 0x35d63808cf70e81 0x16443958cf70dd5 0x35de33585df1aea))) (q (q (w 0x1bf26bcc5910d91 0x35f63758d7b8b26 0x35fe38084650fd5 0x30ca538ca710e81) (w 0x2ea62c7873d1752 0x2d326c0c58f1009 0x309c6108d838b1e 0x2e826c2c33f0ee2)) (q (w 0x29126c3c271035a 0x76c104821307a2 0x35d43f54d8985ee 0x13041fd88489aeb) (w 0x30526c5c4bb097e 0x61435d4c158312 0x1be26c6cc150d7e 0x64438d4d8f88ca)))) (q (q (q (w 0x4ac1914d918df6 0x1b6c68e87e89b27 0x34d669a87cc9a3b 0x3660ab844101b1) (w 0x1ab26cac0dd18cd 0x9bc1bb4d97967a 0x33844314377835a 0xd5c3514d9990e6)) (q (w 0x366e35688fe8d47 0x2fc3c1850913f9 0xb3c08487838d66 0x12126cec28b186e) (w 0x6145074d9f8abe 0x9bc6244a0f88ca 0x31c26d0c37b06f2 0x8c4e44da3867e))) (q (q (w 0x369e040883e9b4b 0x9d26d4cc31149d 0x257c6d08a4f1862 0x36ae1a188e705f2) (w 0xd0c4738da11a21 0x36b605f84969a23 0x197c01c8b6f1b15 0x57c1f98839013e)) (q (w 0x1444c480dd155e 0x51c553826f00c6 0x125c08d8151036e 0x41453440398976) (w 0x274c01c83cf03aa 0xe620f89250d5a 0xb4422d802d1311 0x57c4308d8a80c7)))))) (q (q (q (q (q (w 0x299a0a3c4970236 0x10fc44448618866 0xe9c1c54a698a9a 0x318c22d8989154e) (w 0x107c4928a69058e 0xa3401c8c009b5f 0x6145078a4f0506 0x300417c8dae8073)) (q (w 0x300201cca0f0072 0x1adc4114daf941e 0x2dbc0af83ab1072 0x35444c581470236) (w 0x18c06e810501fa 0x36bc35bc2f7083e 0x329a01cc1850072 0x11fc27d4ca7835a))) (q (q (w 0x36be17c8a810b0e 0x36c617986ad0e4d 0x161a1bbc35306ed 0xb44031820d17ae) (w 0x6b43b04db3859e 0x1c9e17987268ec3 0x1c9c51e86b71b39 0xe435bc28b1b46)) (q (w 0x46c5144039830a 0x36de2c888b29b6b 0x36e66b285911ae5 0x1faa6c1cd830ee1) (w 0x163c40b4c97992e 0xb459c4dbb9036 0x116450ec6b3143a 0x1ed259cc45d08ae)))) (q (q (q (w 0x163c40e4dbd8072 0x218a6e0c8211b7f 0x370e040886387f6 0x30c451a4dc58fca) (w 0x23ac5f04dc79852 0x20325f0cdc7059a 0x11b41bc4d819b02 0x6dc335834111ae)) (q (w 0x21cc6708a9f0986 0x36046e3446d8976 0x36d41904d81949e 0x360c6dd833f07f6) (w 0x6146c082f3058e 0x61406e8d9901ba 0x28d26c0c0391b7a 0x79c6c1846d04de))) (q (q (w 0x28d652782d10502 0x177c0b0811b1449 0x2041fd84c30cd6 0x28d41798d831b76) (w 0x36046de8039030a 0xe3c1e08a36946b 0x293c1408a4509f6 0xa046c14a3785f2)) (q (w 0x36d61fd8dba9b03 0x32fe5a38d51197d 0x13440ec8dc5020a 0x3f40e9822901ba) (w 0x371e06e8dc5020a 0xa241bc8317197d 0xb4416781f70412 0x134417b81d91b8e))))) (q (q (q (q (w 0x6145078dbd146a 0x163c3f54a358072 0x197c1fe8b7a997f 0x36fe6df8d7296f7) (w 0x11d46de8039146e 0x2a741bc4dc7946a 0xbdc22e8d890b12 0x28d423a8dc71b7e)) (q (w 0x26ba01cc0391b7a 0x18a51ac6ad0012 0x246154dbd883e 0x27d467a4c2b801a) (w 0xd546d04dbf81ba 0x37260c28dbe9b8f 0xde469c83571941 0x2041fd82090986))) (q (q (w 0x371c6de87e50c0a 0xb3c14182d10976 0xa9e1aa82a69943 0x32826e5c9f10f65) (w 0x372401c8a0f030a 0x115c55a845a9943 0x37362af8baa956b 0x1f8c3f28cb90fd1)) (q (w 0x116c1dc88de9b9f 0x374620f892508ae 0xbe46e780391b92 0x6145078ca105aa) (w 0x372663388489943 0x37422e84bb0bd6 0x373c17c8dc89b9f 0xde26e4c0dd0976)))) (q (q (q (w 0x373e1668a4f0412 0x12ec2f58dbd17b5 0x37445ed4dd388ba 0x374625d8dd305f2) (w 0xe40c28ca11b92 0x36bc15682949943 0x36cc03186b3149e 0x164c60c4daf9b7e)) (q (w 0x24bc12b852b1a96 0x19ac3328dcb11ae 0x16ac12d84bf0a22 0x2f5c14a835117f6) (w 0xb4403181e70d66 0x36be6d78dbf059e 0x2d322b5c56b054d 0xbdc2b58db3908e))) (q (q (w 0x35746d782f305f2 0x293c00382949b5f 0x15a45f1820d1252 0x20726dfcbcf0b12) (w 0x36fa6e4cd650b26 0x117423a8dc905f2 0xe450781851b5e 0x30dc0e44ca19942)) (q (w 0x27f433086b305ee 0x239c6d185091562 0x30cc145832100ae 0xe46508ab18686) (w 0x79c104846c9b5f 0x11b616782d11862 0x9c461881fb17c1 0x37146cc810501fa))))))) (q (q (q (q (q (q (w 0xbe44af846d01ba 0x36a20fdc34311ce 0x3746cc8be184e2 0xd0c4738bb108da) (w 0xbcc17b8d6c88db 0xd0c473887508da 0x54451241fb83f6 0x293c6188c29036e)) (q (w 0x257c3628bcf0426 0x35b61a188e705f2 0xb3c16882091851 0x36661a188e71762) (w 0xbcc51ac2f71469 0x212443a8d951b32 0x12ec0fd845d1ada 0xd0c4738a0f030a))) (q (q (w 0xe66d780391942 0xa0c5af41fb978a 0x1cdc46f4849949e 0xbe44fb85eb0782) (w 0x7ec01c872b1766 0x5dc5198bbe941f 0x30543b086be9467 0x93c18a4c15977e)) (q (w 0x9dc297811b09ca 0x24bc24b84cd0652 0x16ac2a685c3106e 0x197c3328d510a92) (w 0x3f408285530cd6 0x18c3a284c30a22 0x212420f83fb0432 0x1cac25d8dc71aa6)))) (q (q (q (w 0x7ec39d84ed08ea 0xe4507873f0e72 0x1cea0fdc1fb1466 0xbdc5af8c151972) (w 0x1cfc0fd82d505e6 0x2ecc01c8739141e 0x2b5a0fdc0390e56 0xc8418f82cf017e)) (q (w 0x29c41458c3701a2 0x93e01c81fb0976 0x2ea218ac34106f5 0xbcc17b8b5f067e) (w 0x7ec01c8741049e 0x34441388c48849f 0x12ec1a1837b1762 0x130c29d865e8b87))) (q (q (w 0x170c127484987f6 0x7ec1278d6103f6 0x164438040398072 0x93e01c81fb8dd6) (w 0x257a2e1c24704e9 0x14ba507cd49056e 0x28ce276840304d6 0x274c1388c8f06bd)) (q (w 0x2f8a538c37b06fe 0x1aea56bca4f1806 0xde4351825b106a 0x12a41274ba986ae) (w 0x28446ca8dd09767 0x1bec5d986e102fe 0x1bac6bd824f0072 0x9ac42c424f8072))))) (q (q (q (q (w 0x1c0435b8cf290b3 0x18b235bc24f0072 0x2ece17982f70ec2 0x1aec5d98315049d) (w 0x1adc0bb818902fe 0x2d4c560417f8072 0xc5644682548313 0x2b3a35bc7171a49)) (q (w 0x2ec413a823b02a2 0x22361a1837b036e 0x5dc5e7845d08d9 0x93c0bf834306f6) (w 0x11c057812288db 0x2ea40b0816303de 0x1a5446b85df04ae 0x1be423686ff1466))) (q (q (w 0x1bc44682130df6 0x1bbc0db86bb0292 0xc1c01c84bb0dc6 0xdec0bb8bb104b6) (w 0x48e127817f0686 0x87408d80810629 0x48c61885570642 0x2ec41bd825b02ee)) (q (w 0x5fc127834311ce 0xbdc61d862c8247 0x5fc09182f305f2 0xe4370824f0072) (w 0x48e0818dbc8073 0x5fe37d84650fc9 0x2d5c0948b9702e1 0xdec1a985870a86)))) (q (q (q (w 0xf1c1c5424f8346 0x102c1d6824f090e 0x3fc52d81dd0422 0x12ec10482d10206) (w 0x68c54f837f0426 0x34fc3d442118072 0x1fac45c8814849f 0x242412785910dba)) (q (w 0x65467084c30cbe 0x11943d442118422 0x8446bf85910dd6 0x161a108c0390246) (w 0x206a1d6ca45141e 0x1ed2205c6dd10b2 0x301c68142118422 0x11b60b781730252))) (q (q (w 0x1edc3d884030ccd 0x121e2c886c90f66 0x102e40d8c0f0815 0x2f442364487890e) (w 0x11b60d38c9b150a 0x9bc1af828312b9 0x11b40d3837b06fe 0x2cda108c0390422)) (q (w 0x3fc54b446d8106 0x19b42c788b28a87 0x84610887b4911b 0x25760e682c716c9) (w 0x2574507c12d02dd 0x68c604821105f2 0xd4c393495d8072 0x5c4163804d01b2)))))) (q (q (q (q (q (w 0x3024179812902de 0x3fc5074a5b8346 0x68c1088a5b12ba 0x2f6c243495d8072) (w 0xe425d8103141f 0x8444ae819505f2 0x283e25d8a0e94b7 0x296c47e828d135d)) (q (w 0x4fc4928c62953f 0x6545074925883e 0x296c54f8925141f 0x8444ae82f90072) (w 0x33421c8ab4924b 0x3fc25d8a5b883e 0xbe401c8925141e 0x2dd2492c95d0422))) (q (q (w 0x36c24aec0071252 0x24143ae82f703aa 0x24940d3854308da 0x5ca108c2110072) (w 0x1d76081895d1696 0x360a108c2110f69 0x1cc36d492584de 0x2a7e03986d8941f)) (q (w 0xd6259bc2bb17c9 0x329c25a4359869a 0x15ae0ef856a96cb 0x307a5bac1a11935) (w 0x77c0324b978182 0x2ea66ac8d5680cb 0x23925d9c00b0311 0x70c4dd48e58722)))) (q (q (q (w 0x26ee17c8a448387 0x10ea522c4930645 0x24b465e443b925a 0x4460c0811097a3) (w 0x16a26ec4dd17b9 0x68c50d405b831a 0x1960d1806497bb 0x23925f2cbb30f69)) (q (w 0x2f9444648e5877a 0x300e1fe83ec911b 0x340a60ac05516a9 0x2a140b38c37145e) (w 0x31c260fc28b059e 0xa2c60f872706e2 0x3fc07c888c983f 0x223601c8211183e))) (q (q (w 0x5d46038be5010d 0xe460f81a7111a 0x3e40e4488d8422 0x5044464c3181fe) (w 0x3602446c0390422 0xbdc0a08321144a 0x84460f888d06e2 0x72c193488d8072)) (q (w 0x22ec0118c151862 0x323e0a0817102de 0x326e01c8211111a 0x340c650c13d145d) (w 0xe464d8a85186e 0x6443724ca78422 0x30d46194cbd8ce2 0x326c1458727067e))))) (q (q (q (q (w 0x2236108888d194e 0x1545128b31133d 0x221460381c700a6 0xb4416782890282) (w 0x5045124c358206 0x30d417b82f31b06 0x30d644682110072 0xa2c1678da30e4d)) (q (w 0x8444468103186a 0x2e8c33742118072 0x223637280110d12 0xc8414084ff16c1) (w 0x5041088343159e 0x25845ab4c358072 0x824109858712ce 0xc8467186610512))) (q (q (w 0x2ec41a188e7159e 0x2ec461a8d490282 0x258601c81a70422 0x2b844b3c2410cc1) (w 0xbdc17982f916c2 0xd0c473803912c2 0x1ab46b549618422 0xbdc1798c3b186b)) (q (w 0x239c4b0837b0d8a 0x359a4b0c2110686 0x1ec43db86c904d6 0x28cc4084c9b8f66) (w 0x24bc36c8817103a 0x338426186650b26 0x5dc4b08ca79936 0x12ec01c8bdb034e)))) (q (q (q (w 0x1b240cd86ea9a23 0x36cc1048be29a4b 0xd441bf89610ad6 0x34461088d1106f6) (w 0x344417b82f31b65 0x34464b082110ad6 0x34fe1a88d4917f5 0x164c36c88b91021)) (q (w 0x197c484824f1aba 0x36fc670845d0986 0xbe44b08039034e 0x2b5a127c2111a22) (w 0xdfc1a88be30412 0x93a6acc2f90d8a 0x25846888d5902ee 0xa2c501424f8422))) (q (q (w 0x143436a49618686 0x1b3c36b86cd0d82 0xc2c189805a8d83 0x1cc1f782550746) (w 0x1be43e9875f0e32 0x235c519885909e6 0x197c484866b0ba6 0x34462618665125e)) (q (w 0x34446acc8b9101d 0x3446261865f1212 0x35863f28a330fc5 0x35846ac826b1a21) (w 0x213468e84d90d82 0x19943318909125e 0x326c67084c30cbe 0x5dc29884bb17b6)))))))))) (q (q (q (q (q (w 0x93c4b081a70346 0x367a26cc0390422 0x93c25d84d905f2 0x18ac2f744d98422) (w 0xe8c0fa821f0796 0xfbc12b825507aa 0x2f520fac07307da 0xbcc62c421f84e2)) (q (w 0x17be60881948747 0x216426484f303e9 0x35846ac826b1466 0x24244978d1d0d82) (w 0x19ac32f866511ae 0x7d66708c9b0986 0x2424426857b1a39 0x154c25e865f0cc6))) (q (q (w 0xd5c1be8275054e 0x17bc16a82f7032a 0x14c415d8ce103ea 0x13641278bdb1562) (w 0x7d625d80390422 0x19740de861d0a19 0x306c693895d08da 0x150c65d8c53043e)) (q (w 0x14c401c8ab103ea 0x84426c83a3049e 0xbe411a837e837b 0x84412784d9037a) (w 0x30ec51a8d98837b 0x329a0fac34311ce 0x69c69f81f502ee 0x8440de80390206)))) (q (q (q (w 0x69c69f81f51672 0x8440de80390206 0x107c52d898883eb 0x40c25d81f5049f) (w 0x338a0fac039037a 0x40c6cc84d98282 0x2c0628b8c89e7 0xb3c2798295000e)) (q (w 0x69c69f810305f2 0x7d417c82d11b9a 0xe40de81030422 0x91c5c28aa483eb) (w 0x2d84599837b06fa 0x1ae214ac3a30686 0x5cc3ae8b4b05ee 0x40c0b982950206))) (q (q (w 0x1ae460388fc852b 0x40c0b7817300a2 0x18ae20f86c28bdf 0x5bc0b9805111fa) (w 0xa54360c95d0206 0x17bc17c85ef05ee 0xe410881bd03ea 0x156417684008073)) (q (w 0x15f4295852f0ab6 0x16443d541bd8aee 0x8460058c1483eb 0x1eaa14ac1ab1905) (w 0x18fc5ad42ed8b26 0x1cc2adc52f0803 0x304c3f888430c7f 0x1fcc3aec6d1104a))))) (w 0xe40d581a70fba 0x258601c8c8292bb 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864568328255403278342),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(20,68915671629080378624761991),(28,106115153797167),(30,85835946946058649289744395),(45,386577385510921004679042050606237191643142),(46,1139547611231699126),(49,968389380955103382),(50,7121258451406152687760),(53,117660227911766),(54,1504258905759424519),(68,10604380303),(69,544988885588344857),(80,62871522110316105037914252),(90,282270278373146871828672757766),(102,133605160050823),(104,8265010643666361106462),(105,46),(106,87421509361679),(108,56826155070416369027793036),(133,1121530463943147702),(136,1072082975572320985181528924174),(145,1094492919300546719),(146,123615100178952994481725446),(151,8264983604474263158880),(153,16624574905800796888285198),(163,74961149358398420033986582),(166,151046518514938761147261861910),(191,117655261159513),(196,1089988770118385803),(202,85771571437601),(222,4193041013739506657534169685653457884810518545),(225,2028404386284037923462673126735878),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,23757471843),(249,2535600817311252396811032652480546),(250,123157785583712),(252,12215189671),(253,16912957464),(254,12215181446),(264,1089988770118361227),(267,136905573990569),(268,4169450606599229603872),(271,869295344739156113),(272,1342104577746755594),(279,16616688737389691836617105506075492358),(282,1139547611231355057),(294,139104932790485),(295,1117026313284804758),(313,105565532856492),(316,64684652639368610373615632),(317,9298280542513306992820),(319,11289920815357093109778),(328,950361788171845811),(329,1089971177462849682),(330,9298248990373115584608),(339,139104597057709),(341,103916131229862),(356,6899906535768877908119),(374,123157785501792),(376,4772522824638343840398824986836989585221943310),(394,14508844018487257410519054),(396,4464580488031405129753),(406,1134992872366907451),(407,7084252354570109820987),(409,123617277192009961460531234),(411,846779545021571226),(413,2515266397298923014271456770277404),(428,1139514620849135674),(443,869295894763380881),(453,15302459549),(463,11474311710845455228953),(465,1139516820879220896),(466,1950157048700657686),(468,1657386792259026961),(470,623997044361371742119478616208),(475,133605092892873),(485,181424519471114),(488,1094477526137757862),(497,435806883542358030672054009992),(512,1661884893187670030),(514,1026944424327389329),(517,623996738513868558472355110944),(518,711635268088307742),(523,1522279351851835410),(524,1139513522210095258),(536,133605092581515),(537,133605831155925),(539,1135041812513841332),(541,9298280542510085734567),(566,87971601719435),(568,968361341193633816),(571,1026944424662982860),(572,1121521666105204940),(576,1121521666642092236),(578,1121530462667980984),(579,623996740063485132656504856608),(580,1117016417008984224),(581,819754099772031030),(593,826974172487537723501651214402),(597,139103523578056),(598,1026944424125636753),(599,3481903),(602,117660630597718),(603,136354476007629),(612,34156139337730741036646417),(615,16645005501),(616,1982691),(619,2535581007851665260734022372622370),(620,869297544769151135),(622,1049462422732726427),(623,4169279430226541232145),(633,76472491059874535176593567),(634,13282196222757367775272),(635,2434166482744992868098160277864488),(637,15638003880),(646,299615948062349128209197973538),(651,307042076661049923723839471650),(655,138554371571884),(656,4464634536726706454560),(657,824246153117777944),(658,1008906378531954727),(660,1616854395612930118),(665,13208395741161340067878),(668,93696068076206599713513494),(669,15237528576022754820183),(673,824246703410520199),(679,9003105612983786889371),(682,13872496542212319518776),(683,1139516821147631786),(685,34155991790799201516257294),(686,13724936101522781667380),(688,1121529913046376658),(691,139104932765880),(693,1139547061408506029),(694,1135041812513849524),(695,9298276039463032750258),(697,972895730502123655),(705,4169401058205691543566),(714,224308694499386),(719,7627097172625338603273428251639856),(726,14351864145614343323654),(727,1008893738108371040),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,1508763056686546982),(735,19647258430254539801411598),(736,3514655),(737,130304007536784),(738,3318025),(739,3547409),(740,3449113),(741,3547417),(742,1292558934397468686),(743,111228296694536228559487056),(744,3416349),(745,3547421),(746,3023135),(750,9150593972441799458873),(751,3547423),(752,14499591230488700059682),(753,14647165183078376472610),(754,13208332681419566800943),(755,217711624732730),(756,219910647988282),(757,1139547611231617208),(758,299615645461932312131952443417),(759,968375087236645023),(760,10551929453568162258958),(761,3186987),(762,3219755),(765,2629935),(767,1445681871819423758),(769,34155991687194967395319822),(770,963869287847886934),(772,3055923),(773,3187043),(774,1589801458478759958),(775,2548015),(778,3547447),(780,13872496542762075086873),(781,1117010367546597430),(782,80273610948675),(788,3547457),(789,133605092352135),(790,98967590600728),(791,14647165200672710262850),(792,3252579),(793,14942313105852063088706),(794,15052993570294320398402),(795,3187019),(796,3285347),(799,279805884750227058821180022801),(801,2951812335760220307470),(802,3514703),(804,3187027),(805,1504383700329660486),(806,3318099),(808,711649014735487006),(809,3383639),(810,3449175),(812,3514711),(814,80273610948710),(816,1026919682631098536),(819,37783396483986388673036368),(820,12322934004627232448586),(822,1089951383434608754),(823,80273610948720),(824,702641815480746012),(827,36271648796553706417479720),(828,2941263),(829,31435871654542306642878486),(833,1139544861982597307),(835,103366643654795),(836,1116972981198831736),(839,122406174417886809864421391),(840,9298226478424037605530),(841,4169450602748791087136),(843,963817602948653095),(844,1819518576525467666),(845,16711983320),(846,4316799350066922192914),(848,1896081971361808440),(849,1139516820946133137),(853,837771247530205330),(854,1026919683100868776),(855,11806208973589243494429),(856,963870385950048399),(857,14161469587),(858,3416445),(859,810742502202245148),(860,828762947488833683),(864,8966085994359316283551),(865,118211594018951),(866,1121502422705299616),(873,810742502202146832),(882,80273610948632),(898,2730433392477196206094),(899,134156727894231),(914,125358889853128),(915,76171292622637906039029932),(929,133603213631627),(930,36574286156395326617550880),(932,819735405792378934),(934,837749804301860922),(936,864771402066083904),(937,1022417731398590602),(939,14315123807345938333762),(941,1008886590141939808),(942,74961665606032505902391343),(944,106114483200145),(946,1094493471136735379),(948,1445722007819452472),(950,299615645461891771489036132384),(952,1135006073687965820),(954,133604220297363),(959,851282596369686674),(960,869298093987979421),(961,1094477526070386835),(962,1661881594719895584),(986,16913416378),(1041,133605160050886),(1042,1008885488952279089),(1043,1639378441399271468),(1044,105562780868657),(1045,1504264404458881094),(1046,196819561537603),(1047,196819561537571),(1048,15302598865),(1049,111228259602855062919766096),(1050,11142049619144025038865),(1051,3383655),(1052,3383583),(1053,2629919),(1054,1445673074652561430),(1055,31133086873864435977625614),(1056,31435871654537908059422734),(1057,1117015860474355808),(1058,136354475065433),(1059,837768498281513075),(1060,284760365027428267926410158112),(1061,1292568830941724704),(1062,3449209),(1063,12987052816778589241376),(1064,1661894789933236280),(1065,1697919188905623600),(1066,1117015867454554321),(1067,3383599),(1068,34155991763778151293124625),(1069,299615645461932312132019552281),(1070,36574286124865180886564896),(1071,13872496542763753201752),(1072,9298276039463033053394),(1073,34155733468797935313666062),(1074,123159664599129),(1075,13577348635934461657136),(1076,36573843430029008950460454),(1077,79171683098705),(1078,3481959),(1079,7084261359569871495198),(1080,11142297321521979711530),(1081,86871082655759),(1082,1139547061408456877),(1083,11806425149669892284448),(1084,14206428078128464511811598),(1085,702623118883528763),(1086,864744459064320017),(1087,7464798280505647068122456495882272),(1088,1020099166546597742856454406176),(1089,1094477525801844870),(1090,968374535870169230),(1091,299601136580997818180438376462),(1092,1135043461982617785),(1093,118211527385238),(1094,614062390591248413966297997360),(1095,10551974489564368805902),(1096,34155991790804699544371238),(1097,139104596893867),(1098,1013416029701980302),(1099,105561438552128),(1100,1139547611231568050),(1101,19647258394216945615552526),(1102,1139513522008596634),(1103,963850593868234838),(1104,3514721),(1105,2892097),(1106,133605830877331),(1107,3481935),(1108,2951812344557387202574),(1109,3449143),(1110,157786428801056),(1111,8264992611671437213754),(1112,3579028674007930372125),(1113,1134987379708313724),(1114,9298010295745849467036),(1115,76169447916704787734986908),(1116,12322888965331752443921),(1117,824246703410593939),(1118,3383607),(1119,1445722008624758840),(1120,2629943),(1121,19647073926779507122053142),(1122,2810167),(1123,1292563883072208918),(1124,2810143),(1125,26599578080260235488083990),(1126,3088727),(1127,1292563883072307222),(1128,824256599552082054),(1129,1292563332980850710),(1130,837756402579406875),(1131,3547439),(1132,3247018815225808371782),(1133,12359863512773765292057),(1134,117659958689831),(1135,16980410568),(1136,9150593984536427307062),(1137,188572754444368),(1138,1135044011537080521),(1139,16980418748),(1140,12617998475),(1141,869297544769192109),(1142,133606032556210),(1143,16309330098),(1144,1139516821147631770),(1145,842270997591875723),(1146,2892079),(1147,3579064702805016444960),(1148,102815008735374),(1149,118761685434515),(1150,824241204979908742),(1151,1139547611231699122),(1152,19647258394225192422604814),(1153,118208238706835),(1154,100616052662419),(1155,9150301218122102784120),(1156,3383631),(1157,2892111),(1158,3579064711052024610830),(1159,2941271),(1160,1139547611231748312),(1161,2744607),(1162,26599578080260235488075790),(1163,869297544366366874),(1164,1135007723425087518),(1165,837755299443515453),(1166,8929061886975671803965),(1167,1139547609419415733),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1170,76171255729147009438122129),(1171,14508844000472858901004302),(1172,11275657350),(1173,837756402579324955),(1174,16711983288),(1175,3481969),(1176,1914091971019407408),(1177,1540287703315832914),(1178,136351858475181),(1179,11806208971939372072977),(1180,13557252179),(1181,1026938926702100680),(1182,103366642786347),(1183,76171477072064794515128476),(1184,12618090908207934595091),(1185,102816753819802),(1186,102815075917966),(1187,869282149794267286),(1188,963857187447775265),(1189,623997043402050974995499638963),(1190,156546505898354161178027518096747805097990),(1191,2028404384168011861222355525255174),(1192,13872496542762679066649),(1193,1117015859333111863),(1194,963817603619823671),(1195,19647258394225192691040270),(1196,1135030265561317532),(1197,136343804387383),(1198,74961296891865900722151471),(1199,1121502422705299632),(1200,9298249007417693495343),(1201,9150454358654328373421),(1202,13208332681418425950255),(1203,1067478468093370536),(1204,13872496541113814548536),(1205,1008906378532102201),(1206,118211057508499),(1207,279794095952431733781381193750),(1208,19647258430258388293386262),(1209,864777994169081871),(1210,102816283967647),(1211,160949132097932079029763121166),(1212,1013416029702013078),(1213,65591900464948588764602508),(1214,68915671624569631903293594),(1215,9664208945),(1216,105562780344367),(1217,977398781112328392),(1218,136352327213111),(1219,118211594076303),(1220,118211594076294),(1221,133605092835482),(1222,9298023808193998954652),(1223,3449191),(1224,125359426838728),(1225,118211594215559),(1226,1026938926634991766),(1227,8412728725739308417174),(1228,7084297404314104045593),(1229,134702725243050),(1230,136352328261805),(1231,133056746307754),(1232,8412728725738905714838),(1233,76171514217785310278516936),(1234,15302664392),(1235,6288294749438710112992674367979542),(1236,1121530462936432840),(1237,1121515066820534441),(1238,14094123147),(1239,100617260548230),(1240,824246703410536582),(1241,10588723865274101784601),(1242,106115020226720),(1243,106115020095632),(1244,7121280982050149761170),(1245,76171514204269011489185972),(1246,1950076232918024206),(1247,1116994424628740273),(1248,9150454358654328406176),(1249,9298280542513307254996),(1250,720663361889640587),(1251,8539496118570289373311757392994342),(1252,1094477526070509718),(1253,123709555318944),(1254,1094477526070542490),(1255,869298094457823392),(1256,869297544030929050),(1257,106115221528736),(1258,9335174022963675136160),(1259,30239724199960),(1260,1121530462131003561),(1261,1013397337668722827),(1262,954875282531164297),(1263,13209463093723271061574),(1264,508966138500882464),(1265,133605160050838),(1266,16309305557),(1267,1585320400987095065),(1268,1121530462063894697),(1269,118211594494102),(1270,819734300642762767),(1271,76168156509489641898336288),(1272,118211660873787),(1273,923334690366144648),(1274,157786428866592),(1275,1139547611231748280),(1276,14094540954),(1277,16926990841650492131713038),(1278,1094498968359362743),(1279,16926990841650492131688462),(1280,11806479192865420607517),(1281,103366643826847),(1282,1022428728394137754),(1283,1022432576684834975),(1284,76171514204260215396171936),(1285,508960090112999438),(1286,29319698144468883111936022),(1287,1116971880478531599),(1288,460560846300191125707820359704),(1289,10551803340134145040406),(1290,106115490054193),(1291,702640708921843736),(1292,1099011914909311159),(1293,87971601817742),(1294,8929174500610688868502),(1295,16241180731),(1296,3579064711052293357600),(1297,26296202859679909463449614),(1298,106115422855322),(1299,13023793146800791306265),(1300,29319698112917294823981078),(1301,7084261355171288047631),(1302,26599578080272879938953242),(1303,1094477526070411403),(1304,869295894494961809),(1305,111225640025575111036100625),(1307,76171514204247570609791144),(1308,869291496448458889),(1309,100953275899622720009322576),(1310,1094477526137757864),(1311,235851754438736),(1312,118761685926023),(1313,1139541010403377306),(1314,111613048217770),(1315,118761685926088),(1316,109413756493959),(1317,1121523865061089449),(1318,1657386792527863856),(1319,101167352135848),(1320,10551929453568162258970),(1321,1139547610493149365),(1322,13208413754460270772294),(1323,824256049930616982),(1324,1589886672844808214),(1326,950360688727310483),(1327,15638003879),(1328,1612413468148555846),(1329,3579064714900986707990),(1330,184174707867680),(1331,9298276039463033012434),(1332,9298276039461959049394),(1333,436893149286367246),(1334,869297544366383261),(1335,115462278439051),(1336,5111768917316847455612533420032145),(1337,3579060207452397232153),(1338,11437373169657520209951),(1339,87971601760395),(1340,1288047087694594065),(1341,8929070911221921120426),(1342,96718234826095207838384153),(1343,1504264404458881038),(1344,1121530462130938039),(1345,1139547611231715512),(1346,1094475876803010707),(1347,828762948696940713),(1348,136904500322521),(1349,968361341394993287),(1350,247605539200120032794440384522),(1351,842273746773524627),(1352,118761685827607),(1353,819742553758736438),(1354,1116992769119412278),(1355,720663361621205127),(1356,136351656190009),(1357,7626953570371634206016490371997718),(1358,16443654333),(1359,1089950282311655439),(1360,87971601793047),(1361,34155991687204313848217632),(1363,837756402579759239),(1364,3579064702804949336093),(1365,11806461196059701379097),(1366,2908499),(1367,3579028655864109285398),(1368,1139544309341053111),(1369,1139547610224992471),(1370,9150593985088197378198),(1371,8376917447770183825685918350065698),(1372,5030639288272559713689123910205587),(1373,227054520418318),(1374,3579064702805016510496),(1375,1094492920508293259),(1376,14094393483),(1377,1103514961828012178),(1378,102815075917974),(1379,1135043461982617789),(1380,827043987806001474250431717394),(1381,12618099930801560543254),(1382,1950141653927059482),(1383,1139516821147566234),(1384,3579064714901120614422),(1385,118211594469399),(1386,103366643826845),(1387,8929061902373466046632),(1388,118211593429015),(1389,1089975025887764626),(1390,73146911988722182323912850),(1391,8929066404872709161106),(1392,103366643761311),(1393,1121529911972421813),(1394,819708462119526429),(1395,963875879145185297),(1396,819690869933482013),(1397,10551785325185745502233),(1398,1094478076094898330),(1399,102816283836555),(1400,102266796220470),(1401,9298167906338033598497),(1402,1445681871819456526),(1403,125359426699421),(1404,122105197422654854925770786),(1405,115462278439071),(1406,102816485294234),(1407,1094478076094660755),(1408,103366643761309),(1409,1139513521471725722),(1410,117659958239255),(1411,1013412731167154318),(1412,1094478076094881962),(1413,1504263854031978510),(1414,869295895300268189),(1415,7121294492848293650486),(1416,73450582312183234219262006),(1417,869295894964723857),(1418,117659959222411),(1419,26296202859679909463449626),(1420,1008906933858443360),(1421,846779545021571229),(1422,9298023808193931870364),(1423,67707778714526292569571424),(1424,98416425255046),(1425,8966135548799832473746),(1426,118207567519878),(1427,133605831139506),(1428,133605831139509),(1429,8966135551548611543186),(1430,1026940026146586778),(1431,73147133372170714242826386),(1432,16913375404),(1433,968376734960574611),(1434,16241868902),(1435,86867257516055),(1437,837748699420827695),(1438,15369437304),(1439,1445681871819456550),(1440,128107534688406),(1441,1445686270402904102),(1442,968385533603700886),(1443,15168282794),(1444,138554371571901),(1446,1089970077414260850),(1447,116009148244110),(1448,824246153117778006),(1449,133055269986450),(1450,8929188013058905227403),(1451,828762947891486858),(1452,837768498281513018),(1453,1504258906229702670),(1454,846779545692659851),(1455,810742502202261534),(1456,9335169527061367193780),(1457,864790096045736000),(1458,963872585375948886),(1459,7084391984856363483200),(1460,111063292403859),(1461,117660629655616),(1462,102816753819818),(1463,1121514518809747640),(1464,1589827849979445286),(1465,76473487157030168680571050),(1466,87421711687819),(1467,299615645461932298936269348881),(1468,36574175471427282584936465),(1469,1589823999741927438),(1470,968361891486474387),(1471,1094492917018550406),(1472,7932924197847889428614),(1473,9187505475537685807239),(1474,7932924197847889485967),(1475,968383331963191431),(1476,73146948904731627220058258),(1477,5866758252255289360518),(1478,6604650535400831533190),(1479,1094492917286953099),(1480,1139547611231781052),(1481,100061397180470),(1482,9298176950372001988747),(1483,103366643605651),(1484,6715263390865646919705),(1485,819734300642893839),(1486,869297544769216672),(1487,3579060207452397182998),(1488,1121502421899878560),(1489,36574175493945280184918033),(1490,7969961829223346978962),(1491,1292559484488859662),(1492,6641625096034969722911),(1493,136905573728423),(1494,193521630584864),(1495,13577348635934797389872),(1496,1139516821147680944),(1497,133055269789835),(1498,711604479078096926),(1499,819741997962567710),(1500,1139547610761617589),(1501,86867928686625),(1502,9335174003719671251113),(1503,86871888371745),(1504,31133049948863736691679246),(1505,138549068783646),(1506,138550948642846),(1507,9187347846252058771629),(1508,1121502422369714342),(1509,1116994968142667834),(1510,9150242661980829327447),(1511,1121523865061171383),(1512,9298280542510085726375),(1513,136354474958935),(1515,134704335896755),(1516,1914091971019145233),(1517,136354475982937),(1518,106113543676046),(1519,128107601912018),(1520,68915893003520612515586193),(1521,8929061902373466046630),(1522,138554707198091),(1523,7932942225441410891910),(1524,837701420219359255),(1525,846779546430816403),(1526,136904567423190),(1527,100062068351030),(1528,7121262966551994310710),(1529,8412728725739174199456),(1530,1585329197751664672),(1531,125359426838743),(1532,1139516820879220912),(1533,869298094457921712),(1534,75264635309063060177035447),(1535,13208337187767973240879),(1536,138552827920470),(1537,1504255606821888014),(1538,138546787311687),(1539,101167351849095),(1540,824246703410618515),(1541,7084252339176946802713),(1542,7121168378860896133150),(1543,1135043453861634153),(1544,1139516820946149533),(1545,1008885488952279121),(1547,133053390700598),(1548,1117025756146180201),(1549,1116991675178483832),(1550,819742004003135622),(1551,76171292622639005550518431),(1552,76171477315281164759933111),(1553,711635267551420446),(1554,1094477526137757873),(1555,124806650757288),(1556,8412557571359201657000),(1557,1026919682631073959),(1558,1089950282312196177),(1559,13872496542763753201720),(1560,824252750724522122),(1561,1094478076094898346),(1562,76472970675220451356410024),(1563,1094477526137757831),(1564,75263934283211826116313222),(1566,102815746203699),(1567,1585367130902544416),(1568,711647909250457630),(1569,968375087236792467),(1570,968375087236694151),(1571,117651435413527),(1572,1139533861832867984),(1573,1008905284121591904),(1574,1008892088102420513),(1575,963872585442344983),(1576,1008885483583037465),(1578,1589797059895312398),(1579,98967590600806),(1581,66527299051575),(1582,255032272593907155633241767950),(1583,460561452496959772361404833824),(1584,1116992771199459367),(1585,1094500068206264470),(1586,133606300901577),(1587,4169401035662884593686),(1588,1504242962169978911),(1589,11437373169657520111647),(1590,869298093987979409),(1591,931039112868091513011654033446),(1592,1094478076094898349),(1593,720663361889624199),(1594,11806425149670160719904),(1595,1008859097451470879),(1596,11806208974138932191257),(1597,11437247068317056942099),(1598,1771099121151472033814),(1599,1008911876089978911),(1600,138553499009120),(1601,138554707279968),(1602,86868264230945),(1603,1099011913835569335),(1604,869297544030847121),(1605,1013416029702013070),(1606,7895918079570966880271),(1607,8929188004812299698335),(1608,91284893901607603404111910),(1609,963870386419318807),(1610,7896048723000072126550),(1611,138554707198038),(1612,1008923970047057953),(1614,106115422740637),(1615,134156727500947),(1616,1094477526070452363),(1617,8412728726285708402833),(1618,1657386792259166225),(1620,963817603619627037),(1621,7896075762190894997590),(1622,1121529912375124149),(1623,8412728726289198088337),(1624,963856087935885343),(1625,963849491604750369),(1626,133055268962363),(1627,19647258425752038678929430),(1628,36574175471427282584993817),(1630,5756041752418271895585),(1631,138552827338838),(1632,139104060121269),(1633,1121502422705283232),(1634,9187505493131415617696),(1635,9187505493131415257245),(1636,1121530463271854264),(1637,9335173998771600531624),(1638,235852828254240),(1639,508963939007463456),(1640,9150404801458388541468),(1641,176479200354336),(1642,4169401045560368431136),(1643,708159737625585710627062800398),(1644,76169411027718040785748122),(1645,188022327369750),(1646,1121529912039489715),(1647,76473745596113478644859049),(1648,9664471121),(1650,9298226471827102130332),(1651,1135041808822624435),(1652,864744460742484032),(1653,26296534923593984359268377),(1654,279800745413397015364444094489),(1655,819741997224288271),(1656,16912375832),(1657,16241369112),(1658,1288055334098952214),(1659,10551929449170115747865),(1660,16913416216),(1661,1135006073687965811),(1662,15369650290),(1663,2398346971401226027025),(1664,13577312604388260847663),(1665,828762946549137542),(1666,864770297587687439),(1667,1134992875521056829),(1668,4169401045560099987488),(1669,100615380738087),(1670,6491118844266153468700924303376398),(1671,11843201539279130247199),(1673,96723363430780763346690080),(1674,626466575550026989830371754123),(1675,138554706624528),(1676,12483272816),(1677,16912957552),(1679,1612345298024849446),(1680,1094478076094881946),(1681,74960116241692341310070841),(1682,837748702038147105),(1683,98967590600816),(1684,1396198901371297830),(1685,1396214294466838550),(1686,1121529913448792245),(1687,93698687838172068329078806),(1688,7084252339176946802719),(1689,105565599457344),(1690,138551351525440),(1691,1026919682966642856),(1692,106695599499067296093257742),(1693,10551803340134145040398),(1694,58337533795946528882434106),(1695,1139516820879220880),(1696,13873068538399537184824),(1697,1139535513248047272),(1698,138555109081147),(1699,138555109621880),(1700,12148154512),(1701,837756396002205711),(1702,10551974491763392094230),(1703,1135009372759752872),(1704,111611772813446),(1705,9150548933145380266014),(1706,105560633253921),(1707,105559626096671),(1709,16241868912),(1710,133055269781590),(1711,7516905543),(1713,133053390503966),(1714,1116994968679555130),(1716,869298093786652817),(1719,626455997486016870419141066920),(1720,864757656492777536),(1721,1135043453861503065),(1722,86447494225316325603270688),(1723,106697001577760572230197280),(1724,102264246083600),(1726,16241868824),(1727,1135024762163830873),(1729,1135040159085330600),(1730,5111781296717351003391624606023848),(1731,1121502421430018193),(1732,76171513983567890065268905),(1733,193530690281504),(1734,86871083065377),(1735,56081603305559),(1736,85769423953953),(1737,846779545692659869),(1739,6789212565475876470904),(1740,76471679376112044857458838),(1741,626472924476817994559859818664),(1742,8966081492959786098846),(1743,9335174031209945284792),(1744,76472823101268411704254622),(1745,1094480824873967789),(1746,8965959893569615552647),(1747,31133086873872682381991961),(1749,626472923775684072331663442078),(1750,115462278144147),(1752,623995230455957841328267952296),(1753,1089973376486047912),(1754,138554706239569),(1755,1134987379708313659),(1756,1135043458022252633),(1757,16913416304),(1760,138555110080632),(1761,34155733468806181718056982),(1765,118211661480048),(1766,1139547611231355047),(1767,869298094525046962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546734,get4 s2546734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0460288731229 0x6f251ac58f0e82 0x176c426892f1832 0x9ac07281630bb2) (w 0x1d9c37e881700de 0x1cf43eb881f0db2 0x6f66e08c97146a 0x6f464b846b19f1)) (q (w 0x25840d981bd9b82 0x245a51ac95d02ee 0x2c643d58a5b826e 0x1c9c6ce4aa58b22) (w 0x2c643d58b399b46 0x28d44ae87f90b22 0xe8439c4b4b8072 0x246459c872a97ab))) (q (q (w 0x2ce260ac7410b22 0xe843d84b398516 0x30142c88b391877 0x58c2ec8655089a) (w 0x2ce46274c5390e6 0x316607287010b22 0x1644410846b0e01 0x31646298b391796)) (q (w 0x28d45a581b3182a 0x1ea25a5c17712ba 0x2d2c3f585911672 0x1caa51aca3512ba) (w 0x10041d44b398b26 0x21cc2768c0d0803 0x1afc39c8c410e76 0x1cc4399873f0366)))) (q (q (q (w 0x24524aec95d0072 0x369c3794b4b8102 0x25740bb87f117b6 0x28d24aec0390fba) (w 0x1b224aec95d093a 0x1baa51ac6d90b26 0x9ac5ec4c158b26 0x18bc208844897b3)) (q (w 0x209c2c5868508ba 0xed411c83d909d6 0x24c04883a90a5a 0x24242e386550d16) (w 0xe845ad86470c82 0x20943f88c1300e6 0x1f4417c81770da2 0x165c3fa87dd0fda))) (q (q (w 0xe44ae89610fe6 0x2ec41388daa8473 0x8e40d385930f56 0x257417c87f512c2) (w 0x307c6ce42398072 0x39450943b585f2 0x1fe41da81f487b3 0x367c01c895d0472)) (q (w 0x7d64ae82f90472 0x2f2424d8ce717f9 0x24b41d68a37041a 0x7d44ae81b305f2) (w 0x8e60fa849d0f6a 0x1b221d6c2f91b39 0x2c2c4f7852f07fe 0x151427584970792))))) (q (q (q (q (w 0x126c2408bfd179e 0xb441468109154e 0x24b449381e71792 0x24bc1d681b105f2) (w 0x31640b185db114e 0x6cc4ae887302ee 0x206a1dac1f50356 0x2cec2c886dd04d6)) (q (w 0x10441da8c008823 0x8e41d681b3178a 0xeb64ae81f50356 0x8e41d684c70bd5) (w 0x7d60fa895d05f2 0x2e7211ccb750eb5 0x7d464743ad85e6 0x15f41f98852876b))) (q (q (w 0xed61da87b48823 0x35a2317c33d1b05 0x1440434853867e 0x27be0c086bc92bb) (w 0x1c8250bca170dc1 0x163c51bc74102f2 0x4dc585c1bd142e 0xbdc13a823b13a2)) (q (w 0xed40fa837b06fa 0x1cec0bc871a84eb 0x9d41a08b0a97fb 0xbcc4924275876a) (w 0x249610f837b06fa 0x87c492833f0c5d 0x6f213ac1f504ea 0x1cf437e86d90302)))) (q (q (q (w 0xcfc19e8b4c837b 0x6f410f89250c5f 0x6f61da81f504ea 0x284a13ac3411601) (w 0x6f43da43b582f2 0x285c0bc89ee837b 0x3c0e38bc8924b 0x36246cb8009001a)) (q (w 0xbe44968571067a 0x84c4dd49ef8486 0x27bc3da49bb83b6 0xbe40fa837f0d8a) (w 0xbb43fa41bd837a 0x25e2580c03913df 0x2c024aec89512ba 0xdec1a18b01893a))) (q (q (w 0x155a585c1bd03ea 0x2d8428d89671852 0x12744f7496791ce 0xe458582f712ce) (w 0x2d360fa81bd0746 0x2d341a183551b65 0x6f41d18b0b05ee 0x8246154b0b83ea)) (q (w 0xdfc1a1835517c6 0x2c2c17c892d0d8a 0x6f60fa81bd0746 0x1c9a4e7c1f5139d) (w 0x2c2e1458c330476 0xea25a6c2f31a9d 0x1ec4276885190a2 0x1edc3d98bcb0d92)))))) (q (q (q (q (q (w 0xffc5ad4c018f52 0x303c2358850983f 0x1fac41087010dba 0x164440d48518b22) (w 0x9bc60088511883 0xb54585825b169a 0x273c0fa837d06f6 0xffc20049cf837a)) (q (w 0x1ec4276840180e6 0x1ea43db87b30d92 0x300666d87ce9617 0x1b7460784011029) (w 0x87c58585910fd6 0x273c1b78c2503ea 0x2c2c620825b037a 0x309412d81f5043e))) (q (q (w 0x10060de89cf06de 0x100452782831a9d 0x6f41b78243184a 0xcfc3934401939e) (w 0x10cc2654b0b8516 0x103c26683f314ce 0x24bc2248a550a5e 0x1a7c3528653106e)) (q (w 0x1ec427683a10afa 0x1ea43d587b71796 0x132c4bd80a08867 0x28423584108143) (w 0x1fe43f58701181e 0x10cc4288d450b22 0xb5401c8b4d0492 0x10041bf8b0b05ee)))) (q (q (q (w 0x10460de89cf03ea 0xfcc34f82511575 0xe84050857d10d2 0x1ec459d824909da) (w 0x1eac3db8b591796 0x10a455b42518f52 0x15f41f984050d3e 0x2054124846b0142)) (q (w 0x1dc436e8701181e 0x20343fc876f0fd6 0x26d429885910fb6 0x35141bf82f705aa) (w 0xe4208826b04a2 0x2c2c17b82d5136a 0x273c0fa840106fe 0xdfc5858d1b037a))) (q (q (w 0x273c0de81f50802 0x312c137875c8143 0x1b420dec7dd0fe6 0x1fc44218c130c7e) (w 0x96c24e87dd0fe6 0xe417b821f06fe 0x307a128c0a103ea 0x6f2200c6db141e)) (q (w 0xe8c01c837d093a 0x6f612880a103ea 0x10461aa849d1895 0xe8c01c8251037a) (w 0x72a050c1f50142 0x118c3d541bd8512 0x28406941f58f52 0x1c640bc873884a3))))) (q (q (q (q (w 0x1fe423187ea8853 0x18fe5fe86fa8867 0x69c0d588250fe5 0x82426c86ac8d4b) (w 0x35243f782d1059e 0x13660d381ab0206 0x58c049810f0af9 0x177c2e38111109a)) (q (w 0xffc1d486950d1a 0x1cf436c8c19021f 0x43c36e475d8dfa 0x163c3808c0f0e82) (w 0x163c40d410f8eba 0x21462c788208ebb 0x36ec087c10f1b81 0x320c4bdc1b310e6))) (q (q (w 0xe4128817709b2 0x5e438944d984b6 0x2e540c08010939f 0xa2448c8105142e) (w 0xb34168810f062e 0x360c10f820910e6 0xcf41a089611b76 0x13642f7837b13a6)) (q (w 0x4612884d104b6 0x87e0bb897b12c1 0x36ec26cc26b1a2d 0xa5410f8c830366) (w 0x4601c801106fe 0x91c51284930a1d 0xbcc2688d830476 0x25e210fc01105ee)))) (q (q (q (w 0x40c64182958282 0x1364087491984a2 0x5dc0d988731b76 0xdf2087c0391906) (w 0x87c48c810f1b0a 0xe400882f305ee 0x15e408985768023 0x1a342e3884d0126)) (q (w 0x24e1ff83a90d2a 0x1b52008c01101a5 0x71a087c80f04d6 0x30dc1e88c430e86) (w 0x441458da30e4e 0xe6c548401184a2 0x87e00887b48227 0x18c2ef80dd19e9))) (q (q (w 0x2cec1d4841f0d2a 0x1ecc0bb81b30d92 0x34c01c87ab0e56 0x274c4db835e89b3) (w 0x13621afc37b14e2 0x16443d987b109da 0x94410f812306be 0x2f642ed44d98022)) (q (w 0x6cc0b087278dba 0x1d0404087f90242 0x34c09181770072 0x1ee439087b506be) (w 0x94426c881b181e 0x48453c435f8022 0x6ac0d987410dba 0xb1c4cb44d982ee))))))) (q (q (q (q (q (q (w 0x1eac20f8a690936 0xedc26549198f5e 0x11dc523496188f6 0x24624bdc41f0936) (w 0x9441af89198b22 0x4410f80d30072 0x6cc39384d886bf 0x13644b0897a89b3)) (q (w 0x303c3dc87210ff2 0xe41af880d1036 0x44128821f01a6 0xe40d88aa486bf) (w 0x6044de869489b3 0x1b24393c0dd0752 0x13b4104827105a2 0x1bac5ac872b1a96))) (q (q (w 0x304a4cbc25b0f62 0x265a4decc4b04e2 0xd3c2f780d30b22 0x274c68c837f06f6) (w 0x268226cc0d309b2 0x22544ae80270962 0xe448c48958206 0xd7c26c825101a6)) (q (w 0x1366008821f04a2 0x1c0416887270db9 0x2043b8820904e2 0x274c3a0834f04b6) (w 0x6c42f7837b06fe 0x15f2393c0390ff2 0x225442687410222 0x1cc1d486950d1a)))) (q (q (q (w 0xdf436e825b07fe 0x36c438083530ec2 0x6c439382d505ee 0x203440d8c0f0ff2) (w 0x87c069803909b2 0x446a3825106be 0x1bf40bc871c8023 0x1a1c446875a8223)) (q (w 0x2d84288849d036e 0x41407e8be11a7e 0x96c1ba84f31b32 0x9442b5834311ce) (w 0xbdc6b741b18022 0x15ac0d88bb117f6 0x259a0d8c0110686 0x6c41d6837b05ee))) (q (q (w 0x4455880110686 0x6c458080d28363 0x2a1c527421f8022 0x176c4de893084a3) (w 0x18c06e81631b42 0x1ccc4218081083e 0x96c05080390fe6 0x9441418123093a)) (q (w 0x2840bb801106f2 0x24a091c21f01a6 0x210c15380730aa6 0x1fdc3798c4b0da2) (w 0x6ac0d386a50fe6 0x374127409382ee 0x15e435485df02c6 0x210c04082a70aa6))))) (q (q (q (q (w 0x1fcc3fb87331896 0xbdc049849d0507 0xe409182d505e6 0x4410f80d30142) (w 0x6ac127409382ee 0x27a091c0a10206 0x14402783b7006e 0x1d6c6a8898b11be)) (q (w 0x18c08280fd036e 0x12743f78c4b083e 0xd541b983710246 0xe4049835706a2) (w 0x4410f80d30142 0x1b442ea8a78806f 0x9c40908c510a5e 0x1c4c37989bd1086))) (q (q (w 0x1eac3f987331896 0xdec1ab849d04b6 0x17bc1bf89d30072 0x28400880370746) (w 0x1afa027c1b101a6 0x249450b8703031a 0x1bcc1378c508127 0x48e3998c4b0506)) (q (w 0x18b435b817916bd 0x48a0d8c09304de 0xe8c01c837d093a 0x13c17b86c105aa) (w 0x34c050821f006e 0x13c17b84110022 0x34c01c80370746 0x118c62540118022)))) (q (q (q (w 0x1ec201bc6051836 0x164c3d9404f8b26 0x1f9423187f28143 0x164c3db41239032) (w 0x7d2141c81d043f 0x27bc1418463196a 0xe8e1fd8a0c86bf 0x310a1d6c1f50f6d)) (q (w 0xf3c0a344118512 0xf3c4c544d9883e 0x1d941468ab889e7 0x3f447d456b8846) (w 0x17be1fd8b5a8bab 0x1b94346c2eb0ed9 0x1a9632e87510cde 0x2eec39646b797ca))) (q (q (w 0x1adc06946c19aae 0x1ade00884bb17b6 0x1b02393c19b0d95 0x1adc446c177191e) (w 0x14343f346b78022 0x163c3b387d71022 0x102e069840b1b76 0x24a419081db1319)) (q (w 0x4e445d82cb0342 0x1cf2286c28901f2 0x177c6ba858f18ce 0x36ec06e84bf0cd6) (w 0x94c5158258912b 0x18044508bf491f7 0x225416581e711f6 0x36ec0a18327043a)))))) (q (q (q (q (q (w 0xa24008840b0a1a 0x12ec5ed86b701a6 0x1b0409c88ba8597 0x4435b82cb02ee) (w 0x21dc6b8857c8597 0x19ac3318629109a 0x36d4446840b8986 0xb2c16a80d31b76)) (q (w 0x12ec5ed80110f6a 0x1e940ce86ea8597 0xa2c46889c88a1b 0x1a9465081088d6f) (w 0x4406986b70f06 0x223616584bb17b6 0x125a243c48701a5 0xf3c06e8bf514b2))) (q (q (w 0x12d4243808302ea 0x35dc25f44879a36 0x12ec5ed8011096a 0x2234008848701a6) (w 0x2842243c4bb17b6 0x4d46a98bf5144e 0x12d425d8bdb027e 0x346c243811b01a6)) (q (w 0x35da243c011111a 0x10fc25f8889150a 0x1a9414684250a9a 0x4425a80d3090e) (w 0x12ec5ed82cb111a 0x22260d088ba890f 0x3284291819d0ea1 0x148e36086b701f2)))) (q (q (q (w 0x103c67088e30895 0xf3c53b849701ba 0x12ec5ed813f08da 0x36da446c011096a) (w 0x1b040bb888d1362 0x121c16585230a1a 0x2d1c34842cb8022 0x5141e78229133e)) (q (w 0x3f44d7448789a2 0x121c35246918512 0x33cc6b9448781a6 0x44348848708ea) (w 0x29dc47e44878596 0x5dc360888d8206 0xb2c0088691090e 0x22563a186a4890f))) (q (q (w 0x225423a87430dc9 0x121c291856b01a6 0x121e16580110976 0x1b84396832d0115) (w 0x262c0a381350e56 0x93c1e780dd0206 0x12ec20f856b0d4a 0x34c16587b50022)) (q (w 0x26c44464147890e 0x440a381770d82 0x51e2438db90596 0x93e14488d1151d) (w 0x3452165c4750dd9 0x622243c3230696 0x40c3a88189945e 0x34a291cb6701f2))))) (q (q (q (q (w 0x148c06e872d18ce 0xf3c521899e8a47 0x148c3a886b70452 0x1ef22b5c751028a) (w 0x1f242b586911092 0x1f1427685230d6e 0xcda291c6ed08ea 0x1b043868b67069a)) (q (w 0x1bb429181770322 0x121c1118d148a47 0x51c00885228447 0x216417586ba890f) (w 0x102a291c4ed0eda 0x148c37c886b05d6 0x220441c81628a47 0x15ae13483fb0102))) (q (q (w 0x1db417588498dc2 0x15ac39c486b81ba 0x9a447b456b90d6 0x2236114832290d7) (w 0x121c069886b0652 0xc8419488f690d7 0x4443586a50512 0x21ae069848704d2)) (q (w 0x21ac0a281430d49 0x2122435c0d30022 0x11d425d8bdb0206 0x2c0c0dd489581ba) (w 0x5d40b7808300a6 0xfbc484888091a3 0x234437083fb0102 0x11641cd847504d2)))) (q (q (q (w 0x51422e84bb17b6 0x2f6c34886e5112a 0x12ec008886b08ea 0x21ae24380d3028e) (w 0x1b7c440c34d1635 0x5dc0cb819d0d82 0x121c0a3801110d6 0x8741948956890f)) (q (w 0x2256193832110d7 0xc8c19082890391 0x626005818891a3 0x8a419183290115) (w 0x121c00887c70df6 0x246659f836a91c7 0xca4492c08b0df5 0x443e388e311a2))) (q (q (w 0x50c33748e3890e 0x121c4718931828a 0xfec5b58a0c890f 0x238e08184b501ba) (w 0xbac3758aa90dbd 0x1c624aec2690eda 0x2dd44ae87b11552 0x2f6c47182690a46)) (q (w 0x34c25d80110206 0x25cc4314523890e 0x374376872d08ea 0x37423a884890c7) (w 0x4429188630ad6 0x2b42291c0dd01a6 0xdaa2b5c497081e 0x24bc41987c51236)))))))) (q (q (q (q (q (q (q (w 0x130433586650c52 0x20c4148ce10952 0x14ba419c01102ea 0x48469c47858f0a) (w 0x25cc25f870d07f6 0x164c3e48c630952 0x1f22424c72d0f86 0x118c25a8c630b26)) (q (w 0x21263e187a51092 0x13b413483fb0f09 0x116420f8a1c90c7 0x118c25a88e388ae) (w 0x2576069886308ba 0x23de254891b11ed 0x107c50f496784d2 0x117423184b508ae))) (q (q (w 0x21244ae87b112ce 0x51c00885231066 0x1aea291c48701a6 0x67c0ce86c1138a) (w 0x1c9e39386ec9067 0x20cc3608177138a 0x148e008852302ee 0xb542c98a850f91)) (q (w 0x1e941fd86ed10b6 0x1f22419c0110ea2 0xf242c98497084a 0x20cc16589730b06) (w 0x443a887a501a6 0x5dc45d86c09067 0x443e287511066 0x34a419c523090e)))) (q (q (q (w 0x1754372484990c6 0x11742318475096a 0x12d2424c0111092 0x23dc22e84630eca) (w 0x1ec432e85931022 0x121c0a380111092 0x34c41982690a46 0x212625487028ecb)) (q (w 0x62c0ce86e51176 0x20cc3b28177032e 0xbba291c1470a46 0x584347861701be) (w 0x9842ef81d10bc2 0x28a433582a104ca 0x130c3a2840b0f0a 0x1d3c3e087bb07f6))) (q (q (w 0x1cb416587c509da 0x46c06982bb027e 0x118c22b84b48543 0xfec3a242cb88ba) (w 0x164c3e4854d0aa6 0x31405f80c70596 0x13b43d282a10ea2 0x64437642a18f8a)) (q (w 0xa8436081290e1a 0x102e698872c85df 0xbbc3a8813b0262 0x121c43182a18542) (w 0xbbe291801101a6 0x187c41c808102c1 0x246c30bc36b0bc3 0x9a408d82ef0e72))))) (q (q (q (q (w 0x121c1508135027e 0xbbe291801101a6 0x37437084d91af9 0x118c23a84b511c6) (w 0x148c09f82ef08ba 0x1b92177c011090e 0x218c47b4765817e 0x19b2419c0d304d2)) (q (w 0x31c20f874d0b26 0x11d425a87650596 0xa84177883308c6 0x440a384870a46) (w 0xbbe09486de8597 0xbbe17781350e05 0x1d96096813b0ce1 0x1d9432881310e05))) (q (q (w 0x65c0c5819d05de 0x4429182a10596 0x194c49942a1890e 0xcac49242cb8cbe) (w 0x443e384a90e36 0xa8424381470f66 0x74c0eb8304828f 0x62c38141d39a06)) (q (w 0xc120ebc40b032e 0x9a43c442a18562 0x12a438f83fb1162 0x6243db85911042) (w 0x9a466a41898f96 0x102e194878905df 0x443e5818911a2 0x19a2243c1471032)))) (q (q (q (w 0x125c1e48bad1216 0x1a242438283084a 0x204c40c87e90312 0x22320c4c011028e) (w 0x13cc141440b8816 0x318c141440b8816 0x102c34480fd0d22 0x1f2c40c88090312)) (q (w 0x1a220c4c011028e 0x6240a38143028a 0x2d6c32282f08817 0x29cc3c482690102) (w 0xaec3f483fb0742 0xbc640988070ed6 0xe344ca80dd09b1 0x1c7c178841f11be))) (q (q (w 0x202409f81350e7e 0x4d600887cb1032 0x1f2c3c482690c2d 0x1cfc38f832b0022) (w 0x4d434489070262 0x1edc14185911042 0x20640c4811b0816 0x4d600881470f96)) (q (w 0x1cfc6048b750d11 0x67c0c5871f0db6 0x1f2c09a8177032e 0x2d5209ac011028e) (w 0x234402c81478016 0x32452e405995c2 0x30142c88c3a8313 0x31406385508507)))))) (q (q (q (q (q (w 0x102e0408bc485e3 0x67e0cf819d0d75 0x16457080531109 0x105620a894c80b3) (w 0x121e112851d133d 0xd9a26cc38d0955 0x18a4345869f0b3e 0x10221b3c67f106e)) (q (w 0x3f4592440991ca 0x148e1dd83aa8a3b 0x167e43b82690bfd 0xb042ffcb371925) (w 0x268c4d4461783da 0x1c7e0a083368d23 0x2a5a3b2c1930d75 0x66435e47898202))) (q (q (w 0x1d9436f46bd831e 0x201e31486ae8ecb 0x274051824500cd 0x774180892c848b) (w 0x4f4337483383c6 0x9b436448638272 0xdfc49f837c911b 0x23de09f89ac91c7)) (q (w 0x1e3a35ec6bd0ec9 0x31743c74765930a 0x241e39689730f8a 0x242e013802308b1) (w 0x1c0248dc5910f99 0x1c436e492581c6 0x1bcc6288732927f 0x5e4396494d9b1a)))) (q (q (q (w 0x1b7a4aec70d0dda 0x9c405249678306 0x265e0808b20931b 0x20f2446c1a11119) (w 0x13024d0cc7901c6 0x66436849a396f6 0x1d6a0cfc19f0de6 0x60c35d49a9833a)) (q (w 0x26c620384ca935b 0x319a355c0c10d55 0x2e824dec18501c6 0x259a4d5c2ff1356) (w 0x5f4399496782fa 0x75e0eb87bf0e26 0x1b043df8c770e65 0x27161fd873a8d83))) (q (q (w 0x1efa2b9c1050ae5 0x26c2393c19f0e4e 0x11ec25549b18366 0x21ee43d87c693a7) (w 0x3552508ca9906d9 0x9c45d04a1787f6 0x1b840c78702943b 0x2a8a4aec95d12ce)) (q (w 0x5f43e6496787fe 0x7b43634a1f8e42 0x14343d54a278daa 0x16fe54c85be9457) (w 0x33d252ccb750dc9 0xb744e34a5d81c6 0xdec4db89be938f 0x10e452349b786fa))))) (q (q (q (q (w 0x26f43764435886a 0x203c0f6879c937f 0x29a60c286ea948f 0x33d247ac8f51759) (w 0x6a426548c7918e 0x9b44b34a71880e 0xffc039860284db 0x259e3e386cb1302)) (q (w 0x1fca539c0e3118d 0x1a1253bc71b032e 0x1a160f288270c62 0x231a413c4cd16e1) (w 0x8d253cc0e305c2 0x309c6cd4a87841e 0x2bb402b8c32952f 0x2a9641d8c7480af))) (q (q (w 0x31c244dc3291135 0x17fc3944aa98696 0x7b409945ff960a 0x2ac60d486dc8267) (w 0x1e6a464c8c9089d 0x288e3f187391446 0x31f255cc1ed118d 0x32343674abb83da)) (q (w 0x2c06038816295a3 0x18d2089c11307dd 0x130a237c46f08e6 0xfdc1e544739146) (w 0xb4406e8b008c6b 0x180c34a81e70bbe 0x582581c0810752 0x2041f7483b9076)))) (q (q (q (w 0x2c6e4898a7e9617 0x25f2592cb4109f5 0x2e9c0b1497d826e 0x1bf259fc06f166f) (w 0x8041174b4d833a 0x95405780470036 0x235c0b1816104ae 0x16e2117c29f0bbe)) (q (w 0x954057801b008e 0x215c67a816104ae 0x24da00dc0811072 0x6840b74b5588e6) (w 0x8bc1b54b718256 0x57a117c62906da 0x2a606f81170152 0x343206fcd0b04ad))) (q (q (w 0x19b25bdc62911ae 0x286c5cac0850106 0x1bf40cd86d902ee 0x55c04a8c6c974f) (w 0xd041ab87b49797 0x2ec05f81711796 0x1bf40cd86d9174e 0x2ee5a687c902ee)) (q (w 0x2ec38e81910df9 0x1cf40c286fc8177 0x2e540b940bb8176 0x1b6438e816f024e) (w 0x6140cd81910e7a 0x2ee0bb80bb0dfa 0x2d3605d849f0fe9 0x10125d3cbcf0021))))))) (q (q (q (q (q (q (w 0x63436c8bcb8932 0x1fd437e8b4d0e3a 0x18ba5e7c8050176 0xf0c19b8067131a) (w 0x26440a0846d0936 0x1b6440287b510a6 0x1cf437e871d031a 0x1fd42658b4d0222)) (q (w 0x165c5e781770176 0x44424e881e8223 0x2bba088c0bb0fea 0xf844cf498d827a) (w 0x26465388af687c3 0x1bf40c7849f0e39 0x2ec3fa81110f92 0x4461fd84728177))) (q (q (w 0x2042239c50b064d 0x33d4069471d8742 0x2bde346881095df 0x24325a6c80511bd) (w 0x182413f490d87f6 0xce463a455d8aba 0x17644558c6a8c13 0x20d61358834979f)) (q (w 0x1bb25ecc913183d 0xbec1674be181ca 0x268e1fe89a297f7 0x2ff608080fb0ea1) (w 0x2f865f088c902c9 0x29258bc121162d 0x1c0260cc2430492 0x8404f4c1b8306)))) (q (q (q (w 0x31065b68a7a984b 0x2b6a621c34b0645 0x3ac3c74c518182 0x2a643b24c538dda) (w 0x31660c18cf68ecb 0x12aa63bc08101a5 0x1abc38944ab94e2 0x1efa63cc7bf0f56)) (q (w 0x293a641c195033e 0x60c4614c8d8afe 0x60c4d04c8f81c6 0x2a8e1348aa29343) (w 0x324e23580e50895 0xcd4100805f0a2d 0x95c048852d053e 0x1a2c304887706d6))) (q (q (w 0x242431488d70b8e 0x2f2a02fc1930c8e 0x63437840918fc2 0x1ae4236889e8327) (w 0x1cc4008854305f2 0x5dc0358b651962 0x171e19e871e8403 0x250a5b2c1770402)) (q (w 0x1cc40bc8711026e 0xcf41bd86f116ca 0x2925b2c1770402 0x8544ed80670122) (w 0x2e840bc87310912 0xd0438881910fba 0x9c41bf86f106fa 0x8046448b650c0a))))) (q (q (q (q (w 0x21404d409182ee 0x4f409c8067113e 0x1f7439884890122 0x1c44378819102f2) (w 0xdf41bf8341042a 0x2d9430282711742 0x2460bb82011912 0x26e0488ca90f79)) (q (w 0x1dec19486970b7d 0x9a444f8b970f26 0x1a40428b510902 0x2dc425889910ef6) (w 0x1f943f08b0713b6 0x1c4404887bd096a 0x2443de89490136 0x4e409589488273))) (q (q (w 0x1c4404887bd096a 0x2443de8c990136 0x26e1a083228123 0x4e60488cb30fb9) (w 0x8060958c73160d 0x1ac2dfc6c50021 0x4e40c087310402 0x1c440bb81990f7a)) (q (w 0x24436786f1031a 0x32ac17b8c06913f 0x1ac5a88173113e 0x1ef438887310402) (w 0x1bc40cc818d0302 0x2443678177000a 0x13142c542018272 0x6343888011198e)))) (q (q (q (w 0x24436787e10de2 0xbdc1bf82130272 0x64c388413982ee 0x1b3c09c8cab05ef) (w 0x4e60bb85bf0122 0x6043888d930e61 0xbf43788d37031a 0x1ac04886cf0fc2)) (q (w 0xdf41bd820f0272 0x4e44e044c582ee 0x432262c4c502ee 0x3254398816f00ca) (w 0x64c37887110302 0x2443678177098a 0x19609c806b0402 0x1ac032834105ed))) (q (q (w 0x2b9c04886cf0272 0x582032c0910d9e 0xbf469640919096 0xcf419f86048273) (w 0x17fc4678aea8327 0x80637887930e62 0x9a443b808115e9 0x25c413b889485ef)) (q (w 0x5c406e832900d2 0x323a262c16f066e 0x64c1bd45bf84d2 0x227e06e88f89097) (w 0x252603286f11186 0x1e4c0f6826900d2 0x269a4c8c06b0ef6 0x13024d3c8d70c2a)))))) (q (q (q (q (q (w 0x9ac20189a70cd6 0x5c406e81a70d9e 0x2b9e032814102ea 0x1ef2425c2711095) (w 0x7b4035899115ce 0x2646034877b0f26 0x324415e81cf04fd 0x21dc30f8857117a)) (q (w 0x16fc37841cf84d2 0x212e425837e84ff 0x1dec4c880810e61 0x2b9e0d9884a9323) (w 0x2b4457ac1411915 0x2d96034877b15ce 0x2dc606e88c30de1 0x16dc2fc8607039d))) (q (q (w 0x1a44a48ad0839f 0x5ca303c7bd04d2 0x252603281a916e2 0x181c4a4827f0e61) (w 0x1f745b287bd04d2 0x7b403580691322 0x167a13fc77b0f26 0x7b403287bd12aa)) (q (w 0x1bc2303c77b0f26 0x1f740d38731137a 0x1ac3038ae71096 0x181e13f877b0f26) (w 0x2284425c4030981 0x252613582570c02 0x1fa44aaca890b15 0x1f8430184eb09da)))) (q (q (q (w 0x25243ee826b03da 0x1b3c1ff806503da 0x1dec3c9827f0c0e 0x14445d1427f8fc6) (w 0xa4a303c7e916c2 0x9dc4ba49918192 0x7b412982bd043a 0x215c13487930fc6)) (q (w 0xb5443b861f117a 0x1ac032877b04fe 0x22f430b879295a3 0x9fc16a88770c3e) (w 0x1f8c56880650ef6 0x2b462ff88c68c2f 0x1e4c03287e303da 0x56413f82d50ef6))) (q (q (w 0x1f745bb86ce95cf 0x2d9603281ab034e 0x2db4159854f1285 0x2d944e082a91982) (w 0x1ac1a182d50fc6 0x9e22a7c7e90de2 0x330213cc25b04d6 0x1f743038ba30a22)) (q (w 0x31b41be86cf0356 0x250a303c7e90686 0x181c1078d370282 0x9fc3f0854f1882) (w 0x2b9c39882790de2 0x185c3de806b0686 0x2e44620454f8ef6 0x3102303c23b048e))))) (q (q (q (q (w 0x1ac1a18b91044a 0x1b3e17f82fd0c0a 0x1814367824115c1 0x1cc42a782ff05fa) (w 0x185c3de834315ce 0x1c42120c27f00d6 0x9dc0a081370402 0xb544e8831f0236)) (q (w 0x1cc2100c06b04fe 0x153e3c9806515a2 0xb0413b8a030bfd 0x94c2fe88ab057a) (w 0x9fc16a877b0f26 0x15e230bc8dd00d6 0x1a7c2768baf0b32 0x184445e87e9125e))) (q (q (w 0x18143f182bd05fe 0xc7c5b6820104ee 0x1fac13f82d50f26 0x87446e806b0482) (w 0x9e42a742018c2e 0xb543bd88dd0402 0x7cc2bc420184fe 0x22f4436869f09ca)) (q (w 0x2b142ff41f38c22 0x13b40f982c101ba 0x1d543ef858f0fc6 0x9043f582d50f26) (w 0xdc45d087e903fe 0x8041b7806b0326 0x5cc2ff41f384fe 0x95c160806901ba)))) (q (q (q (w 0x2ebc34a88d70c2a 0x7cc13085150fc6 0x1fac16a877b0f26 0xdc45d087e90482) (w 0x8041b7806b0326 0x1dec3c9869704fe 0x2c400b81ce8327 0x94c15e82c10086)) (q (w 0x215c45e88dd0b3e 0x9a443b861f0b1e 0x9043f581930f7a 0x1d543bd827f05aa) (w 0xc1c3c980650f9e 0x1444341401780d6 0xd1c4cd85aa8087 0x12c12f8a8c80d7))) (q (q (w 0x1cc601825704b2 0x5e00b87e48327 0x73e3d089690f35 0x7ce210841f0525) (w 0x34da100c58f0f45 0x9061be837b041e 0x1e3212fc4650985 0x2b2432542798b26)) (q (w 0x2adc22483890826 0x130c32f89090ca6 0xa8c4a7427f8742 0x45c10280150466) (w 0x58c08c836d0152 0x11ac48a401586d2 0x81641e83688233 0x8ce07e81050cdd))))))))) (q (q (q (q (q (q (q (q (w 0xa8e3db82dd0f49 0x2b721c4cd570f7d 0x94a209c98d0452 0x10ac20b425384d2) (w 0x1ed22a7c44d089e 0x2eb43fa4579893a 0x31d431385791142 0xdac18588708c2f)) (q (w 0x255a34bc62911ae 0xdaa367c315061a 0x1b3c18583131076 0x13403347118102) (w 0x1c42051c0a3014a 0xc2c552471184d2 0xc2e13486cf02c2 0x34a367c84d1a81))) (q (q (w 0x8bc335475584d2 0x1dee0408269175a 0x9023c9c2db12ed 0x27ea3eec37b0552) (w 0xc523efc2db0306 0x225418f811b043a 0xca455281608fc3 0x9a444a87e10236)) (q (w 0x1fa61148b5c8fc3 0x20ee53e85fb04a5 0xf2a41ec4ed0cf5 0xfdc17b863d0096) (w 0x31a244ac01b18d2 0x1bc49346358c6a 0x242444a8b0a91bb 0x2256134836d0c3e)))) (q (q (q (w 0x1aa633f86a918dd 0x232607a88c90be1 0x1fe439081910e01 0x25664ac8496929f) (w 0x96c13380a50db9 0xe3c1e0894a92d3 0xa04145827b09f6 0xe840c28b4a89f7)) (q (w 0x1fc40c286f89297 0xe224cdc73912ef 0x339c24249fb8306 0x2a3616381bd020a) (w 0xc8c552c50b092d 0x159c24285a7084e 0x169e249899e8acf 0x159c18e84850b46))) (q (q (w 0xb1c144828b151a 0x13ea2b3c1bd020a 0xf822d1c28b1376 0x126c2b343db87b6) (w 0x1cec134872c87c3 0xf8424086909377 0x127413d84fb09f2 0x159c49682810516)) (q (w 0x11e4084427b858e 0x13ee0bf87f287c3 0x9ec14581031765 0x2a362298a6e8acf) (w 0xdaa474c8e904f5 0x1f32564c7c71a0e 0x51a568c81b04d2 0x16241f083dd151a))))) (q (q (q (q (w 0x23a44968005153a 0xa2c144827b0ace 0x244c634427b858e 0x20439c42c799ea) (w 0x338460987f287bb 0x159e2c787cc87c3 0x1ab417d8bd105a1 0x162613d82810516)) (q (w 0x1ee43908d3b0e81 0x244e2c8881491d3 0x2a1c5f14a8d8f62 0x253446e4add8412) (w 0x20960ac86d1104a 0xfba46ec69b195d 0x250c3304ae787fe 0x3ac2264b0b8416))) (q (q (w 0x162a5aec4651697 0x6ac61c4b658902 0xbcc155837a96e3 0xa0417982508557) (w 0x168c6e7425197f2 0xb42179c2f912be 0xbe45e485a384f6 0xb401589c896ef)) (q (w 0x2e8e0128da4805b 0x8f45858c2711d9 0xabc105828b139a 0x30cc5cb81c891db) (w 0x300e6ab8c7e9767 0xb3c16988ed15d9 0x1e0c35b48ed8516 0x16942874783800e)))) (q (q (q (w 0x301e27c8c8c8b4b 0x2925b9c1df16e5 0x118c42f4c138372 0x31be04087e09883) (w 0x237a5a1cb4310ed 0x118c25f4c7f871e 0x323e040822e991b 0x2b2a2d1c5a30599)) (q (w 0x11e42b94acb8ca6 0xbec2d14c958732 0x13b42994c9783ee 0x15c5d9453390be) (w 0x326604088789767 0x75a64dc9e718f1 0xd3456a4ca18952 0x329e0c7870095ab))) (q (q (w 0xf622a4c55f0a91 0x49c44443d982f2 0x1476003851c824f 0x13621cbc39718fd) (w 0x1c1274395872a 0x6c60d8895c849f 0x10d226cc1830f25 0x90c3034435871e)) (q (w 0x16609e80588c0f 0x104a20ac3850829 0x1a6c34844138016 0x1a6e0c5877a8d23) (w 0x332a3bdc5710269 0x2ac2ae479385ea 0x45c15f829d085e 0x11ac07582e10c32)))))) (q (q (q (q (q (w 0x1a7c32d86150b96 0x13b418c429d8ca6 0x15322aec1ed085f 0x22261a183210922) (w 0x309a63fc4630a41 0x58a654c34b068e 0x21bc3944b1b9636 0x228e4518c8c90df)) (q (w 0xcc402080190169 0x17c45288c6b14ea 0x18a42ef861506d2 0x23ae49a88ea8033) (w 0x3202655c2e10a41 0x30d2657c0d30072 0x36261ac34311ce 0xbe456e40d9809a))) (q (q (w 0xb3256ec1db0022 0x15c459e8d971856 0x1d02166c01105f2 0x1cc36b493f927e) (w 0x2cf45418be29857 0x2ddc00882f90ae2 0xadc5d54a838022 0xdfc12182cd0556)) (q (w 0x90e00886c505f2 0xbe42b88b3d1511 0x4412189ab0557 0xaae15580108487) (w 0x1b7413583ff1605 0x4417c859101a6 0x6cc0d58177178a 0x4417c858b09d6)))) (q (q (q (w 0x2692155c2ab0486 0x2f7c5408bd7180e 0x15c459e847d174e 0x2c0215bc01105f2) (w 0xadc62787a917b2 0x1b243d8872b00e2 0x6cc0d581770556 0xb32155cd1b0486)) (q (w 0x445e3895f067a 0xaac1798010856f 0xb3c3c18b7085e7 0x162421d820d1496) (w 0xcfc19e82b70052 0xaac2d182f306e6 0xbe42b88b3d0486 0x1e4c56b420d8022))) (q (q (w 0x4417c823515ba 0x83624e820c846b 0x2a0c01c8dcd13dd 0x2ec45fc820d01a6) (w 0x8d4121c01105f2 0x30cc12385a6846b 0x94469b82cd159e 0x8d42d183430412)) (q (w 0xbe42b88b3d0486 0x141c6d642358022 0xa340c488a5059e 0x76c0fb843b0eb6) (w 0x83400882f9046a 0x62458c8a4e8313 0xe43fc801105f2 0x626106823501a6))))) (q (q (q (q (w 0x440c48b191791 0x83406980390ff2 0x1d0c21d4039846a 0x1411a892903b6) (w 0x4417c85a30072 0x4611a820d195e 0x1cc3a081a70db9 0x16f45ad40398102)) (q (w 0xe8416341898742 0x20dc14184e2841b 0x41407e81d4846b 0x2efc4e786f28487) (w 0x1bac17587b6848f 0x108c147855084a3 0x8261048a568557 0x1cfa15bc0a71645))) (q (q (w 0xa8c3c642cd90de 0x1f1c16e88188547 0xbac42d42f38f3a 0x1bb465c87c685f3) (w 0xdce3df87c50f96 0x10ee39982f70fe5 0x1bb22c4c0810e65 0x16f63c785a781c6)) (q (w 0x32e2362c0810e75 0xce43dc47a985c2 0x327a196c32d0e16 0x6842a1485b851e) (w 0x257e5a98496914b 0x273e09f813b0ea1 0x293e16188c5089d 0x35f252bc0eb0df1)))) (q (q (q (w 0x7846d94a8181d6 0x2832541c1e303ba 0x35f41fd80eb0176 0x1174541848113de) (w 0xe341c9898295bb 0x1c742218add0727 0x260e23f8b4c8e3b 0x2cd41d0827f1419)) (q (w 0x27bc6be83fb033a 0x443e483930902 0x357440b871d0f3e 0x1ed43eb87671306) (w 0x10521c9c45d1506 0x1fc03c83d509de 0x19a4499853b1a02 0x117459a80d316b6))) (q (q (w 0xe4c2c987ad0e96 0x197c329890907f6 0x443d28665125e 0x1ed21eac3930b26) (w 0x28ac5fa4415894a 0x357422e84bb07aa 0x164c008841508f2 0x27bc3d98a830726)) (q (w 0x164c54184150902 0x30ec50643d58726 0x1ed220ac7b307f6 0x64420a44ef8952) (w 0x11e46ae8d7d01d6 0xf5460b845d1506 0xe4c2c984ef0e16 0x1ed4252848113de))))))) (q (q (q (q (q (q (w 0x11946be43939506 0x2ec2c9850c87ab 0x14444f78d5b13c2 0x330417e849d09d6) (w 0x15a41c9891f0b0a 0x237c3da44158f6a 0xf5425e450d9506 0x357433489090cbe)) (q (w 0x267c1e4848f08aa 0x1ed428d83931126 0x123c5ef43d587f6 0x305c0f68891002e) (w 0x356c4cf83c915ae 0x146c59a89ef09d6 0x14ee3da8db301a6 0x305c4de81011ac5))) (q (q (w 0x10841218d7d03aa 0x34c6ad8bdf164a 0x27c51a471d844e 0x75a4c1c06900e6) (w 0x305c260801116ae 0x24240f381ed0cbe 0x35744c18b5b0312 0x89c69b823f0e3a)) (q (w 0x34c1ea857f0a76 0x13e459a8db307f6 0x14341df83bb078a 0x2a0c275857913de) (w 0x356c20a84ef0726 0x89e0cb8d0883af 0x1e9211fc0eb173d 0x185a113c70b044e)))) (q (q (q (w 0xeee05d87c9123a 0x13bc1dd8593044d 0x89e3da849d13de 0x212c039826b18a9) (w 0x358c6368a35032a 0x4460b8d7d137a 0xe4c2c582d5044e 0x27bc0eb8d5b09de)) (q (w 0x34dc10e87b5093a 0x36cc11e80d31506 0xfec11f423d882a 0x35746be849d13de) (w 0xe6c60b87b51ab6 0x18444538c688777 0x37407d82c11ac6 0xe9c0ea842108ae))) (q (q (w 0x237c1c9839b0776 0x267c1e783c91506 0x34c0f6851b047a 0x305c20a8db30f6a) (w 0x123c22a41d5966a 0x19a42bc89ee8777 0x2a0416043d58792 0x35741ea86470c2a)) (q (w 0x34c0f681d50776 0x356c1c98c17166a 0x36cc28d823d133e 0x75616a87b5082a) (w 0x4411ec22701a5 0x162c16a8d5b03aa 0x356a0eac1d70726 0x75417f82d5047a))))) (q (q (q (q (w 0x7561c981d70b16 0x1e8a0ebc2d50b15 0x1cc069423d95e2 0x12d400880168727) (w 0x237c26d87068777 0x157c24e88df17da 0xaa461343d583aa 0x113a20ac5491132)) (q (w 0x1d5429544b5921e 0x112422784fb18a6 0x19f441b86590d16 0x2782286c3a109c6) (w 0x1f143f88719032e 0x174266850d101e 0x103c54b8cad05ea 0x13ac63284150776))) (q (q (w 0x157c48885eb042e 0x12f2286c39103aa 0x31e229dc4bf142e 0x1c4c3df86f3031e) (w 0x194c314865f0a76 0x295c3cd457f8cb6 0x15fc30bc9330896 0x4e45298415081e)) (q (w 0xb5424e81d503b6 0xbec27e805c882b 0xeec2428415152e 0x143422e847f0782) (w 0xe440ea855f0a36 0x2e4424e851107aa 0xd7220ac4a903aa 0x75454b82ff0952)))) (q (q (q (w 0x1b421aec5a91982 0x16bc02d802f010a 0x138c24b84f10236 0x22642668507058a) (w 0x103c06e80e90a92 0x1fc41d08933089a 0x1d643f983d90e66 0x1eac38987ed0fa2)) (q (w 0x20dc2e888a1097e 0x188431388390ca6 0xee422e81d50c3e 0x11fc1dd83c30906) (w 0xfec13f844c80b7 0x194c3e28b6b0773 0x1f1c3dd874f0cbe 0x16c1b48c791936))) (q (q (w 0x117416a81d50a62 0x16e23f83bb0906 0xf660bb8c191905 0x16c3768abd0de5) (w 0xd6c1aa830107b2 0x120c1e1835d03b2 0xf541c8845d077a 0x16a466082d50652)) (q (w 0x3424069405b882a 0x1bec37686f306bb 0x14ac1fb86848a1b 0xe841348aa309c6) (w 0x279c3f987f101a6 0x189c41b892f1142 0x14c41b4861f0c4a 0x75448884eb0b2e)))))) (q (q (q (q (q (w 0x2dac32983b887ef 0x1f144f384650cbe 0x1f1c3dd88970e9e 0x14c41ec850d07ee) (w 0xefc16a83290b2e 0xd541ad822b078a 0x33042af8217152e 0x127420a83910b52)) (q (w 0x24441ea8c650776 0x17aa02dc1d500b6 0xf5402d89f70782 0xddc29d405b83aa) (w 0x119425d84bd07c2 0xf24415879c86b7 0x4b401d849716ae 0x79c3398bc50b6e))) (q (q (w 0x39405980e9081e 0x20b441784e703ca 0x8d45ae844d0892 0x197c4848653106e) (w 0x12ec23284b906b6 0x13ac1c7838d0a62 0x31941dd8283151a 0x75466485631a9e)) (q (w 0xee02d81fb09f2 0x113c2a7840f056d 0x2982059c1d50a62 0x193431980b30a52) (w 0x2dc5288bc48167 0x1924364854f14e2 0x1914251875707fe 0x19fc33e85290bbe)))) (q (q (q (w 0x2cc33981e509c6 0x75429887ad0f66 0x3a6227823d075e 0xed41ff8ab11789) (w 0x14a42ef86450946 0x794271867f0cfa 0x206c39080b30ce6 0x118407485911016)) (q (w 0x7542988c01089a 0x8f40758177075e 0x7b406940b38776 0x195c43684e701d3) (w 0x16c24f823d0166 0xf3c2a284968167 0x79c5ab813f180e 0x21b467a84e7178a))) (q (q (w 0x13ac32d86570bbe 0x31941dd8283151a 0x2d5a11ac1d501a6 0x52c38642b791ee) (w 0x172408a82e3053e 0x175c2ec80310ba2 0x2f140da8cf5011e 0x153c05b80ad056e)) (q (w 0x19d42dd85c50c9a 0x79c0f581ef0ce6 0x138c27384d303ca 0xebc0ea8531105e) (w 0x103c008817703f6 0x35e436e4031889e 0x45656483a9016f 0x33d45e281a91302))))) (q (q (q (q (w 0x20dc31485df0d16 0x13ac11a80310cfe 0x31941dd8283151a 0x13e42b18d4f0456) (w 0xefc1e084cb02ee 0xc60ea80d30022 0x20dc314868b0229 0xb440f384e70cfe)) (q (w 0x3945e281a91302 0x44069803101ba 0x127c26581770166 0x13ac0fd803b1902) (w 0xefc1418a8d0782 0x7546648c650776 0x24e4227403180b6 0x202c2c887ac8077))) (q (q (w 0x28ac0ce891a8167 0xfec3e3411583f6 0xeec23f8822836b 0x7be0ea839b0506) (w 0x162a11ac3cf157d 0xfec68d42b78062 0x7ec64083bb047e 0x7bc15b848308fe)) (q (w 0x1a41f8423f80b6 0x4b424b81750792 0x374072840f178a 0x2424329844d0892) (w 0x14ec0fd83bb0cbe 0x162c008845d08fe 0xe3c1c68c810972 0x8fc11e803103de)))) (q (q (q (w 0xe440188b6500b6 0x2b444584031871a 0x2c4c36e423f8f9a 0x177c12b88e904d6) (w 0xe45d6866b11ae 0x22da15bc37f02ee 0x14bc01c84eb0272 0x199446b892f04ae)) (q (w 0x22da09cc1d50cd6 0x12f40bb845d195a 0xadc12d8139175a 0x8fc008823d03da) (w 0xfec0ea80d3151a 0x4e62c887211a36 0x8fe19689a103f5 0x1644406838b0271))) (q (q (w 0x4e602d8c810062 0x17cc589825b1921 0x2cc0c985b30d92 0x242433588d70e96) (w 0xb640fd41938cbe 0x333a15bc011047a 0x14b21adc4f104ca 0x64c1bbc51504c2)) (q (w 0x2a340f682b706b6 0x18243d28011047a 0x1c2c3dc83fb01a6 0x1994497866b0c52) (w 0xa15bcd1b175a 0x69c01f86c900da 0xa6c45b814b029e 0x2c41bb8193052e)))))))) (q (q (q (q (q (q (w 0x7b41ad82c1057a 0x4411e80d3151a 0xfec15b8a010f4a 0x1c2c3dc87a70e96) (w 0x19ac30a85d30c52 0x1994497865f1212 0xe0ac8d1b175a 0xcb42ce85cf0f49)) (q (w 0x1ee41fd80030652 0x346c5d68665125e 0x46c63183ba8007 0x319c0b085f101ba) (w 0x44069823d1a96 0x19ac2ef87af03aa 0xfe5e28c81175a 0xfc3d2869b01a5))) (q (q (w 0x32043d3874b0166 0x346c001803f978a 0x6440fd40039902 0xe2c385800300db) (w 0x16c64081390f5e 0xf412c40038062 0xc3c18883090386 0x8ac16082bd01ce)) (q (w 0x7ec3b881ed06b6 0xbf417f823d01a6 0x185435787cd0022 0x19ac31488d70ba6) (w 0x16443ed80b3175a 0xc546806d05aa 0xe2c4d287211902 0x16c2c8880d1a36)))) (q (q (q (w 0x2f146b486dc807b 0x1dc40c2819b06a6 0x45417e82ff03f6 0xb541ae40b19902) (w 0x374096894681cf 0x7b44de82c1178a 0x4411e80d303f6 0x19ac30a80e70f9a)) (q (w 0x164468d80b1175a 0x12e45468c8105aa 0xf4018838f071a 0xffc5e040b180b6) (w 0x1b7441480d30726 0x1b72073ca7112f2 0x4e60bb817b11ba 0xeec0738bc5162e))) (q (q (w 0xe344068d1b132a 0x120c01882d5071e 0x2c424f8721007a 0x124c2478a8d0b22) (w 0x141c2a840e780b6 0x75407386ab029f 0x39e247803d0062 0x123c0738277029d)) (q (w 0x59c4c540e783aa 0xeec20f899512c2 0x9ac1c983ff1782 0x75453886dd01a6) (w 0xe342c8880d1a36 0x2a3401e80b10906 0xeea073c0e700b6 0x53e1cd82831046))))) (q (q (q (q (w 0x1b744d8823f0f99 0x2f14090813909be 0x1c841c78d1b01ce 0x120c0a78591093e) (w 0x75402d803d0162 0x1b741c98ae681cf 0x2f1430f8a711212 0x34c0c787111a26)) (q (w 0x8f400887cd03f6 0x120c390814f01ce 0x346c0ea80b1093e 0xc416a859100b6) (w 0x11fc0a7403d807a 0x24245ad83ef0776 0x1a41fd8bad0cbe 0x286a058cd1b03aa))) (q (q (w 0x19ac314836d111a 0x39e5ee87a5175a 0xe2c07380b11519 0x320401e87af1a36) (w 0x2c600182d500b6 0xeec160841f15a5 0x34c546828303da 0x1e941cd8011047a)) (q (w 0x18544848a0107de 0x2eb4335865f0c52 0x39e3dc81d507f6 0x5ca09ccd1b00d2) (w 0x2a340d381ed1a52 0x8f41c980d30d92 0x185450087a50022 0x39c5d6866b0c52)))) (q (q (q (w 0x346c058870b0272 0x16c640803d0f72 0x353a058c00305aa 0xbf417f8d250ec2) (w 0x2c408a806d0e16 0xc02d8c81007a 0x1b60c281fa8007 0x46c06e8c63189d)) (q (w 0x2c60ea816102c6 0xc5e2806d007d 0x16c01e8d1b1902 0xfe20580d28007) (w 0x1ebc01f80b11789 0x2b9a036c05b007a 0x2cec62f40b183de 0x444d8823d01a6))) (q (q (w 0x20e430f8a010f4a 0x126c24087b900da 0xc416a849f0e16 0x1ebc02d8003134a) (w 0x443d24031807a 0x2b9c5e0805f047a 0x25841dd81ef151a 0x1c2c3a580b303aa)) (q (w 0x1b61ff80d304d6 0x6ac3d2805f0161 0x1c2c3a580b300da 0x1b241ff80d304d6) (w 0x29c4364839314e2 0x120424f8d1b0062 0x16c00189a50936 0x7ea018c03d0f5e)))))) (q (q (q (q (q (w 0x5dc46e86c9031a 0x1264240870b0062 0x1ebc001849f0936 0x1eca001c05b007a) (w 0x7846a7403187f6 0x1c8201ec1e303ba 0x226202dc70b0b22 0x2fd2036c0c7018a)) (q (w 0xbac39f40b18596 0x30dc35b40b38dc2 0x118c06683ba818f 0x12b466340e788ba) (w 0x12c42568bf2822b 0x53e276855a8273 0x5ee1d080f50cf5 0x64e039826b1781))) (q (q (w 0x1f1c3e288670f95 0x1b1c0398c1e8387 0x28a0eac79b0f3a 0x85a051c27113ba) (w 0x11ac6d341ef8abe 0xa5e0f78a96847f 0x1cfa14dc2690a59 0x1c5bf42b79846)) (q (w 0x4415080ca857b 0x2a1407c82d30416 0xc8c14382408543 0xbf45ce42cb8642) (w 0xd6e0778c7a8613 0x194c45e85390895 0x1bcc0cb86ec86ef 0x63c389438f8dbe)))) (q (q (q (w 0x11d40da84c28723 0x1a621c9c4bb13f6 0xafc4a885550d1e 0x1854426888f0152) (w 0x19ac33185df0b96 0x27ec07180d30726 0x11d425d874f0f76 0x1d943c787cb0dda)) (q (w 0xe4e1128b0a8153 0x237c4f48135112d 0x2a7458e8c290b2e 0x1f0c02c832702aa) (w 0x94081816f11da 0x12a40dd4059910a 0x1f3444b84bb02ab 0x23b43e4816f0b1e))) (q (q (w 0x22140818a8f170a 0x1fa4125899e8753 0x2214029805500b2 0x1661d4810311da) (w 0x10441448393064d 0xea401280590ea2 0x1f1a02cc8850f86 0x1b0c4e7439394fe)) (q (w 0xea65b5898b083e 0x103c3de8aa1089d 0x320c09684971316 0x195432f84c102ee) (w 0xea41f786411212 0x1efc36583fd00d2 0xf2443e89a28753 0x1efc03486cb0752))))) (q (q (w 0x220c50385508753 0x118c50587c6875f 0x1f0c0608c630f7a 0xe4c33c85e4876b) (w 0x2ff463143938f7a 0x13343e283930773 0xed4150878f0aa2 0xf241d780030f96)) (w 0x273c0698425092e 0xea404280830ea2 0xa863df80690f86 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2039994),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1581239),(10,239478555724302879372056982676053456799775627191435274),(11,14362787926),(12,589388002770738417019819339684221330645021),(13,1022662087549966119252370128927),(20,68915671629080378624761991),(22,1094484123408851079),(24,102261091606586),(27,74961665921321318558793817),(28,9298028296396704440335),(29,12618482758210296528918),(30,16913309882),(31,138550948642831),(33,1139544859096866925),(39,12483190886),(43,1094478076094898315),(44,64986847196284368912072768),(45,138550948626460),(46,1139547611231699126),(47,455997149047937053395895111328681188007950),(49,968389380955103382),(50,14362001441),(53,1139540460647653546),(54,1139547611231117459),(68,10604380303),(69,544988885588344857),(72,19647110820264355939172366),(73,86871888756769),(77,869297543829495962),(80,12483190896),(81,4300385880692834866341770484220049),(84,74960485185549673909714975),(88,34155954870290006558785568),(89,1116979573369020446),(90,282270278373146871828672757766),(91,138550948528144),(93,16241279009),(99,1094477526137757846),(102,133605160050823),(104,8265010643666361106462),(105,46),(106,87421509361679),(108,465519862336850895075680575627),(111,91280651564806763794784270),(115,8965955363578688839769),(116,6912663591),(133,1121530463943147702),(135,79171682705455),(136,1445717609303179296),(137,12323397936960361390094),(138,9187505493128194007185),(140,36573216092080926179401742),(145,1117015867252408409),(146,123615100178952994481725446),(147,824246153520504977),(151,8264983604474263158880),(153,31131869222130632009891854),(154,136351723864161),(156,8412728725735952588945),(163,1089988771125354635),(166,151046518514938761147261861910),(167,36574175471421786637598734),(170,1139533863913267344),(189,31435871731103500308176927),(191,117655261159513),(196,3837386685927330725902),(201,34155954825249610090799121),(202,85771571437601),(207,123154966519841),(216,6641625096039064371233),(218,105559626489920),(222,842273747645841542),(225,13577920636516303372336),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,113648177448552962854420534),(232,14905419600110310195234),(233,9150449852303505703046),(234,12323244775540838023215),(235,136904768684089),(242,23757471843),(247,1139547611231617193),(249,968389930576674995),(250,8265105217604838694970),(252,12215189671),(253,16912957464),(254,12215181446),(256,138550679855158),(258,19647258430245742634549270),(260,100617193595030),(262,31133049921837739807072278),(264,1089988770118361227),(267,136905573990569),(268,4169450606599229603872),(271,136351925076083),(272,1342104577746755594),(273,76472970648196653763477643),(275,8929088925066043260975),(279,71946493676246668789299004826024402958),(281,968374535333167216),(282,133605092466827),(284,67705712670180088998838368),(286,138550948839478),(287,36573806464460724954718233),(288,8412584595705812050080),(289,968374536809668746),(290,515044717463179285298995609736),(291,1008893188418838559),(294,139104932790485),(295,102816619348115),(296,1116994966531817529),(297,11142342363015744405542),(303,12986944724889504055321),(310,4169432570757491458065),(313,105565532856492),(314,106115422830749),(316,102266796138550),(317,1121499123834839191),(319,18943588268311194510422005429968306199),(321,138550948061255),(328,950361788171845811),(329,1089971177462849682),(330,1013416031581102230),(331,76473745663674070930456748),(333,13577312604387119996975),(334,6957173539756478022558477596229657),(336,8966126531703160823872),(337,9150449853955188408377),(339,139104597057709),(341,1094498968694907027),(347,1116979574979878942),(350,133605092409491),(355,2730433400723600564246),(356,6899906535768877908119),(357,73450656126184428645122202),(358,9150449851754554531870),(374,123157785501792),(375,4169401045560368422944),(376,133605830647955),(377,1116998272918880313),(379,34154552733070276901994527),(380,299615645461932312132623532057),(388,1121502422638174368),(389,279794096099992167325771186190),(394,14508844018487257410519054),(396,4464580488031405129753),(406,1135009371148263485),(407,7084252354570109820987),(409,123617277192009961460531234),(411,846779545021571226),(413,2515266397298923014271456770277404),(428,1139514620849135674),(429,11437373171306787553299),(430,508960088569348128),(431,9150675054829426393177),(435,888878731603387024313852297264),(441,9150593972433880285216),(443,1022573837773095336522956595222),(452,1008911873942495263),(453,15302459549),(455,1008911880116510744),(456,8264843959344669401113),(458,16980385997),(459,2072789),(463,11474311710845455228953),(465,34155733468828174500757526),(466,1950157048700657686),(470,9150593984536695742522),(471,8966063478559598526598),(475,133605092892873),(476,601707775797377577709005258816),(477,14362820694),(485,181424519471114),(488,1094477526137757862),(493,133054934393002),(494,86868264083471),(496,15033565265),(497,435806883542358030672054009992),(512,827018904956652917954401984559),(514,1026944424327389329),(516,9298280542511763652752),(518,711635268088307742),(520,968376736571383955),(521,8929066404871970963595),(523,1522279351851835410),(524,1139513522210095258),(532,711654509876879385),(535,36574175471421784959795225),(536,133605092581515),(537,9298167937122211668057),(538,1761493),(539,1135041812513841332),(541,554644893711792767924701577248),(566,87971601719435),(567,123314123386405014953541657),(568,968361341193633816),(569,111612981035162),(571,1026944424662982860),(572,1121521666105204940),(576,1121521666642092236),(578,1121530462667980984),(579,1089983823323029677),(580,1117016417008984224),(581,819754099772031030),(597,9335079445721628532881),(599,3481903),(602,1616840100485316630),(603,136354476007629),(610,31073949980720471331529373636572340256),(612,34156139337730741036646417),(615,16645005501),(616,1982691),(619,2535581007851665260734022372622370),(620,2398324453952106733582),(622,1049462422732726427),(623,4169279430226541232145),(631,16241868957),(633,133605092442251),(634,13282196222757367775272),(635,2434166482744992868098160277864488),(637,123159664525401),(651,307042076661049923723839471650),(654,14429905043),(655,138554371571884),(656,4464634536726706454560),(657,15637995654),(658,1008906378531954727),(660,1616854395612930118),(665,931039112868091517959456620582),(673,824246703410520199),(676,1139547611231699154),(679,103375628089502813068115986),(683,1139516821147631786),(686,36574175471421784959868953),(688,1121529913046376658),(691,138551350943808),(693,61056435924611024069853206),(694,1135041812513849524),(695,9298276039463032750258),(697,972895730502393991),(700,16242188474),(705,4169401058205691543566),(708,1008893184392421391),(714,224308694499386),(719,34154552733070276633559054),(721,1121499123901980838),(722,9335156007464110366890),(723,864726316518465559),(726,14351864145614343323654),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,864791188308484119),(735,34154552728566677006180377),(736,3514655),(737,130304007536784),(739,869297544567718047),(741,3547417),(742,1292558934397468686),(744,3416349),(746,118761685704851),(750,9150593972441799458873),(751,3547423),(752,1445681321056919578),(753,14647165183078376472610),(754,13208332681419566800943),(755,217711624732730),(756,219910647988282),(757,1139547611231617208),(758,299615645461932312131952443417),(759,12322934004627232448526),(760,10551929453568162258958),(761,3186987),(762,3219755),(765,2629935),(767,117659959279639),(769,34155991687194967395319822),(770,963869287847886934),(771,76473745411448850015985837),(772,96718677764131256539545629),(773,3187043),(774,1589801458478759958),(775,2548015),(778,3547447),(779,1540331134025130066),(780,13872496542762075086873),(781,1117010367546597430),(782,80273610948675),(788,3547457),(789,133605092352135),(790,98967590600728),(791,8929093430319905046642),(792,3252579),(794,827043686792081221253765259274),(795,3187019),(796,3285347),(799,86871888494625),(801,2951812335760220307470),(802,3514703),(804,3187027),(805,1504383700329660486),(806,3318099),(808,711649014735487006),(809,3383639),(810,3449175),(812,3514711),(814,80273610948710),(816,1026919682631098536),(819,37783396483986388673036368),(820,12322934004627232448586),(822,1089951383434608754),(823,80273610948720),(824,702641815480746012),(827,36271648796553706417479720),(829,31435871654542306642878486),(833,1139544861982597307),(835,103366643654795),(836,1116972981198831736),(838,299615645461891771488432029721),(840,1135044011537137864),(841,4169450602748791087136),(843,1072087206259336866963938205728),(844,1819518576525467666),(846,4316799350066922192914),(848,1896081971361808440),(849,1139516820946133137),(850,475413105969906872746403815456),(852,130568453148416927244681254),(854,1026919683100868776),(856,963870385950048399),(857,14161469587),(858,3416445),(859,1094477526070378630),(860,828762947488833683),(862,85771571175457),(864,123158188507169),(865,118211594018951),(866,86868935172111),(871,15533275505033396830264),(873,810742502202146832),(882,80273610948632),(898,2730433392477196206094),(899,134156727894231),(904,4169256927072885145631),(911,103366643679391),(914,125358889853128),(915,123158188392481),(929,133603213631627),(930,36574286156395326617550880),(932,819735405792378934),(934,837749804301860922),(936,864771402066083904),(937,1022417731398590602),(939,14315123807345938333762),(941,1008886590141939808),(942,16912375920),(946,136352328237113),(948,1445722007819452472),(950,299615645461891771489036132384),(952,1135006073687965820),(954,133604220297363),(957,100614307520609),(959,851282596369686674),(960,869298093987979421),(961,133603213631635),(962,34155991763778153507848224),(964,968361891486376071),(969,1139547607204798632),(980,36574175471427282517884953),(986,16913416378),(1006,8412584595705744941216),(1007,2398324455051618361358),(1008,463043376060961994285355622414),(1012,103366643671179),(1027,15975173134247602159645),(1041,133605160050886),(1042,554640663098753021868756951062),(1043,1589895470011703334),(1045,1504264404458881094),(1048,15302598865),(1049,136904567161014),(1050,11142342353119804121105),(1051,3383655),(1052,3383583),(1053,279794095952418220234122723353),(1054,299615645461810701747874029590),(1055,31133086873864435977625614),(1056,31435871654537908059422734),(1057,1117015860474355808),(1058,136354475065433),(1059,837768498281513075),(1060,139098824359964),(1061,1585329197751205905),(1062,3449209),(1063,12987052816778589241376),(1064,138555109081203),(1065,869297544030838929),(1066,1117015867454554321),(1067,3383599),(1068,34155991763778151293124625),(1069,134156727574675),(1070,36574286124865180886564896),(1071,13872496542763753201752),(1072,9298276039463033053394),(1073,842260551895662704),(1074,123159664599129),(1076,36573843430029008950460454),(1077,57128054056024804384047118),(1078,3481959),(1079,7084369466306188484638),(1080,11142297321521979711530),(1081,86871082655759),(1082,1139547061408456877),(1083,11806425149669892284448),(1084,14206428078128464511811598),(1085,864776897878794299),(1087,7464798280505647068122456495882272),(1088,1139513520800653469),(1089,1094477525801844870),(1090,968374535870169230),(1091,299601136580997818180438376462),(1092,9335151513209727836338),(1093,118211527385238),(1095,10551974489564368805902),(1096,34155991790804699544371238),(1097,139104596893867),(1098,2292085616767813063742908835037215),(1099,105561438552128),(1100,1139547611231568050),(1101,57124143269711187126960142),(1102,1139513522008596634),(1103,102815008669719),(1104,3514721),(1105,1445722007349682208),(1106,824246153520488583),(1107,3481935),(1108,2951812344557387202574),(1109,3449143),(1110,157786428801056),(1111,8264992611671437213754),(1113,1134987379708313724),(1114,9298010295745849467036),(1116,12322888965331752443921),(1117,824246703410593939),(1118,3383607),(1119,1445722008624758840),(1120,2629943),(1121,19647073926779507122053142),(1122,2810167),(1123,16926990828142991851642902),(1124,26297162157928485549760526),(1125,26599578080260235488083990),(1126,3088727),(1127,1292563883072307222),(1128,6936818045460759527558),(1129,1292563332980850710),(1130,837756402579406875),(1131,3547439),(1132,3247018815225808371782),(1133,12359863512773765292057),(1135,16980410568),(1136,9150593984536427307062),(1137,623996740321928747607938826396),(1138,1135044011537080521),(1139,16980418748),(1141,9150454358104572575917),(1142,1094477526070411414),(1143,16309330098),(1144,1139516821147631770),(1145,842270997591875723),(1146,166583595704352),(1148,102815008735374),(1149,91280983642259673844105254),(1150,824241204979908742),(1151,1139547611231699122),(1152,19647258394225192422604814),(1153,118208238706835),(1154,100616052662419),(1155,475423987039837875248516300822),(1156,3383631),(1157,118761685377159),(1158,4169401058205423108110),(1161,16912269371),(1162,26599578080260235488075790),(1163,869297544366366874),(1164,19647258394225192691089440),(1165,138551350526011),(1167,1139547609419415733),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1170,1134975279509528599),(1171,14508844000472858901004302),(1172,11275657350),(1173,837756402579324955),(1174,16711983288),(1175,3481969),(1176,102814740168816),(1177,1540287703315832914),(1178,136351858475181),(1179,11806208971939372072977),(1181,1026938926702100680),(1182,103366642786347),(1183,1134993977180651535),(1184,12618090908207934595091),(1185,102816753819802),(1186,102815075917966),(1188,34155733284153649193426958),(1189,31133418919791600020480025),(1190,123155906691105),(1191,1135030261869674529),(1192,13872496542762679066649),(1193,1117015859333111863),(1194,1121523865866739896),(1195,19647258394225192691040270),(1196,9298167931629888307354),(1197,136343804387383),(1198,105563720744993),(1199,1089988771125084306),(1200,1094498418939207840),(1201,9150454358654328373421),(1202,13208332681418425950255),(1203,7084198299829709168678),(1204,5111682251538762150512594428239919),(1205,1008906378532102201),(1206,118211057508499),(1207,279794095952431733781381193750),(1208,19647258430258388293386262),(1209,864777994169081871),(1210,102816283967647),(1211,123152147685407),(1212,1013416029702013078),(1213,1094500068877852872),(1214,8412557571358597644445),(1215,9664208945),(1216,105562780344367),(1218,136352327213111),(1219,118211594076303),(1220,118211594076294),(1221,133605092835482),(1222,102816283877515),(1223,3449191),(1224,1089987120515678387),(1225,118211594215559),(1226,1026938926634991766),(1227,968372336846889098),(1228,7084297404314104045593),(1229,123155906347041),(1230,136352328261805),(1231,133056746307754),(1234,15302664392),(1235,1072112596985051201050039861270),(1236,67705232969259177191153689),(1237,1121515067424448672),(1238,648554082684100624),(1239,100617260548230),(1240,1013428676904624273),(1241,10588723865274101784601),(1242,106115020226720),(1243,9150454358654328242320),(1244,7121280982050149761170),(1245,864777993162448926),(1246,4169401040061937737753),(1247,58032608742547210662961183),(1248,9150454358654328406176),(1249,9298280542513307254996),(1250,86867928817694),(1251,1042418959786412277015595376678),(1252,1094477526070509718),(1253,123709555318944),(1254,1094477526070542490),(1255,864778550032515136),(1256,869297544030929050),(1257,1139536065151574231),(1258,9335174022963675136160),(1259,30239724199960),(1260,1121530462131003561),(1261,1013397337668722827),(1263,13209463093723271061574),(1265,133605160050838),(1266,16309305557),(1267,1585320400987095065),(1269,118211594494102),(1270,819734300642762767),(1272,118211660873787),(1273,923334690366144648),(1274,157786428866592),(1276,14094540954),(1278,1094498968359362743),(1279,16926990841650492131688462),(1280,11806479192865420607517),(1281,103366643826847),(1282,1022428728394137754),(1283,1022432576684834975),(1284,76171514204260215396171936),(1285,508960090112999438),(1286,29319698144468883111936022),(1287,1116971880478531599),(1288,11807033199941621514272),(1289,10551803340134145040406),(1290,106115490054193),(1292,1099011914909311159),(1293,87971601817742),(1294,1121502421430042769),(1295,9298023790048297885727),(1296,3579064711052293357600),(1297,529893348768565748528165683214),(1298,106115422855322),(1299,819734300173066256),(1300,29319698112917294823981078),(1302,26599578080272879938953242),(1303,1094477526070411403),(1304,869295894494961809),(1305,111225640025575111036100625),(1307,9297870667660967288857),(1308,869291496448458889),(1309,100953275899622720009322576),(1310,1094477526137757864),(1311,235851754438736),(1312,118761685926023),(1313,1139541010403377306),(1314,111613048217770),(1315,100063074705447),(1316,109413756493959),(1317,1121523865061089449),(1318,1657386792527863856),(1319,26297162157928486757777430),(1320,10551929453568162258970),(1322,13208413754460270772294),(1324,5866771760855215292440),(1325,106115422896285),(1326,10551785333982039891993),(1327,15638003879),(1329,3579064714900986707990),(1330,184174707867680),(1331,9298276039463033012434),(1332,837722860897443871),(1333,436893149286367246),(1334,869297544366383261),(1335,115462278439051),(1336,1013428676904345745),(1337,16926990828142991851642905),(1338,11437373169657520209951),(1339,1008892085954682913),(1340,36572035396880715940618265),(1341,8929070911221921120426),(1342,96718234826095207838384153),(1345,16242221242),(1346,1094475876803010707),(1347,1139547611231297705),(1348,136904500322521),(1349,968361341394993287),(1350,16912957542),(1352,118761685827607),(1353,819742553758736438),(1354,1116992769119412278),(1356,136351656190009),(1357,7626953570371634206016490371997718),(1358,16443654333),(1359,1089950282311655439),(1362,14094262426),(1363,837756402579759239),(1364,1139544308938367149),(1365,11806461196059701379097),(1366,2908499),(1367,3579028655864109285398),(1369,1139547610224992471),(1370,9150593985088197378198),(1371,8376917447770183825685918350065698),(1372,31131906138136776894832662),(1373,31131869213123432084135958),(1374,3579064702805016510496),(1376,14094393483),(1377,1103514961828012178),(1378,102815075917974),(1379,1135043461982617789),(1381,15237537589268316872726),(1382,1950141653927059482),(1383,1139516821147566234),(1384,1135012667535532079),(1385,118211594469399),(1386,139100771729565),(1388,118211593429015),(1389,1089975025887764626),(1391,8929066404872709161106),(1392,103366643761311),(1393,1121529911972421813),(1394,819708462119526429),(1395,1504264402646474766),(1396,819690869933482013),(1397,10551785325185745502233),(1398,1094478076094898330),(1399,157232310509590),(1401,9298167906338033598497),(1402,1013416031581102222),(1403,4908642740031766524151854727954457),(1404,122105197422654854925770786),(1405,115462278439071),(1406,102816485294234),(1407,1094478076094660755),(1410,117659958239255),(1411,1013412731167154318),(1412,1094478076094881962),(1414,869295895300268189),(1415,7121294492848293650486),(1416,73450582312183234219262006),(1417,869295894964723857),(1418,117659959222411),(1421,34155733405747540530479118),(1422,9298023808193931870364),(1423,67707778714526292569571424),(1424,98416425255046),(1425,8966135548799832473746),(1426,128107534418070),(1427,133605831139506),(1428,133605831139509),(1429,8966135551548611543186),(1430,1026940026146586778),(1431,73147133372170714242826386),(1432,16913375404),(1433,968376734960574611),(1435,14508844018487257410486286),(1436,102265185525790),(1439,14508844018487257410486289),(1440,128107534688406),(1441,279794095989347741577211330592),(1442,968385533603700886),(1443,15168282794),(1444,138554371571901),(1445,12617969311017995788313),(1447,116009148244110),(1448,824246153117778006),(1450,240186966941167111731060932625),(1452,837768498281513018),(1453,1504258906229702670),(1454,12618009843414642122777),(1455,810742502202261534),(1456,9335169527061367193780),(1457,864790096045736000),(1459,7084391984856363483200),(1460,111063292403859),(1461,117660629655616),(1462,102816753819818),(1463,1121514518809747640),(1465,9335142475223409205418),(1466,87421711687819),(1468,36574175471427282584936465),(1469,1072111387911702669827462397966),(1470,968361891486474387),(1472,7932924197847889428614),(1473,9187505475537685807239),(1474,7932924197847889485967),(1475,968383331963191431),(1476,73146948904731627220058258),(1477,5866758252255289360518),(1478,6604650535400831533190),(1479,1094492917286953099),(1480,1139547611231781052),(1481,100061397180470),(1482,8928940284290255675506),(1483,103366643605651),(1484,6715263390865646919705),(1485,819734300642893839),(1488,1121502421899878560),(1489,1094477526070321287),(1490,7969961829223346978962),(1492,6641625096034969722911),(1494,193521630584864),(1495,13577348635934797389872),(1496,1139516821147680944),(1497,8965964399369407094918),(1498,711604479078096926),(1499,819741997962567710),(1500,1139547610761617589),(1501,86867928686625),(1502,9335174003719671251113),(1503,86871888371745),(1504,31133049948863736691679246),(1505,138549068783646),(1506,138550948642846),(1509,125359426773137),(1510,9150242661980829327447),(1511,10588822942266880737311),(1512,9298280542510085726375),(1513,136354474958935),(1514,86867257647134),(1517,136354475982937),(1518,106113543676046),(1519,128107601912018),(1520,475395272247743958994548637710),(1522,138554707198091),(1523,7932942225441410891910),(1524,837701420219359255),(1525,846779546430816403),(1527,100062068351030),(1528,7121262966551994310710),(1529,8412728725739174199456),(1530,1585329197751664672),(1531,125359426838743),(1533,1121496924475957398),(1534,7932964730244871307328),(1535,13208337187767973240879),(1537,123158187483167),(1538,138546787311687),(1540,824246703410618515),(1541,7084252339176946802713),(1542,7121168378860896133150),(1543,1135043453861634153),(1544,1139516820946149533),(1545,4543774792309250200229201235247240),(1546,12483190808),(1549,1134975280180633631),(1550,819742004003135622),(1551,12322934004626560786446),(1552,76171477315281164759933111),(1554,62871485216815312027091079),(1555,124806650757288),(1556,8412557571359201657000),(1557,79172353777679),(1558,1089950282312196177),(1559,13872496542763753201720),(1560,824252750724522122),(1562,9334921798841533825192),(1563,1094477526137757831),(1564,75263934283211826116313222),(1566,102815746203699),(1567,1585367130902544416),(1568,113643491678320666228826199),(1569,1139513521673158810),(1570,968375087236694151),(1571,117651435413527),(1572,1139533861832867984),(1573,1008905284121591904),(1574,1008892088102420513),(1575,963872585442344983),(1576,1089975025887764631),(1577,864791189852258327),(1579,98967590600806),(1580,10551929459066727030809),(1581,66527299051575),(1582,255032272593907155633241767950),(1584,1116992771199459367),(1585,1094500068206264470),(1587,4169401035662884593686),(1588,1504242962169978911),(1589,11437373169657520111647),(1590,869298093987979409),(1591,56523849616816649693036575),(1592,1094478076094898349),(1593,720663361889624199),(1594,11806425149670160719904),(1595,253967),(1598,1771099121151472033814),(1599,4464634536726639345696),(1600,138553499009120),(1602,86868264230945),(1603,1099011913835569335),(1604,869297544030847121),(1605,1013416029702013070),(1606,1585333595798167584),(1607,8782530966338704686193726175051807),(1609,12618117929806504124441),(1610,75264044954698759489904775),(1611,1121499123834757255),(1612,1734183115005916078102),(1614,106115422740637),(1616,1139533863913242657),(1617,8412728726285708402833),(1618,1657386792259166225),(1619,1134975280180633629),(1620,1139535512979595432),(1621,36574286124865179208646681),(1627,19647258425752038678929430),(1628,36574175471427282584993817),(1630,5756041752418271895585),(1631,138552827338838),(1632,139104060121269),(1633,1121502422705283232),(1634,9187505493131415617696),(1638,235852828254240),(1639,508963939007463456),(1640,9150404801458388541468),(1641,176479200354336),(1642,4169401045560368431136),(1643,708159737625585710627062800398),(1644,76169411027718040785748122),(1646,1121529912039489715),(1647,76473745596113478644859049),(1650,9298226471827102130332),(1652,864744460742484032),(1653,26296534923593984359268377),(1654,279800745413397015364444094489),(1655,819741997224288271),(1656,16912375832),(1658,1288055334098952214),(1659,10551929449170115747865),(1660,16913416216),(1661,1135006073687965811),(1662,15369650290),(1663,2398346971401226027025),(1664,13577312604388260847663),(1666,864770297587687439),(1668,4169401045560099987488),(1671,11843201539279130247199),(1673,96723363430780763346690080),(1677,16912957552),(1679,1612345298024849446),(1680,1094478076094881946),(1681,74960116241692341310070841),(1683,98967590600816),(1685,1396214294466838550),(1687,93698687838172068329078806),(1689,105565599457344),(1690,138551351525440),(1691,1026919682966642856),(1693,10551803340134145040398),(1694,58337533795946528882434106),(1697,1139535513248047272),(1699,138555109621880),(1700,12148154512),(1701,837756396002205711),(1702,10551974491763392094230),(1703,1135009372759752872),(1706,105560633253921),(1711,7516905543),(1714,1116994968679555130),(1716,869298093786652817),(1721,1135043453861503065),(1726,16241868824),(1727,1135024762163830873),(1729,1135040159085330600),(1731,1121502421430018193),(1733,193530690281504),(1735,56081603305559),(1736,85769423953953),(1747,31133086873872682381991961),(1761,34155733468806181718056982),(1765,118211661480048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c9c7c30771 0x53c3c787cb11da 0x1f1c4c083ff0326 0x8c04287c50d96) (w 0xa821d4c06901a6 0xea43de43b5893a 0x273c5c783928753 0x143a1c9c41f0d86)) (q (w 0x1fa42a38b1d0496 0x1f342c887a5131a 0x125c15083b5093e 0x34d2150c05300aa) (w 0x1d4421283af076a 0xa861c983a90542 0x26041ff814f0f89 0x34c36587cb0f8e))) (q (q (w 0x273c0a080850006 0x1a41c987bd0542 0x17cc0008220829f 0x1bb2150c5b30b6a) (w 0x1cb40348ce9122a 0x18ac5b587bd029e 0x177c5d18cd68727 0xfc42c886470f4a)) (q (w 0x1a424b83c9112e 0x225a1d4c62b0f7a 0x27241dac7a50b22 0x2a9a1dcc8c90f1e) (w 0x28b43c789c9093e 0xee420783a90236 0x1cb4012802300d2 0xefe3df862b0f7a)))) (q (q (q (w 0x1d5c275860b13bd 0xf4c1d889a5078e 0x263c4538b5b07e6 0x46c2ec85db0e0a) (w 0x111421583a902c6 0x1f0c2988069081e 0x1cb400e87bb0f82 0x11743df87c50f7a)) (q (w 0x18ac5b58393077e 0xe4c1dc8027029e 0x1cb4011806916d6 0x9431587bd029e) (w 0xe4e24f895c803b 0x53c00e83a98d82 0x1440988750803b 0xee600e808c8763))) (q (q (w 0xec40a7849700aa 0x1b0446443bf803a 0x28bc00143c180d2 0x2dac1e0878f026a) (w 0x1efc221872d003a 0x103c2128751093e 0x53c00e83b1077e 0x1cb40908be08763)) (q (w 0x257446443bf8e1a 0xefc3d289cd0f1e 0x15424b840f16d6 0x53c396806900a6) (w 0x53c1dc83b10886 0x225c64687ca8773 0x20e432f85910006 0x1a44ae87a51a76))))) (q (q (q (q (w 0x1d440a1870d0e5a 0x741d883b900a2 0x2fc4c343b1829e 0x107c00e80510ea2) (w 0x232028c3b10f7a 0x1ef4028898b00aa 0x14600e814f0762 0x2c220a7c33d1a41)) (q (w 0x2a1c5de43b1867a 0x157c44483b10d5a 0x4b46398a1a8773 0x99c037822e877f) (w 0x1b5c037873a8783 0x204c42787f0878b 0x1a3437943d58fc6 0x1bfc0c1873e87b3))) (q (q (w 0x102e134878487ef 0xbac235876910ed 0x11162368670882b 0x120e19483230659) (w 0x21da251c8611481 0x133c19141118222 0x12b620f8b230e0e 0x12c63bf84cf0a99)) (q (w 0x684094808302d9 0x5b66c787f08253 0x1fda0d1c1a316f9 0x12f63ca86f30632) (w 0x1f2a09cc1af0271 0x193420b43f787ee 0x2e605c84d38d32 0x5c4080813d0cd9)))) (q (q (q (w 0x104c33644e382e6 0x138c14a816b0046 0x5ae00881ab1666 0x2e2a14ac1ab066d) (w 0x138e003800b0182 0x228414a884b0fe9 0x954003860115b6 0x1b6454f8b8d04d6)) (q (w 0x5042098787102e 0x5ba14ac0bb0022 0x504008833718a2 0x1c10e8b2e89cf) (w 0x5042098b8d052a 0xa5627381a70022 0xb0c273c1ed1021 0x33d2278c5d91156))) (q (q (w 0x38c27880e30176 0x443cf87870dfa 0xa5614a873d04ee 0x38c57582e1119d) (w 0x99414c82a089e3 0x21e416182c104c2 0x22ac4018767124e 0x38c27381630bb2)) (q (w 0x1bf418380110f3e 0x21c20280a284cb 0x5c431784990046 0x26340a08a0302de) (w 0x444028a6d11d6 0x5ac0d58489052a 0xa863c382650e7a 0xafc13080ab0d39)))))) (q (q (q (q (q (w 0x172c30a8255022e 0x12fc335852111ae 0xc9c317821d03fe 0x1fd423a81411406) (w 0x1e7c40e82e10542 0x1bf414a83070022 0x2ae3c382650e7a 0x7b44a48a310db1)) (q (w 0x280c317881105fe 0x99439e80110f3e 0x127447289a484c3 0x2a240d584cb100a) (w 0x201405582610fea 0x205c132873d052a 0x1a0c40f40ab8f0e 0x217428885530b32))) (q (q (w 0x1b6413584030992 0xb8423a8ac5034e 0x5ac3fa8261103a 0x2ac06e80eb0fce) (w 0x443cf82650e7a 0x1e1c40b86fd052a 0x5ae66182408157 0x2a7a055c0bb0155)) (q (w 0x1a40a08171034e 0x55a130c0ab0f0e 0x20439e42658562 0x2ae3c380ab04c2) (w 0x204205cc5590171 0x1bf440b80bb0f52 0x443cf8003103a 0x15e43fa42618156)))) (q (q (q (w 0x1e1a055c0ab04c2 0x2ac3e4819d15ee 0x98637e881708ea 0x167411b85bb0b29) (w 0x31d417382e30d26 0x1e1c401876710ee 0x205c05587c9033a 0xa5600183070c52)) (q (w 0xa543358bad102d 0x2ac3e486fd033a 0x2d52130c261103a 0xa560ce82eb08ea) (w 0x267c288829b102d 0x9541f6821d0792 0x189442b8909125e 0x1f2413389370c3e))) (q (q (w 0x255214dc7870156 0x205c0f3860309d6 0x1e1c40280030b46 0xb6c175879f103a) (w 0x1fd454f829b05aa 0x6643c3826704c2 0x2ac3e486fd0db2 0xa6c61688168537)) (q (w 0xe6c5fb8a908537 0x316467a88950fce 0x20e440287d70ece 0x1e1c40b88770c3e) (w 0x1bf413087f50176 0x89a150c0ab0f92 0x4ec482879f098a 0x1f2405d878704d2))))) (q (q (q (q (w 0x10e425542278156 0x50412287b5080a 0x286c0b98171003e 0x126c1138b950cda) (w 0xa8439e81a908da 0x1fd440b829b100a 0x12745e8422784c2 0x168c40b80810fc2)) (q (w 0xb5405d87870006 0xbac40e82610fea 0x1bf411382db0f3e 0x19b205dc0ab0f92) (w 0x6a435c854308da 0xb6c3cf80bb0e7a 0x1fd414d822705aa 0x2ac3e486fd04c2))) (q (q (w 0xe84231844c8157 0x125c1e48a6a8177 0x46c4568160844f 0x15d427b4227844e) (w 0x145a103c2070766 0xb84160426187ae 0xa862358b4a8537 0x153a173c44707dd)) (q (w 0x2d9c02c43b38c9e 0x3f43a843d78022 0x5c2223c011020a 0x1bdc5fb40d981b2) (w 0x131648580868957 0x5040ba8007010d 0x1b92264c471011e 0x5040ba84c91216)))) (q (q (q (w 0x1b92264c4710956 0x1aec0d487891666 0x22ac69544c98992 0x139e12b85fd064e) (w 0x40c27bc98b15bd 0x5c40b7805500a6 0x1436264813d0016 0x13dc5bd86471475)) (q (w 0x1540b4805307fe 0x2c376826900d2 0x13da0b4c177027a 0x17c1f644f78016) (w 0x13dc1e483ff00e6 0x1bb413486f50dc6 0x2f9c11486df0df6 0x1aec28681a502d2))) (q (q (w 0x1324002813d13b6 0x17e37d84ab0dce 0x5a602f84f31af9 0x5a20d2c3b71349) (w 0x2dec3234169827e 0x40c0b78a3b02ee 0x11c44f18d7c876f 0x17e255805f02d2)) (q (w 0x34a0b4c49d03f5 0x57c41c861f18ea 0x278c24f80dd12ba 0x1b8437686fb0956) (w 0x34a238ccf900be 0x3741e484c9858e 0x208c4f1898b0736 0x46c02f86e112ba))))))) (q (q (q (q (q (q (w 0x11c467c849f0956 0xce424f86de80bf 0x1274376870100be 0xffc135860280bf) (w 0x1b9c0f684ed00e2 0x17c00886e90df2 0x2692238c6ff0df6 0x17c25586f71362)) (q (w 0x1bdc0d28cf889e7 0x11c437081ab0996 0x17c25584f30d76 0x127467c4471893a) (w 0x2dbc1b88b9689e7 0x269420f89e3174a 0x11c400884ab0dee 0xdc6279805f0356))) (q (q (w 0x102417e8c890c59 0x272c4d581a51412 0x12ac37b83710996 0x17e24e847100be) (w 0x2df4372416982d2 0x4a21b8cb750f12 0x302452c4129962a 0x17405544098a86)) (q (w 0x2ac1d781fa88e3 0x30c25487010b1e 0x102409483bf0dca 0x4b40bb816f033e) (w 0xd8c1c786f31776 0x67c5dd838f06e2 0x4a6379817706c6 0x2ea20cfcb270155)))) (q (q (q (w 0xdec1be82b304e2 0x361c316438f82ee 0xe3c1a984cf069e 0x1bb40bb83710dc2) (w 0x26e21a9c6f30252 0x26542a680c1050e 0x33e400886f7083e 0x5dc1a984a9094e)) (q (w 0xdf21a9c1290dda 0x27040bb8d871752 0xdc4370801106a6 0x1bcc09486ed02ee) (w 0xd4c1a081fa86a7 0xd4e09486ed0952 0x154254898b19f1 0x240c5ee812d0dca))) (q (q (w 0x1bb41a9894d077e 0x1b921a9c1770252 0x65423687891206 0x1bcc0bb8353177e) (w 0xdc632383ee86a7 0xe3e008822516e5 0x224c11d855f12c5 0x270211dc3430022)) (q (w 0x441bd837d0c0e 0x6da1d7c1df0686 0x2ec4137815115c2 0x8ec4e883af093a) (w 0xa9a11dc343071e 0x7640ef83030abe 0x8ee008838f0476 0x2e4402e85030771))))) (q (q (q (q (w 0x8ec1a188e70022 0x9c424e8c4880bb 0x90411d8c35177a 0x239c02e801114f6) (w 0xe3e2b482a78686 0xdec2e181b30909 0xa9c0ed82a91762 0xa9e1a1838f0d06)) (q (w 0x2f622080bd01ad 0x6da06bc2fd0571 0x84c138858d098e 0x35c61a8bbd041e) (w 0xc7c0b58151017a 0x239c1c782a70642 0x280a05ec23b0686 0x141457d40d78686))) (q (q (w 0x1a0c0088a7b1322 0x69c2e141518686 0x76c1548bb106f6 0xd0c34180d702a2) (w 0x2b0c18e84e281af 0x29ec12081a71406 0x4405e80d70ad2 0x17602e834311ce)) (q (w 0x1e5436881930fe5 0x2f61f0877d0fe2 0x27fa06bc011136d 0x1b520a8cb37127a) (w 0x1aec36d8a27085e 0x316a0b5c3c500de 0x249c0a88c6103da 0x157439c415182d6)))) (q (q (q (w 0x1ca4109c73b0e7e 0xb54635423b8dc2 0x17641bc81ed1156 0x5440b1825b021e) (w 0x546008823b02d6 0x14ac021c5530085 0x176c426892f0aee 0x58c276826b0bb2)) (q (w 0x1e84363879d0f36 0x8ec0a88a9513da 0x5dc0d580d30bfe 0x1741a1801701ae) (w 0x22ac69741518022 0x58c43c85d9043a 0x13fc5b6416b83da 0xa9e1bd89c11982))) (q (q (w 0xd0c00881510366 0x44153415180ba 0x291a153c05d0686 0x2f6c49385251b86) (w 0x17fc0a882a702ee 0x5c02e80d30476 0x13b425e42b98022 0x1fdc29287f10fe6)) (q (w 0x8ec04082b8863b 0x4400b805d01a6 0x29d40e7879c8573 0x19ac3318615109a) (w 0x96c1bc82d5097e 0x5dc5ed83430572 0x8ec0a8831d054e 0x4400b805d01a6)))))) (q (q (q (q (q (w 0x370c6af42b984ee 0xc8408d88cb063f 0xd0c2ff823b0572 0xc74153817717b6) (w 0x5c02e815101a6 0x3ac3ce423b8022 0x28cc37c42b98df6 0x1b1a1c7c6ff0d76)) (q (w 0x3ac3d0879b1466 0x29321d7c2b9071e 0x204c08786190086 0x357c1d0838f0f36) (w 0x24bc42683af141a 0xf8426186650cc6 0x34c18e823b034e 0x5dc5ed8011002e))) (q (q (w 0x10e0a8805d054e 0x1761d083fd1419 0x217426183770cbd 0x31ac101825682a3) (w 0x12bc2ec88ab03d2 0x8c04341e98bb6 0x25e46458b150407 0x38c02f423b8022)) (q (w 0x9ac62e405f8bfe 0x1be037881b102a 0x5a2153c98702e9 0x444e0438f81c6) (w 0xee600888e2875f 0x15041e2c5510155 0x2cfa204c40f099a 0x2ffa217c26b0302)))) (q (q (q (w 0xde2220c3a1096a 0x226405544ab8552 0x24b423c8cde896b 0xe3e1c78c46897b) (w 0x307a271c479123d 0x2fc45cd407180e2 0xdbc38f44f38022 0x30c2a88d8286df)) (q (w 0x214613810d1642 0x5bc0b889db04e2 0x13de00881410476 0x13da0c9c3ff0325) (w 0x171c1b7837b067e 0xaf615e80aa86df 0x1afa27bc1290dd9 0x61c37044ff935a))) (q (q (w 0x1ec227fc4ff0332 0x1b22286c7b314aa 0xd545ac807304e2 0x14561d783558686) (w 0x21cc13782711869 0x1cc0d386c88a2f 0x34dc570452b9a96 0x283c25284bc8a73)) (q (w 0x1b5436886d70f52 0x14e402180730d76 0x5dc27981a70356 0x239c295851706ea) (w 0x35a469e437586aa 0xd546a580730d92 0x30d4303851489e7 0xdd4279837b041e))))) (q (q (q (q (w 0x353a1aac01106aa 0x69c03481710282 0x1b4c5af827104de 0xc1c1aa80730102) (w 0xd4419e87b486ab 0xd4617e81a706f6 0x138a1bac3090005 0x78c5dc80430a32)) (q (w 0x163c3a042fd85fa 0x164c29582fd09e7 0xbf617e80028a2b 0xd441ba80810a29) (w 0x1ce21a8cd490156 0x1cfc28ac6e10f52 0x4467780810e76 0x103439f45178b12))) (q (q (w 0x69c0d98516881b 0xd466a4835102ee 0x2aa20fc41f0155 0x15940554287850e) (w 0x14662a580aa8a2f 0x15b229cc54d0155 0x220c055453b8a62 0x15162a380aa8a83)) (q (w 0x2aa149c5310525 0x107405545478abe 0x109e2988426883b 0x2aa212c4250155) (w 0xa2c05544238846 0xa3e14780aa8517 0x2aa146c28d0155 0x14c4268454b9316)))) (q (q (q (w 0x153629889c289a3 0x2aa2a8c9fd0155 0x299c055455593ca 0x156e51780aa8ab3) (w 0x2aa2aec9c90155 0x208c055455f950a 0x159651e80aa8ac7 0x2aa2b6c7750155)) (q (w 0x2ca405545779656 0x42e08580aa8aff 0x2aa2c5c531165d 0x14c454e458d9622) (w 0x167657f80aa8b33 0x21d22d7c5311711 0x23fc05545c38a62 0x171e61080aa8b8b))) (q (q (w 0x2aa2b7c56f0155 0x1c1c05540cd819a 0x173e61b80aa8b93 0x2aa2e9ca190155) (w 0x2e4405543d187a2 0x17ce2988b608baf 0x2aa301cc870155 0x10c4055460795c6)) (q (w 0x182e63880aa8863 0x267a316cc630155 0x17ac055462f8a62 0x18ce2988bd08bd7) (w 0x1ed2326c53114f5 0x25ec05546578a62 0x19ce4b080aa8cdb 0x84233cc53117c9)))))))) (q (q (q (q (q (q (q (w 0x1adc05542118a62 0xd7e298835e8d0b 0x121a0a3c531028d 0xbc405544878a62) (w 0x15e02b80aa85e3 0x2b6a346caa90155 0x271c055468f8a62 0x1a4629886908d33)) (q (w 0x2aa34dccdd0155 0x2734055469d950e 0x15262a480aa8d57 0x15e221bc531086d) (w 0x2bb405545798a62 0x104e29884128d5f 0x2aa35bc8ed0155 0x14c41ed46b99766))) (q (q (w 0x1b4e2988ade87b7 0x2aa36cc7830155 0xb405546db91de 0x1b962988b72805b) (w 0x257a2b0c5610155 0x1b405546e78a62 0xa5e14b80aa80db 0x2aa165c2cb0155)) (q (w 0x14c427741ef83de 0x39e07380aa89df 0x2aa11ac2350155 0x216c05542ab8556) (w 0x31e06380aa8def 0x2aa37ec5311505 0xec4055414f829e 0x14602880aa8763)))) (q (q (q (w 0x2aa258c4b10155 0x278c05547078e86 0x1cf629889908e3b 0x2aa251c4a30155) (w 0x7405544ad895a 0x18ae31580aa803b 0xd42055c1a50155 0x21ec3d941a58a62)) (q (w 0x14c600881ba86a3 0x123422883c3005d 0x35cc3fc4451956a 0x1d0e0e486d2891b) (w 0x10f40a982b501b5 0x167421184570196 0x32e07d8b33051e 0x1e4a06dc8d302c9))) (q (q (w 0x1e2411c415383b6 0xad61fd8a208473 0x1e6423c84a50401 0x1e3c3b2835c8847) (w 0xb5450a8cce887b 0xd0c3cd81cf09da 0x198c426879d087a 0x1e543d0845d097e)) (q (w 0x1e54572879913a6 0x108c100879913a6 0x9e2211c2790e12 0x113221ec4230086) (w 0x194c0ac85ff1726 0x1e3c0cb84bf0cbe 0x108c00b8709087a 0xf2457d459d88ba))))) (q (q (q (q (w 0x1e6c30b8669081e 0x242413c859d0e52 0x1e7425f865f0ca6 0x1c2421e878f032e) (w 0x108e22e8423002e 0x1e3a21ecb990dd1 0x12743ca459d95d2 0x80610084230cd3)) (q (w 0x1e3c6c38b0f18d9 0x108e0c2819d0e52 0x19a40c884a90e11 0x5e437447558dd2) (w 0x2b943ca47618e52 0xdbe1b7823c8ecf 0x126c3b3c7670e11 0x1e645e58cc48ed3))) (q (q (w 0x1dd60bb87690ece 0x269424c84070145 0x1dd449a83030efb 0x5dc3cc837f136a) (w 0xdba181c7690ece 0x29c423d81770eaa 0xc0c3b38799134a 0x1c243b08709087a)) (q (w 0x127c181c7090b3a 0x27041a0823c86df 0x66c3638bf10846 0x1e540ce878f02ee) (w 0x1d5418186e906de 0x1ca41a7878086df 0xc0c0ce81850f1e 0x55a211c36f0dd2)))) (q (q (q (w 0xac40968bdd012a 0x1b1c394834f161a 0x66c0c284230f1e 0xc0c0bb8795033a) (w 0xc0c24f836f0dd2 0xc0e0d78ca2812b 0xb2e0d683410595 0x1e9438581970f55)) (q (w 0x108e0ce84f686df 0x91c21ecbbf0e65 0x83c158800c8b3b 0x91a107c37d06f6) (w 0x91e2548159093a 0x2df45ba87890ea1 0x1d5607d8b1e8563 0x1efa1c8c19d0721))) (q (q (w 0xe4627b83911816 0x1c2a3b0c4a9093a 0x1d9e0c880430b26 0x1d9c3c489030ce1) (w 0x127421e817708da 0x6443b082470952 0x1d8402182ec8ce3 0x1d6a3b3c49d0ce2)) (q (w 0x1da63c4846d1206 0x10f40bb86710ece 0x91e12384a9093a 0x91c1a980431829) (w 0x3132123c761093a 0x1274123843d832a 0x325c0e142478952 0x2b84345834b16c6)))))) (q (q (q (q (q (w 0x22a41f6821d1212 0x250c02c86e70792 0x15742c781410f9a 0x2604012802300d2) (w 0x21436583ff0eee 0x116426381ba80b3 0x22a41e484a90dce 0x163c36987cd043a)) (q (w 0x1a400e814102de 0x1ddc4c080270046 0x7604286cb07fe 0x9400e805905a1) (w 0x51c355401d8046 0x1f2a012cb6707ae 0xc9c36989890d36 0x259c27384ed01ba))) (q (q (w 0x1f140c981ed0f7a 0x1b2c4c080250f1e 0x2d9c041805500a6 0x1a43bb801d0ea2) (w 0x9624e8ca0803b 0x1a0c2d580c10961 0x8642a985110a72 0x73c3b284ed10be)) (q (w 0x107c4ca879d0f36 0x198c4268799094a 0x9e3d08095097e 0xfec55b842d1265) (w 0x30431640598ca6 0x51e2bb819f05e2 0x11e40668ac10e91 0x67c147841f13f2)))) (q (q (q (w 0x6e20e1c799028e 0x27b404e809f17e2 0x374034845b0042 0x1ca404a815f02c2) (w 0x12fc32f81411072 0xf7c1f380cd08ba 0x4dc0a284b90b1a 0x2542ac81c30236)) (q (w 0x1e640a3857f083e 0x2652010c5550976 0x12fc252866b159a 0x11745fb87950042) (w 0x5042c68729019a 0x51c20f8095028a 0x117401340218f32 0x156424e8795019a))) (q (q (w 0x27620f85550386 0x2743a484310959 0x51c0cf828f0386 0x46c010409d8f32) (w 0x33bc3b94021813a 0x2541cd890d013b 0x5043948aaf15a6 0x1c942a5811b047a)) (q (w 0x1e541fd841f11be 0x25422e879917ee 0x52401384b8833f 0x11745fb87950872) (w 0x1e640cf838d08fe 0x1e8c333879a804f 0xfec01387090952 0x1e6422e8bf70f2a))))) (q (q (q (q (w 0x1e740cf847f0f42 0x127461f8794804f 0x20e432f85910f46 0x1e3439487091426) (w 0x1d24560813f046a 0x3740668095017e 0x67e20f80270e3a 0x3ec39482c70ee5)) (q (w 0x152c1e483cf039a 0x3340108095033e 0x1c7406e85630736 0x9e5828021804e) (w 0x8042c784a90f45 0x70e16e8368833f 0x73e09d813f0e99 0x806196832f0f99))) (q (q (w 0x166c10cc8a30385 0xcbe134880085e3 0x348a118c2310441 0x7740f182d5125a) (w 0xd9c5ff43d783c2 0xcbc4008c5709da 0xf5c419880901a6 0x17242e986050f32)) (q (w 0x12743b88cfb007a 0x7745b184e109b6 0x1cda197c1e103c6 0x1a40408a4f113e) (w 0x9a45e081ed0742 0x1e6406983fb18ae 0x174c3028277081e 0xf42e486db19fa)))) (q (q (q (w 0x2d8c27084db19f6 0x1fbc0f081e303ba 0x33521b3c801065e 0xca41ac8717032e) (w 0x78c0ee8b6311ce 0xd6619787ef03c2 0x13b443888d70d51 0x34c134835887af)) (q (w 0x78c0ee8b63060e 0xd661b3880103c2 0x2c40cb84a90e2d 0x181401b840f18ae) (w 0xc37e85c919fa 0x138426d836706b2 0x7840f181dd16c6 0xcbe400832f0fde))) (q (q (w 0x78c36d829119f9 0xcbc0088c35108e 0xa460ee81e303c2 0xdc62b83fb0ccd) (w 0x33f434d81f31012 0xcbc0088cfb0db6 0x77414887710976 0xde40081e303c2)) (q (w 0x25e427680dd0881 0x504404840f0c0a 0xf40858cfd0b92 0x136c0f1849d19f6) (w 0x34c0f084e103ba 0x443cc80370fde 0xf63fe8801065e 0x200462b84ed0881))))))) (q (q (q (q (q (q (w 0x1a6c302880901ea 0x146467e85c9081e 0x138426d849d19f6 0xdc3f780d30f32) (w 0xf45af832f0022 0xde0f181e103ba 0x15f201ec34106f9 0x10cc41041dd919a)) (q (w 0x80419687a483c3 0x206c21786dc83c7 0x2a439641f38e02 0x806534872a8153) (w 0x2e9209cc0370271 0xe62148c03708f2 0xdc46f432d806e 0xd6601b8476865f))) (q (q (w 0x12021b3c0371275 0xdc007437d806e 0x3601b800c801f 0x11e2004c0370011) (w 0xdc5594399806e 0x10ce01b8830885f 0x27521c5c0370715 0xdc5444439806e)) (q (w 0x11de01b86ac8883 0x101223cc0371659 0xdc3924405806e 0x12b601b8b828903) (w 0xa2263c0371851 0xdc4ca4029806e 0x138601b862c89b7 0x19b2273c0370cc1)))) (q (q (q (w 0xdc1114519806e 0x15de01b89d28447 0x25f22c6c0371349 0xdc5f945d3806e) (w 0x90601b82408c0b 0xa5a316c0371929 0xdc08a4297806e 0x198601b87dc822b)) (q (w 0x138a055c0370155 0xdc3be44e3806e 0xc0e01b83028ccf 0x83a165c0370595) (w 0xdc0a3420f806e 0xde01b8bf6828f 0x23c214dc0eb0535 0xa42d1466d84ee))) (q (q (w 0x1bba338c1df05ea 0xe044b246ad88ca 0x60c37746db870e 0x1b3408a87d08dfb) (w 0x1cbc4ae81870316 0x31a238bc1770f76 0x1c9648483830702 0x1f5437e8a7d0ddd)) (q (w 0x1cbc3bc87250c3e 0x35412b46fd8f76 0x1b6c33f88d7134e 0x1bf40a087d303da) (w 0x1de43ea87bb04d2 0x1bf624e87d081ab 0xfcc36681a90871 0xfac39780730fa2))))) (q (q (q (q (w 0xe0463483f11056 0xcc00444398706 0x263c36d87d28e4b 0x2bd43e846418c82) (w 0xfc4415872f00d2 0xe0c1c0864118d2 0x35606a87790faa 0x164441586fd0fb5)) (q (w 0x1f4c36d867d0c8a 0x1f543bc83830702 0x299206ac0d50f4e 0x1c3c41583fb032e) (w 0xe0424e84a90fa2 0x241430e46418706 0x1cbc0d4854308da 0x14bc1ff8c690d9a))) (q (q (w 0x19f441b86450d16 0xe0c1c08a5509da 0x1eec13487d3070e 0x1de406a87910022) (w 0x127c0a08cd88db7 0x1b6430e872f0ce2 0xa2c383843918d2 0xe0433e86450006)) (q (w 0x1f643bc80110706 0x1bf606a87910db6 0x21dc00182d507a1 0x1e4400887bb0c4a) (w 0x6a44a2473781aa 0x1a42c886cd0f4e 0xfac1f887db07fe 0x63c39b88a70872)))) (q (q (q (w 0xe0c1c0849f0e1e 0x1f643bc80110f76 0xfae06a87910db6 0x1c5c63488a70e6d) (w 0x441c183eb0e5e 0x1bf437784e903ce 0xe1c3e983810ef2 0x3543c886db0fb2)) (q (w 0x1ab446c43878faa 0xe141c1838107f6 0x1f541c387d10f9e 0x1e9c6a6870e870b) (w 0x40c38382350e5e 0x1f444c4861d01ba 0x1e4428e841f070e 0x67415a43eb81aa))) (q (q (w 0xe04066845d0dde 0x1e4400887bb0706 0xe141c387d101aa 0xfac1c242b58faa) (w 0x1f4441586470bbe 0xe043ea8383070e 0x50435b42b5856a 0x4432087ba8703)) (q (w 0x3543c8858f0fb6 0x1d1206ac7d5056a 0xfec27680b10a6a 0x1fe402187be8163) (w 0xe0e2dc83b2856b 0x1d421a2c34517d5 0xe1609388a516ea 0x1b4a1c3cc970011)))))) (q (q (q (q (q (w 0xeaa1d9c1450452 0x26f4678402b8056 0x126c08087f90e82 0x106c210832d1166) (w 0x117401584550b1e 0x1fe2015c0d30eba 0x7cc43c89b1030a 0x16fc3e6858b043a)) (q (w 0x4043a08cf10102 0x163c3d186571166 0x28da0f9c0dd0eba 0xf243fc82c7093e) (w 0x33c43a089bd0736 0x108407d8455092e 0x117406e802b03e6 0x205406981ed0eba))) (q (q (w 0x115a015c58f0f46 0x2e1c22c42c788ba 0x23d412c43ab88ba 0xe2c10e87f915e6) (w 0xe9c1968b470936 0xeac3a0808108b2 0xb1c20d875d08ba 0x205426880d303da)) (q (w 0x1084459858f0f46 0xae2c7802b058e 0xb1e3908aeb0e01 0xfa422c890b1849) (w 0x9ac28783db0dba 0x96412b821d04b6 0x117416385db095e 0x163c40a81ed09a2)))) (q (q (q (w 0x106c1d3832c84d7 0x1174135845708b2 0x124c06980810eba 0x5043a081370236) (w 0x303a135c58f0cae 0x139446384eb03ae 0x176429e8a37131e 0x3740b280db19e2)) (q (w 0x22cc3a0808104d6 0x46c09b81430282 0x1d7406981ed0056 0x1e8c40a845d0cae) (w 0x117422c402b8b1e 0x60c16d88c683af 0xb1e0a286d284d7 0x195c015800b0765))) (q (q (w 0xc8c5a4850e8057 0xeae11483cf168e 0x126c24383870919 0x29241968943079a) (w 0x15cc52084590836 0x163c1d588b3020a 0xac2ea865709a2 0x2b4404843b388ba)) (q (w 0x34c524808105aa 0x1d040be810508b2 0x5140a087211166 0x1f341d9811b026e) (w 0x117401580110baa 0x344a015c58f0cae 0x443e68ad101be 0x176c41c84af0c3e))))) (q (q (q (q (w 0x414069808102c2 0x1c84459874102fa 0x4dc0a181450282 0x443e686570236) (w 0x9ec42840df8b1e 0x33c411482eb064e 0x443e681051166 0xb5420880df0b1e)) (q (w 0xa40e443b38cae 0x24021edc229044a 0x443e6848315a2 0xecc16883db03ce) (w 0x37c2c782d50822 0x13441d543e98cae 0xfa42e981f71166 0x10441d982d107b6))) (q (q (w 0x37c32b858f05aa 0xca455e87f88757 0x443e68687093e 0x21443b6875c8767) (w 0x443e683cd0c5a 0xecc28e88b3102a 0x195c2c7802b0756 0x2144152852087d3)) (q (w 0x18b41b482630676 0x19ac3148b7b04ba 0x129c24f87f9097e 0x1f34405876f0b26) (w 0x22cc08281490022 0xac1d583b30a3a 0x125c20d858f0cae 0xa9606f843507d2)))) (q (q (q (w 0x195c1918ce50c5d 0x87417b875c8677 0x195c4a18cd90676 0xece2c780110f9a) (w 0xb3c16883db0675 0xece32b80110766 0xa9400381050a16 0xfa606f80810756)) (q (w 0x8841e1896912ad 0x17e41ac83670372 0xfcc2db845908b6 0xfb4057811f0736) (w 0x24240b08cf518d2 0x8ac124861f1072 0xc8c2418b1d06d2 0xf241e683e9064e))) (q (q (w 0x1c00981050766 0x1f3432b876f0b26 0xeac0ac80df0022 0x163c04082a50e42) (w 0x1474459422b81aa 0xf3c19d83268493 0xa9411582490452 0x20406f86570022)) (q (w 0x443e68c1b0b1e 0xffc1db422b8b1e 0x1d7456883590dba 0x443e6849b0352) (w 0x2214034810302de 0x37c2c7822b0e82 0x14c428e8b848493 0x1a40bb82a50492))))))))) (q (q (q (q (q (q (q (q (w 0x1d04081888502de 0x34c06f858f0456 0x60c4d98a5c81bf 0x30439e84da8457) (w 0x195c1938afd0da6 0x1d72124c3cd01be 0x1fe457980810b06 0xac520835901a6)) (q (w 0x163c3a083cd0792 0x50c0a084951166 0xf3c32b8249026e 0x213430c42498b1e) (w 0xb1a152c5d90a6e 0x195c124896d01be 0x8ac61e87de858f 0xcfc326422b8102))) (q (q (w 0x8ac3e6851f03be 0x33c408080d30e82 0x106c19683a708b2 0x1e8c16388b31482) (w 0x25b4317858f01be 0x13c2115c6570492 0x1c843a08aeb054a 0x163c08d81370282)) (q (w 0x214436982a58cae 0xac115839919e2 0x25b42c780df0f46 0x18ba115c6570492) (w 0x8ae115824907ca 0x148425f85370c19 0xb8407181850493 0x33c415281f2858f)))) (q (q (q (w 0x106c19683a708b2 0x37c3d1802b1482 0x8a42c781c901a6 0x1d0219dc22b0cae) (w 0x5dc0c2845302de 0x33c415287a9092e 0xac19d83590ff2 0x20540f6875d12da)) (q (w 0x37c3d1865701a6 0x2bcc0b542a58b1e 0x4dc18d84dd0102 0x37408081f30e82) (w 0x106c196854d1682 0xa9442883991482 0x37c3d1881503da 0x163c4b681c901a6))) (q (q (w 0x7ce11586570452 0xa960f9838d0d21 0xdfa18dc19d1075 0x21c412c825b0072) (w 0x28fc300433b83da 0xc6c3e684ad0676 0x1d741fd881503da 0xa9422087f919e2)) (q (w 0x87406f87a30056 0x25b40e480d3044a 0x8ac32b82290b1e 0x2134299875c854b) (w 0x163c0158815131e 0xc6e2fe82a510a2 0xc6c19dc1ed1029 0x163c06980df0f46))))) (q (q (q (q (w 0x37c19d87a28637 0x1d021b3c58f01a6 0x20401c86dd0f12 0xc6c1b3825900e6) (w 0x25b40e480d3043a 0x8ac32b82290b1e 0x148429b88868073 0x5d43fc817700d2)) (q (w 0x504080849b02de 0x724069821d0056 0x8ac32b822912da 0xe43e682dd03e6) (w 0x21442c780df0f46 0x14dc35041f3854a 0xb7412c88870bfa 0x2040f987408637))) (q (q (w 0x37c3d1802b0636 0x214411580d3043a 0x163c01c87cd054a 0xe60a08a8a8057) (w 0x4040f9c08502e9 0xaa18dc141054b 0x37c3d180d30676 0x142c115402b8b1e)) (q (w 0xdbc684402b8056 0x944699859305da 0x1cc69986c90352 0xc069852b0142) (w 0x5cc2c988f909de 0x1ea460a40df80d2 0xcee3d486ea8457 0x34a1b3c48f09b5)))) (q (q (q (w 0xe362c9837f9a96 0x20432843ab81be 0xd9e1e683668767 0x6e413881a51869) (w 0x1a44398245013e 0xe642e181a580ce 0xe9c01a83c706b2 0xcbc439888b1682)) (q (w 0x12a406980df094a 0x34c1d9802b0756 0x37c1d5836712da 0xd9e0a08742848b) (w 0x30541768475058d 0xb1e24e82790e56 0x87c3a680fd01f6 0x3f601585930006))) (q (q (w 0x50c4b680c108e5 0x19445c083668757 0x3f406980810756 0x19b447d40fd848a) (w 0x1cec39c81ed0586 0x19ac46b86150102 0x16240d283f30982 0x894254849d048e)) (q (w 0x1c06e86d3043a 0x4040698cef003e 0x129412280fd020a 0x10cc5d243678056) (w 0x69624e8491034a 0x4040828007044a 0x91407e80d3003e 0xd9c09b802b094a)))))) (q (q (q (q (q (w 0x1b9409b81a48757 0xac25283670756 0x34c00f8105000e 0x7e12280fd0202) (w 0x87a0d2c49d0f55 0x40400f8003058e 0x164c12280fd020a 0x3594124401f8056)) (q (w 0x91c13c82e105da 0x221406e8c150af2 0x87c1c6813f01be 0x1a401585930006) (w 0x290c31740df803e 0x37c114814501fb 0x7e015801f079e 0x90c5248b450c5d))) (q (q (w 0x51401586e50a36 0x60439640df844a 0x90e27f86ed0d96 0x1fe2122c60d13cd) (w 0x6743908249893e 0x236c1f842c7831e 0x30c24b83c9180a 0xefc0b78821021a)) (q (w 0x327409680690006 0xd9e3f582bb17ba 0xd9c3a081850491 0x92616387cd02ee) (w 0x30143c5883d1035 0xc41082e1102a 0x199c3b8436781d6 0x1c7c429833d0936)))) (q (q (q (w 0x6343fc86dd06ce 0x9243908a370322 0x1fac0bb82c70f9a 0x1fe409c86dc8493) (w 0x1d0451b81850302 0xb1e339858c8303 0x20c459436782ee 0x1f345ee81a30c56)) (q (w 0x66c0ce87210dba 0x6041b387f90322 0x24da041c2490056 0x21643b941998332) (w 0x66e27684750f52 0x1d7a0d1c671070d 0x9260df81c51a3e 0x110c15c84fb0ad5))) (q (q (w 0xae412243678fe6 0x1fca122c79d0df6 0xb221c3c49d191a 0xb2605081450452) (w 0xe3609a849d0fe5 0xb2438380031a36 0x812164c233020a 0x8d4175835111aa)) (q (w 0x1cec0c180031032 0x46c10242358f8e 0xf442ad832905aa 0x8cc06e823500ae) (w 0x1f1c081873b0306 0x3f202bc6fb0022 0x2840a283cf0452 0xb2402b40fd8eba))))) (q (q (q (q (w 0x264a02bc23301fa 0xa2c2ae89af083e 0x27ac197423380ae 0x8cc68d8dcb046b) (w 0xc6c609423380ae 0x9cc0338b7b12fe 0x362c1e1899d0cd6 0x29dc445857308fe)) (q (w 0x12a419784a50fe6 0x34c00887c7093a 0x1d7402b82d104e7 0x28407e81bd003e) (w 0x37c62142c98466 0x7dc162847707b6 0xa240de82810592 0x8cc05080fd0eba))) (q (q (w 0x3f400f827281bf 0x28406f82cf0eba 0x71a139c0570466 0x37c16982730a3a) (w 0x15e02b823301fa 0x37e37d80e304d5 0x31405f8007135d 0x3f60a180a0818b)) (q (w 0xe0a0e3c0bf0579 0x19546af807700fa 0x1f9407a8a510bb2 0x46c3b180a7038e) (w 0x3143ce813b0e76 0x1f9203bc0d501fa 0xc40c8387057a 0x58441c865f1a36)))) (q (q (q (w 0x50c05f811b00ee 0x18fc07e813b0e76 0x148203bc1310276 0x20643f982e1030a) (w 0x29e22e847f006e 0x1fca05fc4c90e75 0x1cec31f8185093e 0x11541cd80bf018b)) (q (w 0x154c21f832d014e 0x30439d86fb0a72 0x27e427080dd01f6 0x109403b84970792) (w 0x3f624e8d1a817f 0x1f946af8b5d0df5 0x323432f8653017e 0x2fc3f988190fca))) (q (q (w 0x1fca05fc0030f3a 0x346c254849d1b22 0x4c407e80be8263 0x346c25a838c817f) (w 0x109405f828d000e 0x150450283c4817f 0x109424b80bf000e 0x28405fc00b00ee)) (q (w 0x1dc4fc84da81fb 0x32400580071642 0xca467586fa8263 0x16aa0e3c79d0c9a) (w 0x9dc0e383170a0a 0x12743f98197092e 0x1d74254871b0f8e 0x4c43f2875d0086))))))) (q (q (q (q (q (q (w 0x32407e8289050a 0x125a07ec0bf00ee 0x4c607e807708e6 0x65e10c877b0f39) (w 0x65c40c8bfb06cd 0x1c25d8329091e 0x10843f280c301fa 0x349c24e87f300ee)) (q (w 0xc9c1908419044a 0x108402187c701fa 0x2fc3ae80770262 0x127453b87c68263) (w 0x1dc09888f115aa 0x4c605f875d01fa 0x29dc37d82db0489 0x12a424e87c70fe6))) (q (q (w 0x2fc21f853b0086 0xa1407e82770f3a 0x1c00588d10fca 0x2c844c440fd80ee) (w 0x3240cbc0070016 0x1de03b832101fa 0x1dc05f85990261 0x66203bc0bf0142)) (q (w 0x7b414d40bf85b6 0x4c606a85b081fb 0x16e20ccc0d50b6d 0x3543ab41c781aa) (w 0x91606a85ac8467 0x492135c0d509ad 0x35405a412581aa 0x8be06a822e816b)))) (q (q (q (w 0x6a139c0d508dd 0x35400a401b81aa 0x9fe06a827e802b 0x323a00cc0d50031) (w 0x354103428181aa 0xa3606a83c0840f 0x1aaa02cc0d500b1 0x1dc33740d5826e)) (q (w 0x440058106857b 0x322c25c42c5857a 0x27e45678055086a 0x19bc20f843114de) (w 0xb1403b8c9d10c6 0xb2649884e0858b 0x117425f42c5858a 0x1fca168c2c5019a))) (q (q (w 0x20e432f82d10a32 0x1e744f586fb15d6 0x1462168c41f0022 0xd9e066835188f6) (w 0x12fc3f94383858a 0x57c41c865f0706 0x18fc22e82d101ba 0x46c162871b019a)) (q (w 0x1cea168c13702b2 0x25e2168c2d10282 0xe9429c43838202 0x29c25f85530cd6) (w 0x1fcc40c80c505c2 0xdc14886fb0e76 0x117406e81010902 0x33424b84e113f2))))) (q (q (q (q (w 0xb1400382d1083e 0x57a053c0110f3a 0x172c00a888f0082 0x256c33586290bbe) (w 0xa443ce86fb097e 0x13844fc80dd020a 0x1dc20f87630ffe 0x62c0ac80cd08ba)) (q (w 0x62c4fa8aea802b 0xa2c08282d2818b 0x1c6c06286fa8523 0x1f1c00a811b026e) (w 0x33422e87f3014e 0x107c4c982910f3a 0x5401c873a802b 0xca465b40158c56))) (q (q (w 0x2b8437d8d5504ee 0x1fcc05387c712ea 0x1aac3ce82c901ba 0x24c403b866f0862) (w 0x10c43558107002a 0x5449882c90cde 0xe6c264401580ee 0xf2401b84550073)) (q (w 0x127c38d817d092e 0x29c3e3841f002a 0x29c1b38930814f 0x19ba053c0dd002a) (w 0x29c39d81011582 0x1c72053c077083e 0x5405380c586a2 0x29e00889b8802b)))) (q (q (q (w 0xe12083c4d5040d 0x442c5417d8022 0x17e0ac805e840f 0x252a0e9c01103a5) (w 0x764051429188ca 0x36600580d88147 0x8ca162c49f0125 0xaac0a342c9848a)) (q (w 0x99c039825485a3 0xd4617d877085a7 0xd9e0088c1b0f99 0x1ee42e3850916d9) (w 0x15741058011060a 0x31bc40d420b8f72 0x1ee400887cd0516 0x1d4c105430581a6))) (q (q (w 0x171c1828741131a 0xda2105c7b90516 0x1f342b282d50bc2 0x336408d80d30022) (w 0xa2c0ef81d90692 0xd420efc3290022 0x2462157c20b055e 0x35410e830595a2)) (q (w 0x79c49481db06c2 0x77c15783d10b9e 0x34c00887cd0652 0x1ae416741df860e) (w 0x1dc2157c28b0b9e 0x82c17a82fb0c16 0x77e0ef82af060e 0x22cc1a4813d19b1)))))) (q (q (q (q (q (w 0x4407c80ff0d72 0xbec3b883810516 0x1d04183820b05ea 0xc1406940f983be) (w 0xca409e8327043a 0x173c15781e71166 0x1d0407c855f07a2 0x443e6828b03be)) (q (w 0x173c47988b281f3 0x1d040bb828b0abe 0x1fe209ec0f906ce 0x33643808b07033a) (w 0x1adc4a18c3100a6 0x443e6828b064e 0x4f407c83670e82 0x4ac6538720827b))) (q (q (w 0x3e41b38741027a 0x17207cc0110f9a 0x3ac02ec7eb1afe 0x78209ec7eb0e02) (w 0x242432f84c30006 0xa3406941df8976 0x1d0449f8b5b0c8e 0xff4047876f1016)) (q (w 0x1e8c00887cd0fd6 0x97c380408f827a 0x4f63f589090cbe 0x4f45ad806911f1) (w 0x23e04787eb07fa 0x23c0ef88b901a5 0x1743f583fd01ba 0x23e16e8a9a80bb)))) (q (q (q (w 0x1f3209ec2450b65 0x89a0c5c7410316 0x119448a41df87f6 0x357c150420b8742) (w 0x22fc1b642278df6 0x359465586ea848b 0x37444d425f8f6e 0x163c1238180851b)) (q (w 0xb3e2548bbe8303 0x2f14165c1370595 0x2efc25d894d059e 0x7320c0c1850302) (w 0x327424b814700aa 0x440968bdd077e 0x1112167c903083e 0x240c16781950f12))) (q (q (w 0x6060c0819102ee 0x6060c082470055 0x65615982a90a71 0x60625d818106a5) (w 0x8e2154c1690de5 0x99406c423996fa 0x5bc0b88755009a 0x4b464083571822)) (q (w 0x14c04d818102ee 0x4b40b781710eaa 0x1b42026c18102ee 0x134389818d0ed2) (w 0x1360c082a902ee 0x73404dc593028d 0x440bb8903039e 0x1d3206cc1770f12))))) (q (q (q (q (w 0x25e407d81cd0136 0x1e24026801101b2 0x265c4bc409b82ee 0x3660e4814112ea) (w 0x5dc04d87891666 0x26e0bb846d009a 0x16a0e7c49b0c09 0x5dc0e780ab048e)) (q (w 0x163c36e41cf809a 0x5dc26580ab048e 0xee46a488b484cb 0x99423e857701ae) (w 0x1340bb81cf031a 0x127c0c082a90136 0x634390409b809a 0xe0c06c40d78dba))) (q (q (w 0x81c2a540d98282 0x5c406c805300aa 0x35a029cb330282 0x14c04d40d78b1e) (w 0x1632026c177009a 0x12a464040539362 0x1eaa06cc3070137 0x6040bb80d9007a)) (q (w 0x83c0ab403d8272 0x1d6a030c34f00c2 0x312c0978061068a 0xaa030c26f04e2) (w 0x4409b85af0d46 0x183c16040d9800e 0x14940abc871025f 0x3641d8821d0fe2)))) (q (q (q (w 0xc243fb82e100c2 0x1ccc071825b0022 0x34c09c8c4b069e 0x26c13782710552) (w 0x2540bb803d0272 0xf602681810022 0x1634030c47b1361 0xf6026803d0b3a)) (q (w 0x13401e82c51299 0x1360158518807b 0x26e0e681cb0add 0x1af4365818d0e19) (w 0x257409c824281b3 0x1fe209cc03d0d82 0x101406b41818316 0x5dc26584990156))) (q (q (w 0x127c24e803702d2 0x35e01e83908157 0x35a0c5ca1f0e81 0x67415840d78156) (w 0x35c27b87270472 0x5dc01e81390156 0x2ae4cb8974807b 0x35e098863b0795)) (q (w 0x4e621080fb08ad 0x10220c6c1450445 0x7b42f282c304ee 0x31fc565865e8397) (w 0x2a43df41cf93ce 0x81e13f8a0c8153 0xbac045859b18fd 0x88e2548712841f)))))))) (q (q (q (q (q (q (w 0x22ac32a808f0895 0x10742b0408f909a 0x7040df82588473 0xac607a802684cb) (w 0x19d2159cbcf0be1 0x1bb20e3c1e5038e 0xfd426042c58542 0x9ce13984be859f)) (q (w 0xb8e16782e30b76 0xeea078c0f102c5 0x94c3b1430589c2 0xbe43754309837e) (w 0x87c3d987b107f6 0x1b7217cc2ed0b26 0x8dc130405d80ba 0xba41b28baf0a5e))) (q (q (w 0x1be411bc4ed05ca 0xbac37d86f50dc6 0xba62bc82f884c3 0x127411142f99a66) (w 0xd1638880d28447 0x2c6a1a4c1050ef5 0x179c3d9813100fa 0x1eac385811f023a)) (q (w 0x127425480dd0792 0x1d2c08d84e10a96 0x574506434f8f72 0x57623183fb121a) (w 0x1ee41d087b3034a 0x1edc1a783bb0f62 0xd24270434f85f2 0xd4e67f86dc86a3)))) (q (q (q (w 0x5721abc3451031 0x564495871b0742 0x46c1a883bb0952 0x4841ab82230242) (w 0xd961a2881a86af 0xd5e1a782f906ae 0xc1606e80f50609 0x3344384836792e2)) (q (w 0x8f416e83668703 0xd5c1c084a91042 0xd3c0908311061a 0x70a186c2f90236) (w 0x534102434f99a6 0x8d620f8234829b 0x1ecc1bf81df0349 0x17a20d2c159083e))) (q (q (w 0x263c28681e50c72 0xe841bf81610bb2 0x1edc3d881a50776 0xd1402b41a582b2) (w 0x206418580d2868b 0x34c38883868617 0x197c1a283bb0616 0x69463b81611072)) (q (w 0xe2a0d2c2f9061a 0xd441a48aa713d6 0xc2e20f81590ef6 0x6960d283650f71) (w 0xd1640c81df0fed 0x5343d581df0f65 0xd1416e823501ba 0x127463b8021083e))))) (q (q (q (q (w 0x1e844c2814c846b 0xd5e18681a50f6e 0x118c05d8bf5101d 0x1e542ee814c86cb) (w 0xd5c1b2849d0f56 0x176441c86550cbe 0x8d41dd82b102be 0x8d617c81a5061a)) (q (w 0x1e8c16e89250299 0x69411a87b91042 0xf3c3a6414d861a 0x13842a5851d020a) (w 0xf2432a803a834b 0x34c67a820d0bb2 0x6941dd82830f62 0x35a01dc5970236))) (q (q (w 0x2d6c1f883d30092 0x694627803a8093 0x1eda01dc1590236 0x94410240d78616) (w 0x136c24f80dd03c6 0x107c06b8c810936 0xbe40a6803b0b2e 0xf2c000854e81af)) (q (w 0xf4c11986370c92 0x176432a870516b6 0x6960af85db114e 0x232c233845f007e) (w 0xa0c3d887ad02b2 0x35c1dd8c4f0b2e 0xbe40a687b70076 0xee0a6859102b2)))) (q (q (q (w 0x7ec12f859b0115 0x1e343db85970f56 0xdc01c8562807f 0x152c06e83c9007e) (w 0xec17c814d09c2 0xbc429040398236 0xeec3db87ab075a 0x153c092864e807f)) (q (w 0x22f4635828303e2 0x47400c861f0cb6 0x127c0f1870b0386 0xe41dd80f5007e) (w 0x1d2c17c814d0b2e 0xa8c3c687b10f6e 0x166c36740198076 0x5340af82050bb2))) (q (q (w 0x2fa401d80190546 0x5342c8803b0f1a 0xeec5b5815c8033 0xee3d481fa8073) (w 0xe41a884a90f1e 0x1e9408d81210e1a 0x25cc06940398f8a 0xbe40ac841f03be)) (q (w 0x28a201fc0190f8e 0xeea045c46304fe 0x6d401c808b007e 0x1f2c3a782f90f8e) (w 0xe600c87bf0f8a 0xe43d2849d1235 0xe4c60180198032 0xc00cc01902b2)))))) (q (q (q (q (q (w 0x235c132822e8073 0x1f603e80f0807f 0x19ac2ef811302c5 0x1612045c65f1212) (w 0x107c2a3842f17be 0x3c6220805281af 0x36c0b2830f0b99 0x346c01d8d468227)) (q (w 0x7140e3403b951a 0x53601085fe824b 0x2eb20aec11b0609 0x4cc41c880f0cbe) (w 0x574188808102c6 0x4ca0b2c5930626 0x5740b287f10b12 0x164c0ac83110626))) (q (q (w 0xe2c553898882bb 0x564182841f13d6 0x164c07a83bb01ba 0x7165d68a4682cb) (w 0x7140e3c0810225 0x34c0af88390cbe 0x1d413e8124838b 0x44c16184e500f6)) (q (w 0x1fc43f985251086 0x22ac4c781c50b26 0x5740b2815f0bb2 0x1d600180d30022) (w 0xeec47082b11b85 0x1d43ca879d0042 0x4406985930006 0x34c099899a80eb)))) (q (q (q (w 0xf403280f502b2 0x1d40ad8011012a 0x71a089c3130622 0x19407a897703da) (w 0x44c0088095007a 0x2d203ac07501a6 0x1ec16182c10532 0x1eca020c04103da)) (q (w 0x1ec400187b70676 0x4403a878d0f56 0x57c020816280f7 0x1ea020c5df0c2a) (w 0x1d40ac87ab0402 0xa8203dc38f00eb 0x44e17080b583ba 0x34c0f68a790dd5))) (q (q (w 0x1ec43c680030f6e 0x1ec0a641338022 0x2da03dc1590022 0x127403080d300de) (w 0x164c03d85910a32 0x1d2030c0750266 0x88c02d406f893e 0x1bc03a84bb0242)) (q (w 0xa0c15081fa829b 0x176432a849d1a8e 0x1841dd814d02be 0x4cc2c9807b0006) (w 0x14c363406180ea 0x232c26f845d029b 0x1c241dd81210742 0x1e6c3ce849f0042))))) (w 0x1ec03a801100c2 0x30c1330b26 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2039994),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1581239),(10,118210050277488),(11,14362787926),(12,136352328269855),(13,124836680528061379620634655),(14,58035339139938382456430656),(15,14429347855),(16,118209714733110),(18,139101107109921),(19,819717807968346135),(20,6899911046515666509959),(21,16913195123),(22,896319142465953906),(24,102261091606586),(27,15101272279),(28,12886425631),(29,9298276008118293291040),(30,1761313),(31,1072086299564922611997035716622),(32,8782565639842110285384908540207126),(33,139102583791803),(36,6774579849564469983860746981851142),(38,138553566355656),(39,12483190886),(40,105562713768000),(41,123709555220625),(43,14429905008),(44,8376924878735887951176224853385250),(45,138550948626460),(46,76170222490771708669861920),(47,8301877106358865879063),(48,106115354591263),(49,968389380955103382),(50,14362001441),(53,1139540460647653546),(54,1139547605325471858),(55,106115355615263),(56,12322934004626560901137),(58,123158255845407),(59,1204336),(62,1288059732145463303),(65,1134975279509544985),(68,10604380303),(69,106695673542748769691623438),(71,1042382087327481035551121268758),(72,19647110820264355939172366),(73,86871888756769),(74,12214255649),(77,76171477031510404481728626),(78,100066161770511),(80,12483190896),(81,524949448326762066995364200593),(83,869296994677686418),(84,74961665822243225328312384),(85,7932942218294585385098),(88,299616250293804031866558930976),(89,1116979573369020446),(90,299612924825390815511258259481),(91,138550948528144),(92,4612231018311381049395),(93,12618117938603604238358),(94,1008906381753581655),(95,11806208971389616201745),(98,123709487759474),(99,842274297670189170),(101,7932942212246935855218),(102,118761685311602),(104,8265010643666361106462),(105,46),(106,842273747042017394),(107,139104932782194),(108,864776900026048537),(109,16624574865262352122691598),(111,4132363436726442835999),(115,6862796847897752903769),(116,6912663591),(120,136904298733713),(124,1135009922716500082),(126,93696215596118192817561625),(131,4132543599405718667321),(133,1121530462801936498),(135,79171682705455),(136,34155733468816078933450784),(137,36573843362474464784080921),(138,1121520013012082833),(140,36573216092080926179401742),(145,1117015867252408409),(146,513464784553852934),(147,824246153520504977),(148,123149664657432),(151,1364621477110136854),(152,1787947744971800582),(154,136351723864161),(156,118761685508243),(158,247603725516224686323537100806),(163,1017931725769457778),(166,8302007716803896590352),(167,869297544567668850),(168,20106906153538239719257918478580187158),(169,139104932520117),(170,1139533863913267344),(171,255032575083620988169172074518),(180,15101255704),(181,3813556026193075980536481566605326),(182,123152148144215),(189,31435871731103500308176927),(190,824246153520488512),(191,117655261159513),(192,9298167925029865488417),(196,3837386685927330725902),(197,9298023791149957742625),(198,1139513522344231051),(201,4169428079252425007121),(202,115461137539186),(203,118211594313875),(204,1823976541990764550),(205,450646748475349847344255541265),(207,119309226369078),(209,1121499123834781831),(210,1271282689268531670657138805888942218496098318),(216,6641625096039064371233),(218,105559626489920),(222,842273747645841542),(225,11806461178467179749408),(228,94018043199622),(229,886458763679773548573985464342),(230,124804368777350),(231,2454456317570585903216530626387990),(232,14905419600110310195234),(233,1116993322700849286),(234,12323244775540838023215),(235,118210788769881),(238,1544801199621603384),(239,7748141471044366229518),(240,9298276029016866521177),(241,1135012671697158205),(242,23757471843),(244,86743637538542289527496718),(247,1139547609419292786),(249,716157013214765191),(250,8265105217604838694970),(252,12215189671),(253,16912957464),(254,12215181446),(257,83022792745098),(259,2312449739784081361135498978148384),(260,100617193595030),(261,31133418915257762749554702),(262,31133049921837739807072278),(263,37783396411919996394143769),(264,963873134192189555),(265,74959230379077708355452953),(267,136905573990569),(268,36573585103541737923993632),(271,136351925076083),(272,1342104577746755594),(275,1540297600531095607),(277,460550268863464905137457651744),(279,8782530966035846037480816169443342),(280,1342132616232787978),(283,61147003124512628422653508916955521058),(284,136904366006386),(285,8301998709603099164816),(286,138550948839478),(287,36573806464460724954718233),(288,869298094256513184),(289,105563720646689),(290,36574286084320138245832736),(291,16979484705),(292,24025686051),(294,139104932790485),(295,102816619348115),(296,1116994966531817529),(297,11142342363015744405542),(304,13577362151128839987257),(306,166029410197518),(309,309519165997517732022256468002),(310,4169432570757491458065),(313,123323420558933361495900185),(314,106115422830749),(316,102266796138550),(317,1121499123834839191),(320,1072086299564922611997169942559),(323,102816485367922),(325,102816619585650),(326,57127316186261854995341326),(327,102816350888050),(328,3800466176179932749849),(329,819754100241612915),(330,36573585072016539659739153),(331,9335174016363585175666),(333,11437526309087280939033),(334,6957173539756478022558477596229657),(336,12618117929805699014681),(337,9150449853955188408377),(338,968361341395017863),(339,968389379277144214),(340,14429192216),(341,1017931725836279922),(343,846779546632380530),(345,26296202859673312393682958),(346,8265105218154795892800),(347,1116979574979878942),(348,100063075033111),(350,9262121072),(354,103370241671758487270981687),(355,123709487841394),(356,247613398103517339262421909510),(357,869297542956982386),(358,9150449851754554531870),(359,193520556679200),(360,1017931725500735602),(361,1360122824748253201),(369,58488060295676678343869421210990542873),(371,12322825909438941159438),(372,1116994969887318048),(374,123157785501792),(375,4169401045560368422944),(377,1116998272918880313),(379,34154552733070276901994527),(382,139104932602037),(385,123709554925713),(388,1360122824748253219),(394,14508844018487257410519054),(396,4464580488031405129753),(397,968376734893351047),(398,9150593966938469883951),(399,240186967199448545411949912086),(406,14228750536),(407,2072776),(409,123617277192009961460531234),(411,846779545021571226),(418,74961665903273925304115214),(420,968374535333027937),(423,36574175444388092903350304),(425,623965305704423082443699208224),(426,477901379087848868263737286671),(428,123709622509772),(429,11437373171306787553299),(430,508960088569348128),(431,9150593984536695955545),(439,8265006138415385100321),(440,237499880882190),(441,9150593972433880285216),(442,136902151151776),(443,1022573837773095336522956595222),(446,136904298930380),(451,12987647305125219459104),(452,1008911873942495263),(456,123158188490785),(457,123707944321057),(458,16980385997),(459,2072789),(460,136903762043084),(463,11474311710845455228953),(465,34155733468828174500757526),(468,12886196257),(471,1116998823077904544),(472,869297544567799922),(474,105565599301696),(477,14362820694),(482,124258908258418),(488,842274297670320242),(490,106394622720071898432667680),(491,20106906193156853304402915175497547814),(492,4543559366863436102777115330863136),(494,86868264083471),(496,15033565265),(497,435806883542358030672054009992),(507,1116998271308333089),(512,827018904956652917954401984559),(514,123709286916241),(517,279805884528870633537433624608),(518,1116979575516766238),(521,6899902026121064046707),(522,299615645498780756036223762457),(523,1522279351851835410),(527,14430134386),(529,1008911876157349921),(531,963886882650996851),(532,711654509876879385),(539,1135041810433212531),(541,554644893711792767924701577248),(542,123155772473377),(544,16711950553),(547,968374535333167168),(552,5030592244435372884401791496732807),(566,87971601719435),(568,1139547610090487922),(571,98968060395688),(572,119311106113690),(578,1121530462667980984),(580,1117016417008984224),(581,819754099772031030),(593,76171477238713925323776114),(597,869298094323687600),(599,3481903),(600,74961149299900563212877938),(602,1139547609016713330),(603,136354476007629),(606,9335174015815440072873),(610,972895726676861066),(611,842273747646120104),(615,16645005501),(616,1859699),(617,4317051569790614134802),(620,2398324453952106733582),(624,118207835979890),(625,9335174015815440072885),(627,98967590625448),(631,12483534963),(632,36572035410387666330664985),(633,138549069242398),(634,13282196222757367775272),(635,123158187483160),(650,47757034495803778010447902),(651,139104664068210),(652,123709488169074),(654,14429905043),(657,15637995654),(658,1008906378531954727),(660,1616854395612930118),(668,134154512908402),(672,842271545871089778),(673,824246703410520199),(674,124808731189362),(675,139104933027954),(676,1139547610090717298),(677,118211057238130),(680,1017928977057505394),(682,15168348274),(683,1139516821147631786),(684,9298276030116244635762),(686,842273746773524594),(690,842274297670336626),(691,138551350943808),(693,61056435924611024069853206),(694,111063224967282),(695,9298276030114096889970),(697,972895730502393991),(703,124259243827314),(705,4169401058205691543566),(708,1008893184392421391),(710,1843400),(714,224308694499386),(716,16443220083),(718,123155906789409),(719,34154552733070276633559054),(721,1121499123901980838),(722,9335156007464110366890),(723,864726316518465559),(727,56826413437437135541125235),(730,2312442300355490579888528234397714),(733,15089887040847405711394),(734,864791188308484119),(736,3514655),(737,1139547057717354611),(738,1139547610090455154),(740,134155586953330),(741,3547417),(743,842274297670066290),(744,3416349),(746,118761685704851),(747,1139547610761625714),(750,9150593972441799458873),(751,3547423),(753,14647165183078376472610),(754,13208332681419566800943),(755,217711624732730),(756,219910647988282),(757,1139547609419415666),(758,299615645461932312131952443417),(759,12322934004627232448526),(760,10551929453568162258958),(761,9335169523759611019379),(762,3219755),(765,2629935),(767,117659959279639),(769,1098993770350174322),(771,1121511768487010418),(772,96718677764131256539545629),(773,846779546565189746),(778,3547447),(779,1540331134025130066),(780,13872496542762075086873),(781,1117010367546597430),(788,3547457),(790,9187446939189165613191),(791,129755929460851),(792,3252579),(793,9298280510623912878195),(794,827043686792081221253765259274),(796,3285347),(801,2951812335760220307470),(802,3514703),(805,1504383700329660486),(806,6936818044912748806259),(808,711649014735487006),(809,3383639),(810,3449175),(811,16912957555),(812,3514711),(814,80273610948710),(816,869298094189404320),(820,139100435513398),(823,80273610948720),(827,36271648796553706417479720),(828,138552827535475),(829,31435871654542306642878486),(833,1139544861982597307),(834,842273745699651698),(836,1116972981198831736),(838,1139513522344271986),(839,851280397144834163),(841,4169450602748791087136),(843,1072087206259336866963938205728),(844,1042382087290659613793833115686),(845,1121512317907263602),(846,1139547606802047090),(850,475413105969906872746403815456),(852,130568453148416927244681254),(853,842273747041992818),(855,846779546565034098),(856,963870385950048399),(857,14161469587),(858,3416445),(859,842273745968218226),(862,85771571175457),(864,123158188507169),(865,118211594018951),(866,86868935172111),(873,6899902032168378056819),(876,102816619323506),(882,9334894774494520754291),(883,963881381267652723),(891,134152969150578),(899,102816619257970),(910,118761685434482),(911,103366643679391),(914,810742500658585735),(915,123158188392481),(926,950359589014364275),(932,819735405792378934),(936,864771402066083904),(941,1008886590141939808),(942,16912375920),(946,136352328237113),(950,299615645461891771489036132384),(957,100614307520609),(962,34155991763778153507848224),(980,36574175471427282517884953),(1008,463043376060961994285355622414),(1027,15975173134247602159645),(1042,554640663098753021868756951062),(1043,1589895470011703334),(1050,11142342353119804121105),(1051,3383655),(1052,3383583),(1055,31133086873864435977625614),(1056,31435871654537908059422734),(1057,1117015860474355808),(1058,136354475065433),(1060,139098824359964),(1062,3449209),(1063,12987052816778589241376),(1064,138555109081203),(1066,1117015867454554321),(1067,3383599),(1070,36574286124865180886564896),(1074,123159664599129),(1076,36573843430029008950460454),(1077,57128054056024804384047118),(1078,3481959),(1079,7084369466306188484638),(1080,11142297321521979711530),(1081,86871082655759),(1083,11806425149669892284448),(1084,14206428078128464511811598),(1085,864776897878794299),(1087,7464798280505647068122456495882272),(1088,1139513520800653469),(1095,10551974489564368805902),(1096,34155991790804699544371238),(1099,105561438552128),(1102,1139513522008596634),(1104,3514721),(1106,824246153520488583),(1107,3481935),(1109,3449143),(1111,8264992611671437213754),(1116,12322888965331752443921),(1117,824246703410593939),(1118,3383607),(1120,2629943),(1121,19647073926779507122053142),(1122,2810167),(1123,16926990828142991851642902),(1124,26297162157928485549760526),(1131,3547439),(1136,9150593984536427307062),(1144,1139516821147631770),(1148,102815008735374),(1150,824241204979908742),(1152,19647258394225192422604814),(1153,118208238706835),(1154,100616052662419),(1155,475423987039837875248516300822),(1156,3383631),(1157,118761685377159),(1161,16912269371),(1162,26599578080260235488075790),(1163,869297544366366874),(1164,19647258394225192691089440),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1171,14508844000472858901004302),(1175,3481969),(1179,11806208971939372072977),(1184,12618090908207934595091),(1185,102816753819802),(1190,123155906691105),(1191,1135030261869674529),(1192,13872496542762679066649),(1193,1117015859333111863),(1195,19647258394225192691040270),(1196,9298167931629888307354),(1198,105563720744993),(1202,13208332681418425950255),(1205,1008906378532102201),(1206,118211057508499),(1207,279794095952431733781381193750),(1209,864777994169081871),(1210,102816283967647),(1212,1013416029702013078),(1216,105562780344367),(1218,136352327213111),(1220,118211594076294),(1222,102816283877515),(1223,3449191),(1228,7084297404314104045593),(1236,67705232969259177191153689),(1242,106115020226720),(1245,864777993162448926),(1246,4169401040061937737753),(1247,58032608742547210662961183),(1250,86867928817694),(1259,30239724199960),(1260,1121530462131003561),(1261,1013397337668722827),(1269,118211594494102),(1272,118211660873787),(1273,923334690366144648),(1279,16926990841650492131688462),(1280,11806479192865420607517),(1281,103366643826847),(1283,1022432576684834975),(1285,508960090112999438),(1286,29319698144468883111936022),(1288,11807033199941621514272),(1293,87971601817742),(1294,1121502421430042769),(1296,3579064711052293357600),(1297,529893348768565748528165683214),(1298,106115422855322),(1299,819734300173066256),(1308,869291496448458889),(1311,235851754438736),(1312,118761685926023),(1314,111613048217770),(1315,100063074705447),(1317,1121523865061089449),(1320,10551929453568162258970),(1325,106115422896285),(1326,10551785333982039891993),(1327,15638003879),(1329,3579064714900986707990),(1336,1013428676904345745),(1337,16926990828142991851642905),(1342,96718234826095207838384153),(1350,16912957542),(1353,819742553758736438),(1356,136351656190009),(1362,14094262426),(1365,11806461196059701379097),(1366,2908499),(1372,31131906138136776894832662),(1373,31131869213123432084135958),(1374,3579064702805016510496),(1376,14094393483),(1379,1135043461982617789),(1383,1139516821147566234),(1384,1135012667535532079),(1388,118211593429015),(1392,103366643761311),(1395,1504264402646474766),(1399,157232310509590),(1404,122105197422654854925770786),(1405,115462278439071),(1406,102816485294234),(1417,869295894964723857),(1418,117659959222411),(1424,98416425255046),(1426,128107534418070),(1432,16913375404),(1435,14508844018487257410486286),(1436,102265185525790),(1441,279794095989347741577211330592),(1447,116009148244110),(1448,824246153117778006),(1453,1504258906229702670),(1454,12618009843414642122777),(1455,810742502202261534),(1457,864790096045736000),(1460,111063292403859),(1461,117660629655616),(1466,87421711687819),(1468,36574175471427282584936465),(1469,1072111387911702669827462397966),(1478,6604650535400831533190),(1481,100061397180470),(1483,103366643605651),(1488,1121502421899878560),(1490,7969961829223346978962),(1494,193521630584864),(1495,13577348635934797389872),(1496,1139516821147680944),(1498,711604479078096926),(1499,819741997962567710),(1500,1139547610761617589),(1505,138549068783646),(1506,138550948642846),(1510,9150242661980829327447),(1513,136354474958935),(1514,86867257647134),(1517,136354475982937),(1527,100062068351030),(1530,1585329197751664672),(1534,7932964730244871307328),(1535,13208337187767973240879),(1538,138546787311687),(1542,7121168378860896133150),(1543,1135043453861634153),(1545,4543774792309250200229201235247240),(1550,819742004003135622),(1551,12322934004626560786446),(1557,79172353777679),(1559,13872496542763753201720),(1560,824252750724522122),(1562,9334921798841533825192),(1564,75263934283211826116313222),(1568,113643491678320666228826199),(1569,1139513521673158810),(1570,968375087236694151),(1577,864791189852258327),(1584,1116992771199459367),(1587,4169401035662884593686),(1591,56523849616816649693036575),(1594,11806425149670160719904),(1595,253967),(1598,1771099121151472033814),(1600,138553499009120),(1602,86868264230945),(1604,869297544030847121),(1605,1013416029702013070),(1606,1585333595798167584),(1609,12618117929806504124441),(1612,1734183115005916078102),(1614,106115422740637),(1618,1657386792259166225),(1620,1139535512979595432),(1628,36574175471427282584993817),(1630,5756041752418271895585),(1631,138552827338838),(1638,235852828254240),(1641,176479200354336),(1644,76169411027718040785748122),(1654,279800745413397015364444094489),(1655,819741997224288271),(1656,16912375832),(1658,1288055334098952214),(1659,10551929449170115747865),(1664,13577312604388260847663),(1666,864770297587687439),(1668,4169401045560099987488),(1671,11843201539279130247199),(1673,96723363430780763346690080),(1677,16912957552),(1689,105565599457344),(1690,138551351525440),(1697,1139535513248047272),(1699,138555109621880),(1700,12148154512),(1711,7516905543),(1727,1135024762163830873),(1733,193530690281504),(1736,85769423953953),(1747,31133086873872682381991961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127402d817903f5 0x186030807500de 0x17142a480c9014d 0x1d60308b3880df) (w 0x13c050822b043d 0x1b9a03dc2ed0006 0x326005813f079e 0x4865d68827028d)) (q (w 0xeec5ea8463040d 0x145439d41338242 0xc39f415980c2 0x566030873302b2) (w 0x14e42588517075d 0x4420f8903014e 0x118c02c8c40814f 0xafc05684d280b3))) (q (q (w 0xb84056c42d022e 0x1be430b80eb0c32 0x20dc426824900b2 0x198c2e586150ca6) (w 0x445fa866b0cbe 0x185407e405988c6 0x89c37d81178cb6 0xeec0698059101e)) (q (w 0x16603d8159014e 0xeec1d08bdb040d 0x1dac40c83fb014e 0x1ec0ac80591026) (w 0x2194089403b8076 0x29c1dd83a10de6 0x32043f887f71086 0x56403d803b0fe6)))) (q (q (q (w 0x350c34e8ba08077 0x16603784fd0bae 0x4ca01dc0030075 0x1ce4008872309da) (w 0x1be03089c50e76 0x1ee01d801104f1 0xe84103805911c1 0x1e543a380210776)) (q (w 0x1ec11e80110f36 0x4401d879517de 0xb845bc804e8077 0x1bac3648003043e) (w 0x1d40d385930f66 0x1ba027c2ed0076 0x18439f873901d2 0x59c4f54059809e))) (q (q (w 0x107c2838497065e 0xe84103406f828e 0x3ac056895080eb 0x185c37c881305c2) (w 0x20dc426824900ea 0x198c2e586150ca6 0x2f6c261866b0cbe 0xf84008806f0776)) (q (w 0x13c01d8059034e 0x1845e280598006 0x351c2f681fa80f7 0x100c05b40a7951a) (w 0x1ec0d38d1b014e 0x16600180590076 0xeec5ed83a10169 0x1fdc379801100de))))) (q (q (q (q (w 0x1fc4030873312a6 0xc64087f31086 0x13e027803b00b2 0x1845e24059893a) (w 0x7b418c81fa80df 0x351c68d84ed01a6 0xeec053ca8d00f7 0x195c03781ab058e)) (q (w 0x1bea02cc04f00b2 0x162037c0fd09da 0xf403240598006 0x13c254859c80cb) (w 0x10f2056c061178a 0x37453140b58952 0x3a609d816f016f 0x32f404280b702e5))) (q (q (w 0x36441d083fb01d2 0x5dc23680650952 0xf40088bdb063a 0x2d4056804f00ca) (w 0x1c62056c0d3009e 0x1fc437c81910952 0x192056c04f015a 0x2a34056804f00f6)) (q (w 0x144c33b404f815a 0x13e001804e80f7 0x5c2056c10d02dd 0xf40bb816f0d62) (w 0x2540cd879a816b 0x69c36386e90f3a 0x18439480950076 0xee008804f0f2a)))) (q (q (q (w 0x4401d80030f41 0x29c01dc49d009e 0x13e001805900ca 0x44027803b0479) (w 0x15f451f86a68077 0xcac424404f89da 0x13c2318065069e 0x1ccc395873b138a)) (q (w 0xb3439687390e7e 0x2f1415d803b0032 0x34ca02cc03b0032 0xdbc11540618076) (w 0x1eac3d887b309de 0x29e10f85930076 0x1e9443b86990c45 0x13b401d82bb0546))) (q (q (w 0x4a205bc1ed0f6e 0x286c1c840e9833a 0x118c03a405180a2 0x7b409087bd021b) (w 0x1efc3e381b509da 0xaec01d874f0f8a 0x21c41878b428227 0x215c13481ed016e)) (q (w 0x19fa05bc8770c3e 0x4b44b2871b100e 0x27ac26684790736 0x51c066810108b6) (w 0x19bc3d982bb13e2 0x2314113412180ee 0xe84434880f00de 0x19bc0738121002e)))))) (q (q (q (q (q (w 0x291c407807705ba 0x86400b406f8576 0xf3c254854b10f6 0xd743d9806f027e) (w 0x44c16e80590076 0x16615d80d3014e 0x1643f880b70fe5 0x34c053811305ba)) (q (w 0xd6c098863a80b3 0x14a430a86450c96 0x11403f867f0cfa 0x7b444881891242) (w 0x1f1c0da8b6b09da 0x1e943a787c50f7e 0x19407480458076 0x1be0698059007a))) (q (q (w 0x14a422f84670591 0x21a407780f700f2 0xe8433d884117fe 0x1fcc292884304d2) (w 0x1bc3ac87ed0fe2 0xf4032804505ba 0x11606982bb00b2 0x1a5c02cc66b1759)) (q (w 0x206413488130f6e 0x1fdc074803b0f96 0xec06980450f96 0x1be01d8d34808b) (w 0x32e40fd407f808a 0xb746408d1b151a 0x320203fc04500fe 0x11403f806f01d2)))) (q (q (q (w 0x2592022c0451a8e 0x22f441b82c115b2 0x2ab420b407f83da 0x15ec0f280ef085a) (w 0x1a7c2f2844d0892 0x184c45e886d0cb2 0x12745e240a78c22 0x3a65b582c4816f)) (q (w 0x3be150846b03b9 0x1ecc36484ed04d9 0x18a435440f78f62 0x112089c4ed10ee) (w 0xe840774121893a 0x5c06e80c481df 0x187c45e829b0582 0x127c0fd81e30386))) (q (q (w 0x1bc16e80d303da 0xec0908657151a 0x16a094c0450576 0x1bc24f81fb031e) (w 0x16e02281290242 0x16c022849d1a8d 0x16e25e8b62808b 0x452022c0030089)) (q (w 0x3ac047406f835e 0xec01c872a8243 0x4b665286ba8253 0x62c0c381150db9) (w 0x1a4a098c1770e82 0xbbc19485d70a22 0x4ce39687330e76 0x9e209dc4b30d79))))) (q (q (q (q (w 0xe4394413f808a 0x1fc45ed83d8828f 0x2dd438941598fe6 0x8f20adc7270eb6) (w 0xec0a3415d808a 0x164c0944147808a 0xec01c872c8253 0x13b4073878482cb)) (q (w 0x1cec1fd873f026a 0x4cc5e141678e72 0x1cec399826902ce 0x51c0b280390e56) (w 0xe601d80d30252 0x19ac34a887f10ed 0x7c0188b7b19a6 0x184134821f0b26))) (q (q (w 0x4fc01c810301a6 0x2dec1b840318006 0xd7c12881108253 0x18401880d30b26) (w 0x2aac37d40318006 0x1863e388a510f6 0xc617680310141 0x18a050c0450041)) (q (w 0x39c20f804f05aa 0x6d43e5803b0f8a 0x13e09a81030076 0x18c22e82d50221) (w 0x13c081841f0e3a 0x34c01c80310142 0x4343e5404f8006 0xec3a781b50f8a)))) (q (q (q (w 0x1ec4276840a8143 0x1daa073c7b703ea 0x2f6c03a840b09da 0x1644130407587f6) (w 0x444314892f18ea 0xf54231866b0cca 0xfec07380751026 0xeec06980310142)) (q (w 0x2dea027c003009e 0x18a403089811856 0x3fc3d9803b0f8e 0xeea030c0450f3a) (w 0x1843358057191a 0x1143ce8039026a 0xc027881901a6 0x117416a876c809f))) (q (q (w 0x56420f871d00c6 0x1e543f9803b0f7e 0x34c3f88031008a 0x562018c04f0fee) (w 0xe43fb80310206 0x13c3df80450f2a 0xc600180d30076 0xe63db825101ed)) (q (w 0x13e018849d02b9 0xc401d8019016d 0xec1da40198006 0xc417480618976) (w 0x11b42a181d280c7 0x31203ac1a9120a 0x105409640a18206 0x2424497840109da))))))) (q (q (q (q (q (q (w 0x78a05bc61f0c4a 0xc405b8c75093a 0x244a05bc03b01a6 0x18401c80b7093a) (w 0x1d424f80a10776 0xc400c804f00c6 0x18c24e881a80c7 0x18403a80390b22)) (q (w 0xc02780190062 0x1104538858c8033 0xec36080188063 0xec1c980188073) (w 0x2dd41c840398072 0xec2a1890503a6 0x6404a803902ee 0xec393404f808a))) (q (q (w 0x25201dc04f0032 0xec022801900ea 0x127c35e40398072 0xec03080390032) (w 0x5f40ce815a8033 0x13dc1c88149024e 0xe639381770a86 0x1bb2001c0030031)) (q (w 0x9ca00cc6bd01b2 0x1dec3ad403b859e 0x150c5ba89a8808b 0x13e0bb872709ee) (w 0x18624b86b30dcd 0xa02ec05d1029 0x9d40014063860e 0x286142800280eb)))) (q (q (q (w 0xa05bc2870005 0xd1c00140d9867a 0x3de112800281cf 0xa086c2290005) (w 0x51400141278a82 0x4fe0a18002825b 0xa09bc1370005 0x4ac00141418282)) (q (w 0x50e1a080028257 0xa0a2c3230005 0xc840014147864a 0x56e1a680028293) (w 0x8820aec3270005 0xa2c001416580c6 0x5ce1a1800282cf 0xa0bcc33f0005))) (q (q (w 0xa24001417d851e 0x62618b8002830f 0x22ba0c5c34b0005 0x1544001418f80c6) (w 0x66e50380028323 0x179a0cec55d0005 0x18c2f441af80c6 0x71e0318594838b)) (q (w 0xa0e9c5650005 0x289400141dd8ada 0x7c6567800283c7 0xa0facae10005) (w 0xcdc00141fb9762 0x8162d780028403 0xa103c5c30005 0x250c00142199772))))) (q (q (q (q (w 0x8862638002843f 0xa111cac10005 0x2e5c00140298052 0x89e1e88002844b) (w 0xa114cb690005 0x180c001422b8d06 0x8d630380028467 0xa068c0d10005)) (q (w 0x155c001423d8c16 0x94652280028493 0xa12fcc890005 0x1a1400142118422) (w 0x93e127800284c3 0xa136ccd90005 0x1aac0014273993a 0x9e6326800284eb))) (q (q (w 0xa13ec98d0005 0x1ac001427f8e3e 0xa0e48b800280d7 0xa142c6af0005) (w 0x2bec00142878826 0xa2e65480028513 0xa147c5a30005 0x1adc001427b84f6)) (q (w 0xa6e36980028533 0xa151c0630b69 0x1f8400142b19406 0xa76031829c8577) (w 0xa162cc6f0005 0xb400142c7986a 0xb263728002805b 0xa155c2ab0005)))) (q (q (q (w 0x31c00142cf8dee 0x53e0a78002818f 0xa174c3b10005 0x1c1c00142ed91e2) (w 0xbc652d800285df 0xa021c0430005 0x2bf4001405f80be 0xc161aa800285f3)) (q (w 0xa183c68d0005 0x25d4001430b9102 0xc3e2e78002861b 0x8c20b5c16b0005) (w 0x32c001423180c6 0x7600e80028197 0xa0dec1bd0005 0x68c00142b5856a))) (q (q (w 0x35606a80028347 0xa188c96d0005 0x23e400143138636 0xc666218002862f) (w 0xa18dc6d90005 0x5400140f981f2 0xabe1578002802b 0xa190c89d0005)) (q (w 0x2ac001418d831a 0xe16580028157 0x26a020c0630081 0x107c168857f0946) (w 0x26e041870080c7 0x1fe2165c633051d 0x1a2202ec58f00ba 0xa741504045808a)))))) (q (q (q (q (q (w 0xa861858390853b 0x5d2027c04f0721 0x12ac14942d19862 0xce41b5430b8d1e) (w 0x1e3c24f87090f46 0x17fc23e871c8647 0x101c049432581ba 0x5dc24f84cb0b1a)) (q (w 0x3a43e543278882 0x1f1460f86ca81d3 0x4fc096865c8657 0xce61948144866f) (w 0x257203ec07d0279 0x70c40c413d8642 0x11da0e1c79d0f8e 0xda2190c2c905f2))) (q (q (w 0xc840ae433b9a1e 0x17cc28282288643 0xa4c39e81968453 0x9020cbc2ed0086) (w 0x64c36e41ad835a 0x163c3ae87a3102a 0x6b2120c02b197e 0xf8a0d6c2410286)) (q (w 0x27ca19ec1b31472 0x1b9c4ac84b71216 0x126c1ac86e6867f 0xa0c019833f00a6) (w 0x142c08682930392 0x34c0cb824104e2 0xc72019c0f709ce 0x5c5ed85ff0ad6)))) (q (q (q (w 0x23419e859d0622 0x9c40198007035a 0x3dc28584e70482 0xce0cb80d3021a) (w 0x125c21b802b0909 0x90450e81b30a16 0x34c07b84e705fe 0x3ba019c033032e)) (q (w 0x1e8c40a8c0f05c2 0x21442c7875d19e2 0x5740608989002e 0x1cf40f8829b000e) (w 0x11e2046c03302ba 0x16642c3821709f2 0x11dc39e82ff01df 0x2340f1827902ba))) (q (q (w 0x342421d40338066 0x62409e87650152 0x23624e80d3043a 0x215c00b801f04b1) (w 0x1f1c179861f0676 0x1cec3ce8a470386 0xca40c4813d011a 0xa4a046c21d01a6)) (q (w 0xcc04681490452 0x1cb4464878e811b 0x2a600b897316d6 0x1f3460782dd02f5) (w 0x1d743d18741102a 0xac4288cbf0b1e 0x95443883dc827b 0x4f4069417b84d2))))) (q (q (q (q (w 0x21e2046c08d0066 0x25cc0f681898b4e 0x34c39687c50f1e 0x1cf424e8344832f) (w 0xca416e81470102 0x215c30f8c7510ee 0x1a5411b41ad82f6 0x33bc14082f712ae)) (q (w 0x1d1c3cb879b0f42 0x6b61348597035a 0x1cfc43781ed07ad 0x9a40d687390e52) (w 0x2340698033032e 0xca430f81c2832f 0x1b1412c814510ae 0x34c0198197148e))) (q (q (w 0x29cc3764197811a 0x6b6069878f03da 0x12e02580470c85 0x1cb43e287650359) (w 0x275c2cf41b38066 0x34c13484d905ba 0x240419482788387 0x34c13481c318c2)) (q (w 0x34c0d9808d0102 0x14bc5f78668811b 0x8bc2768695042f 0x1e5c3cd87a119de) (w 0x9a40cb81c1011a 0x44a046c0d30366 0x1ca439f886f03da 0xcc0d9808d0e72)))) (q (q (q (w 0x37c3e3408d81a6 0x1cec3ce8a470227 0xcc069808d032f 0x34c09e8033004a) (w 0x25cc0c4408d8066 0x1f140f6872d043a 0x4f606980330f1e 0x51c054818b00b5)) (q (w 0x22ac16182770a7e 0x33d446385d905aa 0x1e3c0f6813d0b7a 0xcc069872d0f8a) (w 0x17c202dc4a5011a 0xb5425e80170102 0x215c2e0861f10ee 0x9a425288710c02))) (q (q (w 0x136437c40a981a6 0x47408f807c827b 0x255c18a82d7066a 0x20417b87190b82) (w 0x1fec0bd84a90c02 0x139c0ff80a90ebe 0x9a4046821d01ee 0x240203ec0d300b6)) (q (w 0x9a404080d30672 0x20409e40a981a6 0x9a403e80a903da 0x66203ec0d300b6) (w 0x12f40e8801701e6 0xa7c08f80af066a 0xc5459b870905aa 0x33bc25482f712ae)))))))) (q (q (q (q (q (q (q (w 0x87407b848b03fe 0x16c13484a5011a 0x1f43cb874701a6 0x9a419c89568153) (w 0x18d41f740af81a6 0x6c22c863d0736 0x24430f80dd008e 0x11e13488771246)) (q (w 0x34c00b84bd05aa 0x17bc33440f38e8e 0x191c057832101e6 0x67c0548cef0502) (w 0x1f43a387970f36 0x16c13484a5011a 0x29f4370407d81a6 0x2be5da859e8153))) (q (q (w 0x2592079c72901a6 0x2d0c30f853d106e 0x2ed408ec1ed10ee 0x5ee00f801717aa) (w 0x1ce439481ed01e6 0x16e069805b00fa 0x16c0698033032d 0x205407a8aba80b7)) (q (w 0x163c3d18ad10e82 0x34c02d802b197e 0x4c40c0405b8066 0x16c2c780250f9a) (w 0x33c2012c033011a 0x2c92019c58f0106 0xb542c282c101ba 0x15a40ed84e30732)))) (q (q (q (w 0xbf409e87c480b7 0x37404c802e80fb 0x2cdc6a483a7006a 0x4341bc832d0392) (w 0xe5c0508661043a 0x10c17681f1043e 0xbe25280e701a6 0x204c01781c30f89)) (q (w 0x203c0ed81f900fa 0x7ea041c73918ee 0x9a43e2808d843e 0x2054041825b101e) (w 0x3d463e408381a6 0x3ce069802b197e 0xb5416e84e30dfd 0x187c00b86ed06da))) (q (q (w 0xbc42b80e301ea 0x3cc2528257124e 0x7e404080d303da 0x8aa079c0d303b6) (w 0x1cfc1568baf0a22 0x4c639d82fd05da 0x1a2c09880a90e59 0x7b412b88570c3e)) (q (w 0x1cca054c73b01a6 0x864288849d0d26 0x2f54396811d059a 0x2a400f80170086) (w 0x34c079873b0e82 0x2a6012858f0106 0xbe407a821d1931 0x225a079c02b197e))))) (q (q (q (q (w 0x6b208ec0d3137e 0x4743e34131930a 0x37a08ec25b011a 0x20c0f6811d04d2) (w 0x20c0f680f301a6 0x2a406980250b1e 0x1d0404689ba8107 0x34c054825b0106)) (q (w 0xba041c58f004a 0x1e52017c043003e 0x864288849d1a02 0x1e8427682168153) (w 0xfc34a879d0152 0xbc3c7803f8f2e 0xbe2c787a301a6 0x96c134808d0f1d))) (q (q (w 0x1e8c3ce809d005e 0x163c041879b0e52 0x34c01281db03f2 0x940198094804b) (w 0x113a012c025048e 0x3014227402f8396 0x22ac32a82c30a7e 0x3d40f68a510bb2)) (q (w 0x32fc40a87410f46 0x46c069858f0056 0x14c4224033804a 0x13c429b861908ba) (w 0xc2c12440838df2 0x95c12c825b043a 0x2762488a40811b 0x1aa054c0430732)))) (q (q (q (w 0x87429682790a22 0x43c36a831507fe 0x1c640548c610106 0x23452381ed066e) (w 0x176c426892f095e 0x7c25281610bb2 0x46c069804302e6 0x204a035c13f026e)) (q (w 0x9a40e1829300fa 0x34c40787c5058a 0x94019806b027e 0x36c29e85e480fb) (w 0x3d4069807d03da 0x46c52885d9131e 0x20e0698081004a 0x276206dc11301a5))) (q (q (w 0x9e400484950b4a 0x93402d8a41065a 0xb2426884a50732 0x36c13487510262) (w 0x7b412b8259043a 0x176c45584af00fa 0x5c00f81610bb2 0x4fc096806b0106)) (q (w 0xcc012811b01a6 0x96c606852e8013 0x1aa416a81fb06f6 0x1cfa02dc17309da) (w 0x235c345805b0152 0x1944046873b10ae 0x7c09f812d094a 0x7b401980250086)))))) (q (q (q (q (q (w 0x16e06980090e72 0x34c39681ed015d 0x16c396873b02f6 0x2606980090e72) (w 0x1d240cf809d0085 0xaea02dc12d027e 0x9a43cd803f0526 0x1e3c67780d30f3a)) (q (w 0x24394813f00b6 0x2601280d30066 0x960e083090e9d 0xce1e7810d0c5d) (w 0xcc0a2824b1661 0x2eb201fc12d021a 0x6d425283990116 0x443e389730f7e))) (q (q (w 0x63202dc00901a6 0x18b429188fd1496 0xe6413d824d08b2 0x7c02b84a50576) (w 0x2402d80d30a3a 0xa44cc405b8056 0xd241b986ed05aa 0x443e587bf0ef6)) (q (w 0x114405280888053 0x6fc023839710aa 0xb5410a859f05ee 0x82462281b90c8e) (w 0x19c08281f716f6 0x12a428e8011008a 0x512022c0d304d2 0x43409680330b52)))) (q (q (q (w 0xaec02282208067 0x7c10384a50052 0x2402d80d30066 0x11607b83188053) (w 0xac004802900ad 0xa3c27c8a5e8053 0xa2023c2fb1496 0x1bb2014c02b093a)) (q (w 0x25cc3df87bd0416 0x18ba02bc0110f8a 0x3dc0c5851b04a2 0x6f416280d280b7) (w 0x68c15e80090346 0x34c019805700b6 0x17ba02bc0090052 0x1fac04082810c8e))) (q (q (w 0x206c3e68ad10ff2 0x15c40a876f1016 0x2400880d30b1e 0x118c05840578052) (w 0x1f2c3df87bd00d7 0x1fda03ec7c50f8e 0x1284213408382b2 0x61c040808303be)) (q (w 0x4403e80d3058a 0x22633583868107 0x22e172833106d1 0x6640458af90501) (w 0x33d40b080ed023e 0x4c04486290bbe 0x20643f2871b057a 0x20c3ff87630d8a))))) (q (q (q (q (w 0x34c254803300fa 0x15c01480090022 0x78405887f880fb 0x1d744288cbf102a) (w 0xa402b807d0b1e 0x1240484057893a 0x196c00982d51282 0xa040de82cb0c8e)) (q (w 0x2b446028081058a 0x20543b7880b0f9a 0x163c3ae8cbf0cf2 0x2402b80d30022) (w 0x105467840498052 0x214465f87cd181e 0x15c069858f0eba 0x2400880290092))) (q (q (w 0xe6c0eb8bf48053 0x4145bd81290cd6 0x9a428e801f0ca2 0x522024c0110e5a) (w 0x4fc12780c301de 0x2d7c32881bd05f6 0xcc0a9805b0346 0x15c035873e80af)) (q (w 0x2401980490e62 0x271439d873901a6 0x2601484f30052 0xa4004849d0e65) (w 0xda2004c02909e6 0x97413182e30666 0x187c32f80298076 0x15e22e83028093)))) (q (q (q (w 0x16e00881350f7d 0x1c0401e80430711 0x2401e82b5030a 0x10c1c9406b8b1e) (w 0x26c03ec009007a 0x2404a858f00d6 0x1d40a1866080d7 0x1f4360407585e2)) (q (w 0xd8c678807d8012 0x1ae004806b0306 0xe4c008858f0301 0x1ac008800900fa) (w 0x163c03e874080d7 0x10c279407d80d6 0x2401e806b00fa 0x1ae0e4829a8013))) (q (q (w 0x5c18983990272 0x23f203ec0090282 0x1f45a881f3049e 0x5ba03ec0090282) (w 0x6ec041c1710406 0x12a4252803300fa 0x283203ec0090282 0x314c0da808988ca)) (q (w 0x110c3df8b6b0dda 0x189c66685248117 0x874046c36b1232 0x2c84112830d0652) (w 0x52204dc0d304d2 0x149204ec30d10d6 0x86c48082d51a12 0x9e4190832909f2))))))) (q (q (q (q (q (q (w 0x1cf4144850b04d2 0x2740508269013a 0x5bc03480970132 0x22c134809b02ea) (w 0x7f40358077065e 0x24143807d01a6 0x236134808c812f 0x1e740bf82db1579)) (q (w 0xca404687f30df6 0x141410c82930292 0xa6c373808b043a 0x110c0698097000e) (w 0x25e004814100fa 0x2414381550105 0x20e0048141012e 0x6f404bc50b02b9))) (q (q (w 0x68a04cc03300c2 0x20c0a08099008a 0x116004807d0886 0x21c03580fb02e9) (w 0xe8a03ec009050e 0x30143d18d7f01d6 0x5c2c78cf10ff2 0x26603b802b0107)) (q (w 0xa94041c0830eb9 0x24143809900d6 0xac02e4099808a 0x240a08099008a) (w 0x26e00e87c68133 0xe841e48d7f1441 0x20543f5806107f6 0x163c3ae802b0ff2)))) (q (q (q (w 0x240a08099008a 0x1bec30486de808b 0x18668982db0e02 0x266004828700d5) (w 0x28600481770541 0x30c186850b0511 0xf4108806b1642 0x5dc0b781710046)) (q (w 0xe42054c0450012 0xe405440af8256 0xe60228009015e 0x2407d8421054d) (w 0x1d941bb885c808b 0x213c231865f18a6 0x1efc3c781b50f96 0x1d9408840a98072))) (q (q (w 0x48437940b197a6 0x2c431187f70f2a 0x2a41348bd31422 0x2a606980770072) (w 0x2640548045002d 0x2f6c3b28150808b 0x5d406e8101002e 0x1e3c0da87cb003a)) (q (w 0x7600387c70f7e 0xa94015815502dd 0x72054c0090202 0x2f4c04740b18162) (w 0x954034817501ba 0x21dc30f862310ae 0x2c43fb85dd0f2a 0x34c13480a9002e))))) (q (q (q (q (w 0xa6c10e8039003a 0x760048045000e 0x1bea022c0a90089 0x48c40c82b9039e) (w 0x1fcc1798045002e 0x240a08039003a 0x7401c805a803b 0xcc0de809c808b)) (q (w 0x24069802b003e 0xc3403482d0803f 0x7c06481bd013a 0x19ba00fc00901a6) (w 0x9a456880770066 0x74069858f003e 0x554015401f808a 0x11632383ec8067))) (q (q (w 0x954194821d03e9 0x23e31488d718ea 0xcc37383c9008a 0x1a40f9816f000e) (w 0xf844c080ff02ea 0x3fc0ba809b03e6 0xa5437d4033800e 0xcc3f988190dae)) (q (w 0x5d40f983e10136 0x34c00f800701fe 0x50400e80390012 0x163c0c7401d8012) (w 0x2f6c14483c91416 0x84403580c30722 0x1a401e803904fe 0x2bc0b781710046)))) (q (q (q (w 0x1d74004801d02ee 0x26a00fc01d0142 0x5dc0b888bb009e 0x7400480af003e) (w 0x7e1d0802e803b 0x2403e81a71205 0x20a017c0110132 0xbc00e80110086)) (q (w 0x3524149402f803a 0x5cc176820506f2 0x1c152802b0022 0xae00e8009005e) (w 0x69c019c08502e1 0xac021805c8073 0x2400e802f0072 0x253a015c0090282))) (q (q (w 0xf402182730b1e 0x76015801d0012 0x26403e81a91205 0x23f2015c01d0012) (w 0xac08185d5007e 0x126c0048359093a 0x6a40b7402b803a 0x2d3c061802f810e)) (q (w 0x5bc5908096807f 0x26401f82890352 0x2400e802b0192 0x163c1a987cc807f) (w 0x5240ae8329043a 0x34c24e803f171a 0x2401580c9003a 0x30c40178174807f)))))) (q (q (q (q (q (w 0x32401f81bd02ba 0xae00e80090056 0x5bc0de8c3102b9 0x7400481a913b6) (w 0x26040308322805f 0x11623e890a807f 0xb4a019c1a90065 0x1e8c36e80bf0bf6)) (q (w 0x13e2b3858f19e2 0x34c027849d0039 0xa6c10e801d0066 0x13e004802b000e) (w 0x191c36e8c0515cd 0x2dec2c78cbf0eba 0x5d403489810136 0xcc0038045093a))) (q (q (w 0x1312003c0ff02ea 0x240ba801d006e 0x194c6028448806f 0x24dc122861f0a6a) (w 0x1b74175846b04ce 0x214465f8cf10f9a 0x1401b849d0b1e 0x13c00380ff0066)) (q (w 0x34c004801d0056 0x294203858c800f 0x2c4c244821500ce 0x9cc1438271143a) (w 0x78c10080d9001e 0x322c01180991206 0x2400e81ab12f2 0x264481823b0022)))) (q (q (q (w 0x322c01181ab0022 0x3e00e800912f2 0x276c5908aa502b9 0xbc05a80c3003a) (w 0x5dc0b781710046 0xae0078009000e 0x92c04d813b1661 0x2c08680550c5e)) (q (w 0x5c4011801d010e 0x24100802b02de 0x1e007800702ee 0x1f1436581930f8d) (w 0xcac3de400b8f1e 0x504003400f9a0a 0x15140ae40078012 0xb3c0e6810d0446))) (q (q (w 0x26003854708e2 0x260449182d50909 0x1b04099854710e6 0x73200ec00701a6) (w 0x11c4004806d025a 0x15140a34009800e 0x16ac2808503092e 0xef4609402b8a8e)) (q (w 0xa2c14b80670d3a 0xac073818b02b6 0x1c252832f006a 0xa443744005800a) (w 0x2044ff8a230f2a 0x4cc2a3848505aa 0x1b0400b85ff01a6 0x35c00384b504ee))))) (q (q (q (q (w 0x1244002402b800e 0x22c00e80090056 0x11c406b80170bfe 0x982002c0070d82) (w 0xc6c06b81a30212 0x51a004c007060e 0x2dc11a85030922 0x7bc14583010b56)) (q (w 0x7623885470bd6 0xdf2002c0090009 0x2400e8005072a 0x6c39c4005800e) (w 0x71c31881e500fe 0x34c20f8021035e 0x187c42b8025000e 0x541b9826910ee))) (q (q (w 0x143b28597000e 0xaca004c0d30d82 0x1cec362879d148e 0x1d941b9831d0222) (w 0x2400b8bdb0d82 0x2ae2004c00501a6 0x1cb43c787c501c6 0x2624e80088037)) (q (w 0x965e686a50d11 0x248a00dc01b0dd9 0xc3a015c2690102 0xbe02d837305aa) (w 0xd6399840d0221 0x24410e811b04e9 0x1c01a808105ee 0xa3201ac0d304d2)))) (q (q (q (w 0x2cc06382af0102 0x34c134803505aa 0x82c4074035800e 0x1b143f986fb0fca) (w 0xbc01a80150e76 0xbe00380d30d82 0x58406e811b0531 0x20400380d319ea)) (q (w 0x1274017403581a6 0x1ef2002c0050012 0x2dac3e589730232 0x203a004c72d0dda) (w 0x206437d87e5047e 0x1c0b380810576 0x164292402f81a6 0x21dc31480810b3e))) (q (q (w 0xdc5d68732806f 0x6c43b86271142 0x1c00a86c101a6 0x1efc4df878e806f) (w 0x1c00a80d30e5a 0x107c0ef896a808b 0x540698081000e 0xdc0228bb7000e)) (q (w 0x16ec01d40378d82 0x241c43c865f045a 0xb6407181ed1072 0x1f1400d888f05be) (w 0x1efc3c786ed12e6 0x1b04396874f0f82 0x1fec01488148077 0x231c29281ed0df2))))))))) (q (q (q (q (q (q (q (w 0x197c30f80811246 0x1e8a022ccf51072 0x1e5c3ca86e90052 0x187c32f8265008a) (w 0x33d42ed8839095e 0x122014c0811246 0x11646182c1117a 0x112014c02901a5)) (q (w 0x1ca439c874103da 0x1c8c39a86e10e66 0x1be2014c0d30052 0x22ac06982db003e) (w 0x1e6a027c98f0caa 0x13c3ca86e90522 0x2edc0698cf50bb2 0xdc00b85ff0052))) (q (q (w 0x1406986c10076 0xa8c00081648053 0x22ac2f182c30bee 0x241c2ec8879045a) (w 0x17c16c8a5d03da 0x25cc3e2801b05be 0x1d3c3e0878f0dda 0x606980070e5a)) (q (w 0x1e8c24f8a010e11 0x6c52388c68037 0x33d401588390c3e 0x6c02f80268037) (w 0x4002800701a6 0x9a439d401b8052 0x17fa013c0d31186 0x7b401380dd018a)))) (q (q (q (w 0x6c37087290e72 0xa400080d3000e 0x13c0b486f08037 0x9a43ce402785b6) (w 0x20e430f80270646 0xc940698cf50bb2 0x6c0028a99000e 0x6c5db80290002)) (q (w 0x3a2000c0290002 0x6e37687c5022e 0x184c32c80570899 0x32140f683a10582) (w 0x4543b283f70036 0x257404a82430bfe 0x40bb803d00ca 0x116a000c0d30052))) (q (q (w 0x107c2238751005a 0x82c3de851d05de 0x1bb44b987c5000e 0x4069872d0f7e) (w 0x1c5402440298d82 0xa1409b87130dbe 0x28041b4836d0652 0x12bc13288390c3e)) (q (w 0x1c04080350bb6 0x87406a402b81a6 0x7640f3836104b2 0x74c11382af03b6) (w 0xaa016c0d3000e 0x176c257802d05aa 0x1c07c8081006a 0xd7439d402b81a6))))) (q (q (q (q (w 0x87448c40378e66 0x1cec1b0826901aa 0x76c0ec81e70652 0xb540e98227055e) (w 0x1b04014802b006e 0x1400080d3000e 0xbbc22380c48053 0x46c0d2402b800e)) (q (w 0x1bc1fc842b04da 0x2d6c2278da705ea 0x245b5800f01ca 0x1f040b3802b0f7a) (w 0xa43e387c50dda 0x229c2ec8655000e 0xd42ed84af005a 0x406989730e5a))) (q (q (w 0x1bc0174009800a 0x24dc68980150dae 0x187c01682d510ee 0xd42ed8839095e) (w 0x3e00380d30102 0x134328847b0ae5 0x33c135402b8a3a 0x13a40f585a10296)) (q (w 0x64411984cd0aa6 0x113c2308469081e 0x20dc32980d3089a 0x188435a85d10c3e) (w 0x492016c0070742 0x79c2cf84e900f2 0xb406e80e1033a 0x354194811b0e06)))) (q (q (q (w 0x68c07b823d04ea 0x1c8c18d86510026 0x1cec43b861f106e 0x1c1d082ef01a6) (w 0x1cfc15b876c8027 0xbbc01587310026 0x1ce437080f901a6 0x30e2009c0070e76)) (q (w 0x31c18780470636 0x4c16a80b303a6 0xa40028009001e 0x61d480070002) (w 0x107c270822317f9 0x4002c0070282 0x2404580168013 0x240bb80508013))) (q (q (w 0x2a004c001000e 0x34c00280170062 0x5a004c0090002 0x406980050036) (w 0x1600487cb0f1e 0x5041868c310531 0x413e800702ce 0x1c002800982ce)) (q (w 0x4040e480aa800b 0x107c06584e10446 0x1a4435400b8282 0x34c0ba814902ba) (w 0x1c0058000801f 0x125c34d830c8027 0x11c428385090282 0x108c04680d28037)))))) (q (q (q (q (q (w 0xca4186821d000a 0x94a014c0010562 0x1e5429282db025e 0xc3410e80290de6) (w 0xa6002800101a6 0x11944b78b931419 0x188c030402b87f6 0x1aec5a181a1009e)) (q (w 0x1ba437c819303da 0xae00b80d30056 0xac379896f0f29 0x49c05a802302e2) (w 0x1c01482770182 0x40a080d3000a 0x112011cb1501ba 0x206c05a802985b6))) (q (q (w 0x1bec3ff8763148e 0x8c03b879d0fe6 0x50400280d301ba 0xb9c5fa40238002) (w 0x191c00b83fb0056 0x5dc134808f0cd6 0x33b43ca402b81a6 0x3c13b802b0de6)) (q (w 0x1a400b80d304d2 0x5040b78177062e 0x291c014881a801f 0x1bec3ff87630572) (w 0x5dc007879d0fe6 0x14069802302de 0x6c0008141002e 0x3e00380010026)))) (q (q (q (w 0x21dc31388a11b15 0x8e003800a8037 0x1bec6af829d1031 0xc74003801b0f3a) (w 0x83c40c401b81a6 0x108c00d81110df6 0x4c00b8bdb063a 0x34c002800f0eca)) (q (w 0x3f41d080a6801f 0x34c37987f70fe2 0x1cc04e4013800e 0xafc1608277144e) (w 0x1aea00dc14101a6 0xae407586f90326 0xa4013801a8053 0x24240ea803101a6))) (q (q (w 0xfc30f8623117a 0x26041be8017003a 0x126c24f800b0032 0x3c00280d30062) (w 0x6a00cc001000e 0x26040148a111182 0x34c0008765000a 0x7656382ce8037)) (q (w 0xcc24e827f004a 0x34c00d81a913b6 0x2c00b81410932 0x40078019000e) (w 0x6a401980ac8037 0x126400e80b4804b 0x1c0a0849d04fe 0x3c000801b02ee))))) (q (q (q (q (w 0x1db43ce400f8032 0x254069800b0c36 0x3c003879b0f42 0x1400080190eca) (w 0xdea000c0070012 0x160b983af032a 0x1fc4004c08103bd 0x1cfa007c0d30e72)) (q (w 0x13f42e4401994e6 0x1bfa00dc0430456 0x1fc34f8c2f0032 0x9bc163401983da) (w 0x6416a837904e2 0x3c00d85530a2e 0x18e40f28005036e 0x34c254841f038a))) (q (q (w 0x35c00a81730b2e 0x8400080070086 0x1c00080430022 0x141c1554005893a) (w 0x3345d28c1d0a96 0x107c00080110e3a 0x1c9404f4019800e 0x5ac361825b02f2)) (q (w 0x1624412875b04ae 0x19ac2ed84bf095e 0x4071804102be 0x6e06981ed000e) (w 0x9c4137830504ad 0xdec1bc81b704b6 0x1fc266810a803b 0x235c00e82d50b02)))) (q (q (q (w 0x1ccc5d6866b0cbe 0x7b411a801101a2 0x129c0698015001e 0x107c00080190732) (w 0x24154401d800e 0x4fc00e801b0013 0x11e41f383df0236 0x6422e847f0732)) (q (w 0x107c11a8223001e 0x6e003801501a6 0x8200ec9bd01a5 0x1c00080110036) (w 0x139400e88428037 0x1c07180410cfe 0x133400480d303da 0x107c111800f00c6))) (q (q (w 0x5406980050022 0x2600d80070002 0x1ce439f87a90e65 0x1c00a80090dc2) (w 0x4400380210036 0xc7c5ae40098002 0x33dc2ec865508ca 0x3c00f87f0801f)) (q (w 0x17644558655131e 0x4400b80d319ee 0x319c379400f8002 0x3e069800f0df6) (w 0x2f5439989c50111 0x82c3ca40158dc2 0x3c67786e90f36 0x17fc00b80d3002a))))))) (q (q (q (q (q (w 0x2600080110012 0x1c28c847b0031 0x1ec296400f8012 0x43c1ff8ae70a5e) (w 0x117423080530daa 0x1a0200ac80f01a6 0x12c27a82310bea 0xffc41a852f0a5a)) (q (w 0xdf402986d5021e 0x5448a839d0936 0x2042b88815101e 0x176c45384af125e) (w 0x34a00ac0d319ee 0x263c00a8019803e 0x17640f488ab0caa 0x560698cf70102))) (q (q (w 0x22ac32a898f0031 0x2bbc00a85d90df2 0x17fc00b8009000a 0x560008011001e) (w 0x1cec0c980f10d7d 0x2406980150e72 0x4008800f002e 0x1174038814c802b)) (q (w 0x58c2ed8da7114e 0x33bc374879b0f3a 0x2406980150e52 0x4400785ff002e) (w 0x2e415f40098002 0x11ac17086191926 0x22ac42688151026 0xf4c08340158caa)))) (q (q (q (w 0x31f446384610a4e 0x8346d38bff16b6 0x263c453801503da 0x20457785d90bb6) (w 0x5c002800701a6 0x4400785ff0012 0x15d45ff40058002 0xacc32d867f089a)) (q (w 0x2040f683a10082 0x34c00286ff0df2 0x3c2ff8017000e 0x1600480010022) (w 0x34c00282130dc1 0x4008800f002e 0x186c41f40058012 0x1ca467786e90f36))) (q (q (w 0x3c00b8009000a 0x16000801101a6 0x12e2004c0070016 0x3e28383cd0472) (w 0x15ac22783a102d9 0x130432f86530052 0x72401c83e1017a 0x103c34d827d061a)) (q (w 0x504007828903ba 0x1c002827301a6 0x400880170086 0x69c36a400f8012) (w 0x160c034807302e2 0xe7c1614015901e 0x15bc2ac8277081e 0x53c28380eb0aaa))))) (q (q (q (q (w 0x540f680070282 0x15ac1e4800101a6 0x10c002814101d6 0x2f6c0008011002e) (w 0x5ba00ac00f0012 0x1aec00cc0dd034e 0x242432988b9089a 0x1be41d08c8d0cbe)) (q (w 0x5c06980150dfe 0x245ed80010022 0x560028141001e 0x1bcc3fb82e10025) (w 0x40088017002a 0x3e007800917b6 0x2c07881410475 0x92005c001000e))) (q (q (w 0x9fc11d84cf059e 0x1c0d580110282 0x2c01180138002 0x122a005c005001e) (w 0x440d3825f143a 0x3c45c86c6801f 0x1b1a00ac01101a6 0x4445c80bb0032)) (q (w 0x2a4c0a780150f42 0x197c48486530f36 0x5c3d18465097e 0x34c3ca80090086) (w 0x1c002800b0dd2 0x8ea00ac0010022 0x6ac1ba800f1526 0x10c3d18005002a)))) (q (q (q (w 0x2c00080110012 0x2400a80050026 0x25340038002800b 0xe00080050b3a) (w 0x2600183270009 0x340d880670149 0x101419680a30786 0x14c01e80090912)) (q (w 0x5dc03a809304be 0x260008003000a 0x22005c4290df1 0x55a001c0030932) (w 0xdec12d821d05aa 0x1c06c89b505d2 0x7b401e85ff02ee 0x40088005012a))) (q (w 0x1d4005800301a6 0xe000800502ee 0x5f4061819b0789 0x5dc0a080b502de) (w 0x400880050006 0xe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h61 h76 h95 h97 h109 h110 h111 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2546734 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z972 18),Z2030,Z3542⟩,⟨(R u39 Z320 39),Z1262,Z2261,Z3794⟩,⟨Z556,(R Z1441 u76 76),(R u117 Z2732 117),(R Z3939 u76 76)⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z3113,(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u53 53),(R u109 Z2103 109),Z3615⟩,⟨Z403,(R u18 Z1303 18),(R u110 (R u109 Z2361 109) 110),Z3860⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2871,Z3960⟩,⟨Z805,(R u39 Z1763 39),(R (R Z3203 u46 46) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1109 82),(R u110 (R u98 Z2161 98) 110),Z3683⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3898⟩,⟨(R u109 Z660 109),Z1529,Z2932,Z3980⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z3337,Z4071⟩⟩,⟨⟨Z275,Z1186,Z2227,Z3759⟩,⟨Z516,Z1404,(R u98 (R u82 Z2587 82) 98),(R Z3919 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),Z1552,Z2994,(R Z4006 u115 115)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z3488,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R (R Z2060 u103 103) u120 120),Z3561⟩,⟨(R (R Z350 u87 87) u103 103),Z1273,(R Z2273 u76 76),Z3823⟩,⟨(R Z560 u76 76),(R u61 Z1454 61),(R u119 (R u117 Z2739 117) 119),Z3944⟩,⟨Z786,(R u34 Z1723 34),(R (R Z3120 u123 123) u128 128),(R Z4032 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1069 117),Z2117,Z3619⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),(R u110 (R u109 Z2365 109) 110),Z3864⟩,⟨Z646,Z1500,(R (R Z2880 u55 55) u64 64),Z3964⟩,⟨Z812,(R (R (R Z1793 u97 97) u103 103) u115 115),(R u110 Z3223 110),Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1119 82),(R (R Z2191 u47 47) u59 59),Z3697⟩,⟨(R u65 Z452 65),Z1381,(R u110 Z2476 110),Z3902⟩,⟨Z671,Z1534,(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3434,Z4076⟩⟩,⟨⟨Z300,Z1191,Z2232,Z3763⟩,⟨Z521,Z1412,(R (R Z2620 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨Z755,(R (R Z1629 u31 31) u64 64),Z3004,Z4012⟩,⟨Z922,(R u98 Z1950 98),Z3495,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4155 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z2067,Z3577⟩,⟨Z377,Z1282,(R u110 (R u109 Z2309 109) 110),Z3830⟩,⟨Z574,(R u61 Z1466 61),Z2753,Z3950⟩,⟨Z790,(R u98 Z1737 98),(R u63 (R u61 Z3128 61) 63),Z4036⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1083 18),(R Z2140 u46 46),Z3637⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),(R u110 Z2370 110),Z3870⟩,⟨(R u109 Z651 109),Z1512,Z2912,Z3970⟩,⟨Z819,(R u34 Z1810 34),Z3321,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1135,Z2198,Z3708⟩,⟨Z472,(R (R Z1392 u95 95) u123 123),(R (R Z2538 u97 97) u115 115),Z3909⟩,⟨(R u110 Z701 110),Z1539,(R (R Z2964 u123 123) u125 125),Z3988⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3452,Z4085⟩⟩,⟨⟨(R u39 Z309 39),Z1225,Z2240,Z3771⟩,⟨Z529,Z1418,Z2654,(R Z3929 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),Z1644,Z3071,Z4016⟩,⟨Z937,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3501,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4163 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R Z2090 u45 45),Z3596⟩,⟨Z387,(R u18 Z1290 18),(R u110 (R u109 Z2356 109) 110),Z3848⟩,⟨Z590,Z1479,(R u117 Z2787 117),(R Z3955 u115 115)⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z3182 61),Z4043⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1095 18),(R u110 (R u98 Z2154 98) 110),Z3663⟩,⟨(R u1 Z426 1),Z1337,(R u110 Z2381 110),Z3881⟩,⟨Z656,Z1516,Z2922,(R Z3975 u115 115)⟩,⟨(R Z826 u76 76),(R u98 Z1827 98),Z3327,Z4064⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3722⟩,⟨(R (R Z509 u66 66) u76 76),Z1397,(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z724,Z1545,Z2977,Z3999⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),Z3463,Z4099⟩⟩,⟨⟨(R u39 Z316 39),Z1236,Z2252,Z3787⟩,⟨Z550,Z1427,Z2693,(R (R Z3934 u76 76) u115 115)⟩,⟨Z778,(R (R Z1654 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),(R Z4020 u87 87)⟩,⟨(R (R Z965 u87 87) u115 115),(R u39 Z2017 39),Z3524,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z2031,Z3543⟩,⟨Z328,Z1265,Z2266,Z3799⟩,⟨Z557,(R Z1444 u76 76),(R u117 Z2733 117),Z3940⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),Z3117,(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1057,Z2106,Z3616⟩,⟨Z404,(R u18 Z1305 18),(R u110 (R u109 Z2362 109) 110),Z3861⟩,⟨(R Z643 u45 45),(R (R Z1497 u95 95) u125 125),Z2872,Z3961⟩,⟨Z806,(R u39 Z1764 39),(R u110 Z3220 110),Z4049⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1113 82),Z2170,Z3684⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3899⟩,⟨(R u109 Z663 109),Z1530,Z2947,(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z3339,Z4072⟩⟩,⟨⟨Z276,Z1187,Z2229,Z3760⟩,⟨Z518,Z1406,(R (R Z2615 u55 55) u59 59),(R Z3920 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),Z1606,Z2995,(R Z4009 u120 120)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),Z3489,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4151,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R (R Z2061 u103 103) u120 120),Z3566⟩,⟨(R (R Z351 u87 87) u103 103),Z1274,(R Z2274 u76 76),Z3826⟩,⟨(R Z561 u76 76),(R u61 Z1456 61),(R u119 (R u117 Z2742 117) 119),Z3945⟩,⟨Z787,(R u34 (R Z1729 u2 2) 34),(R (R Z3122 u123 123) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u34 Z2119 34),Z3620⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),(R u110 Z2367 110),Z3866⟩,⟨Z647,Z1503,(R (R Z2881 u55 55) u64 64),Z3965⟩,⟨Z813,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3225 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1120 82),(R (R Z2193 u47 47) u59 59),Z3703⟩,⟨Z455,(R Z1388 u95 95),(R (R Z2486 u111 111) u128 128),Z3903⟩,⟨(R Z694 u46 46),Z1535,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1877 u45 45) u53 53),Z3439,Z4077⟩⟩,⟨⟨Z303,Z1192,Z2233,Z3764⟩,⟨Z522,Z1413,Z2647,(R Z3924 u76 76)⟩,⟨Z761,(R (R Z1630 u31 31) u64 64),Z3015,Z4013⟩,⟨Z924,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3496,Z4123⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4156 u115 115),Z88,Z88⟩,(R u82 Z1009 82),Z2068,Z3578⟩,⟨Z378,Z1285,(R u110 (R u109 Z2311 109) 110),Z3831⟩,⟨Z585,(R u61 Z1467 61),Z2767,Z3952⟩,⟨Z791,(R u98 Z1739 98),(R u63 (R u61 Z3137 61) 63),Z4039⟩⟩,⟨⟨Z173,(R u18 Z1087 18),(R u98 Z2145 98),Z3639⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R u110 Z2371 110),Z3872⟩,⟨Z652,Z1513,(R u61 Z2917 61),Z3972⟩,⟨Z823,(R u34 Z1813 34),Z3323,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1151 u31 31) u55 55),Z2200,Z3716⟩,⟨Z478,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z709,Z1540,Z2965,Z3991⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),Z3458,(R Z4091 u115 115)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1230 u87 87) u120 120),Z2241,Z3773⟩,⟨Z530,Z1421,Z2665,(R Z3931 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),Z1646,Z3086,(R Z4017 u87 87)⟩,⟨Z938,Z2011,Z3517,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4164 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u109 Z2091 109),Z3602⟩,⟨Z400,(R u18 Z1296 18),(R u110 (R u109 Z2357 109) 110),Z3849⟩,⟨Z618,Z1481,(R u117 Z2788 117),(R Z3957 u120 120)⟩,⟨Z795,Z1746,(R u61 Z3184 61),(R Z4044 u115 115)⟩⟩,⟨⟨Z194,(R u82 Z1103 82),(R u98 Z2157 98),Z3665⟩,⟨(R u65 Z434 65),Z1341,Z2435,(R Z3895 u76 76)⟩,⟨(R u109 Z657 109),Z1525,(R u61 Z2929 61),(R Z3977 u120 120)⟩,⟨(R Z829 u76 76),(R u98 Z1828 98),Z3328,Z4065⟩⟩,⟨⟨Z249,Z1182,(R (R Z2222 u111 111) u123 123),Z3724⟩,⟨(R (R Z511 u66 66) u76 76),Z1400,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z726,Z1546,Z2978,Z4000⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3464,Z4101⟩⟩,⟨⟨Z317,Z1238,Z2254,Z3789⟩,⟨Z551,Z1429,(R (R Z2696 u115 115) u120 120),(R (R Z3936 u76 76) u120 120)⟩,⟨Z779,(R (R Z1655 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),(R Z4023 u87 87)⟩,⟨(R (R Z966 u87 87) u115 115),(R u39 Z2019 39),Z3536,(R Z4141 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),Z2052,Z3559⟩,⟨Z331,Z1267,(R Z2271 u76 76),Z3813⟩,⟨Z558,(R Z1446 u76 76),(R u117 Z2736 117),Z3942⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128),(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u117 Z1058 117),(R u109 Z2109 109),Z3617⟩,⟨Z405,(R u18 Z1306 18),(R u110 (R u109 Z2363 109) 110),Z3862⟩,⟨(R Z644 u45 45),(R Z1498 u125 125),Z2875,Z3962⟩,⟨Z807,(R u39 Z1765 39),Z3221,Z4050⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1114 82),Z2174,Z3686⟩,⟨(R u65 Z449 65),Z1369,(R u110 Z2472 110),(R Z3900 u87 87)⟩,⟨(R u109 Z664 109),Z1532,Z2948,(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z3357,(R Z4073 u115 115)⟩⟩,⟨⟨(R Z296 u66 66),Z1189,Z2230,Z3761⟩,⟨Z519,Z1407,(R (R Z2616 u55 55) u59 59),(R Z3921 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),Z1617,Z2998,(R Z4010 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u98 Z1948 98) 110),Z3491,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R (R Z2062 u103 103) u120 120),Z3572⟩,⟨(R (R Z352 u87 87) u103 103),Z1277,(R Z2275 u76 76),Z3828⟩,⟨(R Z562 u76 76),(R u61 Z1457 61),(R u117 Z2745 117),Z3946⟩,⟨Z788,(R u98 Z1735 98),(R Z3123 u128 128),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),(R u34 Z2125 34),Z3632⟩,⟨(R u1 Z415 1),(R u82 Z1323 82),(R u110 Z2368 110),Z3868⟩,⟨(R u109 Z648 109),Z1504,(R (R Z2883 u55 55) u64 64),Z3966⟩,⟨Z817,(R (R (R Z1798 u97 97) u103 103) u115 115),Z3317,Z4057⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1121 82),(R (R Z2195 u47 47) u59 59),Z3704⟩,⟨Z460,(R (R Z1389 u95 95) u123 123),Z2488,Z3904⟩,⟨(R Z695 u46 46),Z1536,(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u109 Z1886 109) 117),Z3445,Z4078⟩⟩,⟨⟨(R u39 Z307 39),Z1202,Z2235,Z3765⟩,⟨Z525,Z1414,Z2652,(R Z3925 u76 76)⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),Z3016,Z4014⟩,⟨Z935,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3498,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4157 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),Z2080,Z3579⟩,⟨Z382,Z1286,(R u109 Z2320 109),Z3832⟩,⟨Z586,(R Z1468 u31 31),Z2768,Z3953⟩,⟨Z792,(R u98 Z1740 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4041⟩⟩,⟨⟨Z174,(R u18 Z1089 18),(R u110 (R u98 Z2148 98) 110),Z3641⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R u110 Z2374 110),Z3874⟩,⟨(R u109 Z653 109),Z1514,(R u61 Z2918 61),Z3973⟩,⟨(R Z824 u76 76),(R u34 Z1815 34),Z3324,Z4062⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1153 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3719⟩,⟨Z491,Z1394,(R u34 (R u18 Z2557 18) 34),(R Z3912 u115 115)⟩,⟨(R u110 Z713 110),Z1541,Z2968,Z3995⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3460,(R Z4095 u120 120)⟩⟩,⟨⟨Z314,(R (R Z1231 u87 87) u120 120),Z2242,Z3774⟩,⟨Z531,Z1424,Z2671,(R Z3932 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1649,Z3091,(R Z4018 u87 87)⟩,⟨Z941,(R u39 Z2013 39),Z3519,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u109 Z2096 109),Z3613⟩,⟨Z401,(R u18 Z1297 18),(R u110 (R u109 Z2358 109) 110),Z3854⟩,⟨Z619,Z1490,(R u117 Z2789 117),Z3958⟩,⟨Z796,(R u39 Z1751 39),(R u61 Z3186 61),(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1107 82),(R u98 Z2158 98),Z3670⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3896⟩,⟨Z658,Z1527,(R u61 Z2930 61),Z3978⟩,⟨Z830,(R u98 Z1836 98),Z3333,Z4068⟩⟩,⟨⟨Z261,Z1184,Z2223,Z3756⟩,⟨Z512,Z1401,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨Z735,Z1547,Z2990,Z4004⟩,⟨(R u82 Z909 82),(R u110 (R u98 Z1936 98) 110),Z3465,Z4115⟩⟩,⟨⟨(R u39 Z318 39),Z1247,Z2255,Z3791⟩,⟨Z554,Z1433,(R u119 (R u117 Z2727 117) 119),(R Z3937 u76 76)⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),(R Z4025 u87 87)⟩,⟨(R (R Z969 u87 87) u115 115),(R u39 Z2020 39),Z3539,(R Z4142 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z2055,Z3560⟩,⟨(R (R Z349 u87 87) u103 103),Z1268,(R Z2272 u76 76),Z3817⟩,⟨(R Z559 u76 76),Z1447,(R u119 (R u117 Z2738 117) 119),(R Z3943 u87 87)⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128),(R Z4031 u87 87)⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1059 117),(R Z2114 u97 97),Z3618⟩,⟨Z406,Z1311,(R u110 (R u109 Z2364 109) 110),Z3863⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),Z2878,(R Z3963 u87 87)⟩,⟨Z811,Z1781,(R u110 Z3222 110),Z4051⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1115 82),Z2179,Z3688⟩,⟨(R u65 Z450 65),Z1370,(R u110 Z2474 110),Z3901⟩,⟨Z665,Z1533,Z2958,Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z3399,(R Z4075 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),Z1190,Z2231,Z3762⟩,⟨Z520,Z1411,(R (R Z2619 u55 55) u59 59),(R (R Z3922 u76 76) u87 87)⟩,⟨Z751,(R (R Z1628 u31 31) u64 64),Z3003,Z4011⟩,⟨Z917,(R u110 (R u98 Z1949 98) 110),Z3493,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4154 u115 115) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),Z2064,Z3575⟩,⟨Z353,Z1280,(R u110 (R u109 Z2307 109) 110),Z3829⟩,⟨Z573,(R u61 Z1465 61),(R (R u117 Z2751 117) u125 125),Z3947⟩,⟨Z789,(R u98 Z1736 98),(R u63 (R u61 Z3125 61) 63),Z4035⟩⟩,⟨⟨Z139,(R u18 Z1081 18),(R u34 Z2137 34),Z3635⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R u110 Z2369 110),Z3869⟩,⟨Z650,Z1510,(R (R Z2884 u55 55) u64 64),Z3967⟩,⟨Z818,Z1799,Z3318,Z4058⟩⟩,⟨⟨(R u65 Z225 65),Z1130,(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),(R Z2513 u53 53),Z3907⟩,⟨(R Z697 u46 46),Z1538,(R Z2963 u125 125),Z3987⟩,⟨(R u18 Z894 18),(R u117 (R u109 Z1898 109) 117),Z3446,Z4081⟩⟩,⟨⟨Z308,Z1222,Z2236,Z3769⟩,⟨Z528,Z1415,Z2653,(R Z3926 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),Z1643,Z3017,Z4015⟩,⟨Z936,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3500,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4162 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R Z2089 u45 45),Z3582⟩,⟨Z384,Z1288,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3847⟩,⟨Z588,Z1478,(R Z2778 u53 53),Z3954⟩,⟨Z793,(R u98 Z1742 98),Z3177,Z4042⟩⟩,⟨⟨Z186,(R u18 Z1094 18),(R u98 Z2151 98),Z3661⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R u110 Z2375 110),Z3875⟩,⟨(R u109 Z654 109),Z1515,(R u61 Z2919 61),Z3974⟩,⟨(R Z825 u76 76),(R u98 Z1826 98),Z3325,Z4063⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1154 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3721⟩,⟨(R (R Z507 u66 66) u76 76),Z1395,(R u34 (R u18 Z2560 18) 34),(R Z3914 u120 120)⟩,⟨Z718,Z1542,Z2969,Z3996⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3462,Z4097⟩⟩,⟨⟨(R u39 Z315 39),Z1235,Z2250,Z3784⟩,⟨Z532,Z1425,Z2673,(R Z3933 u76 76)⟩,⟨Z777,(R Z1653 u95 95),(R (R Z3092 u59 59) u64 64),(R Z4019 u87 87)⟩,⟨Z951,(R u39 Z2014 39),Z3521,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u109 Z2102 109),Z3614⟩,⟨Z402,(R u18 Z1299 18),(R u110 (R u109 Z2359 109) 110),Z3858⟩,⟨Z620,(R (R Z1495 u95 95) u125 125),(R Z2805 u120 120),Z3959⟩,⟨Z797,(R u39 Z1752 39),Z3195,Z4047⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1108 82),(R u110 (R u98 Z2160 98) 110),Z3680⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3897⟩,⟨(R u109 Z659 109),Z1528,(R u61 Z2931 61),Z3979⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z3335,Z4070⟩⟩,⟨⟨Z262,Z1185,Z2226,Z3758⟩,⟨Z513,Z1402,(R u98 (R u82 Z2586 82) 98),(R Z3918 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),Z1551,Z2992,(R Z4005 u115 115)⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z1942 98) 110),Z3467,Z4116⟩⟩,⟨⟨(R u39 Z319 39),Z1260,Z2257,Z3792⟩,⟨Z555,Z1438,(R u119 (R u117 Z2730 117) 119),(R Z3938 u76 76)⟩,⟨Z781,(R (R Z1657 u95 95) u128 128),Z3112,(R Z4026 u87 87)⟩,⟨Z970,(R u39 Z2021 39),Z3540,(R Z4145 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
