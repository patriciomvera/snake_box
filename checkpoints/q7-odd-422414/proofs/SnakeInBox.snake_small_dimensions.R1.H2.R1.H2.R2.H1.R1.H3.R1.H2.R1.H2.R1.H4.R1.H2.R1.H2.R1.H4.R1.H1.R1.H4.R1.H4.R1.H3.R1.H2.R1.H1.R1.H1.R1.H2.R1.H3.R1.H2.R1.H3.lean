import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1640415 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 48384350666774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6789122479188201341064) (lf 7584194609) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16174686383) (lf 105562780467216) (lf 16174686383) (lf 16174686383)) (node (lf 106115489988768) (lf 16107044931) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 13490069641) (lf 16980353237) (lf 13490069641) (lf 13490069641)) (node (lf 105563922071696) (lf 134156727894226) (lf 105563922071696) (lf 105563922071696)) (node (lf 1499191) (lf 10469769244) (lf 1499191) (lf 1499191)) (node (lf 109964519030918) (lf 15435874400) (lf 109964519030918) (lf 109964519030918))) (node (node (lf 43432789811215) (lf 1044962122311188646) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515697) (lf 136905573990584) (lf 1515697) (lf 1515697)) (node (lf 16711622839) (lf 11677728814) (lf 16711622839) (lf 16711622839)) (node (lf 14027432139) (lf 138554572243056) (lf 14027432139) (lf 14027432139))) (node (node (lf 12013756563) (lf 130307900137643) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 991297) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 12885450816) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192721))) (node (node (node (lf 1597579) (lf 53332287348761) (lf 1597579) (lf 1597579)) (node (lf 10537361555) (lf 132507057660081) (lf 10537361555) (lf 10537361555)) (node (lf 16174686353) (lf 136349106503696) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 16913031292) (lf 1728707) (lf 1728707))) (node (node (lf 11476787339) (lf 6510288977) (lf 11476787339) (lf 11476787339)) (node (lf 56628540203047) (lf 2007157) (lf 56628540203047) (lf 56628540203047)) (node (lf 101717107957927) (lf 12885426206) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270279) (lf 16643981408) (lf 14564270279) (lf 14564270279))) (node (node (lf 79174434898054) (lf 136905372803303) (lf 79174434898054) (lf 79174434898054)) (node (lf 1400875) (lf 139104664395965) (lf 1400875) (lf 1400875)) (node (lf 136902151184537) (lf 105565330604086) (lf 136902151184537) (lf 136902151184537)) (lf 15906513101)) (node (node (lf 1237015) (lf 129758144315562) (lf 1237015) (lf 1237015)) (node (lf 25841342136334) (lf 3162371) (lf 25841342136334) (lf 25841342136334)) (node (lf 33539064504349) (lf 12885688384) (lf 33539064504349) (lf 33539064504349)) (lf 131955422757008))) (node (node (node (lf 10134560903) (lf 136903762026649) (lf 10134560903) (lf 10134560903)) (node (lf 837755303000948874) (lf 132506722107568) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 32439284424723) (lf 105563317338136) (lf 32439284424723) (lf 32439284424723)) (node (lf 1679555) (lf 16107044942) (lf 1679555) (lf 1679555))) (node (node (lf 7453250302387237781643) (lf 128658297348290) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282290311) (lf 139104933028053) (lf 12282290311) (lf 12282290311)) (node (lf 101167352135830) (lf 16107044894) (lf 101167352135830) (lf 101167352135830)) (node (lf 8560262142083443769480) (lf 131956831289446) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1187857) (lf 136905372803273) (lf 1187857) (lf 1187857)) (node (lf 102816082649227) (lf 139104597278908) (lf 102816082649227) (lf 102816082649227)) (node (lf 32989308665882) (lf 131953610063926) (lf 32989308665882) (lf 32989308665882)) (lf 43985767317518)) (node (node (lf 47832447049751) (lf 139104396091627) (lf 47832447049751) (lf 47832447049751)) (node (lf 96768768655502) (lf 3195173) (lf 96768768655502) (lf 96768768655502)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (lf 1089987672217763986))) (node (node (node (lf 11208417415) (lf 1810587) (lf 11208417415) (lf 11208417415)) (node (lf 88521223381137) (lf 134706483716307) (lf 88521223381137) (lf 88521223381137)) (node (lf 102266796662930) (lf 126454038577176) (lf 102266796662930) (lf 102266796662930)) (node (lf 116561924391106) (lf 16107044950) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 112159850864778) (lf 1892455) (lf 112159850864778) (lf 112159850864778)) (node (lf 1450151) (lf 136905641238745) (lf 1450151) (lf 1450151)) (node (lf 12953526455) (lf 786467) (lf 12953526455) (lf 12953526455)) (node (lf 15772262603) (lf 136355146301546) (lf 15772262603) (lf 15772262603))) (node (node (lf 7674638247921714299016) (lf 59380809351210) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128654538793098) (lf 1024097) (lf 128654538793098) (lf 128654538793098)) (node (lf 103916399648923) (lf 12483035194) (lf 103916399648923) (lf 103916399648923)) (lf 44535523123217)) (node (node (lf 1253401) (lf 131957302051020) (lf 1253401) (lf 1253401)) (node (lf 35737416622097) (lf 3342701) (lf 35737416622097) (lf 35737416622097)) (node (lf 138551351550138) (lf 786499) (lf 138551351550138) (lf 138551351550138)) (lf 14832836821)))) (node (node (node (node (lf 1138823) (lf 47834259308566) (lf 1138823) (lf 1138823)) (node (lf 7969822190145161576584) (lf 508966138500743216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607919) (lf 9664315408) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115221553312) (lf 16107724912) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 2730307288387953983499) (lf 16980353229) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 1315106070263595042) (lf 134156727894194) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 30790016974870) (lf 131951865233436) (lf 30790016974870) (lf 30790016974870)) (node (lf 126457193447558) (lf 15704342624) (lf 126457193447558) (lf 126457193447558))) (node (node (lf 43433863553039) (lf 127558852591782) (lf 43433863553039) (lf 43433863553039)) (node (lf 1908913) (lf 136904768684216) (lf 1908913) (lf 1908913)) (node (lf 136901614297241) (lf 131953073193006) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832738507) (lf 136355683172466) (lf 14832738507) (lf 14832738507))) (node (node (lf 14161436819) (lf 129207851638955) (lf 14161436819) (lf 14161436819)) (node (lf 26391433527334) (lf 925793) (lf 26391433527334) (lf 26391433527334)) (node (lf 102816283967642) (lf 13087801408) (lf 102816283967642) (lf 102816283967642)) (lf 132505178579089))) (node (node (node (lf 1597587) (lf 66526426882073) (lf 1597587) (lf 1597587)) (node (lf 10537361547) (lf 132506990739664) (lf 10537361547) (lf 10537361547)) (node (lf 132504104607889) (lf 138548129792016) (lf 132504104607889) (lf 132504104607889)) (node (lf 1859779) (lf 704590) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 1859683) (lf 13624270987) (lf 13624270987)) (node (lf 12282355879) (lf 139104933028083) (lf 12282355879) (lf 12282355879)) (node (lf 101717107957911) (lf 639006) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564335817) (lf 16912449632) (lf 14564335817) (lf 14564335817))) (node (node (lf 95667176464522) (lf 16175145191) (lf 95667176464522) (lf 95667176464522)) (node (lf 32438747504683) (lf 139104127525053) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711622809) (lf 12214452278) (lf 16711622809) (lf 16711622809)) (lf 15906611405)) (node (node (lf 30238650343447) (lf 129207784521898) (lf 30238650343447) (lf 30238650343447)) (node (lf 792729753094504590) (lf 3350935) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 33539064438813) (lf 12885729344) (lf 33539064438813) (lf 33539064438813)) (lf 131955422724240))) (node (node (node (lf 11208302727) (lf 136903761928345) (lf 11208302727) (lf 11208302727)) (node (lf 8117288054694580748428) (lf 1085497268139327664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 63225878470707) (lf 10201186328) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745091) (lf 16643981390) (lf 1745091) (lf 1745091))) (node (node (lf 15944059559947) (lf 133056343859394) (lf 15944059559947) (lf 15944059559947)) (node (lf 15503646887) (lf 136355885498580) (lf 15503646887) (lf 15503646887)) (node (lf 101167352037526) (lf 16643981342) (lf 101167352037526) (lf 101167352037526)) (node (lf 1663051) (lf 136354877866086) (lf 1663051) (lf 1663051))) (node (node (lf 2951695242168969052172) (lf 16712081641) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 129205167055019) (lf 139104060407996) (lf 129205167055019) (lf 129205167055019)) (node (lf 32989308600346) (lf 136351656640566) (lf 32989308600346) (lf 32989308600346)) (lf 43985767284750)) (node (node (lf 100615582834835) (lf 132507057873101) (lf 100615582834835) (lf 100615582834835)) (node (lf 96218677297294) (lf 3326245) (lf 96218677297294) (lf 96218677297294)) (node (lf 139100906021021) (lf 136352327729216) (lf 139100906021021) (lf 139100906021021)) (lf 5973385299))) (node (node (node (lf 13355901063) (lf 1728715) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893785) (lf 134706483716275) (lf 106113677893785) (lf 106113677893785)) (node (lf 133053390700723) (lf 131951596797976) (lf 133053390700723) (lf 133053390700723)) (node (lf 1630279) (lf 16643981398) (lf 1630279) (lf 1630279))) (node (node (lf 112160656171146) (lf 57181517660198) (lf 112160656171146) (lf 112160656171146)) (node (lf 1515687) (lf 136905641107641) (lf 1515687) (lf 1515687)) (node (lf 106115288719513) (lf 16107044899) (lf 106115288719513) (lf 106115288719513)) (node (lf 13758980235) (lf 138554169589866) (lf 13758980235) (lf 13758980235))) (node (node (lf 12013707411) (lf 58830449360938) (lf 12013707411) (lf 12013707411)) (node (lf 128655344099466) (lf 1024065) (lf 128655344099466) (lf 128655344099466)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (lf 62128917192783)) (node (node (lf 119307280507029) (lf 138554371817676) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688721) (lf 3187075) (lf 62125695688721) (lf 62125695688721)) (node (lf 138551150198940) (lf 1597536) (lf 138551150198940) (lf 138551150198940)) (lf 16443449557)))) (node (node (node (node (lf 1597575) (lf 1777753) (lf 1597575) (lf 1597575)) (node (lf 1269787) (lf 132507057856721) (lf 1269787) (lf 1269787)) (node (lf 12953460881) (lf 9664462864) (lf 12953460881) (lf 12953460881)) (node (lf 1630403) (lf 16241942642) (lf 1630403) (lf 1630403))) (node (node (lf 9597722763) (lf 16980353181) (lf 9597722763) (lf 9597722763)) (node (lf 1368103) (lf 134156727763122) (lf 1368103) (lf 1368103)) (node (lf 30790016876566) (lf 136349911810076) (lf 30790016876566) (lf 30790016876566)) (node (lf 4899528713) (lf 16107044960) (lf 4899528713) (lf 4899528713))) (node (node (lf 43433863667727) (lf 127008761233574) (lf 43433863667727) (lf 43433863667727)) (node (lf 1908921) (lf 2072701) (lf 1908921) (lf 1908921)) (node (lf 12953526425) (lf 136351119769646) (lf 12953526425) (lf 12953526425)) (node (lf 15906480331) (lf 138554706460786) (lf 15906480331) (lf 15906480331))) (node (node (lf 86321931657363) (lf 129758144512202) (lf 86321931657363) (lf 86321931657363)) (node (lf 26391433527310) (lf 925761) (lf 26391433527310) (lf 26391433527310)) (node (lf 1548349) (lf 12885540928) (lf 1548349) (lf 1548349)) (lf 132505178546321))) (node (node (node (lf 106662426919046) (lf 66526963769369) (lf 106662426919046) (lf 106662426919046)) (node (lf 12550643867) (lf 132506990739632) (lf 12550643867) (lf 12550643867)) (node (lf 1466419) (lf 10200793112) (lf 1466419) (lf 1466419)) (node (lf 11953940565911115726914) (lf 786510) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11476885643) (lf 63229100089443) (lf 11476885643) (lf 11476885643)) (node (lf 11745419399) (lf 136905641320661) (lf 11745419399) (lf 11745419399)) (node (lf 100617327796375) (lf 704542) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638077641) (lf 16107044965) (lf 15638077641) (lf 15638077641))) (node (node (lf 95667176464518) (lf 136904835915977) (lf 95667176464518) (lf 95667176464518)) (node (lf 32438747488267) (lf 139104597410012) (lf 32438747488267) (lf 32438747488267)) (node (lf 1531963) (lf 12214517814) (lf 1531963) (lf 1531963)) (lf 15906480269)) (node (node (lf 47830836387863) (lf 1941613) (lf 47830836387863) (lf 47830836387863)) (node (lf 96768768688294) (lf 3211529) (lf 96768768688294) (lf 96768768688294)) (node (lf 68723570860061) (lf 126456722931776) (lf 68723570860061) (lf 68723570860061)) (lf 1728595))) (node (node (node (lf 10134610055) (lf 119311240331416) (lf 10134610055) (lf 10134610055)) (node (lf 8117414155484147122316) (lf 63779392733234) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816619585683) (lf 10201251864) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 16912449614) (lf 1679561) (lf 1679561))) (node (node (lf 24740957921293) (lf 133056612294850) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059360903) (lf 138554908754132) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515577) (lf 16912449566) (lf 1515577) (lf 1515577)) (node (lf 58829174317131) (lf 138553901154406) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 2951695242168969052168) (lf 16712016073) (lf 2951695242168969052168) (lf 2951695242168969052168)) (node (lf 129205167022219) (lf 1024121) (lf 129205167022219) (lf 129205167022219)) (node (lf 32438948806682) (lf 138550679928886) (lf 32438948806682) (lf 32438948806682)) (lf 1712209)) (node (node (lf 100615582834823) (lf 139104127639757) (lf 100615582834823) (lf 100615582834823)) (node (lf 1450033) (lf 3195205) (lf 1450033) (lf 1450033)) (node (lf 139101174472861) (lf 138551351017536) (lf 139101174472861) (lf 139101174472861)) (lf 14564368595))) (node (node (node (lf 13356032135) (lf 1663131) (lf 13356032135) (lf 13356032135)) (node (lf 106113677861009) (lf 134706483585203) (lf 106113677861009) (lf 106113677861009)) (node (lf 133053122240658) (lf 136349643374616) (lf 133053122240658) (lf 133053122240658)) (node (lf 56630687948871) (lf 16912449622) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1171471) (lf 127558852821190) (lf 1171471) (lf 1171471)) (node (lf 1368201) (lf 136905574121688) (lf 1368201) (lf 1368201)) (node (lf 136902151184567) (lf 16643981347) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772246155) (lf 133057014022256) (lf 15772246155) (lf 15772246155))) (node (node (lf 10403111059) (lf 130307900334283) (lf 10403111059) (lf 10403111059)) (node (lf 3020251149) (lf 991345) (lf 3020251149) (lf 3020251149)) (node (lf 103366643826858) (lf 136351925076026) (lf 103366643826858) (lf 103366643826858)) (lf 53331750412305)) (node (node (lf 88520954929289) (lf 138554573168844) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953460911) (lf 3219847) (lf 12953460911) (lf 12953460911)) (node (lf 106115490054320) (lf 15436636262) (lf 106115490054320) (lf 106115490054320)) (lf 14564368533)))) (node (node (node (node (lf 1204363) (lf 66526963769431) (lf 1204363) (lf 1204363)) (node (lf 32437673631771) (lf 132507057856689) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174817457) (lf 131951059927056) (lf 16174817457) (lf 16174817457)) (node (lf 1663171) (lf 16644595832) (lf 1663171) (lf 1663171))) (node (node (lf 10403045515) (lf 139103053652125) (lf 10403045515) (lf 10403045515)) (node (lf 30239724199943) (lf 133605831098546) (lf 30239724199943) (lf 30239724199943)) (node (lf 30239925518358) (lf 12214255646) (lf 30239925518358) (lf 30239925518358)) (node (lf 14027399367) (lf 16241279072) (lf 14027399367) (lf 14027399367))) (node (node (lf 783705509597364358) (lf 1908841) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1044936280432230536) (lf 139104664527037) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16711688377) (lf 138550143057966) (lf 16711688377) (lf 16711688377)) (node (lf 14832771277) (lf 138555109113976) (lf 14832771277) (lf 14832771277))) (node (node (lf 116558702747794) (lf 129758144512170) (lf 116558702747794) (lf 116558702747794)) (node (lf 26391433494542) (lf 794689) (lf 26391433494542) (lf 26391433494542)) (node (lf 35738222026781) (lf 12885606464) (lf 35738222026781) (lf 35738222026781)) (lf 114912656949392))) (node (node (node (lf 2617319431) (lf 103972048137830297449857048) (lf 2617319431) (lf 2617319431)) (node (lf 12550627467) (lf 132506990543024) (lf 12550627467) (lf 12550627467)) (node (lf 32439284441139) (lf 100065759117336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1646787) (lf 15435874382) (lf 1646787) (lf 1646787))) (node (node (lf 13624500363) (lf 133606435250403) (lf 13624500363) (lf 13624500363)) (node (lf 15503581351) (lf 139104664576213) (lf 15503581351) (lf 15503581351)) (node (lf 101167352135846) (lf 786462) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638143177) (lf 16643981413) (lf 15638143177) (lf 15638143177))) (node (node (lf 95667109314694) (lf 16712016103) (lf 95667109314694) (lf 95667109314694)) (node (lf 58827831894059) (lf 139104597409980) (lf 58827831894059) (lf 58827831894059)) (node (lf 32989308665898) (lf 12214599734) (lf 32989308665898) (lf 32989308665898)) (lf 8707854109071898132620)) (node (node (lf 47832447000599) (lf 110016824881924623227781164) (lf 47832447000599) (lf 47832447000599)) (node (lf 96768768688270) (lf 3178789) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557187741) (lf 128655746220096) (lf 106115557187741) (lf 106115557187741)) (lf 16309199059))) (node (node (node (lf 11208351879) (lf 1810643) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 63228495937586) (lf 1318945) (lf 1318945)) (node (lf 133603213631667) (lf 10201333784) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745101) (lf 786518) (lf 1745101) (lf 1745101))) (node (node (lf 112710479093899) (lf 893029) (lf 112710479093899) (lf 112710479093899)) (node (lf 127005875298439) (lf 138555110105300) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524279136281) (lf 12885426211) (lf 66524279136281) (lf 66524279136281)) (node (lf 58829174300683) (lf 131957099724906) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 114909770817679) (lf 59380809351242) (lf 114909770817679) (lf 114909770817679)) (node (lf 102266259726474) (lf 1024113) (lf 102266259726474) (lf 102266259726474)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (lf 44535523155985)) (node (node (lf 83573018345606) (lf 139104396091597) (lf 83573018345606) (lf 83573018345606)) (node (lf 26941189365777) (lf 3211609) (lf 26941189365777) (lf 26941189365777)) (node (lf 105565801365660) (lf 1597526) (lf 105565801365660) (lf 105565801365660)) (lf 16443416787))) (node (node (node (lf 1188989885655097350) (lf 120960373571738) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 88521156264080) (lf 133605898215603) (lf 88521156264080) (lf 88521156264080)) (node (lf 133053390676114) (lf 138548666662936) (lf 133053390676114) (lf 133053390676114)) (node (lf 47834057990151) (lf 827488) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 25840603766799) (lf 127558852821158) (lf 25840603766799) (lf 25840603766799)) (node (lf 1908903) (lf 136905574121656) (lf 1908903) (lf 1908903)) (node (lf 12416639129) (lf 105564793733166) (lf 12416639129) (lf 12416639129)) (node (lf 1053954476615417994) (lf 136355548954736) (lf 1053954476615417994) (lf 1053954476615417994))) (node (node (lf 12013723795) (lf 130307900334251) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 991329) (lf 4094042157) (lf 4094042157)) (node (lf 103366643826842) (lf 138550948364346) (lf 103366643826842) (lf 103366643826842)) (lf 62127843434513)) (node (node (lf 119307817394327) (lf 1974385) (lf 119307817394327) (lf 119307817394327)) (node (lf 11879702673) (lf 9663922192) (lf 11879702673) (lf 11879702673)) (node (lf 106115490054304) (lf 15705071722) (lf 106115490054304) (lf 106115490054304)) (lf 16443482325)))))
set_option maxRecDepth 65536 in
private def p1640415 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2618280fb0681 0x11a1e5c1ab0331 0x62c13243cd8052 0x2a407143cf830e) (w 0xf4e06780e487a3 0xa921eac2710515 0x22c00643d78556 0xb9c1ac40898112)) (q (w 0xb6c1d5408b86ae 0xf661b1800c85b7 0xbd21edc37b0019 0x6360c682f705fa) (w 0xbca17ac2230331 0xb02175c0a305d6 0x2fc16142f38556 0xf760b8815e85ef))) (q (q (w 0xf7e0af802d02b9 0xa8a1f0c10302f9 0x9241e043e38556 0x40c1e043e5876a) (w 0xb541d443e7868e 0xb7c19942d585b2 0xb8c1d443e9865e 0xb7c1b942dd85ba)) (q (w 0xb841d4437386d2 0xd4a1b9c37305ce 0xe421f5c34f05be 0x62c12243ed83a6) (w 0x74c1c543ef830a 0x8b41d1438b8402 0xe8416f83b287e3 0xe9416f83be87e7)))) (q (q (q (w 0x45409842dd85ba 0x6bc14843bf80e6 0x1bc09243f58356 0xfe6089815087ef) (w 0x9ea1fdc08d013d 0xff6148828d0392 0xba21ffc0c901d1 0x28c00082ef05f6)) (q (w 0xba608681268003 0x48a177c113029d 0x33c1a242fb821a 0x2a4074440186ba) (w 0xa4015826a8807 0x101e1388266880b 0xbd2204c2710599 0x2a407342218442))) (q (q (w 0x102e035812285eb 0x5f2206c1f703e1 0xa2413c440f8272 0x38e06780e28513) (w 0x8ea208c1a90331 0xb02209c2470152 0x220ac2bd018a 0x5fa087c10f0222)) (q (w 0xb3220bc1810182 0x840cc44198556 0xb6417383748043 0x1840ac809086eb) (w 0x6b40d382428123 0x106e043815282b3 0x9ea14ec29d0565 0x41c146427b8396))))) (q (q (q (q (w 0x107e04d817e883b 0x108603682090401 0x8fa211c27504c9 0x109e05984258496) (w 0x4ca214c19d0401 0x1d4058813f827e 0x107e0ba841e8857 0x60a216c2850579)) (q (w 0x41c0be442f828a 0x10ce03682008863 0xb0a21ac1ef0331 0x10de127823f0176) (w 0x8f411f801d0341 0x10e616c8340803b 0x106221dc2e30681 0xadc150443d8442))) (q (q (w 0x10fe02081d0856f 0x48a020c04103a5 0xb7c1a0444180e2 0x4c400c812e8887) (w 0x8ce0c58232888b 0x68a02dc05b00cd 0x6140d04067830a 0x68e0c481f08343)) (q (w 0x10320dfc187037d 0x8dc13741f18312 0xbf417880a2846f 0x8c60c582308147) (w 0x32137c1f70539 0x724144429d8316 0xa261be800c8393 0x32178c3850019)))) (q (q (q (w 0xe1c00642fd8706 0xdfe1bf800c86fb 0xa9a1c2c02d01b1 0x10fa0fbc2a303ee) (w 0x2dc09942a783be 0x10360b882d2816f 0x10fe15882790599 0xb32223c2b10599)) (q (w 0xbac17c44498566 0x4fe059813e85d7 0xbe614781ad0519 0x87a0dfc1c5037d) (w 0x6e413241c584ba 0x5c40b0425d84e6 0x113613e82648897 0x4ba224c2770891))) (q (q (w 0x42c0c1444f822e 0x114e09e817c88a3 0x7611e81a90039 0x84610982110331) (w 0x71e0fc81c70795 0x108a1e5c1490585 0x18408e41b98372 0xb0a211c15d02c2)) (q (w 0x1d405b44558282 0x66413b8418816f 0x66222bc1ef0442 0xaa415f445984e6) (w 0x10fe21f819888b7 0x111e11084470331 0x5fa22ec17102b9 0x92c20e445f827a)))))) (q (q (q (q (q (w 0x118e0cd820088c3 0xb0a224c1970891 0x9e2232c24f0296 0x4340974467832e) (w 0xafc163817c88d3 0xaf2235c107028e 0xb0a0e3c2cd038e 0x11ac20e42bd828e)) (q (w 0xd1e21c834688d7 0xd0221cc25308d5 0xd1c21c833f05ce 0xd121a1c43b0686) (w 0x5f21a1c3430886 0x7ec15a434581ea 0x96221dc2bf068f 0x3440b044438192))) (q (q (w 0x11b606480e488d7 0xa82237c08d02c1 0x10ba0fac1fb03ea 0x1840ae4471820a) (w 0x33c12c406182c2 0x11d6052824488e7 0x79a23bc0a501cd 0x17c00641c18382)) (q (w 0xd6406783a288f3 0x11f606b826a88f7 0xad211dc2470475 0xae416642c98592) (w 0x11a60528468859b 0x116223fc10d029d 0xd4000445987ea 0x85c16840018066)))) (q (q (q (w 0x46410d826b02ae 0xaac15182a100c6 0x10c02282fe8067 0xcac01f8302806b) (w 0x21c1914035806a 0xafa10dc35b0662 0x11419442ff8182 0x7fc159432b86ca)) (q (w 0xd9a240c2d3059e 0x8fa241c36d033a 0x2ec0764485845e 0x66c12244878182) (w 0x7740f08390848b 0x1226138828c83c3 0x74a245c2ab059d 0x72c13c448d8086))) (q (q (w 0x9e6069826a8397 0x962247c1470305 0x72c16842598456 0x640784491859e) (w 0x4cc0978479002a 0x11e611082d28033 0xbda249c0bf057d 0xad624982b503f6)) (q (w 0x7a60f4819503d5 0x36a0f5c2e7065d 0x121c17bc0f10052 0x11ba243c0c10176) (w 0x5c40be446f82e6 0x125e124828c892b 0x125224cc225013d 0x41c24a449b828e))))) (q (q (q (q (w 0x127e0a382be893b 0xf1a0f2c1e50331 0xf1e16a83ab05be 0xb6e1ba82db06d1) (w 0x74a1bac13d025d 0x4f416144a183aa 0x81c10583168947 0xc7410483a8840f)) (q (w 0x83418a4207840e 0x4e40c1420b872e 0x82c1cd420d81fa 0xa40764207840e) (w 0x4bc02f811e8053 0xa4078420b8266 0xafc0fd84588053 0x3c222cc2c307fa))) (q (q (w 0xff2252c0c3017e 0xb0c10344a784a6 0x2bc11844a9840a 0x12b604381508957) (w 0xb2211ac18b0469 0x27423842c983fe 0x115e0c48456895f 0x12e02580030099)) (q (w 0x1360ce81dd0919 0x12361ca81dd0615 0x4ca17bc2f701d9 0xbc06b44b1802a) (w 0x82a132c26704ca 0x92415f42678172 0xc140ef838c8967 0x12d60de826883bf)))) (q (q (q (w 0x128a25bc16f013d 0x12ee12984b98876 0x57a25ec05d02bd 0x41c2074385870a) (w 0x12fe07e817c881f 0x64422644c1828e 0x5f20c8c18b030e 0x2cc119444d828e)) (q (w 0x120423382b28987 0x9540cc42b38922 0x5e00b84b088cf 0x6b60d681ab0585) (w 0x3aa258c0c301d9 0x1740b140eb8186 0xa5202ec1150262 0x1fc03b416388b6))) (q (q (w 0x30c05c84a30266 0x122229c45302fe 0xb6419a4049880a 0xcc4171832e866b) (w 0xafc1a382c2880b 0x4de09b83f688b7 0x2b608380ad01d9 0xa34148827703cd)) (q (w 0xe3c054834a87ef 0xe3e11684728697 0xafa251c03f01cd 0x1ac18a44c58556) (w 0x1b41a6431580e2 0xeca036c315061e 0x49a18ac3530152 0x73413e434d80e2))))))) (q (q (q (q (q (q (w 0xaf612782bc839b 0xe5a263c04501cd 0xada264c32f00e2 0x64e0c581890326) (w 0xd9a15bc19d03a5 0xb0a265c39705ce 0xb641cb44cd84a6 0x13460318118899f)) (q (w 0xb0a10bc2170549 0x52c13b82530422 0x12b60b384ac89a7 0x121a26ac2ab05a1) (w 0xe5a243c0c50912 0xe5a26bc39b05be 0x93c26244d985c6 0x10e426c839889b7))) (q (q (w 0x132c267839d09ae 0x334053810e873b 0x11407440cb8196 0x84413a843c899f) (w 0x8bc01944d78426 0x1376171839889b3 0x135224fc24f093d 0xa3a0e5c48b0396)) (q (w 0x1b419644df84e2 0x13860b283f8865b 0x121a0f1c1e303c9 0xa400c41e58202) (w 0x111a243c0ab0033 0x2ac105425d84ba 0x138e06184c4888f 0x90a11bc2eb046d)))) (q (q (q (w 0x84c16141a98352 0xa32175c143049a 0x2d400c445988b2 0x66c12140b5800a) (w 0x68e0d1821e89cb 0xb02273c25308b1 0x95416144e98422 0x12cc14d823e89d7)) (q (w 0x55e0ab80ec89db 0x1162277c10709cd 0x2940c580e701ea 0xf940cd8243047a) (w 0x123402681d3076a 0xf04185803f072a 0x3bc0c5804887cb 0x94c0698459015a))) (q (q (w 0xf941a183e7094e 0x27416c82e30782 0x1261e383350292 0x78418181db060d) (w 0x12602482da815b 0x34e26080fd02ad 0xf82077c24909d9 0xf2a081c10302ae)) (q (w 0x3bc12484b3068e 0x40c1a080a90742 0x49c05282d7074a 0xcbc1a780710756) (w 0x1102077c3c7021a 0xcbc08680ef026a 0x63410740ef869e 0x75c100820303e6))))) (q (q (q (q (w 0x40e15b819d03b2 0xb5c16a84ef0749 0x1240abc3ab06f6 0x12616d814505b6) (w 0x90a0abc13b02ad 0x55c077418d849e 0x55e16b83a481df 0xafc0fc81af0429)) (q (w 0x1bc18641d78582 0x92416141d980da 0x25413a803883b7 0x474003806501b2) (w 0x57201cc4d505a6 0xf4074409588da 0x23401c815e807b 0x284237822502e6))) (q (q (w 0x1c06c80608073 0xe140ae4061823a 0xaac10b841883c3 0x94c084828c83e7) (w 0x7e613a82108213 0x62c0e182110829 0x1064155803304d2 0x42626981088387)) (q (w 0x80e171836306e2 0x4241d2420f85ce 0x83c1bd836905ca 0xe60248039041f) (w 0x87c017826101b1 0xb440af82d304de 0x11bc1128173011a 0xe601c8372842f)))) (q (q (q (w 0x87c0178261037d 0xb4426a82d303e2 0x11bc1128173011a 0xbc10780a0805f) (w 0xe40a183bf0092 0x61c0de800c8073 0xe601c8372811b 0x134a0b9c29b04d5)) (q (w 0x3640b041bd86f6 0xe601c84ca82c3 0x12820dfc22b0825 0xe8c1ea81f18336) (w 0xe841e982490486 0x3e407380a50152 0xe341a78305074a 0xd404582e705ca))) (q (q (w 0x3e601c834305b6 0x9c41d3810d03e5 0x33c1d183f902a2 0xe940b3808702a6) (w 0xb941a7832f0642 0x26416d808b05ce 0xdcc01c834301f2 0x3dc066810e8133)) (q (w 0x294263812701d2 0x66c0cf82490486 0x1c402681d306da 0x7741b0833706d6) (w 0xdc41b283290086 0xd0c180837305c6 0xd5c1a48369073a 0xdca026c0390132)))))) (q (q (q (q (q (w 0xda402682db0406 0x2fc105404d8132 0x3360a184cc8133 0xa3207bc0b30415) (w 0x1064129820b0172 0x50c16d8225037a 0x1fc26640f986e6 0xc820b3c1430262)) (q (w 0xe404580f9095a 0xb941d28167021a 0xcbc026837305ce 0x135c179408b85ce) (w 0x67e261820a81f3 0x7ce138841904ca 0x8441fb82770599 0xf4c07a80cd0426))) (q (q (w 0x28411281f306de 0x50c16d835706c6 0xdcc1b482e306e2 0xd0c045832b009a) (w 0xb6c1b181090072 0x22c1b482e306e2 0xbe40e0403986e6 0x136138826909be)) (q (w 0x8f2045c4770265 0x16a050c18b030a 0x4c041808103fa 0x4e03a84450266) (w 0xb0c16082b108cd 0x26202dc1430422 0x1312041c2c305e6 0x4cc08f8099817e)))) (q (q (q (w 0xdc049807b0262 0x50c041842b001a 0x2f40404037844e 0xdc03280730266) (w 0x16c21580890286 0x9dc0bb82d2806f 0xee2032c05b0446 0x92c148407b8802)) (q (w 0x48c08680948103 0x13941d0408980e2 0x81405c81030402 0x424161828d060a) (w 0x24e0de814b04a6 0x11416d82e5074a 0x1e41a78071071a 0xdec1bc839f0686))) (q (q (w 0x25617383a9072e 0x88c0dd843d0345 0x16c0478195032e 0xe9400981bd07b6) (w 0xefc16d82e5005e 0xdec01c80950286 0x3204ac2e70752 0x25205ec3df088a)) (q (w 0x1e4049409585c2 0xe941bd8379073e 0xb6c1b982e105ca 0x24e1a78071008a) (w 0xdc17280650749 0x24c1bd82db06e6 0xb9c1cb8095071a 0x3a2049c0390686))))) (q (q (q (q (w 0xe8204ac14f08d2 0x7421b40cd85ea 0x40e0a584cc803b 0x9d427441098422) (w 0x1344151411f858e 0x61c23e41778542 0x720c2c18b0012 0x24c0f541bd8492)) (q (w 0x52e0a584c48127 0x1c41008229056d 0xd9419583670906 0xda41a4836d0652) (w 0x5720e0c093067e 0x93c00e41eb85d2 0x90c0cd838a803b 0x119405c81d5040a))) (q (q (w 0x7ce124848907aa 0x52a0fec0a50489 0x2e424b414b8492 0x80e124823f09a6) (w 0xcac1b3807103e5 0xdc40a58203046a 0x70416d837305c6 0xcfc1b483490652)) (q (w 0x1920a5c09306c6 0xde1b1814d006e 0x88c0dd808f0345 0x4c02d83d9032e) (w 0xdc1ab83bf005e 0x50c16d83630072 0xb8c1b8814b06e6 0xa82009c09306d2)))) (q (q (q (w 0xbcc155821308ae 0xdcc0a182db0026 0xda417183710296 0x16a009c2310126) (w 0x50c07c82330372 0x24c16d83630026 0x632009c14b06e6 0x2dc17581a10166)) (q (w 0xdcc0a580130286 0xe741a683308027 0xd44054835b0226 0xadc1cc402f85c6) (w 0x5fc04e8035015a 0xef41d8802f02e2 0xbe17184390722 0x44c1ce834d0665))) (q (q (w 0xde16f83eb06ba 0x42c01cc03501cd 0xdc02dc49501ea 0xbc16e83150786) (w 0xbe1a1801305be 0x2a40718281071d 0xde21c83a5069e 0xe2032c4c9024d)) (q (w 0x12540bf80f5013a 0x2a401b835902e2 0x44c0324037869e 0xd6201cc34f0152) (w 0xdc16e803900b6 0xd3c1d383a10152 0xd0c009802f0746 0xf2a017c013028a)))))))) (q (q (q (q (q (q (q (w 0x8b411d80378876 0xf141dd80398152 0x52416c8355076a 0xe41d0405b878e) (w 0x16c1d1834f074e 0x4c01783c70292 0x5140bf402f8686 0x5141a2403982e2)) (q (w 0x5c422580c901ca 0x66c23a80e880b7 0xedc21c83b880cb 0x86c0aa40938776) (w 0xd6c0678113083e 0x2de0a4843906a2 0x38e09380a50849 0xb74089839d00e2))) (q (q (w 0x2dc1f4835306ba 0xb7c16c80930686 0x4c11a802f05c6 0xf1c0de83c0816f) (w 0x3e616c82e30712 0x2dc1de84390785 0x4c17182df01f2 0x55205bc02f046a)) (q (w 0x107c190832f010e 0x50e08980cf0292 0x50c16e84c901c5 0xe92071c3a70226) (w 0xeac1e382d7037a 0xd3c1ac80e30287 0x4c05b837b0746 0x2de01782350686)))) (q (q (q (w 0x3d41f681fd01cd 0x52421c8495015a 0x51424a40e3806a 0x103411e82870297) (w 0x16c0e982190336 0xe4c16e830903ba 0xe404e803501c6 0xd0c17182df01f2)) (q (w 0x4c11a802f016e 0x761bd801c80b7 0xb74071c1450939 0xdec0a18235003a) (w 0x8d401780b700b6 0xaac0bb401d8026 0x16e0838182805f 0x133c1f440b7828a))) (q (q (w 0x2a41dc83930802 0xbc1f982df07d6 0x3e600e83430462 0x8fa0a1c14909b5) (w 0xb720d0c0c30172 0x1020d1c0b70286 0xc241f481dd00ca 0xd416f83930802)) (q (w 0xb7c049802f0686 0x8da017c2e3058a 0x96c0b4816b036a 0xfa4043815308e6) (w 0xebc19e83250802 0x50c1a1835d0726 0x26c04e802f0456 0xb8c16f80930346))))) (q (q (q (q (w 0xb1400e801301f2 0x124414d81a0805f 0x72c16e406583c2 0x4c017817101c6) (w 0x16c009402f803a 0xb8c16c83c081f3 0xd6c06783b68287 0x41c25383c682d7)) (q (w 0x50c01780130343 0x6dc011402f805e 0x4440538001021e 0x39407480df02d2) (w 0xd4043815302aa 0x2741908305065e 0xde419c839f0136 0xb72000c0cf071a))) (q (q (w 0x5140618023898a 0xe8c1ac8001085e 0x37e16b83aa814f 0x405b83a5014e) (w 0x741a1801306b2 0x6017834f0746 0xe94009803901bd 0x40178013016e)) (q (w 0xe8403284948073 0xe5c04482b7026a 0x38c1d281df0792 0xd3c1c6801d02e2) (w 0xd4017832f0002 0xd0c0098039013a 0x1960248396803b 0xbc0008039003a)))) (q (q (q (w 0x7609d805a8003 0x30c05c80230415 0x4ec0c1801d0047 0x92c03e80c6803b) (w 0x102017c0b3027e 0xc241cd819d03ba 0xb7c1f483f30726 0x74017809d0872)) (q (w 0x41c00080130276 0x86c0a9401d8026 0x594171835b02d6 0x409d841f003a) (w 0x99a017c3430026 0x5f416e84910556 0x4c09d801d005e 0x274228401d8002))) (q (q (w 0x59c067847e805f 0xb641e3809306be 0x60c0be816505be 0x4ec13f801d0686) (w 0x4c08380130002 0x16e06780948073 0x7600e80390285 0x409d849d0341)) (q (w 0x114a01cc01d0026 0x4ec1df817100ea 0x22408b82b28113 0x4ec0b883bf017a) (w 0x2417182fc8113 0x4ec1df80750112 0x3d404e80350116 0xd0c0b8849502fe)))))) (q (q (q (q (q (w 0x7400980010276 0x3ec181408b8072 0x12426e40958722 0xf1a053c13b0306) (w 0x30c05c844f006e 0xe404580a70276 0x760098001003a 0x16c0b2834507a5)) (q (w 0xe61828043006f 0x60a017c13b005e 0x41c09d805b80ca 0xd0c0178359093a) (w 0xbe1d180130276 0x4ec1ac84af0071 0x41c683a30026 0x16a01cc01d0686))) (q (q (w 0x4ba02dc013092a 0x5fc0b880b901de 0x4ca032c0130276 0x124044808b8172) (w 0xe402d839700ca 0x741bd838d005e 0x600980010276 0x86c26283f90779)) (q (w 0xb8c16e835b06a2 0x5fc0b281830186 0x76009841f01f2 0x1040cd82430199) (w 0x77c1828043065e 0xe9423880c30172 0x3d400e838d069e 0x4c1a180f90306)))) (q (q (q (w 0x7407c8142803b 0xe60ab83aa805f 0x7607c801d005e 0x11240168299043d) (w 0x8840f380d70812 0x13426f82f904c6 0x9c41328439030a 0x5ea017c107005b)) (q (w 0x41c009404d8136 0x274017804d02fa 0x1360098001003a 0xbcc0e1818903f1) (w 0xef4064810d07ae 0x86c1fc815302a2 0xb8c16e835b06a2 0x26c000817d02ca))) (q (q (w 0x16e0268013003a 0xbb40a881690145 0x3c0d2801f0196 0x15407380e501ba) (w 0xcc410d804100a6 0xeb41c08323060e 0xd6c1c883510676 0x1e402d80f505c6)) (q (w 0xd0c01a809b012e 0x7404e804d015a 0x3e02681430026 0x5f200fc27108c1) (w 0x32c07380f502f6 0xeac0b6815302a2 0xde419c839f005e 0xbe1908359069e))))) (q (q (q (q (w 0x9b412182470505 0x2a40cd82690742 0x1040d980c9014a 0x77c15380e501ce) (w 0x21c01783a50792 0xd641908305065e 0xd4007838d069e 0x400e809b013a)) (q (w 0x4c0a280130686 0xf1c1bb84ee801f 0x52c00ec1830092 0x3c0098107028a) (w 0xe40b88142805f 0x4c007802f02e2 0x8740b982d0809b 0x112c211815d0432))) (q (q (w 0xd0c01a805388da 0x1340a1817d01ea 0x3c0178145095e 0x122017c0130002) (w 0x3d4017839700a6 0xd4026817f02fa 0xd0c0078145095e 0xe2007c0010026)) (q (w 0xe6083802f8286 0x4ec04d81750306 0x9d421a82a48093 0x9a40c58233058e) (w 0x6c404683ff04d6 0x29405f80b300ce 0x4bc039807f00fa 0xb72026c42b0262)))) (q (q (q (w 0x14e099807f0106 0x9a40c5811f05b9 0x2540e881b304d6 0x2b401a80e90192) (w 0xd402980a501ce 0x4340a8405382f6 0xcbc1908087009a 0xb40f4805306b2)) (q (w 0x12bc01a813b0306 0xd0c024817b02ca 0xb60098001001e 0x5ec01681070045) (w 0x4c007813b0092 0x1fc1e582dc8047 0x41c06180b90266 0x8c016c17f02fa))) (q (q (w 0x8e009800f0276 0x5c409d81070039 0x12d40e68030803b 0x644006808f01aa) (w 0xefc0468171003a 0x8c016842b0276 0x3c09d84af0096 0x82a000c0130002)) (q (w 0x3e059824f098a 0x2e4061844f0971 0x95410a40138272 0x7626282f303ea) (w 0x992011c19d0865 0x33c1dd402d84e2 0x4e425d403186be 0x4bc05c817c8093))))))) (q (q (q (q (q (q (w 0x13604584948097 0x14e083824b07f9 0x12f202ac12103b1 0x10e4024405b80be) (w 0x1960a080828093 0x12e2007c141001d 0x10e42774067827a 0x1f6158821480e7)) (q (w 0x3203fc1890541 0x4e407b4083822a 0x11ac041815e8113 0x22e02a832c8107) (w 0x1152046c107091d 0x9c417c409584a6 0xb8c1738370812f 0xe3416f8392813b))) (q (q (w 0x1ec16f83a28147 0x29e0a68343019e 0xe52056c49f0461 0x138a059c38d05b2) (w 0x94c14540b78182 0xef421c83c4817b 0x1fa065c2e305b2 0x22c193407f8316)) (q (w 0x2a4093406d80da 0xc34220830e8117 0x35607e8342819b 0x35e001800700ed) (w 0x32e16f80cb0785 0x85206ec1410261 0xac400082c3035a 0xa340e381010182)))) (q (q (q (w 0xb6c1b980df84a6 0x38e1b4809d06c6 0x2f2073c0010429 0xdcc1b4809d01c6) (w 0xe9405e837281c7 0x2f607182e705ca 0xb941d2837b01bd 0xdcc07180bd05ce)) (q (w 0x90c1d040bd85b6 0x814100819b033a 0x5041a7806f0176 0xc5c1cb8285057e) (w 0xe9413b842d0422 0xdec16d836905ca 0x1be1c68373017a 0x44c1ac84430845))) (q (q (w 0xcbc1a783a70816 0x4d41d08317045a 0x69c11e80950206 0xe9c11a83f5035a) (w 0xb1c15882ab0332 0xdcc0e4828500de 0xe8c13b837b04da 0xda417283a504e2)) (q (w 0xa42037c2db017a 0x42204ac25305fe 0x8c1cb40df86f6 0x8fc16183a1040a) (w 0xaac05c80c1046a 0xcbc12980950522 0x37c18b806f04e2 0xda417283a504ee))))) (q (q (q (q (w 0xe341b982db017a 0x66c11e848280df 0x94c13882350842 0xdcc04e80bd05b6) (w 0xb9c1b3832906ca 0x90c241409580de 0x131405d84330336 0x94c1948365012a)) (q (w 0x8241b9809d05b6 0xc4403782e706ce 0xb9c13b83630212 0xb6c05e806f013a) (w 0x924050406f86e6 0x276138825c812b 0x28613883cf08f1 0x12fa05ec141090d))) (q (q (w 0x3f403740c18272 0x38e04c80ec81bf 0x87a077c0630239 0x10e41aa40f783da) (w 0x3f409c801881f3 0x1bc1c180fb8156 0x37e06f80f08203 0x60a081c2cb04f5)) (q (w 0x162009c13d0026 0x860cc80210356 0x2f202cc0970141 0x25e1c4817901fa) (w 0x25c08b84b108b5 0xb8c1ed40978156 0x94c16b81008143 0x9c225410188b6)))) (q (q (q (w 0x126c08283cd008e 0x45c00a8049005e 0x25a023c12d01a6 0x34401380830202) (w 0x45c09580150012 0x9e023806e802b 0x11e08a800100ed 0xdfc11680c302c5)) (q (w 0xa24023827901e2 0x4b4095810d07de 0x61c08b82f1053a 0x360138115001a) (w 0x3400b812d01bd 0x8c18b40178256 0x8e1d0832f072e 0xd407280c908dd))) (q (q (w 0x5c422f809f0686 0x1ba013c0f500de 0x31c0138035820a 0x45c0d7845b035e) (w 0x4ac00b8011025a 0x4ac275800d00ea 0x117c08283fa8023 0x9e0b8849502c2)) (q (w 0x80424a80c30951 0x6740378049005e 0x45c095807500d2 0x1bc02483b080d3) (w 0xe6204bc3a105c6 0xe5c171806f0092 0x3408b809700d2 0xe54013806e8093)))))) (q (q (q (q (q (w 0x340958075002e 0xfc41d040178092 0x5c16280b2804f 0xb8c1c840178092) (w 0xe3416c8395013a 0x45c1198011000a 0x63400b800d0092 0x36006801b025a)) (q (w 0x1ba008c25308b5 0x84403b40178872 0x1260cb80e68037 0x4ac08b80170021) (w 0x75c0cb843e8023 0x20a00bc2b901ce 0x340048003011e 0x5407540698686))) (q (q (w 0x4b4095811708b6 0x3ca00ac00d01a2 0x1d6096800d01a2 0x1d40158025039d) (w 0x7a400d82c9058e 0x30c07f82c3057e 0x240018115022e 0x1a4006812b0022)) (q (w 0x2405e8343002a 0x11a004c343001a 0x24070800d0006 0xc0a081328007) (w 0x2409482b48013 0x85c04f4009822e 0x1340828003001b 0x4e4000817f02fa)))) (q (q (q (w 0xf1c001c1710182 0x82001c0030012 0x17401d80c9007a 0x35c04f818f032a) (w 0xab40b7821500ee 0x116c22a82bf0096 0x4c1a180bf0172 0x409880a5088a)) (q (w 0x4f400183750156 0x16c05082fc8013 0x240b8843907be 0xc09e8131088a) (w 0xf6c16f837c8013 0x4c400483df00b6 0xf1a001c003088a 0x4e4004800302e2))) (q (q (w 0x641e780da8007 0x2ac09c802901da 0x46001800981fa 0x4e4223807f0031) (w 0x4e16380fd0156 0x4600180110182 0x4e422381930031 0xc00880fd0156)) (q (w 0x2c04d80768023 0x4c0bd80b50266 0x3f4055800901f6 0x834008813d0182) (w 0x39c22a40098006 0x9f405f8195032e 0x2c02f8073025e 0x4f4004800100ee))))) (q (q (q (q (w 0x6541fa827c8023 0xafc03382ad042a 0x4409980bf08aa 0x4609e80090002) (w 0x4cc05f841d005d 0x1cc0174013827a 0x4c03b800b002b 0x4f400480010022)) (q (w 0x2c00280148017 0x82a002c039027a 0x1062005c0b9016e 0x5c048829f038a) (w 0x740eb807f04aa 0x82c15584c501ae 0x2400083750266 0x2c0be817500ca))) (q (q (w 0x1409e80030872 0xec02780208023 0x5d40c180d7013e 0x6540c7813d02fa) (w 0x40018065042a 0x9c14a40138012 0x5ac0a74015874e 0x43400a82e306b6)) (q (w 0x241a1801301ba 0x5f40b2800f0872 0x67c1328003027a 0x26415482b1058e) (w 0x5f400880b10926 0xc00480050016 0x2e16e8005827a 0x3e044822f084d)))) (q (q (q (w 0xd6400580370746 0xd0c00283e9008a 0x4e41c680090006 0xe3400082070046) (w 0xeca008c009000a 0x106c0ce807b001e 0x81c051839b0866 0xc940b28001063a)) (q (w 0xf1c005840f02ea 0x4416f835d07d2 0xe00280030012 0x1ec05382df06b1) (w 0x28c21c80b2800b 0xc1416f83088013 0xabc0f782a48017 0x46065806e801f))) (q (q (w 0x1ba009c2ab0541 0xaac05640098012 0x5c420b401587c6 0x6616f834e802f) (w 0x6e1a882e3069d 0x49200ec04301d1 0xcd4197402180d6 0x9605b849a8047)) (q (w 0x9e183803f0661 0x1bc16f82d90125 0x4600883a68053 0xc6a015c0bf05ed) (w 0xb7c171831d0872 0xfea01bc2d9063e 0x604062829100ae 0x51c16e817102fa))))))))) (q (q (q (q (q (q (w 0x6201cc17102fa 0x51c20583530006 0x4d41ce810d019a 0x66001817102fa) (w 0x43400c8123064d 0x5f409a803907ba 0x3c4001806d02e2 0x5140b8817d0176)) (q (w 0x6607e817102fa 0x126201cc037062d 0x5c420b849b020a 0x105c1fd815e8077) (w 0xf624d810502e2 0x1c06c8261043d 0xf408e80ef02b6 0x9401d840d0846))) (q (q (w 0x1e00c81710006 0x2a407480c903d5 0xee001806c804b 0xd0c1a581370725) (w 0x64001839d000e 0xf421483f2807b 0xec1ce8007040e 0x940228312807b)) (q (w 0x5c401e8319061a 0x9601d80190686 0xc012800707d5 0x1c00183ea804b) (w 0x4d417d81e08077 0x97c2318240807b 0xf424284230902 0x4140be80bb018a)))) (q (q (q (w 0x81c036800302e2 0xc0038019073a 0x32012c03b004a 0x105c00380250032) (w 0x1e00c800102e2 0x10e40b582e308f5 0xa2002c343000a 0xc2006c3a305c6)) (q (w 0x1bc002835905b2 0x1600680cf01c2 0xf1a00cc08d00dd 0x5e0378019002e) (w 0xb740b881cb0845 0xc0028017005e 0xba00bc0c900de 0x1400cc06f000e))) (q (q (w 0x43425b815c804b 0x1bc00280c90816 0xa603c801700a2 0xc61d082d90769) (w 0x4d404f816f0861 0x1401280170052 0x5e03c805100de 0xa60708001062d)) (q (w 0x3840148001006d 0x2a00bc01700de 0x48c09a84950216 0x1bc22e8439021a) (w 0xde16c83048053 0xf1c0378107094d 0x9400280170052 0xdc18540058192))))) (q (q (q (q (w 0xfac16c80f8802f 0xa60378003069e 0x1401bc0710739 0xfa4002c0250052) (w 0x10e400280228053 0x1603780250052 0xd52012c03900dd 0x1bc001834f05b2)) (q (w 0xe6083806e8053 0xc030403b805e 0x72c08d81cb00de 0x384037800305ba) (w 0xfa201cc03b0072 0x10e41f5839d0882 0x5f409a810d0006 0x4a01dc03900de))) (q (q (w 0x6408c806304b2 0xc006848b04da 0x46a00cc06f05ba 0xc01d8019000e) (w 0xa200cc06f000a 0x52401280230816 0x1bc0be8135078e 0x6600c8039021a)) (q (w 0xe601180450165 0xee1ac82df06b9 0x640b28005029d 0x5c421c803b021a) (w 0x22a01ec01900de 0x1bc0298031006e 0xf40118029021a 0xaac0568012806f)))) (q (q (q (w 0x5c408c811b00c6 0x1bc00182dd005e 0x6600c80370027 0xf4201bc2ef0021) (w 0x14c037403d81ea 0x2a401c80e88087 0xa400280430062 0xdec16f83868073)) (q (w 0x11e003806e8087 0x760f1801d0015 0x7fc0be80c50526 0x41c02182d3059e) (w 0xfac23083f30152 0x12e03780030872 0xfac05480430039 0xfa200ec06f0006))) (q (q (w 0x741474045808a 0x8c4083801903ee 0x14004846107e6 0x7603780390872) (w 0x1bc00182ef07d5 0x13400e8010809b 0x12c0b8803b02ca 0xe421c80050012)) (q (w 0x841f4401d80de 0x5f409a8145004a 0x41c00c82a3058e 0x10e41f580a9003a) (w 0x8c403780030072 0x29407440218472 0x114007819902b2 0x10c0048019000a)))))) (q (q (q (q (q (w 0xfcc040801d04ee 0x41c01c84390042 0x7c411e400f80de 0x100c1f9824b0102) (w 0x41c0078235008a 0x10e41f58009000a 0x3e03780030072 0x761ad82e306b1)) (q (w 0x8619182e30641 0xfc18282e3004d 0xb8c1d84025880a 0x21c20240278742) (w 0xd401280e48073 0x113407a800f000a 0xc00d402580de 0xda01ac06f001e))) (q (q (w 0x64002801d002a 0x940b88165001e 0xb72002c03500de 0x3c0178005001e) (w 0x3e21480b2800b 0x2540ed84110485 0xa405280a90062 0x8a00cc06f0872)) (q (w 0x8e03784390946 0x961bd82d90711 0xb0c01ac14700dd 0x64011403784a6) (w 0x116407a810b002e 0xdc15d81fb0572 0x5e0378439004a 0x5c13982530839)))) (q (q (q (w 0xafa00bc06f000a 0xc200cc017006a 0x5c01a84b3001e 0xe74102806f0872) (w 0x641288048801f 0x1541ce401981c2 0xa400780190422 0xb040378439004a)) (q (w 0x9a007c017006a 0x136401984c5037e 0xbc001801b000a 0x5e007803500de) (w 0x44c1ce834d0809 0x1c00e80170022 0xc007801b005e 0x9c054800780de))) (q (q (w 0x1bc001800f0036 0x6612681a8802f 0x93c00c807d057d 0x400380a5057a) (w 0x3c0178035002e 0x1ba000c0e100de 0xb7400283c7003e 0xf402c40078002)) (q (w 0xfcc037800307d6 0xb7420380c9000e 0x3e0028001078e 0x1bc00781710059) (w 0xf1c16e800501c2 0x8ec20e400f8002 0xb7400283c704e2 0x41f583f30152))))) (q (q (q (q (w 0x3c115806f0006 0x11c0f24001800e 0x41a182dd07c2 0xd0c03784c100de) (w 0x129424440058002 0x1e000834305ba 0x240ce804107d1 0x15c00581d505ba)) (q (w 0x7c0c183f3073a 0x1c16e84df03ca 0x14000834302e2 0x324071400780de) (w 0xe41fc81530022 0x51c00d801d0042 0x59400180070872 0x1bc002817102ea))) (q (q (w 0xd0c07e80010686 0x352003c06f0002 0x12004c06f0002 0x6cc07b400b89c2) (w 0x2c0428257052e 0x9b40068113045a 0xbdc05783f30206 0x5c416e802b051a)) (q (w 0xd0c004800700de 0x42005c0050002 0x12ac163800b02ee 0xb74015828d05ee) (w 0x1c00083430012 0x1bc002800302e2 0x5427080108003 0x1400084390026)))) (q (q (w 0x8401c806f000e 0x140ba80010872 0x10e400d400180de 0x4037800307d6) (w 0x421c801c8003 0xec037800502e2 0x1bc00281710002 0xba001c3c70003)) (w 0xd427340058002 0x140018001004a 0x12 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640415 : (runProg 5 (evenMask 217) (s1640415,get4 s1640415 0) p1640415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h84 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s1640415 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z612,(R u64 Z2874 64),Z612,Z612⟩,⟨(R u84 Z1215 84),Z3903,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4095,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u84 Z186 84),(R u109 Z2361 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2959 u123 123) u125 125),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1341,(R Z3952 u112 112),Z1341,Z1341⟩,⟨(R (R Z1794 u103 103) u107 107),(R Z4135 u112 112),(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩,⟨⟨Z309,(R Z2643 u119 119),Z309,Z309⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z3120 u123 123) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u84 Z1429 84),(R Z4025 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u98 Z1932 98),Z4164,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2736,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1129,(R u64 (R u63 Z3271 63) 64),Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),Z4065,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2031⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 Z651 109),Z2901,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1227 84),Z3916,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4102,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z2452 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z935,Z2965,Z935,Z935⟩,⟨Z1369,(R Z3966 u79 79),Z1369,Z1369⟩,⟨(R u98 Z1827 98),(R Z4139 u112 112),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2678,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1023,Z3222,Z1023,Z1023⟩,⟨Z1439,Z4035,Z1439,Z1439⟩,(R u98 Z1943 98)⟩,⟨⟨Z512,(R (R Z2750 u119 119) u125 125),Z512,Z512⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z3317,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1506,(R Z4070 u112 112),Z1506,Z1506⟩,(R (R Z2061 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2265,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z665 u79 79),(R (R Z2910 u119 119) u128 128),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1247,Z3925,Z1247,Z1247⟩,⟨(R u98 Z1731 98),(R Z4110 u103 103),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z244,(R (R Z2537 u81 81) u114 114),Z244,Z244⟩,⟨(R u84 Z951 84),Z3003,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3977 u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1850,Z4154,Z1850,Z1850⟩⟩,⟨⟨Z353,Z2690,Z353,Z353⟩,⟨Z1063,(R (R Z3226 u125 125) u128 128),Z1063,Z1063⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z4046,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨Z531,Z2781,Z531,Z531⟩,⟨(R (R Z1180 u95 95) u119 119),Z3489,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1530,Z4075,Z1530,Z1530⟩,(R Z2114 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u111 (R u109 Z2306 109) 111),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z814,Z2946,Z814,Z814⟩,⟨(R (R Z1282 u81 81) u90 90),Z3934,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z4120 u107 107),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2594,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z997 82) 84),Z3111,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u84 Z1425 84),(R Z3999 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u109 Z1886 109),Z4160,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨Z402,(R (R (R Z2722 u55 55) u61 61) u181 181),Z402,Z402⟩,⟨(R (R Z1072 u81 81) u86 86),(R u64 (R u63 Z3267 63) 64),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1479,(R Z4056 u112 112),Z1479,Z1479⟩,Z2018⟩,⟨⟨Z565,(R (R Z2802 u86 86) u114 114),Z565,Z565⟩,⟨Z1190,Z3817,Z1190,Z1190⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z4085 u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z616,(R (R Z2882 u55 55) u184 184),Z616,Z616⟩,⟨Z1217,(R Z3906 u103 103),Z1217,Z1217⟩,⟨(R (R Z1657 u95 95) u128 128),Z4096,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R Z218 u133 133),(R u109 Z2363 109),(R Z218 u133 133),(R Z218 u133 133)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z2960 u123 123) u125 125),(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z3957,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1798 u103 103) u107 107),(R Z4136 u112 112),(R (R Z1798 u103 103) u107 107),(R (R Z1798 u103 103) u107 107)⟩⟩,⟨⟨Z310,(R (R Z2645 u119 119) u123 123),Z310,Z310⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z3122 u123 123) u128 128),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1430,Z4030,Z1430,Z1430⟩,⟨(R u98 Z1936 98),Z4165,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2745,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u64 (R u63 Z3272 63) 64),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4066,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2053⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2233,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 Z653 109),(R (R Z2906 u119 119) u128 128),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1228,Z3917,Z1228,Z1228⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z4103 u103 103) u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z948 84),Z2992,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1370,(R (R Z3969 u79 79) u103 103),Z1370,Z1370⟩,⟨(R u98 Z1836 98),(R Z4140 u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u84 Z2680 84),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1025,Z3223,Z1025,Z1025⟩,⟨(R u84 Z1440 84),(R Z4038 u103 103),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u98 Z1948 98)⟩,⟨⟨Z518,(R (R Z2752 u119 119) u125 125),Z518,Z518⟩,⟨(R Z1176 u95 95),Z3328,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1508,Z4071,Z1508,Z1508⟩,(R (R Z2062 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2269,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z719,(R Z2911 u128 128),Z719,Z719⟩,⟨Z1248,(R Z3928 u103 103),Z1248,Z1248⟩,⟨(R u98 Z1732 98),(R Z4112 u103 103),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z249,(R (R Z2538 u81 81) u114 114),Z249,Z249⟩,⟨(R u84 Z952 84),(R (R Z3015 u90 90) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3979 u79 79),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1852,Z4156,Z1852,Z1852⟩⟩,⟨⟨(R Z377 u136 136),(R u84 Z2691 84),(R Z377 u136 136),(R Z377 u136 136)⟩,⟨Z1064,(R (R Z3227 u125 125) u128 128),Z1064,Z1064⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z4048,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z541,Z2782,Z541,Z541⟩,⟨(R (R Z1181 u95 95) u119 119),Z3496,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1536,Z4077,Z1536,Z1536⟩,(R u34 Z2119 34)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u111 (R u109 Z2313 109) 111),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z815,Z2947,Z815,Z815⟩,⟨(R (R Z1283 u81 81) u90 90),Z3936,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1746,(R Z4122 u107 107),Z1746,Z1746⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z998 82) 84),Z3113,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1426,Z4009,Z1426,Z1426⟩,⟨(R u109 Z1887 109),Z4161,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u64 (R u63 Z3268 63) 64),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1490,Z4061,Z1490,Z1490⟩,Z2019⟩,⟨⟨Z595,(R (R Z2804 u86 86) u114 114),Z595,Z595⟩,⟨Z1192,Z3866,Z1192,Z1192⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z4086 u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2223,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z618,Z2897,Z618,Z618⟩,⟨(R u84 Z1225 84),(R Z3909 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4098,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z2365 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z917,(R (R Z2961 u123 123) u125 125),Z917,Z917⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z3959,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,⟨(R u34 Z1803 34),(R Z4137 u112 112),(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z320,(R (R Z2646 u119 119) u123 123),Z320,Z320⟩,⟨(R u84 (R u82 Z1011 82) 84),Z3177,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u84 Z1437 84),Z4032,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u98 Z1937 98),Z4166,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z486,(R (R Z2747 u119 119) u125 125),Z486,Z486⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u64 (R u63 Z3273 63) 64),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1500,(R Z4067 u103 103),Z1500,Z1500⟩,Z2056⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2242,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u109 Z654 109),(R (R Z2907 u119 119) u128 128),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1235,(R Z3919 u79 79),Z1235,Z1235⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z4105 u103 103) u112 112),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2499,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z949 84),Z2994,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1381,(R (R Z3970 u79 79) u107 107),Z1381,Z1381⟩,⟨(R u98 Z1837 98),Z4145,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2681,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1037,(R (R Z3224 u125 125) u128 128),Z1037,Z1037⟩,⟨Z1447,(R Z4039 u107 107),Z1447,Z1447⟩,(R u98 Z1950 98)⟩,⟨⟨Z519,Z2753,Z519,Z519⟩,⟨(R (R Z1177 u95 95) u119 119),Z3352,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1510,Z4073,Z1510,Z1510⟩,Z2064⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2271 u107 107) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z722,(R (R (R Z2934 u59 59) u61 61) u185 185),Z722,Z722⟩,⟨Z1273,(R Z3929 u107 107),Z1273,Z1273⟩,⟨(R u98 Z1735 98),(R Z4113 u103 103),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z261,(R (R Z2539 u81 81) u114 114),Z261,Z261⟩,⟨Z960,(R (R Z3016 u90 90) u114 114),Z960,Z960⟩,⟨Z1394,(R Z3980 u79 79),Z1394,Z1394⟩,⟨Z1855,Z4157,Z1855,Z1855⟩⟩,⟨⟨(R Z378 u136 136),(R u84 Z2693 84),(R Z378 u136 136),(R Z378 u136 136)⟩,⟨Z1069,(R u64 (R u63 Z3265 63) 64),Z1069,Z1069⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z4049,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,Z2011⟩,⟨⟨Z546,Z2787,Z546,Z546⟩,⟨Z1182,Z3633,Z1182,Z1182⟩,⟨Z1542,Z4078,Z1542,Z1542⟩,(R u98 Z2145 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u111 (R u109 Z2317 109) 111),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z820,Z2948,Z820,Z820⟩,⟨(R (R Z1285 u81 81) u90 90),Z3938,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1763,(R Z4123 u107 107),Z1763,Z1763⟩⟩,⟨⟨Z300,(R (R Z2641 u119 119) u123 123),Z300,Z300⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z3118 u123 123) u128 128),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1427,Z4013,Z1427,Z1427⟩,⟨(R u109 Z1898 109),Z4162,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨(R u65 Z443 65),Z2732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 Z1082 18),(R u64 (R u63 Z3269 63) 64),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4063,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2020⟩,⟨⟨Z596,(R (R Z2805 u86 86) u114 114),Z596,Z596⟩,⟨(R u84 Z1213 84),Z3868,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4092,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u98 Z2158 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2229,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z621,Z2898,Z621,Z621⟩,⟨(R u84 Z1226 84),Z3914,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4100,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z231 65),Z2375,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z934,(R (R Z2964 u123 123) u125 125),Z934,Z934⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z3964 u79 79),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,⟨(R u98 Z1826 98),(R Z4138 u112 112),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z347 u79 79),Z2647,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 Z1021 84),Z3221,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u84 Z1438 84),Z4033,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u98 Z1942 98),Z4167,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z2748 u119 119) u125 125),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u64 (R u63 Z3274 63) 64),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1503,(R Z4068 u107 107),Z1503,Z1503⟩,(R (R Z2059 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2249,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u109 Z664 109),(R (R Z2909 u119 119) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1236,Z3923,Z1236,Z1236⟩,⟨(R u98 Z1730 98),(R Z4108 u103 103),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2525,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z950 84),Z2997,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3972 u79 79) u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z4149,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u84 Z2682 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1038,(R (R Z3225 u125 125) u128 128),Z1038,Z1038⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z4041 u112 112),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,Z1955⟩,⟨⟨Z522,Z2779,Z522,Z522⟩,⟨(R (R Z1179 u95 95) u119 119),Z3488,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1529,Z4074,Z1529,Z1529⟩,(R u109 Z2096 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u111 (R u109 Z2303 109) 111),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z777,(R (R (R Z2938 u59 59) u61 61) u185 185),Z777,Z777⟩,⟨Z1274,(R Z3931 u112 112),Z1274,Z1274⟩,⟨(R u98 Z1739 98),(R (R Z4115 u107 107) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z282,(R u34 (R u18 Z2560 18) 34),Z282,Z282⟩,⟨Z963,(R (R Z3017 u90 90) u114 114),Z963,Z963⟩,⟨Z1404,Z3987,Z1404,Z1404⟩,⟨Z1868,Z4158,Z1868,Z1868⟩⟩,⟨⟨Z388,(R (R (R Z2721 u55 55) u61 61) u181 181),Z388,Z388⟩,⟨(R (R Z1070 u81 81) u86 86),(R u64 (R u63 Z3266 63) 64),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1478,Z4050,Z1478,Z1478⟩,Z2015⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2793,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1185,Z3726,Z1185,Z1185⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z4082 u107 107),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R (R u109 Z2327 109) u125 125),(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,⟨(R (R Z825 u79 79) u112 112),Z2958,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3939,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1764,(R Z4133 u112 112),Z1764,Z1764⟩⟩,⟨⟨Z308,(R (R Z2642 u119 119) u123 123),Z308,Z308⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z3119 u123 123) u128 128),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u84 Z1428 84),Z4019,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z1901 u103 103),Z4163,(R Z1901 u103 103),(R Z1901 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z2733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1087 18),(R u64 (R u63 Z3270 63) 64),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4064,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2021⟩,⟨⟨Z598,Z2859,Z598,Z598⟩,⟨(R u84 Z1214 84),(R Z3897 u79 79),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4094,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u98 Z2160 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640415 ok1640415)
