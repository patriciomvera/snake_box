import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 1138823) (lf 12550824107) (lf 117658213859356) (lf 1138823)) (node (lf 30238650343447) (lf 1654982) (lf 1523813) (lf 30238650343447)) (node (lf 53328528777233) (lf 1089999767986790562) (lf 53328528777233) (lf 53328528777233)) (node (lf 15906218155) (lf 2039929) (lf 15906218155) (lf 15906218155))) (node (node (lf 110511187435657) (lf 1532079) (lf 15704768542) (lf 110511187435657)) (node (lf 101715094462601) (lf 5973385237) (lf 1916995) (lf 101715094462601)) (node (lf 123708011454609) (lf 1044962122311188646) (lf 123708011454609) (lf 123708011454609)) (node (lf 62126769446959) (lf 3195173) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 9731956875) (lf 1876181) (lf 1917091) (lf 9731956875)) (node (lf 120409073885339) (lf 53332287348761) (lf 16644784248) (lf 120409073885339)) (node (lf 1482925) (lf 130307900137643) (lf 1482925) (lf 1482925)) (node (lf 837768498751226002) (lf 85771570872336) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 792721505079361672) (lf 15638012041) (lf 1523766) (lf 792721505079361672)) (node (lf 10805829775) (lf 121510733455517) (lf 1982698) (lf 10805829775)) (node (lf 11879653543) (lf 62129386946608) (lf 11879653543) (lf 11879653543)) (node (lf 30239925518358) (lf 95667712540696) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 1335435) (lf 1548349) (lf 16241623068) (lf 1335435)) (node (lf 87421443301523) (lf 62128917192721) (lf 16107651184) (lf 87421443301523)) (node (lf 53330676293657) (lf 1876195) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 66528238829624) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 1581121) (lf 11678277678) (lf 13624270987)) (node (lf 828750302635278484) (lf 14832803989) (lf 15369683030) (lf 828750302635278484)) (node (lf 417827) (lf 108807456308923179341512744) (lf 417827) (lf 417827)) (node (lf 106114751766673) (lf 3162411) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11745239183) (lf 15503794375) (lf 11677384750) (lf 11745239183)) (node (lf 120409073868939) (lf 103972048106303450790821912) (lf 16242180192) (lf 120409073868939)) (node (lf 1368103) (lf 129207784521898) (lf 1368103) (lf 1368103)) (node (lf 12416622771) (lf 12483428368) (lf 12416622771) (lf 12416622771))) (node (node (lf 12013723795) (lf 129207314784459) (lf 15033172022) (lf 12013723795)) (node (lf 18144022470681) (lf 1843297) (lf 18144022470681) (lf 18144022470681)) (node (lf 15637815465) (lf 134706483716307) (lf 15637815465) (lf 15637815465)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 10134610055) (lf 103916399665309) (lf 10603642910) (lf 10134610055)) (node (lf 118207768879239) (lf 133604958691475) (lf 14631305280) (lf 118207768879239)) (node (lf 123705863954589) (lf 1892455) (lf 123705863954589) (lf 123705863954589)) (node (lf 26391433494542) (lf 136905574121656) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 7453250302387237781643) (lf 12953526449) (lf 1523875) (lf 7453250302387237781643)) (node (lf 1269787) (lf 48384350666774) (lf 16242098262) (lf 1269787)) (node (lf 1859747) (lf 136904835915977) (lf 1859747) (lf 1859747)) (node (lf 132503030800529) (lf 3293509) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11745353871) (lf 14430036103) (lf 14631157806) (lf 11745353871)) (node (lf 103914386137229) (lf 120960977617050) (lf 1917157) (lf 103914386137229)) (node (lf 56628540203047) (lf 130307900154029) (lf 56628540203047) (lf 56628540203047)) (node (lf 12416622741) (lf 123154966773776) (lf 12416622741) (lf 12416622741))) (node (node (lf 14161436819) (lf 129207314768011) (lf 1916982) (lf 14161436819)) (node (lf 18144022437905) (lf 1843420) (lf 18144022437905) (lf 18144022437905)) (node (lf 1342096881098178570) (lf 134156727894226) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 94300641405253634983526424) (lf 15704719384) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 13355901063) (lf 864795044787683500) (lf 14631026718) (lf 13355901063)) (node (lf 1253401) (lf 133605361344659) (lf 131954281152576) (lf 1253401)) (node (lf 123705863938193) (lf 128108608643271) (lf 123705863938193) (lf 123705863938193)) (node (lf 1450033) (lf 892989) (lf 1450033) (lf 1450033))) (node (node (lf 112711552966797) (lf 11953940565911115726914) (lf 14362632278) (lf 112711552966797)) (node (lf 102814874558611) (lf 14430126230) (lf 15436824678) (lf 102814874558611)) (node (lf 1482915) (lf 8855486620552901755048) (lf 1482915) (lf 1482915)) (node (lf 1378130076700524562) (lf 3285391) (lf 1378130076700524562) (lf 1378130076700524562))) (node (node (lf 6493974569610265067656) (lf 7047094345) (lf 15704899630) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 6510321693) (lf 131956831289446) (lf 8117288054694580748428)) (node (lf 1384489) (lf 1974385) (lf 1384489) (lf 1384489)) (node (lf 9002857885867424759956) (lf 16241524752) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 99516339658901) (lf 14832738507) (lf 12886425664) (lf 99516339658901)) (node (lf 53328528793617) (lf 1859683) (lf 53328528793617) (lf 53328528793617)) (node (lf 6862972516324592599178) (lf 2007157) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 136902151184537) (lf 95667980976156) (lf 136902151184537) (lf 136902151184537))))) (node (node (node (node (lf 1204359) (lf 12550824091) (lf 123155772080156) (lf 1204359)) (node (lf 47830836387863) (lf 1654926) (lf 1876154) (lf 47830836387863)) (node (lf 53330676293661) (lf 860261) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685025453) (lf 66527500640313) (lf 12685025453) (lf 12685025453))) (node (node (lf 2885804043) (lf 1532063) (lf 131951999451166) (lf 2885804043)) (node (lf 101715631349897) (lf 14832804051) (lf 14631485526) (lf 101715631349897)) (node (lf 7084274890716363292816) (lf 127008761233574) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 62125695688721) (lf 3260709) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 87420906365063) (lf 125358554317000) (lf 16107044899) (lf 87420906365063)) (node (lf 120407194820755) (lf 66526426882121) (lf 126458870415456) (lf 120407194820755)) (node (lf 1876141) (lf 129758144512202) (lf 1876141) (lf 1876141)) (node (lf 1482805) (lf 86871082516496) (lf 1482805) (lf 1482805))) (node (node (lf 1204243) (lf 127556839325832) (lf 12885426230) (lf 1204243)) (node (lf 10671579287) (lf 121510733389981) (lf 16644915320) (lf 10671579287)) (node (lf 12416524455) (lf 16175169768) (lf 12416524455) (lf 12416524455)) (node (lf 1515577) (lf 10200989720) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1335443) (lf 4362575925) (lf 10603487262) (lf 1335443)) (node (lf 118207768879251) (lf 1728595) (lf 1982650) (lf 118207768879251)) (node (lf 53330676293649) (lf 1908965) (lf 53330676293649) (lf 53330676293649)) (node (lf 1433647) (lf 66527433523256) (lf 1433647) (lf 1433647))) (node (node (lf 11476885643) (lf 35738154893344) (lf 442403) (lf 11476885643)) (node (lf 828746454143238280) (lf 1761367) (lf 126458199326806) (lf 828746454143238280)) (node (lf 1368227) (lf 108807751456828358694338600) (lf 1368227) (lf 1368227)) (node (lf 132504104607917) (lf 3277107) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 10671480971) (lf 13490512007) (lf 12483674158) (lf 10671480971)) (node (lf 3394471143134332141588) (lf 120410684874907) (lf 136354475212896) (lf 3394471143134332141588)) (node (lf 30239724216359) (lf 1941613) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058227) (lf 105562780467216) (lf 12685058227) (lf 12685058227))) (node (node (lf 14161207443) (lf 15772377291) (lf 827446) (lf 14161207443)) (node (lf 18144022470673) (lf 53332488683552) (lf 18144022470673) (lf 18144022470673)) (node (lf 12416524425) (lf 134706483716275) (lf 12416524425) (lf 12416524425)) (node (lf 66524816023607) (lf 14630977560) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 11208351879) (lf 103916399599773) (lf 12483543070) (lf 11208351879)) (node (lf 711652314142883974) (lf 133605361377491) (lf 123158187999296) (lf 711652314142883974)) (node (lf 123705863954585) (lf 57181517660230) (lf 123705863954585) (lf 123705863954585)) (node (lf 97318524510375) (lf 16712007864) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 86321394720907) (lf 12953526433) (lf 12885426211) (lf 86321394720907)) (node (lf 87421711769747) (lf 47834259308566) (lf 136353804124246) (lf 87421711769747)) (node (lf 10773348927599370633250) (lf 136904835915945) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132504104607889) (lf 3277145) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 6420178585566483398790) (lf 15503777927) (lf 123156980039726) (lf 6420178585566483398790)) (node (lf 121506572181645) (lf 120960977551514) (lf 16107044965) (lf 121506572181645)) (node (lf 127004935774343) (lf 132507057627309) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443187381) (lf 126453501706256) (lf 16443187381) (lf 16443187381))) (node (node (lf 7748434236364146507923) (lf 1053962173263995018) (lf 16107044918) (lf 7748434236364146507923)) (node (lf 35736342749209) (lf 15101296800) (lf 35736342749209) (lf 35736342749209)) (node (lf 102815948431499) (lf 134156727894194) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115288703129) (lf 16241590296) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 13356032135) (lf 1581243) (lf 123155906297886) (lf 13356032135)) (node (lf 84122774184073) (lf 981902380739747986) (lf 16241918016) (lf 84122774184073)) (node (lf 106113677861009) (lf 127008828350631) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416622125) (lf 3285391) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 1171471) (lf 1679561) (lf 1786019) (lf 1171471)) (node (lf 120407060603027) (lf 14430027926) (lf 1917146) (lf 120407060603027)) (node (lf 1417385) (lf 9150634525732254580904) (lf 1417385) (lf 1417385)) (node (lf 102816485367955) (lf 3187075) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 720655664502898824) (lf 7047159881) (lf 131953073193006) (lf 720655664502898824)) (node (lf 8117414157133615939732) (lf 123709890978005) (lf 16242229350) (lf 8117414157133615939732)) (node (lf 3288670247) (lf 62129454063665) (lf 3288670247) (lf 3288670247)) (node (lf 30790016974886) (lf 136349106503696) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 117108525703317) (lf 15906480331) (lf 14362820694) (lf 117108525703317)) (node (lf 53330676293663) (lf 133606435250403) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094009387) (lf 136905641320661) (lf 4094009387) (lf 4094009387)) (node (lf 136901614182553) (lf 10469425180) (lf 136901614182553) (lf 136901614182553))))) (node (node (node (node (lf 1335431) (lf 102816351084699) (lf 126454307012636) (lf 1335431)) (node (lf 47832447000599) (lf 1622158) (lf 15436562534) (lf 47832447000599)) (node (lf 35736342700049) (lf 893029) (lf 35736342700049) (lf 35736342700049)) (node (lf 15906250925) (lf 66528238960728) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403045515) (lf 1433759) (lf 16241639454) (lf 10403045515)) (node (lf 6789122479188201341064) (lf 16443416787) (lf 123159664394326) (lf 6789122479188201341064)) (node (lf 319523) (lf 1908841) (lf 319523) (lf 319523)) (node (lf 62126769446953) (lf 3309861) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9731956871) (lf 1630279) (lf 16107462768) (lf 9731956871)) (node (lf 120407194820747) (lf 66526426882073) (lf 15705309280) (lf 120407194820747)) (node (lf 1876149) (lf 129758144512170) (lf 1876149) (lf 1876149)) (node (lf 4094074931) (lf 95667175669776) (lf 4094074931) (lf 4094074931))) (node (node (lf 5570453523) (lf 14698520779) (lf 14362001462) (lf 5570453523)) (node (lf 720663361889681550) (lf 995415378645057692) (lf 16242311280) (lf 720663361889681550)) (node (lf 15637749927) (lf 16175169712) (lf 15637749927) (lf 15637749927)) (node (lf 35737953558581) (lf 12483493912) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 89070240874630) (lf 4362575917) (lf 10940039198) (lf 89070240874630)) (node (lf 87421443301511) (lf 133605092925651) (lf 16644522104) (lf 87421443301511)) (node (lf 88521357631641) (lf 1941733) (lf 88521357631641) (lf 88521357631641)) (node (lf 26391433527334) (lf 16712106216) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 13624369291) (lf 35738154827808) (lf 1335350) (lf 13624369291)) (node (lf 828750302635278472) (lf 48384350765126) (lf 15705227350) (lf 828750302635278472)) (node (lf 1400995) (lf 136905372803303) (lf 1400995) (lf 1400995)) (node (lf 132503030833297) (lf 3211577) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11745222795) (lf 127008023060679) (lf 105564793733166) (lf 11745222795)) (node (lf 3394471143134332141580) (lf 120960977617098) (lf 15436914790) (lf 3394471143134332141580)) (node (lf 56628003282983) (lf 132507057873101) (lf 56628003282983) (lf 56628003282983)) (node (lf 16443154611) (lf 117657408552976) (lf 16443154611) (lf 16443154611))) (node (node (lf 12013756563) (lf 14698504331) (lf 1876022) (lf 12013756563)) (node (lf 35736342749213) (lf 53332488618016) (lf 35736342749213) (lf 35736342749213)) (node (lf 15637881001) (lf 134706483585203) (lf 15637881001) (lf 15637881001)) (node (lf 66524279136281) (lf 123155503644696) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 13355835527) (lf 106115557138589) (lf 105563719991326) (lf 13355835527)) (node (lf 963853893275631750) (lf 120410953375891) (lf 126456722931776) (lf 963853893275631750)) (node (lf 88521223381137) (lf 57181517660198) (lf 88521223381137) (lf 88521223381137)) (node (lf 11879702699) (lf 958525) (lf 11879702699) (lf 11879702699))) (node (node (lf 95118293082253) (lf 12953460897) (lf 12886237248) (lf 95118293082253)) (node (lf 87421711769739) (lf 118211661586583) (lf 15034171488) (lf 87421711769739)) (node (lf 1384611) (lf 136905372803273) (lf 1384611) (lf 1384611)) (node (lf 7084346957107568115856) (lf 3318163) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 79724190736521) (lf 1035945575462789254) (lf 15369355310) (lf 79724190736521)) (node (lf 121508719730837) (lf 120410617757850) (lf 1982693) (lf 121508719730837)) (node (lf 127005338427527) (lf 1067481769849749676) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685058197) (lf 15704653840) (lf 12685058197) (lf 12685058197))) (node (node (lf 86321931657363) (lf 5436448781) (lf 1982518) (lf 86321931657363)) (node (lf 53328528793625) (lf 15101296800) (lf 53328528793625) (lf 53328528793625)) (node (lf 129205167038635) (lf 134156727763122) (lf 129205167038635) (lf 129205167038635)) (node (lf 136901614280857) (lf 136349643374616) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 84122371432583) (lf 1581231) (lf 10604027934) (lf 84122371432583)) (node (lf 101715094462613) (lf 1089990970819895442) (lf 136352327729216) (lf 101715094462613)) (node (lf 123705863905425) (lf 127558852821190) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737416622121) (lf 3350935) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 1745097) (lf 15033720928) (lf 25840603766799)) (node (lf 102814874558603) (lf 118211594469526) (lf 16107913328) (lf 102814874558603)) (node (lf 1482921) (lf 9150666052578913616040) (lf 1482921) (lf 1482921)) (node (lf 133603213615283) (lf 3219847) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 792721505079378060) (lf 15638012103) (lf 16241770542) (lf 792721505079378060)) (node (lf 8117414157133615939724) (lf 123709890977997) (lf 136354877866086) (lf 8117414157133615939724)) (node (lf 3825606697) (lf 62129655578672) (lf 3825606697) (lf 3825606697)) (node (lf 30790016974870) (lf 85772107743256) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 954862087519248530) (lf 15906611405) (lf 1786042) (lf 954862087519248530)) (node (lf 18143888220177) (lf 1053968771944571042) (lf 18143888220177) (lf 18143888220177)) (node (lf 4094042157) (lf 136905641320629) (lf 4094042157) (lf 4094042157)) (node (lf 864792845361676440) (lf 12483526684) (lf 864792845361676440) (lf 864792845361676440))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 15704752156) (lf 1204363)) (node (lf 47832447049751) (lf 13557612686) (lf 1917114) (lf 47832447049751)) (node (lf 53328528744465) (lf 958565) (lf 53328528744465) (lf 53328528744465)) (node (lf 15906218125) (lf 66528238960696) (lf 15906218125) (lf 15906218125))) (node (node (lf 11476787339) (lf 105565599940766) (lf 136350046027806) (lf 11476787339)) (node (lf 720660063086346376) (lf 16443482325) (lf 14362124374) (lf 720660063086346376)) (node (lf 352291) (lf 66528037642343) (lf 352291) (lf 352291)) (node (lf 62126769446929) (lf 3326245) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 10671497359) (lf 14430052551) (lf 1982627) (lf 10671497359)) (node (lf 120409073868947) (lf 66526963769369) (lf 131956428636256) (lf 120409073868947)) (node (lf 1026919682631073954) (lf 129758144315562) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7852171315) (lf 9664118800) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403111059) (lf 15772262603) (lf 1785910) (lf 10403111059)) (node (lf 1318945) (lf 1008927826794610844) (lf 16644980856) (lf 1318945)) (node (lf 12416589993) (lf 16175136944) (lf 12416589993) (lf 12416589993)) (node (lf 35737953558569) (lf 105563317338136) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 13355786375) (lf 4362575901) (lf 95668115193886) (lf 13355786375)) (node (lf 118208171548823) (lf 133605361361107) (lf 117660629778496) (lf 118208171548823)) (node (lf 88521357631633) (lf 2007269) (lf 88521357631633) (lf 88521357631633)) (node (lf 26391433527310) (lf 16712106168) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 13624500363) (lf 35737886392352) (lf 1523747) (lf 13624500363)) (node (lf 828750302635262088) (lf 48384350765078) (lf 131955757547606) (lf 828750302635262088)) (node (lf 1466531) (lf 132506789404873) (lf 1466531) (lf 1466531)) (node (lf 106114751733905) (lf 3260741) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 10671480967) (lf 15503909063) (lf 117659421818926) (lf 10671480967)) (node (lf 86322065875085) (lf 990912328639266970) (lf 1917029) (lf 86322065875085)) (node (lf 56628540153895) (lf 132507057873069) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685090997) (lf 14630912016) (lf 12685090997) (lf 12685090997))) (node (node (lf 14161240211) (lf 15772246155) (lf 15435874358) (lf 14161240211)) (node (lf 53328528793629) (lf 53332220182560) (lf 53328528793629) (lf 53328528793629)) (node (lf 1400875) (lf 133605898215603) (lf 1400875) (lf 1400875)) (node (lf 66524816023577) (lf 126454038577176) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208417415) (lf 106115557073053) (lf 117658348077086) (lf 11208417415)) (node (lf 963857191810515078) (lf 133605092909203) (lf 15705047104) (lf 963857191810515078)) (node (lf 123705863938201) (lf 56631426072614) (lf 123705863938201) (lf 123705863938201)) (node (lf 11745419407) (lf 893021) (lf 11745419407) (lf 11745419407))) (node (node (lf 112710479126669) (lf 869298094524989600) (lf 14362001443) (lf 112710479126669)) (node (lf 120407194837147) (lf 14430126278) (lf 1876186) (lf 120407194837147)) (node (lf 1417379) (lf 136905372803241) (lf 1417379) (lf 1417379)) (node (lf 1466419) (lf 3342697) (lf 1466419) (lf 1466419))) (node (node (lf 97316511015049) (lf 5973352521) (lf 126455514972206) (lf 97316511015049)) (node (lf 6936696433977169445004) (lf 1810525) (lf 15705358438) (lf 6936696433977169445004)) (node (lf 783718705347707014) (lf 1080994217999302828) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16443220149) (lf 131951059927056) (lf 16443220149) (lf 16443220149))) (node (node (lf 99516071190675) (lf 7315628109) (lf 16643981366) (lf 99516071190675)) (node (lf 35736342749201) (lf 1843360) (lf 35736342749201) (lf 35736342749201)) (node (lf 129205167022219) (lf 133605831098546) (lf 129205167022219) (lf 129205167022219)) (node (lf 106115288604825) (lf 86871887822876) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 92919001391241) (lf 1581215) (lf 126454441230366) (lf 92919001391241)) (node (lf 101715631349911) (lf 6241853525) (lf 14362001475) (lf 101715631349911)) (node (lf 123708011454617) (lf 127558852821158) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737416622097) (lf 3178789) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 87420906365067) (lf 1745101) (lf 1916963) (lf 87420906365067)) (node (lf 120407060603019) (lf 66526963769431) (lf 1982682) (lf 120407060603019)) (node (lf 1876137) (lf 130307900334283) (lf 1876137) (lf 1876137)) (node (lf 133603213598867) (lf 83572547584016) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 792721505079378056) (lf 13490512009) (lf 136351119769646) (lf 792721505079378056)) (node (lf 1302559) (lf 123709890977949) (lf 16108044400) (lf 1302559)) (node (lf 7046897705) (lf 62129655382064) (lf 7046897705) (lf 7046897705)) (node (lf 30790016876566) (lf 86871619387416) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 1237015) (lf 14832738445) (lf 15033909344) (lf 1237015)) (node (lf 35736342732825) (lf 1089997568963535010) (lf 35736342732825) (lf 35736342732825)) (node (lf 11879686315) (lf 1117027413064843444) (lf 11879686315) (lf 11879686315)) (node (lf 1116998273120764072) (lf 105563585773596) (lf 1116998273120764072) (lf 1116998273120764072))))))
set_option maxRecDepth 65536 in
private def p2574519 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1132274c293056d 0xf2a0d3c1a3034e 0x69e0d383c50342 0x8ba275c03d031d) (w 0x9c02944ed833e 0x13c617d831c89df 0x76a279c3270709 0x9ac16644f583d6)) (q (w 0x13e60b2833c89ef 0x8ba27dc0110509 0x3dc1e844fd8342 0xe0c1b044ff81f6) (w 0x321c1c22f05de 0x632280c12f037e 0x7240e045038342 0x87c10e840e8a0b))) (q (q (w 0x142621c800c8a0f 0x11f405d80bf0019 0x10ec006450b8862 0x30405c80bd0877) (w 0x10d4006450b8a16 0x10f621e800c886b 0xa02218c4310019 0x10b4006450d849e)) (q (w 0x11940f584b2885b 0xafc23b450f891e 0xe82288c46908ca 0xe8609983ad077a) (w 0xe8c0dc839b0755 0x12a421c81468373 0x4cc1ce83a68737 0xe8e13682d2873b)))) (q (q (q (w 0xe9e184830f06e5 0x321d5c04b0869 0xcb425543ad80da 0x35403e43bd895e) (w 0x14a06ac1d50552 0x75614282810052 0x101a154c26d0599 0xe840f84439841e)) (q (w 0xe86214800c83e3 0x144e22782bf08bd 0xa12197c32f04c5 0x83c115451584a6) (w 0x14660b381b48a2f 0x146e23381510971 0x125a1aac30d06a9 0xa1228ec4e303d6))) (q (q (w 0xa8c173451f8032 0x148e0db81dc8a43 0xfd60f481eb07e9 0x149622481eb0899) (w 0x32293c15103bd 0xbfa294c01100ce 0xa1a17fc1310612 0xa5416a452b84d6)) (q (w 0x5440c8452d818e 0x234044800c8a5f 0x13c02883a08a63 0x14ce13582d480a3) (w 0x68422d819f07ad 0x38417b43d78316 0x7b60f6849c81c3 0xbc229ac2470575))))) (q (q (q (q (w 0xb5229bc2430546 0x9414145398526 0x14f616e82428a77 0xeaa29fc2470501) (w 0x5a419d43ab809e 0xaf22a0c36306ca 0x9e416842bd84a2 0xb6e16d853c8a87)) (q (w 0xce229ec32706b9 0x15161c6838f02da 0xfba09ac1350019 0xc2417e43ef82a2) (w 0x151e14482ee85fb 0xdc22a4c2930571 0xa3c168854b854e 0x153e13582808a9b))) (q (q (w 0xe3a2a8c2c105d5 0xf1a2a9c38d02da 0x6e40994555807a 0xb520e3c1c70373) (w 0xc6c17f45438a86 0x155e19683668637 0xe2c0cc832506cd 0xf722acc1ef045e)) (q (w 0x14ea2adc3bf01d6 0xafc156402d805a 0x157616c82ea8a77 0x116a2afc01b063d) (w 0xc9c18944f389e6 0x14141c7431388b6 0x158e17884528ac3 0x1132189c31308ad)))) (q (q (q (w 0x5dc28045658a0e 0x34064844a8acf 0xa9c1ba842900da 0x15a622882d5059a) (w 0xae4034826f0019 0x9c41d682d08ad7 0xdc41bb82a708a2 0xeb62b4833f0852)) (q (w 0xae22b4c4f308ad 0xa022b6c2b70032 0xa1a2b7c283002a 0xa1e15e82510022) (w 0x1144135856f0759 0x8161028178875b 0x103a2b8c4550a89 0x9522b9c3c5008e))) (q (q (w 0x5e22bac2810ade 0xbc22b3c0270ace 0xac102457784fa 0x9ec1668450840b) (w 0x11541d6824304fa 0x9ec1498574875b 0xeb4228828f0486 0x115429b457988aa)) (q (w 0x3bc06c83f88af7 0x144c175457d81ce 0xc7c0b183928aff 0xd440a341638666) (w 0x1606152837d0486 0xd441a4820505a5 0xa3c121827b04fa 0x54c006420585f6)))))) (q (q (q (q (q (w 0xb4c199802b063e 0x9ec13e85810692 0xa64102824306e6 0x11542148451051e) (w 0x54e2bc82fb075a 0xc8a1a8c2530645 0x157a27cc31d09f2 0xac09e800d067a)) (q (w 0xdcc1a482d306fe 0x90c102827b04fa 0x13e4228828f0532 0xeb422a842902a6) (w 0xe320a9c57905f6 0x159c1414205865a 0xbec006826f0692 0xc8c00982848abf))) (q (q (w 0xbec2af856784a6 0xa941b9834f0852 0x54c1a682430522 0x15e417d83ad08aa) (w 0x3e4085856482a7 0xb429482b8875b 0x150c13484290506 0x14a622a824308a2)) (q (w 0x90c2afc2670ae9 0x14a6294857988aa 0xdfa1d8c3b10471 0x16061b88377039a) (w 0x159607a81090ac9 0x15ce07d810b0ae5 0x341a381770ac1 0xae42b680690ad6)))) (q (q (q (w 0xdec2b841778852 0x11340d983c48ac3 0x29a2b8c0fb01f2 0x14c403d8255001e) (w 0x15cc1f083f9050a 0x141c22681090206 0x10a40738571081e 0x14c6117844c801f)) (q (w 0x3c1c781e30462 0xd942ba819904de 0x3e0a9856106f6 0x114a2b0c3ad05d9) (w 0x39c298400f801e 0xd9417b81990462 0x21c0ee453183c6 0x1514298838e8b07))) (q (q (w 0x54c22a8177001e 0x3e294837b06ea 0xd0a0bbc0c905a9 0x13ca298c56d0ad6) (w 0x8040bc817f06ca 0x10a41a1834504de 0x14c4289845708be 0x3c0a9842906d6)) (q (w 0x1504189445786f2 0x117c22a82b7048a 0x144c2a085688627 0x117c0a984550626) (w 0xddc17c8379001e 0x14a4153856308ae 0xc4e0138282801f 0x1b40bc81410381))))) (q (q (q (q (w 0xd1c16a82010056 0x54c214845104d6 0x1122007c00f06ea 0x9e41784429810e) (w 0x13ce12782b688af 0xd0c294c26b08a1 0x3e007815305f6 0x8ba298c32d06c5)) (q (w 0x15ec007456383d2 0xbf609882fc8ad3 0xc020abc12b02ad 0x4b40bc43018262) (w 0x70609781c082f3 0xce21bfc30f06fd 0xc2c19e43398616 0xd5e1868356867b))) (q (q (w 0x141219dc30b0675 0x12c0284505825e 0xca6181832880a3 0xcaa0b8c12702e1) (w 0x924197432b8606 0x71e18381c6865f 0x4ca183c39f0265 0xebc11c4133874a)) (q (w 0xe7e1dd83a88473 0xec211cc3b90471 0x4ac00643a5876a 0x4e609c800c8257) (w 0x32098c1310019 0x4bc006412d825a 0x4de09b800c825f 0x321d4c40d0019)))) (q (q (q (w 0x111400643af888e 0x36220800c8763 0x51a002c005028d 0x2c0a340098012) (w 0x51e18483008017 0x15e2094c129038d 0xe820e3c569047e 0x15bc180c283004e)) (q (w 0x3c14b8267068e 0x71e0e381530ad2 0x115400784570a6d 0x71c0a982fb0686) (w 0x4ec19d8366838f 0x4ba09dc355030a 0xd9219dc009000a 0x1c41b943b584fa))) (q (q (w 0xb7417843b98536 0x103613285748777 0xdda220c2a30a95 0x9ca222c373054a) (w 0x9ce14282810052 0xd8c1b3818506a9 0x71e0e38458888f 0x81222bc20d0739)) (q (w 0x83c116453786f6 0x2c00283a08a97 0x10a428345698012 0x141e0e3845c8853) (w 0xd242b5c18106ad 0xe822bdc3430af3 0xa2c15645858052 0x161e0f1822e855b))))))) (q (q (q (q (q (q (w 0xb2c016856f0741 0x15ee135857a8597 0xa722b4c4550ad1 0x93415d82b700d6) (w 0x162612e8362853b 0xd0a2c5c1b306cd 0xa3c007458d85f6 0xeda2c7c4550486)) (q (w 0x162c292439d873a 0xf141c28389064a 0x149605f8538870b 0x1646064827105a5) (w 0x164e191825d063d 0x1ca2cac1e30455 0x8f414e459780ea 0xb8c1708242853b))) (q (q (w 0xd2413e856a8b33 0x6c0ab456b8686 0x58c00dc31f063a 0x166e1a6834282c7) (w 0xc722cec3350485 0x59c2b4459f8662 0x168e19681628b43 0x58a283c23d0a0d)) (q (w 0xa641bb416385f6 0x169e08482ea8b4b 0xd8c1b3834f0b41 0xee61dc83708b43) (w 0x5e22d4c24f0639 0x13ec15d45ab8302 0xa9412144fb84a2 0x11402083a0854b)))) (q (q (q (w 0x16be2cc82d28b5b 0x9bc2d8c3130691 0x16d612482808b67 0xb2a2cdc2670b35) (w 0x9ac27b82d300de 0xa1400981568597 0x16a4127832302ca 0x16de123800e89ef)) (q (w 0xe8400782910485 0x16e622a82530492 0xa0a2ddc2990b59 0x16b41d085bd84de) (w 0x17061bd83708b7f 0x16fa2dbc5b7056d 0x16fe2d682850496 0xa0a2e1c089014d))) (q (q (w 0xb522e2c26b0b5a 0x15822e3c299018e 0x171c2e283c50512 0x116c225845104d6) (w 0x116e22c845308ba 0xd8a2b0c2670505 0x99c14045c584f6 0x90c19a84468b93)) (q (w 0xd1c27d83008b97 0xc062db829702a6 0x58a2e6c2970571 0x8ec2af4163865a) (w 0xe4c1be85a08abf 0x9bc18045a1871a 0x13ec2d083a1066a 0x117c22c85b7052e))))) (q (q (q (q (w 0xcd42c784508b9f 0x11640b1855f0b42 0x116c22e845f0b9e 0x117e0b3836682c7) (w 0x163e1d080130645 0x1154121828d001d 0xa02180c30104ce 0x91c27d82850b0a)) (q (w 0x11642db82970602 0x4ee13d813a8603 0x16e4148858f0509 0xbec2cd85b30486) (w 0x11542a0800f08aa 0x702007c38102a6 0x61c2be41538396 0x9cc1aa85990176))) (q (q (w 0xd941fc827b00ea 0x113420781b301de 0xa042b985ad008e 0xac205dc455050a) (w 0xe120d9c2450852 0x171422341cb875a 0x72c1bc83710632 0x6cc22685730506)) (q (w 0xf8405d8245055a 0xbac1d68565078a 0x3c1c08513089e 0x15d409d85408177) (w 0x3c1c084550176 0xc041c0857e801f 0x4ee29482808177 0x15a420780770b85)))) (q (q (q (w 0xd9c1a785710362 0x16fc09d825d0b12 0x15941f0802101ce 0x9ca03bc3ad078a) (w 0x9742c082850b76 0xcbc03b844705fa 0x15941e283e10042 0x8f411d8455075a)) (q (w 0x114c180800f0176 0x58c1c0845b08ba 0x1de1228284801f 0x116400782d70595) (w 0x1ac279400f88a2 0xe4a05dc24f0576 0x58e199813b83f6 0xa120d9c2490b3d))) (q (q (w 0x46417b41cb8496 0xa46178800e84e7 0xab612384fb03a9 0x3c14882df08a1) (w 0x141c17282f08523 0x11740e3823b0522 0xa2c1594291801e 0xb4227808705aa)) (q (w 0xe841228247081e 0xa04141844900a2 0x112c13585c70ade 0x11740e3829108b2) (w 0x91c15b400f801e 0x8cc1c940518526 0x8ce17c8314838f 0x5e00b806b0255)))))) (q (q (q (q (q (w 0x10b2148c2510575 0xdd423a40b38166 0x7be0f784768597 0x2ca172c2fb0691) (w 0xde416540b3816a 0xc060d0822c8597 0x11b400580090859 0xcbe07c8546862b)) (q (w 0xb3218ac0050629 0xd92166c2d300de 0x11b418a4333869a 0x85e10b8215062b) (w 0xd5602280410859 0xe162c682fb0af1 0xe8621685010b49 0xeb60de837d06e5))) (q (q (w 0xf16033802d0859 0xf860f981f70629 0xae21fcc2490485 0x4041fb440f80ce) (w 0x94402282848203 0xadc00b82ba84a3 0x112614983768853 0xa4c1b881cd06ed)) (q (w 0x7340e08376839b 0x5940ab444b8526 0xaea0abc31d0646 0x1d4054431d849e) (w 0xd242d58342889b 0x114e127832288a3 0xa0a22ac245062d 0x934121445984da)))) (q (q (q (w 0xc5e17c8316849b 0xc1a22dc1a30791 0x6842b14307873e 0xc2c2d484cc873f) (w 0x97415d45078612 0x4c00a83228577 0x400380948027 0x144e196831e812b)) (q (w 0x952294c19f0459 0xcd41b1454184ba 0xd1413d83488a8f 0x1596107830084f7) (w 0x124c20a80f90795 0x15c61a783448ad3 0xc8c0a481db08cd 0x6dc137812f04a6))) (q (q (w 0x78c2a28243051e 0x5d41a4827b0ae2 0xe3c0e4833b0a0a 0x1c41c6830b0aa6) (w 0xee20edc37306e2 0x18415643b98af6 0x86c15d81fd013e 0xee413082230442)) (q (w 0x61c0c281db047a 0x5d42b8827b068a 0xe3c0e4833b0a0a 0x1c41c6830b0aa6) (w 0x10c2038c37306e2 0x2c2418009000a 0x61e17d8322813f 0xa6a0e4c2fb063d))))) (q (q (q (q (w 0x15b404941db8546 0x110417842618572 0xaee01080a6855b 0xa0a090c12105ed) (w 0xb141f242f184d6 0xb042644323891a 0x42c20d43b987e6 0x118227fc4ff0786)) (q (w 0x6bc18a45538436 0xb7c17a41a98352 0x15ce03c80ae835f 0x38c06b457583ea) (w 0x1e42b980a7039e 0x224046842c81c7 0x13fe27f85688af3 0x38a19dc00b0675))) (q (q (w 0x8ec20640e3821a 0x27e241809e821b 0x1036222837f06e5 0xcf618f85930679) (w 0xd5a195c39d0655 0x4c21abc34504f6 0xc2400280090016 0x4ae005812a873b)) (q (w 0x15b21b8c29306e1 0x9c40bb45698526 0x15f60d183c28af7 0x15fe015802f0a71) (w 0x4b22c0c20f0a51 0x6422c2c00b000a 0x2041f44589807a 0x20c232458f810e)))) (q (q (q (w 0xf42041c58f07c6 0x14ba2c7c0f101ea 0xf242428413007a 0x11dc0a884dc8b3f) (w 0x168612e84e889bb 0xdd4034826d025d 0x168412182a70ad2 0xb442a185490a72)) (q (w 0x21c0ef45a18526 0x78604381e08b4b 0x16ae0f480f30455 0xe32089c11305ed) (w 0x1262187c30f0616 0x105a0d3c3d7034e 0xe541c343d7807a 0x115e10584568933))) (q (q (w 0x6340c8802302e1 0x5560aa83508047 0x35a05cc0b90a11 0x11428a41718066) (w 0xd4613582cc831b 0x15ba00bc26d002d 0x10422c451584d6 0x16de07382f68b5b)) (q (w 0xd1a2dcc25d0a9d 0x1292134c34d04d2 0x16ee07380fb05ee 0xa6e1bb84450535) (w 0x105a2dfc33506cd 0x16c422845c38106 0x6141a345c584d6 0xd4c2ce45cf82fe)))))))) (q (q (q (q (q (q (q (w 0xe6a1a9c36506ce 0xe4a0d8c1b1035a 0x84c18a45958b2a 0x67c275459d8422) (w 0x174601b824289d7 0x7be1fa81ef07c5 0x7b61fa81ed07cd 0xaac041808507bd)) (q (w 0xfd60ba8570810b 0x13f22c2c0090b09 0x7ac1e345d383d6 0x19409445d587b6) (w 0x4a607d822e80cb 0xe3a05cc0bd0171 0xe6a05ec1f506fa 0x3bc1ff42118422))) (q (q (w 0x5fe0bf85848baf 0x176607780f90781 0xa6a2bec57d0845 0x4041e145db8676) (w 0x116c24441018bb2 0x3ae075840288b7 0x176607d80f507cd 0x177607d810907bd)) (q (w 0x176e005839d0bb5 0x2c00480050875 0x41c1ef400b896e 0x3d41df410781f2) (w 0x1432083c1070786 0x13e4279829d002e 0xcf4188824f0a0e 0x24002812a802f)))) (q (q (q (w 0x4ae0968348800b 0xa761f282c108f5 0x16820d3c18b034d 0xc0c195433d8616) (w 0x12de08a82f68657 0x13b227cc0f70a51 0x50c1a9450781ee 0x6060c0858486a7)) (q (w 0xf7a1e0c0f10781 0x3a41e045298ab6 0xafc23f43c18a52 0xb341d7455b88f6) (w 0xf44075841a8b43 0x59400b40eb8202 0x5e2d48453063a 0x14a41fb80fd0785))) (q (q (w 0x156c24640fd8782 0xf06033812c8203 0x10521abc12d06ad 0xb32294c5d90bba) (w 0x16ba2d4c26b0ad6 0x4540b840bf817e 0x16f602085bc82e3 0x35a2ebc5d70829)) (q (w 0x3ec1fb45df822a 0xea22ebc5d70206 0x11e22f0c43501f6 0x8402d45e381f6) (w 0xbe01783128bcb 0x4c409c812f0819 0x2ae12f80aa8627 0x179e036806f06ed))))) (q (q (q (q (w 0x15122f1c5e30825 0xa3415c454586f6 0xc2c18683628bd3 0x9b401682d28bd7) (w 0x10a409884528bdb 0x13ec05dc24f0176 0x170a214c50d04de 0x5ac0fe4085810a)) (q (w 0xe4c1c681d30146 0x92419881c704c6 0x13ec04940a385ee 0x4de09b83568127) (w 0x4da0b5c22308f5 0x93427441378262 0x9360f484ec838f 0x1f21abc5eb0b95))) (q (q (w 0x1f605380ad03a2 0x106a0f6c1ed08c5 0x41e08383ed0b1e 0x114e26280fb092d) (w 0xffc1f380e90829 0xf7607983dc81d3 0xed21ffc37d0409 0x14ba274c2790b9e)) (q (w 0x3b41ee458f8346 0x170e08e82f687bb 0x124c20180ed0835 0x3fc1fb40ed8bae) (w 0x3a607483dd07be 0x3fe1e98151078d 0xf76104816f040d 0xfde23480fb0821)))) (q (q (q (w 0x20e04180850821 0x2161a785cf06c9 0x13221ebc3d70799 0x894007440385ee) (w 0x172e110800e844b 0x10220e9c1d303f9 0x10414241fd8a2e 0xe3c19a82a48b9f)) (q (w 0x6142ab42a58726 0x57c19545d78a62 0xcae111848a82bf 0x17be07d85eb884a) (w 0x122a2f8c041075d 0x17bc24d85f38436 0x17bc2db84c88bdf 0xcc05a80d88bdf))) (q (q (w 0x156616285588beb 0x8bc115815b08ad 0x7ec0fa858488af 0x90c298855e8b0b) (w 0xcdc22f45f78a8e 0x7bc0f6445f8726 0x4ee19b813a83db 0x16920f7c0f30ac5)) (q (w 0x88c20b45f983d6 0x11ea2ddc5bb08f6 0x16ec24785fb8436 0x17f616b82ea8b77) (w 0x17c0678011014d 0x16a2ffc01d00c2 0x161c05646018022 0x742dd80cf0c02)))))) (q (q (q (q (q (w 0x161c05746018172 0x2e400e85bb0c02 0x17fa2c3c48f08f6 0x11ec05c85870332) (w 0x8422c3c47b0436 0x4542c342118426 0x7140be81b88427 0x8bc04b80630456)) (q (w 0x78c03f801103ba 0x10dc25380af014e 0x123c0ac84650b76 0x1820acc47b0436) (w 0x4d4056803302ce 0x7c0ac8075012e 0x98c2e841c5822a 0x2b40b3816d00c2))) (q (q (w 0x1ec0e28011002a 0x7c08a84a902b2 0x8bc1ad82ee82b3 0x59c02f416d8716) (w 0x56400f8115015e 0x90c00c8262838b 0xcc01b80ad026a 0x17c02d816702d2)) (q (w 0x5640e2807b00ea 0x5ac00f81150952 0xde110847a8033 0xc413c85e50485) (w 0x1ec03a850902e6 0x12a401a80d701ba 0x161c23d80190422 0x66402f4031822a)))) (q (q (q (w 0x15d42878159845e 0xe6c10d848f0b76 0xc423d8019022a 0x764050807282e7) (w 0x8412182a70546 0xcc28481bb02e6 0x1e406d80d704fe 0x84425480310736)) (q (w 0x4542c3847b0032 0x7cc0ac848e8063 0xd41cd85bb03c6 0x161c06b8031003a) (w 0x11ec00c8211022a 0x35c01a839b0ae6 0x161c23d80190422 0x1ce018801d022a))) (q (q (w 0x1e41cd803500b5 0x7408a801900e6 0x56c0dc40318062 0x8ac0ee81df02fa) (w 0x15d4247850f045e 0x1541cd821b0386 0x18c03a80d7006a 0x1fc00880b9012e)) (q (w 0x11942dd8437094e 0x64108816b022a 0x29a039c03108f6 0x84408a80d700aa) (w 0x1cc018847b0032 0x11402085088033 0xc4109801900ea 0xfa2018c3e90033))))) (q (q (q (q (w 0xa241764073873e 0xe340e983928143 0x36e0d081ee8173 0xfa2039c5bb00e5) (w 0x7a401841598ac6 0x1cc23240318802 0x1ce22785fb091e 0x1cc00c85650801)) (q (w 0x113c2fd848f0b76 0xa1413283f88033 0x16ec0ac40738506 0x152c200415988ca) (w 0x28425284a305be 0x68400c83cd05ae 0x17ec22785bb091e 0x5ce2dd856482b7))) (q (q (w 0x10040bec11705e9 0x123c0d0815902e6 0x56e0ad85fb089e 0x8e41d983830591) (w 0xd8414f827704b6 0xcbc14480a106be 0x56404c815b094a 0x123c0d08019079a)) (q (w 0x129c0b584170bf6 0x88422785bb093e 0x45c17b401988f6 0x5660f5822a822f) (w 0x8b4117820f0061 0xb42018c4650b76 0x8aa0adc36d0406 0x12cc19285bb0932)))) (q (q (q (w 0x5ae2fd850f091e 0xe6a0b9c23300e1 0x5cc1be837b06a6 0x12bc19b83250962) (w 0x5ac1de846502a2 0x11ec2e584ad0032 0x6ee11983ac82e7 0x12b20e1c1510465)) (q (w 0xe6c0bf81c30ae2 0x88422781510376 0x12c42548465077a 0x5cc0b4832508f6) (w 0x5a60b58019095e 0x12c425582fb0035 0x5ae256803702d2 0x4f40a080310369))) (q (q (w 0x17ec24780370332 0x88c1eb81908063 0x12bc0d8819902a2 0xbec0b0831e82e7) (w 0x5a425884ab02d6 0xc40b9416b895a 0x11940b5847b0032 0x12ba018c037089e)) (q (w 0xc40b4801906ce 0x12340f584788033 0xde29984868063 0x1764249416988fa) (w 0x5ce01e858e82d7 0x17da08fc11f05ed 0xafc175417f869a 0x6d604382b28363))))))) (q (q (q (q (q (q (w 0x17b400a82cd0269 0x6ee2a782f104d6 0xaea0e1c26b0b61 0x6841af41c5822a) (w 0x46e08d806083a7 0x766169852105a9 0xfb420d80f302d5 0x83c27c416b8a52)) (q (w 0x80e24a840507a6 0xeba0afc25902bd 0xf52108c0c70192 0x86c24b421389f2) (w 0x60618681808473 0x121a12cc5cf03a9 0x43c2fa425b8436 0x9de11e854484c7))) (q (q (w 0x115a12cc00104b1 0x90413b427f824a 0x10842db84528483 0x9de12d84870446) (w 0x16ac1f885c30425 0x9d41d2421388e2 0xbac17682a104ae 0x79409980cb019a)) (q (w 0x8b40cd819d0456 0x3c10984c505b2 0x1284267843f0442 0x11c40608407041e) (w 0x121c13b84970162 0x1941c440b18976 0x86c0584065855e 0x10400640cb890e)))) (q (q (q (w 0x33625d8073031a 0x434006824b0485 0xec066802f050a 0xa64268816f031e) (w 0x3625d84e1051e 0x3410382090459 0x32c155848704ee 0x134401d8072801b)) (q (w 0x8b41ee818e80e7 0xa9c03982fc819b 0x341ba837705a2 0x121c06580cd09c2) (w 0xca2006c4bb04ee 0x1941db83870586 0x16942c1827f072a 0x155c27181eb0456))) (q (q (w 0x133c23880870622 0xa92039c4df092e 0x78c0f584e3021a 0x135c1bb81510b4a) (w 0x9dc270807305fa 0x134423882ab0976 0x137c0cd819d0332 0x86c24b800d0342)) (q (w 0x13ac11c400d890e 0x1ce00683d5090e 0x82410d84f9092d 0xf54039816f040e) (w 0x172c0658487001a 0xa9c0e3400d890e 0x96c058854305a2 0xdd422482fd074e))))) (q (q (q (q (w 0x3400c84bb0526 0x88c210400d89c2 0x6d2006c487001a 0x20423340738516) (w 0x6fc1bb40b187d6 0xc423040cb852e 0x336297841e8063 0xd22099c20f07f9)) (q (w 0x2fa0b7c3430302 0x6142a340bf84da 0xd9c1c98167013e 0xdf41c64167866a) (w 0x59e245833502ce 0xdec173827d06c5 0xc3c1c682db0b32 0x27a0c0c47d0916))) (q (q (w 0xdec1be824309d2 0xcdc18584870916 0x15441f341858302 0x11ec07280e7045e) (w 0x15fc04a802b004e 0x6540bc8585044e 0x13a413481990462 0xb6c23f82d7076a)) (q (w 0x122c24381810616 0xae0f1816708fa 0xdd4282806d0a65 0xe3c0158243051e) (w 0x61423e81810616 0xae0b3848b090e 0x11f204ac55108f5 0x14920b3c4870b72)))) (q (q (q (w 0x59c1c9417984e2 0x1b409e81c082cf 0xa9c1c883750672 0xbec12181d9051e) (w 0x9ac2b583090b32 0x14e41e082b8827b 0xd1c2b7802f0526 0xbec09e827d0abe)) (q (w 0xac245826b0ad6 0xbe0b3848708fa 0xf9209ec21f0825 0xa6409b418183f2) (w 0x11f40258169009e 0x30c09b4169890e 0x122c025804f02d2 0x11f2027c48708fa))) (q (q (w 0xac027848705e2 0x3d40c08478809f 0x14404a416981f6 0x11f424581f907ca) (w 0x25623f841302d2 0xbc400780490791 0x25423c84fd0142 0x121c23e82d70b32)) (q (w 0x78c241802b0912 0xbc027841302d2 0xa4c207404988fe 0xa7429c8431012b) (w 0x7e413580450082 0x157417884790792 0xb5c24585170142 0xac244848708fa)))))) (q (q (q (q (q (w 0x13c209816903c6 0x1241fe847f005e 0x116c051859e805f 0x8740908461001e) (w 0xff4015851708f2 0xb6c0b381e305be 0xae241847d005e 0x121c01580e105e1)) (q (w 0xbc2db847d005e 0x4fc0a1809e8057 0xdf4038402f828a 0x11f413584868093) (w 0x121c2a7847c809f 0x4dc00a82828147 0xb4c243802d0146 0x13c015847d059a))) (q (q (w 0x6ec09c809e8147 0xb405180850ade 0xac02782cd05a6 0x5ba015c48708fa) (w 0x14f423b40498092 0x2b40e880a6809f 0x160c0db800c813f 0x118c07b83c68147)) (q (w 0xa1401480ba81c3 0x3205dc4fb0a1a 0x5fa090c4e1037a 0x16fc121413f847e) (w 0x51617d85e68287 0xeac14c80c30a65 0x124400a854e82cf 0x9140da8462802b)))) (q (q (q (w 0xa2c0b384150a9e 0x14ca014c02905aa 0x5401484350532 0x10d406384788053) (w 0xa600a8029004a 0xa424782930a65 0x9404a843482cf 0xa4247801502ce)) (q (w 0x39c2b28404802b 0x1652014c2df05ee 0x136417b833501ce 0xb6c202820f0052) (w 0x1042014c4cd05be 0x234072409581c2 0x4341ab408d8086 0x59e008851e81c3))) (q (q (w 0xe40c4827d01b9 0x1ac03385328073 0x5a612281b481bb 0x5fe05a803f01c9) (w 0x16002839d0a25 0x117a05dc24f0175 0x43c0bf4181866e 0x5fe19f8320821f)) (q (w 0x12fa0c2c2210915 0x14aa0c4c4e10a66 0x22c04881470be2 0x12c400b824f063a) (w 0xb3200bc4e7057e 0x9ac28a83af0bfa 0x14542d0414789c2 0x16b40a3418f84d6))))) (q (q (q (q (w 0xb1c2f9849b0212 0x169c24d414787e6 0x149c26d41958be6 0x10940f4832d0102) (w 0x60419584750172 0xfcc2f9849b08ba 0xbfc2d483ae8173 0x2e421485bd0a2a)) (q (w 0x13840ca83b90962 0x51c27383f305d2 0x122c2c8818e8173 0x12fc05c82d709c2) (w 0x126c084824c8173 0xf6423a845d0be6 0xa0205cc3f30172 0x11d20a3c24902fe))) (q (q (w 0x13b424d817f83d2 0xfcc1ec810508ba 0x7f20cac5f30936 0x2e420141198232) (w 0x2e426485ef0232 0x5fc0ca85f30936 0x2e62f9849b07e6 0x126c08b85810811)) (q (w 0xbdc08e83d90be6 0x46622e85ef0172 0xa2c08ec1b50961 0xebc1228189052a) (w 0x14542a785bd0422 0x5fe23a84bf09c2 0xbfc0f5801702d9 0x2e401585c509ce)))) (q (q (q (w 0x126c08c85ef0992 0x12fc27083590be6 0x2ba00bc17f08ea 0x166406c40d381a6) (w 0x1d405381c500aa 0x22c18e40d9822a 0xb5c0c784be822b 0x46426485ef0362)) (q (w 0x6341d781150962 0x45627080b90b7a 0x166c10880d903b1 0x37408a82ff08a2) (w 0xbc41358515075e 0x2e408c84d50b7a 0x5c27284e1097e 0x14541088188802f))) (q (q (w 0x139c01584bf09c2 0xa5408e4017802e 0x14542a783af048a 0x138423a84bf0b7a) (w 0x74a00bc0170516 0x2e614480a1072e 0xc6c0a385af03b1 0xd1c01682ff0632)) (q (w 0x13bc02982690692 0xbc413585150a9e 0x117426a80b909ca 0x17cc24d85ef0992) (w 0x5c1ec80df0232 0x6142f584bf09c2 0x14e03b82b0802f 0x5a03bc22307c9))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2ee40b9830e 0xb840e3407787da 0x112400b40d985c6 0xf6c07c84ca81bb) (w 0x5740c84115884e 0x6208cc14b0b4a 0xddc00b411d83c2 0x52e10f8410828f)) (q (w 0x3b20aec5cd002d 0xffc00240ed8b6e 0x3cc1df40058bae 0x3dc1ef40f38786) (w 0x5a079c0f3020a 0x6f400b40f78526 0x5b61b98016820b 0x5a0bfc375002d))) (q (q (w 0x140400b418585f6 0x6261b58016830f 0x5a0c6c36f002d 0xa3400b418f86d2) (w 0x6761478016832b 0x5a0ddc299002d 0x6fc00b41bd86f6 0x70629c8016837f)) (q (w 0x5a0e2c54d002d 0x13c400b41d18a6e 0x766220801683a7 0x5a0f0c445002d) (w 0x171c00b41fd8b1a 0x14602880168413 0x5a107c44b002d 0x1c400b41cd839a)))) (q (q (q (w 0x8461c2801680e3 0x5a109c3a1002d 0x103400b4221855a 0x8e62b480168463) (w 0x5a11fc371002d 0x152400b424b867a 0x93e14d8016849b 0x5a12bc2e5002d)) (q (w 0xc4c00b42418482 0x71e0e3801684b7 0x5a134c5db002d 0x56c00b41c98392) (w 0x9c61d3801682b7 0x5a13ac5c1002d 0x32c00b417982f2 0x12602480168197))) (q (q (w 0x5a0a2c145002d 0x17a400b4015802a 0x36606c801684ef 0x5a002c005002d) (w 0x17541e54017817a 0xd7c0af835c817b 0x9fe077814a82bf 0xa26208821f08c5)) (q (w 0x46a088c111035d 0x85c00f80af01a2 0x87c20880ef07f6 0x3be07381f9046e) (w 0x3d607a81090511 0x39402d80330af1 0xfec13f84688237 0x11a210fc0e705ee))))) (q (q (q (q (w 0x87c23181030b6e 0x34c179421f87f6 0xfdc2a9846281a7 0x39c052857904ff) (w 0x46c1fb8462814b 0x29403c80cf0352 0x16c02f803301a6 0xfda02fc21f01ce)) (q (w 0x8dc2168463011a 0x39c06880cf00ea 0x2ba052c21f0066 0x10c21640af81ce) (w 0x442164043807e 0xfda008c02500ce 0x6a423180d1896e 0x34c052411b843e))) (q (q (w 0x2bc10f80e700c2 0x87c03c811a814b 0x2bc03a8043014a 0x10b202fc21f00be) (w 0x29c03a80cf011a 0x87c01980e70af2 0xd41f0846301a2 0x86201ac05f043e)) (q (w 0x88c07185df0306 0x15e401f80b500b2 0x39c11485b707ee 0x17c04e8035043e) (w 0x16400880d6807f 0x7cc0fb81a9042e 0x4604e821f01ce 0x118a02cc2f707ed)))) (q (q (q (w 0xd402f8011007e 0x39c01a805a8023 0xfc0218058807f 0x39c00880a700ea) (w 0x6a4030403f843e 0xd404f803f08c6 0xe2008c0e70022 0x1d4121842d004e)) (q (w 0x39c23680d700f6 0x2242264035843e 0x118c0ff83f70086 0x39c0a08035042e) (w 0x2240544035843e 0x85423183f70086 0xc5403c85df039e 0xd610f80e7006a))) (q (q (w 0xae416585110711 0x1b410b823703c6 0x10b4231806700de 0xd4059802507ee) (w 0x8410f80e708ee 0x15402b801f003a 0x11c1fb40258022 0x11a401280ef08c6)) (q (w 0x87c25b801100ae 0xd625b821e804b 0x75c18a818300b9 0x16640ed815302fe) (w 0x15e404482630066 0x2cc072809b011e 0x85c2ce846307ee 0x8410f80e708da)))))) (q (q (q (q (q (w 0x94008801f003a 0x5c42bc401f806a 0x39c05980e50136 0x94008801d043e) (w 0x4601a827f003e 0x254085811308d1 0x7600883c708c6 0x47c23480f90295)) (q (w 0x4600883c7003a 0xf8c2db80f508d1 0xde41c340118022 0x7cc0fb8008803b) (w 0x374034824c8013 0x90a010c20f003f 0x3dc0e2854300a2 0x8fa012c46d05fa))) (q (q (w 0xce01080dd02b6 0x71c216857b0049 0x6fc07b85430472 0x96236802101ba) (w 0x8406482390425 0xd40ec8024806b 0xf1429940258066 0x9407b84f305fa)) (q (w 0x10c2012c24d0472 0xd12019c0c3018a 0x134418683090402 0x10f2017c02f04e2) (w 0xd627f80410bc2 0x137a01cc1a106b9 0x11c41ea84d702e6 0x10e0998478807f)))) (q (q (q (w 0x11e0358167012d 0x1ac12885cf0875 0x10ea028c047056a 0xad403581d5009a) (w 0xa14023809100a2 0x1ac0498047056a 0x11c15a854f008e 0x11e07b804680a3)) (q (w 0x12ea02ac03f001d 0x62023c051008e 0x1fc12282b50566 0x88c21840518516) (w 0x15e0b3804700d6 0x15c02580510509 0x90a023c2b7008e 0xbc19d4051805e))) (q (q (w 0x16601782da80af 0x50a02dc02f04d1 0xbc05f405d805e 0x186017813e80bf) (w 0x12033c02f01b1 0xbc0044005805e 0x76192801c8013 0x142017c1bd071d)) (q (w 0x6142e24069837a 0x1b60c2856680d7 0xa12037c1850441 0x6140ab80b9032e) (w 0x924028406d80da 0x1b40c2827b00eb 0x14203cc1850442 0x7f4036824904ce))))) (q (q (q (q (w 0x14203dc1850442 0x1be037807b0aee 0xd9c0b081930035 0x8ec2c9825d0422) (w 0x1ec1a0806d030a 0x70200dc06f00f2 0x3c420a406d84d6 0x1be07983e70796)) (q (w 0x6140e4801d02d9 0x77c0db8149001a 0x22c0ae401d83ba 0x31c06483b080f3) (w 0x226063848880f7 0x137c04481bb0a65 0x23e0b4854e8113 0xb52045c08b0571))) (q (q (w 0x8e403d83b104da 0x1ee25e808901ee 0x1162044c24904b1 0x2841e3404d809a) (w 0x130a049c47308d2 0x131c1e8841b02e6 0x25608a800f0a76 0x2404a81ab06cd)) (q (w 0xd408380ad03f2 0x6400880e7009a 0x97c2a08245012e 0x412a80070516) (w 0x2622c80410096 0x46073807d01f9 0x440d7800905a9 0x9b412a823d04be)))) (q (q (q (w 0x1c04b80e70082 0x2622c804b0002 0x24008c26d0501 0x13404480588013) (w 0x12c13682d300fb 0x16d402f408988b2 0x9b4004808901d6 0x70422c804b0082)) (q (w 0x15f4066400984da 0xe34027405f8822 0x11cc0c7834b0346 0x70c1a3846f078e) (w 0x10402f8055036a 0x9141458019004e 0x12c03e801104ba 0x13400784590076))) (q (q (w 0x13e1d1805904da 0x146410380d50155 0x63411a8123044e 0x111c1b381c3010a) (w 0xbdc008825d009e 0x9c020804d04da 0xe8c16e805905be 0x12c0008007012e)) (q (w 0x5dc01b400788b2 0x16429f826d000e 0x702003c26d0746 0x1444175401184da) (w 0x4341228357036a 0x1164020803f0502 0x4400c80070012 0xb4c15182d70516))))))) (q (q (q (q (q (q (w 0x134007826d05aa 0x24a01bc007098a 0x11a417585110a62 0x9240da805104fa) (w 0x10401b8281048a 0x64003800908b2 0xa8c16b828b0022 0x108413682d505a6)) (q (w 0xa0201bc4590096 0x104420f815108aa 0x6c423b403f801e 0xa040478541071a) (w 0xbe40c7803f0032 0xdc01382570386 0xb5414582d305ae 0x116402580090022))) (q (q (w 0x6000826d009a 0xfc000808f08d1 0xdc0e1825705f2 0x4400c82d50516) (w 0x1164013804b000e 0x6016804d04da 0x4c400083510255 0xb42003c2cd0002)) (q (w 0xe740b7400981ee 0x9e29a80508023 0x8c2016c0910521 0x5aa01bc131025e) (w 0x11fa01fc0e705ee 0x9cc03740418bc6 0x6f40bf404b81d2 0x13f4239404d832a)))) (q (q (q (w 0x1560ce8274809f 0x14ca02cc26700d1 0x55409681bb028a 0x40c282570b8a) (w 0x56202fc47d04d6 0x5417840698086 0xb3c122807280df 0x1ce13282e30502)) (q (w 0x110a03ec05f090d 0x4ba044c1250a06 0x562047c1470552 0x404048c389072a) (w 0x8e412d4093891a 0x53c0bc81b900c6 0x774021820b041a 0x10bc240822b03be))) (q (q (w 0xbf40188461090a 0x8603e847d0042 0x11f4010807f0499 0x19408b83228043) (w 0x77c021820d029e 0x24c04385830456 0x1184018802108f6 0x11e403e848d090a)) (q (w 0x8406f80408043 0xc408b804a8063 0x8601080df01da 0x8ba002c1810009) (w 0x142018c1e7034a 0x1ac24340418662 0x1712021c47d043a 0x11c013404b8466))))) (q (q (q (q (w 0x11f2013c051048e 0x121400781510096 0x12342448327008f 0x1214230821d0056) (w 0xd9a025c4870086 0x162c1e485890332 0x3c0a88047064a 0x11840218485043a)) (q (w 0x3e09e84870096 0x168a021c2950115 0x62c0ab40478316 0x18e0c584f68097) (w 0x104a035c33500a1 0x11e2010c00f0042 0x9dc013407d801e 0x1b414380328117))) (q (q (w 0x242019c26b01ee 0x11f40f580330ab6 0x165a019c07d0042 0x1fc08784310376) (w 0x23427a81df036e 0xff41e48151016e 0x1dc112848508fa 0x7ac081810b0212)) (q (w 0xcc073802100fa 0x1a2019c48d08fe 0x3c23e807d0222 0xcc2db80210066) (w 0x1a007c02b091a 0x1e13585150ad6 0x86017806b0725 0x122007c05f001d)))) (q (q (q (w 0x121a015c07100b2 0x86c007c461001e 0x126082800e8067 0x3a02cc175001d) (w 0x304007405f830e 0x1ae2e5800e80d3 0x3a036c223001d 0x5dc00740718412)) (q (w 0x1f61fa800e80ef 0x3a046c121001d 0x14b400740918196 0x3e03d800e8127) (w 0x7c0e6856d006d 0x764154401f81ee 0x8fc07b801f06fe 0xc1c011401f839a))) (q (q (w 0xc4281830102f6 0xc60f280238342 0xde09380890865 0xc0c182803909a5) (w 0x11e023806a8073 0xfaa03dc26b0125 0x22603f8081049a 0x9604480250161)) (q (w 0xb04248801500a5 0x20c00c83e70926 0x13e027806a802b 0x137a003c185000d) (w 0xfc403581e909fa 0x102044c00700a7 0x1061c78393037a 0x125c003808908e1)))))) (q (q (q (q (q (w 0xe7c25e4007800e 0x119c044c3eb00d6 0x2ec003801b002a 0x812003c0070976) (w 0x56023800d0312 0xa1a002c005000d 0x145409b400781ee 0x11e000826b00e2)) (q (w 0x24607b809104c1 0x11c24b805308e1 0x4e409a801080a7 0x9ac04280710a2a) (w 0x24407040118002 0x14c00882fd00aa 0x2162488053800a 0x119c03580db07d5))) (q (q (w 0xf7c2b184108123 0x1ac25e81a10122 0x24e02980850123 0x17c199804d00b9) (w 0x7bc12885bd0332 0x1ac0f48507079e 0x14c23384bb07d6 0x14c20c80850126)) (q (w 0x1ac28d85a4809b 0x106400c83eb03d2 0x14c042804d08ce 0x742314005800a) (w 0x204002849d03da 0x13620a83e708c6 0x20402685270929 0x1ac20a83e708c6)))) (q (q (q (w 0x96a026c00503da 0x9ac17880710026 0x138a009c001030a 0x20c0098471003a) (w 0x4e00281ed0176 0x760f68089009d 0x17c02581e100e9 0x59402b404b80d6)) (q (w 0x93c0e980b90092 0xe025800304a6 0x16cc00e807d0b36 0x4c05d84bb030a) (w 0x96a009c04d000a 0x4135807b000e 0x1ac28d81de800f 0x7b40038467003b))) (q (q (w 0x1e01280050026 0x1c17e801f0975 0x192003c0050026 0x46426e819b058a) (w 0xfbc2c185a5045e 0x1ac178803b0b4a 0xa0a012c01903da 0x1c401283c706aa)) (q (w 0x1ac0f6850704d6 0xf8c2ac8476804b 0x4c0128091003a 0x7b400380830032) (w 0x11c2012c04d000a 0x1c00c80250146 0xea2003c00503da 0x407b807b057a))))) (q (q (q (q (w 0x1fc04184210832 0x104420f815103be 0x140f68013000e 0xcc036803f00d6) (w 0x1600880468003 0x6140d981630055 0xec14140078002 0x1ac28d806b0322)) (q (w 0x3c03584910342 0x904002802704ce 0x72c2a04013800e 0x158402882850726) (w 0x4a401d81e3005e 0x146c25e81a10322 0x9624884b500d6 0x108c27e81510061))) (q (q (w 0x107420a8411083e 0x1c00980250816 0x8a003c00500d6 0x4e01c81e5006e) (w 0x534105820d03e1 0x1ac0c8822d045e 0x1242011c0010132 0x174c2604025800a)) (q (w 0x1c012806b0057 0x12f40028467000a 0x9bc21d4007800a 0x1641a78347005a) (w 0x4ec03c80010016 0xd92005c001002e 0x2c0034017835a 0x5c1e7400b800a)))) (q (q (q (w 0x7d4283805b069e 0x18401081e303f6 0x1244000806b0016 0x1420c8005000e) (w 0x166c2d980028017 0x1ac0c2807d00c6 0xc5a001c007000a 0x22c2cd85c9048a)) (q (w 0x13040f5801d00fe 0x1ac28d84670972 0x1c0028491002f 0x119a003c00b0006) (w 0x1ac28d84c10bf2 0xc00380190922 0x1420c800b000a 0xa40be82028007))) (q (q (w 0x1e00085c300d6 0x69c0c8803b05e1 0xc00085c300d6 0x1ac00381510022) (w 0x8a003c0030036 0x11bc1e38555033e 0x1bc003842b08d6 0x170c00d838100d6)) (q (w 0x1622003c0030002 0x146c2e183cf033e 0x1244000801b00d6 0x1372003c003000e) (w 0x2e117819103d6 0x4607f80bd03bd 0x5c035802b001d 0x1c00280250036)))))))) (q (q (q (q (w 0x67c005400f8006 0x21c2e18011007a 0x4035800f0032 0x94001801b000e) (w 0x1062001c00508ce 0xd2001c003000a 0x9ac1788071008a 0x12d4002c00309fe)) (q (w 0x1e001802501f6 0x16dc00380050831 0x19c00440038006 0xc24b400580d2) (w 0x137c2b28406800f 0x57a004c01500d6 0x684116820d0732 0x68411781e5087e))) (q (q (w 0x1ac188838109be 0x1cc0e883568017 0x1400c800b00d2 0x9e417340058012) (w 0x37402f808f00ee 0x411c80f70086 0x4c27e400980aa 0x1ac26b84df02a2)) (q (w 0x92c223400b800a 0x3dc004850b0a86 0x2c07082fd0472 0x1c00282fd00aa) (w 0xc23840058006 0xc25d4005800a 0xc2108005000f 0x6428e8582800b)))) (q (q (q (w 0xc00681b70176 0x260018471000a 0x21c006851d0a45 0xbf400f801908e2) (w 0x1c00280090006 0x140018420800b 0x140018452800b 0x102002c0030842)) (q (w 0x69c11781e30776 0x58c2e180570bae 0x10e2003c00100d6 0x1c28e822b022e) (w 0x3404680050002 0xc24b84710976 0x1541dd8026800f 0x1408e82fd0976))) (q (q (w 0x135c0a8800d036e 0x1ac0018471000e 0x7c2fc80188013 0x135c0a8800909c6) (w 0x11c424b800705fa 0x1084001806b0976 0x45c07640038006 0x1b400180050002)) (w 0x66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574519 : (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) p2574519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h62 h91 h95 h97 h103 h104 h108 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1484 95),Z3950,(R u65 Z24 65)⟩,⟨Z518,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R Z4057 u29 29),Z518⟩,⟨Z792,(R Z2539 u97 97),Z792,Z792⟩,⟨(R u82 Z1109 82),Z3071,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z185,(R u127 (R u95 Z1594 95) 127),(R Z3976 u53 53),Z185⟩,⟨Z599,(R u34 Z2132 34),(R Z4093 u53 53),Z599⟩,⟨Z823,(R Z2643 u119 119),Z823,Z823⟩,⟨Z1191,Z3489,Z1191,Z1191⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z1742 98),(R Z4008 u53 53),(R u103 Z330 103)⟩,⟨Z654,Z2230,(R Z4131 u45 45),Z654⟩,⟨(R u82 Z910 82),Z2736,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1282 u91 91),Z3896,(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩,⟨⟨(R Z405 u104 104),(R u98 Z1841 98),(R (R Z4034 u29 29) u91 91),(R Z405 u104 104)⟩,⟨(R u95 Z758 95),Z2362,(R (R Z4159 u53 53) u57 57),(R u95 Z758 95)⟩,⟨(R u82 Z997 82),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z3922,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,(R Z3958 u57 57),(R u65 Z29 65)⟩,⟨Z539,Z2031,(R Z4061 u29 29),Z539⟩,⟨Z796,(R u98 (R u82 Z2577 82) 98),Z796,Z796⟩,⟨Z1126,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1126,Z1126⟩⟩,⟨⟨(R u65 Z233 65),Z1606,Z3982,(R u65 Z233 65)⟩,⟨(R Z614 u108 108),(R u98 Z2161 98),Z4117,(R Z614 u108 108)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2670,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1222,Z3517,Z1222,Z1222⟩⟩,⟨⟨(R u103 Z336 103),(R u103 Z1778 103),(R Z4017 u91 91),(R u103 Z336 103)⟩,⟨Z664,Z2247,(R Z4138 u57 57),Z664⟩,⟨Z917,(R (R Z2752 u119 119) u125 125),Z917,Z917⟩,⟨(R u82 Z1316 82),(R Z3902 u29 29),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1886,(R Z4041 u91 91),(R u65 Z446 65)⟩,⟨Z778,Z2435,Z778,Z778⟩,⟨(R u82 Z1009 82),Z2946,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1400,Z3929,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1532,(R Z3964 u91 91),(R u65 Z125 65)⟩,⟨Z547,Z2100,(R Z4069 u45 45),Z547⟩,⟨Z807,Z2594,Z807,Z807⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z3121 u108 108) u123 123),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z244,(R u95 Z1637 95),(R Z3986 u29 29),Z244⟩,⟨Z618,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z4121 u57 57),Z618⟩,⟨(R u82 (R u65 Z866 65) 82),Z2681,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1227,Z3639,Z1227,Z1227⟩⟩,⟨⟨(R u103 Z346 103),(R u103 Z1790 103),(R Z4024 u45 45),(R u103 Z346 103)⟩,⟨Z714,(R (R Z2325 u111 111) u125 125),(R Z4144 u53 53),Z714⟩,⟨Z935,Z2789,Z935,Z935⟩,⟨(R u82 Z1328 82),Z3909,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1898,(R (R Z4045 u53 53) u91 91),(R u65 Z452 65)⟩,⟨Z782,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z782,Z782⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z2959 u123 123) u125 125),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1418,(R Z3935 u53 53),Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1548 u126 126),(R Z3971 u45 45),(R u65 Z129 65)⟩,⟨Z565,Z2109,Z4075,Z565⟩,⟨Z818,Z2623,Z818,Z818⟩,⟨Z1182,(R u62 (R u61 Z3186 61) 62),Z1182,Z1182⟩⟩,⟨⟨Z293,(R u34 (R Z1729 u2 2) 34),Z3996,Z293⟩,⟨Z650,(R (R (R Z2219 u108 108) u111 111) u123 123),(R Z4127 u45 45),Z650⟩,⟨(R u82 Z903 82),Z2696,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1260 u29 29) u57 57),Z3823,(R (R Z1260 u29 29) u57 57),(R (R Z1260 u29 29) u57 57)⟩⟩,⟨⟨Z400,(R u34 Z1811 34),(R Z4029 u53 53),Z400⟩,⟨Z719,(R u62 Z2345 62),Z4154,Z719⟩,⟨Z970,Z2859,Z970,Z970⟩,⟨Z1337,(R Z3915 u57 57),Z1337,Z1337⟩⟩,⟨⟨Z497,(R u98 Z1936 98),(R Z4050 u29 29),Z497⟩,⟨Z786,Z2488,Z786,Z786⟩,⟨Z1070,Z2965,Z1070,Z1070⟩,⟨Z1439,Z3943,Z1439,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1485 95),Z3952,(R u65 Z25 65)⟩,⟨Z519,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R Z4058 u29 29),Z519⟩,⟨Z793,(R u34 (R u18 Z2557 18) 34),Z793,Z793⟩,⟨(R u82 Z1113 82),Z3091,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u127 (R u95 Z1595 95) 127),Z3977,(R u1 Z206 1)⟩,⟨Z608,(R u98 Z2148 98),(R Z4114 u45 45),Z608⟩,⟨Z824,(R (R Z2646 u119 119) u123 123),Z824,Z824⟩,⟨Z1192,Z3493,Z1192,Z1192⟩⟩,⟨⟨Z331,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4009,Z331⟩,⟨Z657,Z2231,Z4135,Z657⟩,⟨(R u82 Z912 82),(R (R Z2747 u119 119) u125 125),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1288,Z3897,Z1288,Z1288⟩⟩,⟨⟨Z406,(R (R Z1850 u104 104) u108 108),(R Z4035 u91 91),Z406⟩,⟨(R u95 Z762 95),Z2364,(R Z4160 u53 53),(R u95 Z762 95)⟩,⟨(R u82 Z998 82),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1394,(R Z3923 u91 91),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1513 62),Z3961,(R u65 Z31 65)⟩,⟨Z542,Z2064,(R (R Z4062 u29 29) u57 57),Z542⟩,⟨Z797,(R u98 (R u82 Z2583 82) 98),Z797,Z797⟩,⟨Z1129,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z3983 u91 91),(R u65 Z237 65)⟩,⟨(R Z615 u108 108),Z2170,Z4118,(R Z615 u108 108)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2671,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1223,Z3559,Z1223,Z1223⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z1779 103),(R Z4018 u29 29),(R u103 Z341 103)⟩,⟨(R Z694 u142 142),Z2320,Z4139,(R Z694 u142 142)⟩,⟨Z922,Z2753,Z922,Z922⟩,⟨(R u82 Z1319 82),Z3903,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u103 Z1892 103),(R Z4042 u91 91),(R u65 Z447 65)⟩,⟨Z779,(R (R (R Z2458 u47 47) u64 64) u176 176),Z779,Z779⟩,⟨(R u82 Z1010 82),Z2947,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1401,(R Z3930 u45 45),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1534,(R Z3965 u29 29),(R u65 Z126 65)⟩,⟨(R Z559 u91 91),Z2102,Z4070,(R Z559 u91 91)⟩,⟨Z810,(R (R (R Z2615 u55 55) u59 59) u179 179),Z810,Z810⟩,⟨Z1156,(R (R (R Z3122 u108 108) u123 123) u128 128),Z1156,Z1156⟩⟩,⟨⟨Z275,(R u95 Z1638 95),Z3987,Z275⟩,⟨Z645,(R (R (R Z2196 u47 47) u59 59) u171 171),Z4122,Z645⟩,⟨(R u18 (R Z900 u2 2) 18),Z2682,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1228,Z3729,Z1228,Z1228⟩⟩,⟨⟨Z347,(R u103 Z1791 103),Z4025,Z347⟩,⟨Z715,(R (R Z2326 u111 111) u125 125),Z4145,Z715⟩,⟨Z953,Z2795,Z953,Z953⟩,⟨(R u82 Z1329 82),Z3912,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z455,(R Z1903 u97 97),(R Z4046 u91 91),Z455⟩,⟨Z783,(R (R (R Z2483 u104 104) u108 108) u111 111),Z783,Z783⟩,⟨Z1057,(R (R Z2960 u123 123) u125 125),Z1057,Z1057⟩,⟨Z1432,(R Z3937 u57 57),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u95 Z1583 95) 127),Z3972,(R u65 Z130 65)⟩,⟨Z593,(R Z2112 u97 97),(R Z4076 u57 57),Z593⟩,⟨Z820,Z2636,Z820,Z820⟩,⟨Z1184,Z3324,Z1184,Z1184⟩⟩,⟨⟨Z300,(R u98 Z1735 98),(R Z3998 u45 45),Z300⟩,⟨Z651,(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z4128 u45 45) u53 53),Z651⟩,⟨(R u82 Z906 82),Z2697,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1267,Z3866,Z1267,Z1267⟩⟩,⟨⟨(R Z401 u104 104),(R u34 Z1813 34),Z4030,(R Z401 u104 104)⟩,⟨Z720,Z2356,(R Z4155 u57 57),Z720⟩,⟨(R u18 Z971 18),Z2878,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z3916,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z498,(R u98 Z1937 98),(R Z4054 u29 29),Z498⟩,⟨Z787,Z2525,Z787,Z787⟩,⟨(R u18 Z1081 18),Z2994,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1440,(R Z3944 u91 91),Z1440,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1490,Z3955,(R u65 Z26 65)⟩,⟨Z522,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R Z4059 u29 29),Z522⟩,⟨Z794,(R u34 (R u18 Z2560 18) 34),Z794,Z794⟩,⟨(R u82 Z1115 82),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1599 95) 127),(R Z3978 u57 57),(R u65 Z231 65)⟩,⟨Z612,(R u98 Z2151 98),Z4115,Z612⟩,⟨(R u18 (R u1 Z833 1) 18),Z2647,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1200,Z3495,Z1200,Z1200⟩⟩,⟨⟨(R u103 Z333 103),Z1746,Z4010,(R u103 Z333 103)⟩,⟨Z659,Z2233,(R Z4136 u53 53),Z659⟩,⟨(R u82 Z914 82),(R (R Z2748 u119 119) u125 125),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u18 Z1293 18),Z3900,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u103 Z1880 103),(R Z4039 u91 91),(R u1 Z426 1)⟩,⟨(R Z772 u111 111),(R Z2380 u126 126),(R Z4162 u57 57),(R Z772 u111 111)⟩,⟨(R u82 Z1000 82),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1395,(R Z3924 u29 29),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u62 Z1515 62),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z543,Z2093,(R Z4063 u29 29),Z543⟩,⟨Z804,(R u98 (R u82 Z2586 82) 98),Z804,Z804⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z3984 u91 91),(R u65 Z238 65)⟩,⟨(R Z616 u108 108),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z4119 u53 53),(R Z616 u108 108)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2678,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,Z3582,Z1224,Z1224⟩⟩,⟨⟨(R u103 Z342 103),Z1780,Z4019,(R u103 Z342 103)⟩,⟨(R Z695 u142 142),(R (R Z2323 u111 111) u125 125),Z4142,(R Z695 u142 142)⟩,⟨Z924,Z2782,Z924,Z924⟩,⟨(R u82 Z1323 82),Z3907,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u103 Z1893 103),(R Z4043 u91 91),(R u65 Z449 65)⟩,⟨Z780,(R (R (R Z2459 u47 47) u64 64) u176 176),Z780,Z780⟩,⟨(R u82 Z1011 82),Z2948,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1404,Z3931,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1538,Z3966,(R u65 Z127 65)⟩,⟨(R Z562 u91 91),Z2103,Z4073,(R Z562 u91 91)⟩,⟨Z814,(R (R (R Z2616 u55 55) u59 59) u179 179),Z814,Z814⟩,⟨(R u95 Z1157 95),(R u62 (R u61 Z3184 61) 62),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨Z287,(R u95 Z1640 95),Z3988,Z287⟩,⟨Z646,Z2211,(R Z4124 u45 45),Z646⟩,⟨(R u82 Z901 82),Z2690,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1229,Z3756,Z1229,Z1229⟩⟩,⟨⟨Z380,(R Z1796 u97 97),Z4027,Z380⟩,⟨Z716,(R (R Z2328 u111 111) u125 125),(R Z4148 u57 57),Z716⟩,⟨Z962,(R Z2804 u126 126),Z962,Z962⟩,⟨(R u82 Z1331 82),(R Z3913 u53 53),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z486,(R u34 Z1918 34),(R (R Z4047 u57 57) u91 91),Z486⟩,⟨Z784,(R (R (R Z2484 u108 108) u111 111) u128 128),Z784,Z784⟩,⟨Z1058,(R (R Z2961 u123 123) u125 125),Z1058,Z1058⟩,⟨Z1436,Z3938,Z1436,Z1436⟩⟩⟩,⟨⟨⟨Z172,(R u127 (R u95 Z1588 95) 127),Z3973,Z172⟩,⟨Z594,(R Z2115 u97 97),Z4077,Z594⟩,⟨Z821,(R (R Z2641 u119 119) u123 123),Z821,Z821⟩,⟨Z1187,Z3328,Z1187,Z1187⟩⟩,⟨⟨Z308,(R u98 Z1736 98),Z4000,Z308⟩,⟨Z652,(R (R Z2222 u111 111) u123 123),(R Z4129 u45 45),Z652⟩,⟨(R u82 Z907 82),Z2699,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1268,Z3868,Z1268,Z1268⟩⟩,⟨⟨(R Z403 u104 104),(R u98 Z1828 98),(R Z4031 u57 57),(R Z403 u104 104)⟩,⟨Z721,Z2357,Z4156,Z721⟩,⟨(R u18 Z981 18),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z3918,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1948 98),(R (R Z4055 u29 29) u45 45),(R Z510 u66 66)⟩,⟨Z788,(R Z2537 u97 97),Z788,Z788⟩,⟨(R u18 Z1087 18),Z2995,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1441 u91 91),(R Z3945 u29 29),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1498 u125 125),(R Z3956 u53 53),(R u65 Z28 65)⟩,⟨Z531,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z4060 u29 29) u53 53),Z531⟩,⟨Z795,(R u34 (R u18 Z2561 18) 34),Z795,Z795⟩,⟨(R u82 Z1121 82),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 (R Z1600 u91 91) 95),Z3979,(R u65 Z232 65)⟩,⟨(R Z613 u108 108),(R u98 Z2160 98),Z4116,(R Z613 u108 108)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2652,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1202,Z3496,Z1202,Z1202⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1777 103),(R Z4012 u57 57),(R u103 Z335 103)⟩,⟨Z663,Z2242,Z4137,Z663⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2750 u119 119) u125 125),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1297 18),(R Z3901 u91 91),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u103 Z1881 103),(R (R Z4040 u45 45) u91 91),(R u65 Z443 65)⟩,⟨Z777,(R Z2381 u126 126),(R Z4165 u57 57),Z777⟩,⟨(R u82 Z1007 82),(R (R (R Z2910 u104 104) u119 119) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1399,Z3925,Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u62 Z1516 62),Z3963,(R u65 Z118 65)⟩,⟨Z545,Z2096,Z4068,Z545⟩,⟨Z805,(R u98 (R u82 Z2587 82) 98),Z805,Z805⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z3985 u29 29),(R u65 Z239 65)⟩,⟨(R Z617 u108 108),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4120,(R Z617 u108 108)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2679,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,Z3637,Z1225,Z1225⟩⟩,⟨⟨(R u103 Z344 103),(R u103 Z1789 103),Z4023,(R u103 Z344 103)⟩,⟨Z702,(R Z2324 u111 111),(R Z4143 u53 53),Z702⟩,⟨Z926,Z2783,Z926,Z926⟩,⟨(R u82 Z1325 82),(R Z3908 u45 45),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u103 Z1894 103),(R Z4044 u91 91),(R u65 Z450 65)⟩,⟨Z781,(R (R (R Z2460 u47 47) u64 64) u176 176),Z781,Z781⟩,⟨Z1023,Z2958,Z1023,Z1023⟩,⟨Z1413,Z3934,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1540,Z3970,(R u65 Z128 65)⟩,⟨(R Z564 u91 91),Z2106,(R Z4074 u53 53),(R Z564 u91 91)⟩,⟨Z816,(R (R (R Z2620 u55 55) u59 59) u179 179),Z816,Z816⟩,⟨(R u95 Z1172 95),(R u62 (R u61 Z3185 61) 62),(R u95 Z1172 95),(R u95 Z1172 95)⟩⟩,⟨⟨Z288,(R Z1658 u128 128),Z3995,Z288⟩,⟨Z648,(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z4126 u45 45),Z648⟩,⟨(R u82 Z902 82),Z2691,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1235,Z3800,Z1235,Z1235⟩⟩,⟨⟨Z385,(R u34 Z1810 34),Z4028,Z385⟩,⟨Z718,Z2329,(R Z4153 u53 53),Z718⟩,⟨(R Z964 u91 91),(R Z2805 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u82 Z1332 82),Z3914,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z488,(R u34 Z1922 34),(R Z4048 u91 91),Z488⟩,⟨Z785,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z785,Z785⟩,⟨Z1069,(R (R Z2964 u123 123) u125 125),Z1069,Z1069⟩,⟨Z1437,Z3940,Z1437,Z1437⟩⟩⟩,⟨⟨⟨Z184,(R u127 (R u95 Z1589 95) 127),Z3975,Z184⟩,⟨Z597,(R u34 Z2128 34),Z4081,Z597⟩,⟨Z822,(R (R Z2642 u119 119) u123 123),Z822,Z822⟩,⟨Z1190,Z3488,Z1190,Z1190⟩⟩,⟨⟨Z328,(R u98 Z1739 98),(R Z4007 u53 53),Z328⟩,⟨Z653,Z2229,(R (R Z4130 u45 45) u57 57),Z653⟩,⟨(R u82 Z909 82),Z2732,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1280,Z3895,Z1280,Z1280⟩⟩,⟨⟨(R Z404 u104 104),(R u98 Z1829 98),Z4032,(R Z404 u104 104)⟩,⟨Z724,Z2359,(R Z4158 u53 53),Z724⟩,⟨(R u18 Z985 18),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z3919,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z512,(R u98 Z1949 98),(R Z4056 u29 29),Z512⟩,⟨Z789,(R Z2538 u97 97),Z789,Z789⟩,⟨(R u82 Z1103 82),(R Z3017 u126 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1442 u91 91),Z3946,(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574519 ok2574519)
