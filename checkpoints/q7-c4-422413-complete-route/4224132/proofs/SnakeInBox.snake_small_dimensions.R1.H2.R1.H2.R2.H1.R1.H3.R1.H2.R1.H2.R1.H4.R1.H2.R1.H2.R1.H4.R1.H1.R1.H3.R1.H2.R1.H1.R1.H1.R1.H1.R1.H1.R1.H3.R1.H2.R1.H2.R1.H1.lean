import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2570229 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874334) (lf 90119) (lf 90119)) (lf 7046766631) (lf 1745097) (lf 15839346858)) (node (node (lf 1140973575) (lf 136351925076026) (lf 1140973575) (lf 1140973575)) (lf 62125695688749) (lf 5436432455) (lf 139104664576181)) (node (lf 30238247673875) (lf 16443220149) (lf 48384350765126) (lf 3211543)) (node (lf 121508719730837) (lf 103366643826842) (lf 139103053766861) (lf 3187075))) (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 127007083520135) (lf 139104127393965)) (node (node (lf 44533509398543) (lf 16107044931) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849705) (lf 5436448785) (lf 1892567)) (node (lf 100615582834823) (lf 1515577) (lf 8120901705) (lf 3326251)) (node (lf 106113677861009) (lf 35738221912093) (lf 13060808269526108487714) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 105564793733166) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 15638077641) (lf 1085497268139327664)) (node (node (lf 7674638256168252850312) (lf 133055537627226) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 102158438020455122562727954) (lf 136905641238713)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 1117012018828214424) (lf 3260741)) (node (lf 1417385) (lf 139101174472885) (lf 56631493189671) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 12214640694) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 6241755211) (lf 134706483585203)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 8929061901273753084066) (lf 5973385237) (lf 139104597409980)) (node (lf 102814874558603) (lf 9150449853405433594024) (lf 990912328639266970) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 106115557171361) (lf 108807456308923179341512744) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 16912449566) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 1876181) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 119859653066816) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 5369315398) (lf 139104664330421)) (node (lf 47832447000599) (lf 31339772796967) (lf 972895731106496662) (lf 3195173)) (node (lf 8117414157133615939732) (lf 1548349) (lf 139103053652125) (lf 9663922192))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 5973286983) (lf 62129722695729)) (node (node (lf 360297316978098184) (lf 119861129461846) (lf 360297316978098184) (lf 360297316978098184)) (lf 106114751766673) (lf 132505178579089) (lf 2039929)) (node (lf 963870386017198214) (lf 35737953558553) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 319523) (lf 95509714816837451367415836) (lf 827491) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 15638012041) (lf 64329148555315)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 133605361377491) (lf 68727329366109)) (node (lf 50029859676187) (lf 106115288719529) (lf 51133398212635) (lf 3162443)) (node (lf 1876141) (lf 139100905971869) (lf 56631426072614) (lf 10469228572))) (node (node (node (lf 13624500363) (lf 133053121708086) (lf 13624500363) (lf 13624500363)) (lf 26391433527310) (lf 5436448781) (lf 1099011914909499570)) (node (node (lf 46732801187861) (lf 136355683172466) (lf 46732801187861) (lf 46732801187861)) (lf 3825639475) (lf 16443416787) (lf 3187075)) (node (lf 120409073868939) (lf 33539064487963) (lf 6241869901) (lf 3342691)) (node (lf 127005338443943) (lf 106115490054320) (lf 132506789404873) (lf 138548935098396)))) (node (node (node (node (lf 89070240874630) (lf 12215148598) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 6912811079) (lf 16980517101)) (node (node (lf 2080497671) (lf 131954281152576) (lf 2080497671) (lf 2080497671)) (lf 62126769446953) (lf 4966629390) (lf 9298276040562678857908)) (node (lf 30238650327047) (lf 30790016974886) (lf 5973401673) (lf 3326245)) (node (lf 17044242358287) (lf 68723839311931) (lf 1135028616763637916) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 7047159881) (lf 62129655578672)) (node (node (lf 97317584773263) (lf 131955757547606) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607913) (lf 50033618231379) (lf 66527500640313)) (node (lf 101715094462613) (lf 66524279136281) (lf 119311441666201) (lf 3277113)) (node (lf 1368227) (lf 106115557187741) (lf 1876195) (lf 102264782405656))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 6107521035) (lf 63779392733234)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 1089988771796639890) (lf 68727262249052)) (node (lf 50029859659795) (lf 136901614297241) (lf 50033282596890) (lf 3342667)) (node (lf 30239724216359) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 15906480331) (lf 66528306159669)) (node (lf 99516339658901) (lf 7852236853) (lf 16443482325) (lf 3285391)) (node (lf 414364153013288980) (lf 32989308665882) (lf 8389369941) (lf 3244397)) (node (lf 8486322024707362447522) (lf 581699) (lf 132506789159081) (lf 12214255646)))) (node (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 5839052807) (lf 16980484269)) (node (node (lf 96216999387271) (lf 14362001475) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 925777) (lf 2039991)) (node (lf 84023517438318590189256710) (lf 101717107957927) (lf 66526426882073) (lf 3309863)) (node (lf 17044175241230) (lf 68723570860077) (lf 753744) (lf 15369109520))) (node (node (node (lf 84122371432583) (lf 16912449571) (lf 84122371432583) (lf 84122371432583)) (lf 6862972516324592599178) (lf 14564270279) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 14630559834) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 50033618214931) (lf 66527433523256)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 1117012018962530504) (lf 3350935)) (node (lf 10773348927599370633250) (lf 103916399599773) (lf 1892455) (lf 119856968712216))) (node (node (node (lf 10403029131) (lf 105565330604086) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 14698504331) (lf 16443662547)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 6241820755) (lf 139104664527069)) (node (lf 50031738707979) (lf 106115288604825) (lf 120410684874907) (lf 3342675)) (node (lf 56628540203047) (lf 4362567736) (lf 66527500755017) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 15369453626) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 14027432077) (lf 112434676543674628493180980)) (node (lf 954862087250813074) (lf 16443154611) (lf 1761367) (lf 3326217)) (node (lf 86322065875085) (lf 103916399583387) (lf 8389369885) (lf 3277173)) (node (lf 1384489) (lf 630857) (lf 15906463915) (lf 14362001438))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 1876169) (lf 129757540335786)) (node (node (lf 25840603766799) (lf 138550948364346) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 5436432399) (lf 139104933028053)) (node (lf 17044108140551) (lf 16443154581) (lf 48384350765078) (lf 3293463)) (node (lf 121508719730829) (lf 103366643761306) (lf 121510733389981) (lf 3219847))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 126458200129735) (lf 9298240007367613317292)) (node (node (lf 44533509398541) (lf 16241279043) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783057) (lf 7583965257) (lf 1892535)) (node (lf 118207768879239) (lf 35737953558581) (lf 5973286937) (lf 3178801)) (node (lf 88521156264080) (lf 68723839311917) (lf 16309346531) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 11677491246) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 14027399305) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 120410953392339) (lf 136905641107641)) (node (lf 17044376608787) (lf 94300641436780481642561560) (lf 1794139) (lf 3293509)) (node (lf 1482921) (lf 106115557073053) (lf 57181517660230) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 15369420854) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 7315497035) (lf 16309313747)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 8929043885775664726162) (lf 7852499029) (lf 139104597278908)) (node (lf 120407060603019) (lf 9150418326558640242840) (lf 120410617757850) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 106115557105825) (lf 108807751456828358694338600) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 125358554317000) (lf 68727060930605)) (node (node (lf 2080497675) (lf 12885729344) (lf 2080497675) (lf 2080497675)) (lf 35737416605713) (lf 43985431740430) (lf 9298276040563618513076)) (node (lf 30238650327059) (lf 31339772796951) (lf 1777753) (lf 3227941)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1135028616763703500) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 11745468587) (lf 7047028807) (lf 62129722499121)) (node (node (lf 360314359609671688) (lf 14362124374) (lf 360314359609671688) (lf 360314359609671688)) (lf 132504104607917) (lf 132505178546321) (lf 66528306077785)) (node (lf 963870385950048390) (lf 66524816023607) (lf 136903762043093) (lf 3309875)) (node (lf 352291) (lf 95509714830349899516968988) (lf 860261) (lf 10939990040))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 8560262142083443769480) (lf 64329148424243)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 120410953375891) (lf 68727329366077)) (node (lf 32437539397651) (lf 106115288719513) (lf 50583642456138) (lf 3195211)) (node (lf 1876149) (lf 139100905906333) (lf 15638257891) (lf 10469269532))) (node (node (node (lf 9887797121270329483274) (lf 136351656640566) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26391433494542) (lf 7315628109) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 138554706460786) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094074931) (lf 14832836821) (lf 3195139)) (node (lf 837755303000948874) (lf 33539064422427) (lf 8389369947) (lf 3211625)) (node (lf 100617059360903) (lf 106115490054304) (lf 132506789404841) (lf 286750)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 4899528711) (lf 16175177933)) (node (node (lf 3154239495) (lf 133053792796736) (lf 3154239495) (lf 3154239495)) (lf 62126769446929) (lf 1712209) (lf 2040051)) (node (lf 47830836371463) (lf 30790016974870) (lf 8120901719) (lf 3162407)) (node (lf 2080587798) (lf 33539064504349) (lf 6241853521) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 16241680498) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550791339) (lf 5973286921) (lf 62129655382064)) (node (node (lf 114909770817679) (lf 133055269191766) (lf 114909770817679) (lf 114909770817679)) (lf 132503030800529) (lf 63227757764691) (lf 66528238960728)) (node (lf 119307280490633) (lf 35737953542169) (lf 136903762043033) (lf 3326265)) (node (lf 1400995) (lf 139101174472891) (lf 1908965) (lf 105563317338136))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 12175256454401242972170) (lf 63779392602162)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 1089990970954113170) (lf 68727262249020)) (node (lf 32437673615371) (lf 106115288703129) (lf 121510733439179) (lf 3162451)) (node (lf 56628003282983) (lf 9298023808193998979228) (lf 1908841) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 13758980237) (lf 68727329415221)) (node (lf 117108525703317) (lf 12416622771) (lf 14832803989) (lf 3293443)) (node (lf 414364153013288972) (lf 32989308600346) (lf 6241820701) (lf 3309933)) (node (lf 8486285992611741450374) (lf 614467) (lf 9150666052579048063176) (lf 12482723870)))) (node (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 6912794631) (lf 139104396091597)) (node (node (lf 79174434898054) (lf 14630469699) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849709) (lf 663569) (lf 1990887)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 8120901717) (lf 3162411)) (node (lf 88521223381137) (lf 68723570860061) (lf 720976) (lf 126453501706256))) (node (node (node (lf 92918464454791) (lf 16912769148) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 15638012103) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 15369715802) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827363070096) (lf 63227757748243) (lf 16712114409)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 977398781112287384) (lf 3178821)) (node (lf 1384611) (lf 139100906021037) (lf 57731273482311) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 119860459298954) (lf 16443662515)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 102816619585683) (lf 7852433491) (lf 139104664395965)) (node (lf 85232590957988797898440714) (lf 136902151184553) (lf 120960977617098) (lf 3211609)) (node (lf 56628003266567) (lf 4362567728) (lf 66527500754985) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 15906611405) (lf 112434676557187076642734132)) (node (lf 954862087519248530) (lf 12685090997) (lf 48934106587207) (lf 3178765)) (node (lf 103914386186389) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3309941)) (node (lf 3288670247) (lf 696397) (lf 15235375275) (lf 14630469662))))) (node (node (node (node (node (lf 1138823) (lf 16241279006) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 1745101) (lf 15168258218)) (node (node (lf 2080514063) (lf 12885450816) (lf 2080514063) (lf 2080514063)) (lf 35737416622097) (lf 5436399631) (lf 139104933028021)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 48384350666774) (lf 3244315)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 139103053766813) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1876003) (lf 11208302727) (lf 11208302727)) (lf 10994466657705893576714) (lf 126457260597382) (lf 1974385)) (node (node (lf 44533509398537) (lf 16643981379) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607919) (lf 5436416017) (lf 1761463)) (node (lf 118209782161559) (lf 66524279136309) (lf 8120901657) (lf 3211569)) (node (lf 105563922071696) (lf 68723839311901) (lf 1089997568963535010) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 117659421818926) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 15638143177) (lf 132506722107568)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 133605361361107) (lf 1121530463204868280)) (node (lf 17044376608779) (lf 106115288719541) (lf 51133398278219) (lf 3342661)) (node (lf 1876137) (lf 139101174472877) (lf 57181517660198) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 6241787981) (lf 16309313715)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 14564368595) (lf 139104060407996)) (node (lf 120409073885339) (lf 1531963) (lf 1810525) (lf 3260771)) (node (lf 100617059377319) (lf 106115288670369) (lf 108807751488355205353373736) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 1630279) (lf 13429734148748914294828)) (node (node (lf 3154239499) (lf 15369502784) (lf 3154239499) (lf 3154239499)) (lf 62126769446957) (lf 5369315342) (lf 9150688575524852891828)) (node (lf 47830836371475) (lf 31339772698647) (lf 5973401685) (lf 3260709)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 995415378645057692) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 5973352521) (lf 62129454063665)) (node (node (lf 79724190736521) (lf 15369683030) (lf 79724190736521) (lf 79724190736521)) (lf 132503030833297) (lf 114912656949392) (lf 66528306077753)) (node (lf 1253401) (lf 31339772715033) (lf 119311441764505) (lf 3178809)) (node (lf 417827) (lf 106115557187765) (lf 893029) (lf 95667712540696))) (node (node (node (lf 1006739467) (lf 126455514972206) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 1663051) (lf 63228563054643)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 133605361344659) (lf 68727329235005)) (node (lf 50031738724379) (lf 136902151184567) (lf 50583642456090) (lf 3244363)) (node (lf 1026919682631073954) (lf 7084401006900703232156) (lf 128108608643239) (lf 10940022812))) (node (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (lf 25841342136334) (lf 14027432139) (lf 68727597867123)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 16443449557) (lf 3227907)) (node (lf 981870491076804746) (lf 32439015923739) (lf 6241869853) (lf 3309929)) (node (lf 127005875364007) (lf 106115489988768) (lf 136905372803273) (lf 1335326)))) (node (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 56630687899719) (lf 16175177901)) (node (node (lf 3154370575) (lf 136352327729216) (lf 3154370575) (lf 3154370575)) (lf 91882494582086001678942224) (lf 663629) (lf 2040039)) (node (lf 47832447049751) (lf 30790016876566) (lf 5973401625) (lf 3211559)) (node (lf 2080587790) (lf 68723570860085) (lf 6174736464) (lf 119856431841296))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 11745452171) (lf 3837319128084159971336) (lf 62129386946608)) (node (node (lf 114910844559501) (lf 136353804124246) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 63228026200147) (lf 66528238960696)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 136903762026649) (lf 3277117)) (node (lf 1466531) (lf 103916399665309) (lf 1941733) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 138550143057966) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 14698520779) (lf 63228495937586)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 1744981) (lf 68727262117948)) (node (lf 50029859659787) (lf 136902151184565) (lf 121510733439131) (lf 3277139)) (node (lf 56628540153895) (lf 1581121) (lf 66528037642343) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 119859250413626) (lf 112711552966797) (lf 112711552966797)) (lf 96768768688270) (lf 14832771277) (lf 68727597867061)) (node (lf 117110136316053) (lf 12685058227) (lf 16443416725) (lf 3326211)) (node (lf 414364153013239820) (lf 32438948806682) (lf 8389369933) (lf 3342701)) (node (lf 8486322021408760414342) (lf 680003) (lf 9150634525732254580904) (lf 12885426206)))) (node (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 95667109314694) (lf 1876035) (lf 95667109314694) (lf 95667109314694)) (lf 106114751783081) (lf 7583965201) (lf 1990871)) (node (lf 100615582834835) (lf 12282290327) (lf 5973385241) (lf 3244331)) (node (lf 106113677893785) (lf 35738221977629) (lf 1859683) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 100067235512366) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 13490512009) (lf 132506990739664)) (node (node (lf 7674638247921714299016) (lf 126458467762266) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 63228026183699) (lf 16712114393)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 1117012018962530456) (lf 3195205)) (node (lf 1417379) (lf 139100906021021) (lf 57731273482279) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 1679437) (lf 134706483716307)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 6241853525) (lf 139104127525053)) (node (lf 102814874558611) (lf 136902151184537) (lf 120960977617050) (lf 3244381)) (node (lf 56628540137479) (lf 4362534960) (lf 66528037642313) (lf 10469810204))) (node (node (node (lf 17043571204107) (lf 131953878499386) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622125) (lf 15906480269) (lf 139104933028083)) (node (lf 1237015) (lf 16443187381) (lf 48934106587159) (lf 3277077)) (node (lf 121506572230805) (lf 846779546229620890) (lf 139103053766869) (lf 3342709)) (node (lf 3825541159) (lf 11953940565911115726914) (lf 15839543498) (lf 827422))))) (node (node (node (node (node (lf 1204359) (lf 16643981342) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 1876173) (lf 1941613)) (node (node (lf 3154255887) (lf 117660629778496) (lf 3154255887) (lf 3154255887)) (lf 62126769446959) (lf 5033746447) (lf 136905641074869)) (node (lf 47830836387863) (lf 1499191) (lf 47834259308566) (lf 3178789)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 139103053717661) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 1335397) (lf 13355786375) (lf 13355786375)) (lf 10994520700901422022666) (lf 5436416071) (lf 62129722695761)) (node (node (lf 216182128902242312) (lf 16912449603) (lf 216182128902242312) (lf 216182128902242312)) (lf 132503030849681) (lf 7583965201) (lf 1117025763931635894)) (node (lf 963870386017198226) (lf 35737953558569) (lf 66526426767385) (lf 3162419)) (node (lf 1335331) (lf 95507501207548606221221916) (lf 1876069) (lf 10200793112))) (node (node (node (lf 900812294115631238) (lf 119858445107246) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 14564270217) (lf 1990771)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 120410819158163) (lf 2072701)) (node (lf 32437673631771) (lf 101717107974297) (lf 51133398278171) (lf 3211591)) (node (lf 1482925) (lf 139101174472861) (lf 57181517430822) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 26391433527334) (lf 7315529805) (lf 133605898215603)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 14832804051) (lf 3162371)) (node (lf 120409073868947) (lf 33539064487979) (lf 6241869909) (lf 3309923)) (node (lf 96218610196615) (lf 869298094524989600) (lf 136905372803303) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 5839069255) (lf 13429788191944442740780)) (node (node (lf 25840603750407) (lf 126456722931776) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 5369282574) (lf 9298262528114529304756)) (node (lf 47832446984211) (lf 30239992635415) (lf 66526426882133) (lf 3309861)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 1135028616763703452) (lf 102264245534736))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 12550774955) (lf 7047094345) (lf 62129655578704)) (node (node (lf 114908697059469) (lf 126458199326806) (lf 114908697059469) (lf 114908697059469)) (lf 106114751733905) (lf 1728595) (lf 66528305946681)) (node (lf 48932092846103) (lf 66524279136297) (lf 136903762043081) (lf 3211577)) (node (lf 811043) (lf 106115557187757) (lf 958565) (lf 100065759117336))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 6107537483) (lf 63779392733266)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 981902380739747986) (lf 68726792364093)) (node (lf 32437673615379) (lf 101717107875993) (lf 50583642390554) (lf 3293515)) (node (lf 1368103) (lf 9298023808194401697964) (lf 15504007335) (lf 95667980976156))) (node (node (node (lf 112711552835723) (lf 105565599039546) (lf 112711552835723) (lf 112711552835723)) (lf 792729753094504590) (lf 14832738507) (lf 66528306159701)) (node (lf 99516339626131) (lf 7852204085) (lf 14564368533) (lf 3260675)) (node (lf 1286173) (lf 32989308665898) (lf 68725718605853) (lf 3342697)) (node (lf 127005338427527) (lf 106115221553312) (lf 136905372803241) (lf 11677319198)))) (node (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 6912925767) (lf 16980484301)) (node (node (lf 96216999387275) (lf 138551351017536) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783085) (lf 663625) (lf 2040023)) (node (lf 47832446984199) (lf 30239925518358) (lf 66526426882121) (lf 3260711)) (node (lf 2080555022) (lf 33539064438813) (lf 753752) (lf 9664503824))) (node (node (node (lf 9740205152083657170950) (lf 16644333688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550758539) (lf 14027399367) (lf 132507057856721)) (node (node (lf 97317584773257) (lf 138552827412566) (lf 97317584773257) (lf 97317584773257)) (lf 7084346957107568115856) (lf 63228026216531) (lf 66528238829624)) (node (lf 7969714099905612644488) (lf 66524279119897) (lf 136903761928345) (lf 3326269)) (node (lf 1859747) (lf 139100906021045) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 120410282221707) (lf 16443662563)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 5973385299) (lf 68726725247036)) (node (lf 50031738740763) (lf 136901614280857) (lf 121510733373595) (lf 3293523)) (node (lf 30239724199943) (lf 35738222010417) (lf 62129454243881) (lf 10469531676))) (node (node (node (lf 918828891648401546) (lf 12483076154) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 15906513101) (lf 112434528969722038816768052)) (node (lf 954848893111279762) (lf 12148170901) (lf 9003002018649834406036) (lf 3350935)) (node (lf 121506840682651) (lf 103916399648923) (lf 6241755165) (lf 3285391)) (node (lf 8486322024707295297670) (lf 811075) (lf 15906660523) (lf 548894)))) (node (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 98531217821732469624815622) (lf 132507057627309)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 7583965261) (lf 1990839)) (node (lf 118207768879251) (lf 828762948696850582) (lf 66526426865689) (lf 3309867)) (node (lf 106113677893777) (lf 68723839311925) (lf 13060754226330580041762) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 102266258800686) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 14564335817) (lf 132506990739632)) (node (node (lf 7674638256168252850316) (lf 131956025983066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 136905641238745)) (node (lf 7969822190145161560200) (lf 94298575369917379513745432) (lf 1117012018962432152) (lf 3227973)) (node (lf 1482915) (lf 106115557138589) (lf 57731273252903) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 5436448843) (lf 134706483716275)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 7852466261) (lf 139104597410012)) (node (lf 120407060603027) (lf 136901614182553) (lf 120960977551514) (lf 3342685)) (node (lf 88858040197222780681601030) (lf 106115557171377) (lf 66528037642281) (lf 15369207836))) (node (node (node (lf 17043571204103) (lf 133053390143546) (lf 17043571204103) (lf 17043571204103)) (lf 26941189365777) (lf 8707854109071898132620) (lf 139104664576213)) (node (lf 17044108140563) (lf 12685058197) (lf 48934106488855) (lf 3162391)) (node (lf 121508719763613) (lf 103366643826858) (lf 121510733455517) (lf 3252619)) (node (lf 2751782921) (lf 1679561) (lf 15839543466) (lf 1875998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2102477c5ad0c1d 0x1e42478c2890526 0x23c6478878b050e 0x170a479c4990911) (w 0x171247ac3f107ee 0x102a47bc1a9035e 0x20c13448f9887e 0x239429287c091f7)) (q (w 0x23fe0ab819291fb 0x240646188071102 0x1aca481c5310815 0x55c43d49058baa) (w 0x129c3cd4907917a 0x129c3c4490991b6 0x8cc1bf490b9006 0x243e3bf8770921b))) (q (q (w 0x1cfa488c60f0e16 0x183e1fe860f121e 0x99a487c23304f1 0xa1c1ee491383b2) (w 0x22fc2b687e2922b 0x24661c787e2922f 0x246e3f782330fe5 0x18d248ec1570329)) (q (w 0xf742cd891f8d62 0x6d416f80109243 0x1c9e3c087269247 0x24960dc82cf0e0e) (w 0x1b4a493c32b0621 0x1802494c675072a 0x65a495c27500c6 0x93c370492d820a)))) (q (q (q (w 0xe441ec492f849a 0x24ce308863c9263 0x73249ac6110bf9 0x207c008493786a6) (w 0x24ee1a781349273 0x4249ec2b107dd 0x205443a815f02c6 0x208e4118010927f)) (q (w 0x24fc0b2815d02c2 0x250641d8010927f 0x4240cc8190021 0x1bdc3a24815902a) (w 0xfb24a1c71107fa 0x25161e286e504aa 0x240a49bc359126d 0x7b4138452d8a5a))) (q (q (w 0x16d42db86de9207 0x20464088010928f 0xf144a4c29707d9 0x217419588b49297) (w 0x1604205494d910e 0x2174289886a929f 0x1cbc3c1870892a3 0xa740e649538372)) (q (w 0x22b440f8845075a 0x24da4aac25110e6 0xebc1d988d91076 0xb44378872892af) (w 0x207c0e646f18e1a 0x1cec1fe481f915a 0x6cc0da837e92b3 0x16d42db86e092b7))))) (q (q (q (q (w 0x24de4ad893712bb 0x20ee46c883b0399 0x256e1a98359126e 0x1bde0dc86f70e21) (w 0xebc1f4824b06fd 0x257e1d983808e23 0x9c24b0c06506fd 0x8cc30049638466)) (q (w 0x259e15283e892cb 0x17fa488c9110371 0x179c45749698b46 0xaac1f6496b9162) (w 0x9e24b7c3c512db 0xe3c3f4497183da 0xe941ed49738722 0x1f941c7887e92eb))) (q (q (w 0x234c4a9834092ef 0x203640680108683 0x7ca4a9c23104e9 0x11042fa41f38362) (w 0x9da4bcc6430c7e 0x1f824bdc1e5053a 0x25f643d8801028e 0x25fe1d682d306fd)) (q (w 0x2606422851310a5 0x260e12682590c01 0x26162da84770c45 0x261e0e081c706c5) (w 0x22f24c4c28507b9 0x23724c5c85f03b2 0x22ca4c6c6a10d3a 0x26364c688af0d36)))) (q (q (q (w 0x263e17982fb0701 0x1c1c4c8c7810dcd 0x1ada4c9c1b90006 0x149435b49958cde) (w 0x26663368806932f 0x22d24cdc3890da5 0x22ba4cec8df0d42 0x26744cfc6950d2e)) (q (w 0x26664cc8808933b 0x1a4c4d0c6971165 0x269634e88b49347 0x22ca4d3c9a311d2) (w 0x21a24d4c85d0d3e 0x26a64d486a50d3a 0x1b9e37486e70005 0xc5c19882c7134d))) (q (q (w 0x19b432946e9862a 0xca419587c49357 0x7c60d881f0935b 0x70c15883d107d1) (w 0xcac42049af8382 0xcc43d349b1907a 0x26d630386d69367 0xcc44cb49b78bfa)) (q (w 0x26e60ec85c8932f 0x26ee0db85b10b49 0x1944dec0670c09 0x270630385fe937f) (w 0x12b24e1c6070da5 0x271631f86430882 0x271e03080630c09 0x17fa4e4c32b07b9)))))) (q (q (q (q (q (w 0x8cc13a49cb8c22 0x273e109813c939b 0x274633583890dc5 0x274e2ea84a70c69) (w 0x1fd24eac6110dbd 0x1a5c42e49d78656 0xb1c32a49d98d32 0x1a5434985a493b7)) (q (w 0x1a7c35185a493bb 0x253e2be894e93bf 0x13b434649e18ab6 0x14b408f850893c7) (w 0x279e33586e293cb 0x59c2ae49e98aca 0x1b9418086de93d7 0x934128827493db))) (q (q (w 0x27c6163837093df 0xfa24f9c4e909a1 0x17a431e49f58692 0x27de0e785d08bd3) (w 0x1b924fcc27b0c89 0x1e043a949fb89e2 0x1d263c087488ea7 0x18ca4fec3b30dc5)) (q (w 0x191444849ff84f6 0x213c142879c9403 0x2252501c25f050e 0x13ac2054a058662) (w 0x28260e382ba940f 0x18f432182150be9 0x1eae3d580109417 0x28361f782fb07d9)))) (q (q (q (w 0xff400189910e75 0xafc16289928e77 0x1b6c18086909323 0x6ee0dd80108d23) (w 0xfb41f5821106c5 0x2846220840a941f 0xe0a509c2dd070d 0x250c0dc4a15875e)) (q (w 0x285e27686de9287 0x10e0e280430815 0x163e2c784050b21 0x157a2c8c4a70b35) (w 0x165a50cc58108aa 0x20c3c64a1b8a2a 0x287e3718854943b 0x1572378c6f10371))) (q (q (w 0x64a510c56308de 0x19b435b4a23820e 0x289e2b5854a944b 0x169634e86a10b49) (w 0x114622784510e75 0x1aca514c3a507b1 0x18fa515c5d30cd6 0x179c3224a2d8562)) (q (w 0x28c60ce83ea945f 0x1cea519c1570a9d 0x1912258c4b90962 0x1ae413d8a358ba6) (w 0xdfa51bc33b07ba 0x65251cc2f90602 0x51c0c94a3b810a 0x28fe29286b8947b))))) (q (q (q (q (w 0x2152520c6170bf9 0xad44204a438c22 0x291e24c862e948b 0x284a524c1150325) (w 0x125c2cd4a4b846e 0x293e15783ee949b 0x165a528c20903e5 0xef43e74a538af2)) (q (w 0x29562b5856d10aa 0x4e250fc56b143e 0x165a52bc7ad01fa 0x159450f4a598ad6) (w 0x296e1d88a30943f 0x1eb23a2c74507f9 0x15942cb4a5d8272 0x29862ce860494bf))) (q (q (w 0x1412531c1250f59 0x4542824a658212 0x1a7c41e87ef14cf 0x1a4c42284171302) (w 0x1b5a534c84d0d3a 0x1a6c5344a6b8736 0x29b620b850094d3 0xff2537c44d0c09)) (q (w 0x12642ca473f8e7e 0x1d0e3a183fc94e3 0x1792539c2470c1d 0x8062e185c90402) (w 0x158a53ac0850919 0x41c3f74a7782d2 0x29ee08a831294f3 0x116a53ec57d0dbd)))) (q (q (q (w 0x29fe2ff85fd00d2 0x21044d8833b14c5 0x2a0636f885494c7 0x1662541c5650ad6) (w 0xec41c04a858ad6 0x2a2620b88f2950f 0x20fa545c5e70c79 0x6d41724a8d86e6)) (q (w 0x7de0d881f685cb 0x1a3a346c5b70d19 0x6d4171468f8b6e 0x8e60d9823885c7) (w 0x1a2a0fac1b103e9 0x6d4170468b8b6e 0x17ce2d985f285c3 0x17d2311c5b50c45))) (q (q (w 0x16dc4f145f58b66 0x27760db89dc93c7 0x1a424efc1b713bd 0x6dc2d2469189e2) (w 0x8960d582248b4b 0x19e22f0c5ab0bc1 0xfc420f46798b5e 0x114e1f98452883f)) (q (w 0x178a113c1ab044d 0x16ac2f245e38b56 0x19ee2d7867a8bcb 0xb4233bc5af0ced) (w 0x6b416742d1835a 0xb360d682cc859f 0x18320efc1a903bd 0xfd4260460d8b5a))))))) (q (q (q (q (q (q (w 0x12fe1fa84be8983 0x7820f1c1a903c5 0x6bc2cf41e18352 0x16860d785a08b3f) (w 0x24924abc95712b5 0x20d41a04925835a 0x11461f984508683 0x2992258c3f50961)) (q (w 0x1bcc001495b8a2a 0x1bd637a80028de7 0xa375c6eb0005 0x1bbc00146ed8dda) (w 0x1bbe38381b88007 0x6e2383c7090371 0x1c340dc47098e16 0x6e638781b88e17))) (q (q (w 0xff2386c73d07f9 0x1e043b143fd8e82 0x1bfe3c086fe8e1f 0x1c6a389c7810e25) (w 0x1e0c3a5471b8f02 0x1bae3c186ea8e7b 0x1c32383c7830e0d 0x1dfc376470d8f06)) (q (w 0x1c263bf87088ddb 0x1d9239fc77f0e7d 0x1ddc38b47418eee 0xe3bb80028e2f) (w 0xff2385c7770e15 0x1d8438143fd8eee 0x1d2e3b0874e8e07 0x1bca3a7c7610ead)))) (q (q (q (w 0x1d843a146f38ec2 0x1be639c86f88e87 0x1cca390c7390e41 0x1ce439b47338e72) (w 0x1bd639c86f48e6f 0x420d8c1b10021 0x6dc00841bf837e 0x69e0d38010836f)) (q (w 0x420d9c1b30021 0x6f400841b5836a 0x1ce640d8010837b 0x423abc8270021) (w 0x20ac00847618fda 0x1d9641980108ec7 0x423bbc82f0021 0x20dc008477f8f9a))) (q (q (w 0x2600481cc8023 0x732006c00d0399 0xfdc2cf400f801e 0x167e1fb85a0839b) (w 0x167a0e6c5a90399 0x16dc348459f8b52 0x1a461d989368b43 0x154428381910921)) (q (w 0x1b4c1eb86b48f03 0x240da47838c62 0xe3c1ec47cd801a 0x206e23d86428fdb) (w 0x250a413c42d1285 0x1caa415c5d90bb6 0x43437a482f8de6 0x1bda419c1970226))))) (q (q (q (q (w 0xf0c1f648378746 0x299610286f6926f 0x2a3e321827b07b9 0x2032548c6f50eb1) (w 0x2a4e006800f0012 0xfb41ac83530556 0x123254ac84b07d6 0x1b9224ec085093a)) (q (w 0x12bc2ae4a978766 0x114254cc5030282 0x15342a78a9b897a 0x2a7e19083ea953b) (w 0xfb2550c64b0da9 0x2d61d8818b016a 0x1b8a4ffc60713fd 0x93c3114aa389d2))) (q (q (w 0x298c19d8a5c954b 0x140a52ec8410642 0xac0d84a638212 0x12340278550954f) (w 0x2aae19886b69553 0x29fa556c7430ed9 0x4342284aaf8c22 0x18343a187729563)) (q (w 0x178255ac2491567 0x203255bc7070ed6 0x250a406c9e50246 0xfaa4f2c60b0c12) (w 0xebc1f64ab98712 0x5042ae4abb8556 0x2afe34186de957b 0x18fa560c3790471)))) (q (q (q (w 0x19b45404ac38c2a 0xc043724a818cd6 0x2b1e180868c958b 0x2b260a082bd0701) (w 0x3e2565c34b1461 0x2b360c7818b01aa 0x2b1e36f8ac70dc9 0xf6a567c46f0bf9)) (q (w 0x2b4e31f8ad184f6 0x2b4a549c84b1525 0xf2c4208a930bd6 0x1b943408389078e) (w 0x1f3c2b2861b1506 0x29543724ad38ada 0x29a44284a558aca 0x114455486f494d3))) (q (q (w 0x1d9c0e686550192 0x15a42b387430e8a 0x165420b840f0832 0x213c24c85010a06) (w 0x12dc40588431092 0x140a56ac8451553 0x1adc190833b14ae 0x1f3c27a83c71082)) (q (w 0x2a0c5638a810dca 0x184432385650ada 0x165252bc853096e 0x1206280854b0902) (w 0x211425b8ad514ae 0x23cc00e841e94af 0xdca56ac499091a 0x6e441f8389047a)))))) (q (q (q (q (q (w 0x19ac3388a1f0dc6 0x287e2b2880b1092 0x73450f85450c9d 0x1d1c3b38ad50a92) (w 0x177c2ee870d0e86 0x212431786330baa 0x12642b385691086 0x1adc1e38a5c943f)) (q (w 0x2b1c54086e509ea 0x287c3038a819506 0x159427c88530c8e 0x1cea56ac56d0f9e) (w 0x191c5404ad78122 0x15b43e7856510a6 0x295c56a884f0c22 0x1acc10385e094af))) (q (q (w 0x165a56ac6b71503 0x120252bc85514ae 0x295c5344481896e 0xf644204a57908e) (w 0x13d41c483c714ba 0x214c5418ac70dca 0x2b662b687cf0aca 0x181c50f8611109d)) (q (w 0x2604429864715b2 0x102a56dc8530a26 0x16622c3c5870b12 0xc0c3704add8932) (w 0xf6c1ee838914ba 0xad41568a931082 0x190c3c5827b0566 0x18442cc84930936)))) (q (q (q (w 0x2b6c56e884f14bb 0x2b6e4298981108e 0x2b7e428869d1301 0x214256dc85515b6) (w 0x2b6c52b4ae18d3a 0x1264285859494af 0x2aa450f4adb909e 0x287e42788530a16)) (q (w 0x181c54184ed158d 0x29a42b28647143e 0x285a50fc85515b6 0x142c2cb4a1789d6) (w 0xacc1568a929507 0x2b6e5418a569553 0x1844571ca17158d 0x2b6c2b28a690c8e))) (q (q (w 0x21544238a57143e 0x18d410186b4943f 0x17540e64a578bbe 0xbac17686510d6a) (w 0x1d0c3b38a570372 0x1b4436a860b0c12 0x19b453885210a36 0x287a534c56b0932)) (q (w 0x202c4298a690a86 0x2482534c8491086 0x6740cd884111e2 0x15b429287cf0f5a) (w 0x126453485990b36 0x9243064a6990a6 0x19b4538c6d10daa 0x1cfc3b88a5d10aa))))) (q (q (q (q (w 0x210c4248599092a 0x14844c0850b109e 0x2a7252ec8530a36 0x5240c981950032) (w 0x1e2c0cd87cf0fde 0x202c42485990936 0x18363b8860c953b 0x14943d68a9d14b9)) (q (w 0x214c53485210a36 0xad41f647718b2e 0x2a760e6865094bb 0x247256dc56b1485) (w 0x1e2c3f78ae5810a 0x2b6452a819b107e 0x15b43e7856b10aa 0x14943d689810a16))) (q (q (w 0x1dc43238adb10a6 0x287a41fca69109e 0x166c24d878b0336 0x190c51b8a44943f) (w 0x166c249849b0f16 0x150c5218a1f0f5a 0x15ac2b687cf10a6 0x20fc534884f0ee2)) (q (w 0x18f241fcadf0ee3 0x18fa21dc43b086e 0x1912220c6430882 0x20fc2cb4a1f856a) (w 0x141400c8490946f 0xbbc33c4a438832 0x1dc45704a458d72 0x291652286b294d3)))) (q (q (q (w 0x2b66280854511e5 0x2b6e428869b1099 0x2aba56ccad9082e 0x150c4268ad30b46) (w 0x211456c884f10a2 0x21543b8883f14d2 0x2a32569ca370ad6 0x18443728a550712)) (q (w 0x124424b84b100a2 0x15142a38a430912 0x213c56984170a02 0x2124534884515b2) (w 0x21542b485651016 0x20fc3b88a370ad6 0x5418681de8963 0x123c2e386b903fe))) (q (q (w 0xff424b85d9086a 0x5642188490e2e 0x21045188a790f59 0xbb43a181b90746) (w 0xc8410385d90712 0x19b451286b30da6 0x1f3c00a87550982 0x184442a85790aea)) (q (w 0x202c42188490c0e 0x140428280cb09b2 0x118424441df882e 0x2aa425641ff88ca) (w 0x1004202863d0c7e 0xc0435985d3158e 0x214c37286df0cd6 0x14c04086f4886b)))))))) (q (q (q (q (q (q (q (w 0x12ac24784890f16 0x202c421863d0926 0x212c2498a0a8e2f 0x6437a47718b72) (w 0x20fe247848900a6 0x32c41f87170ee1 0x105c4c085050a02 0x1d14421880b108a)) (q (w 0x19b435985d30bb2 0x1304323843510aa 0x77c0ff80150eaa 0x140428284d90196) (w 0x214c4218849082e 0x260442285650962 0x141406584c0802b 0x2a0451241df8a02))) (q (q (w 0x1c343b58adb0cda 0x125430888550ae2 0x214c4218849092e 0x166c00a86251302) (w 0x1dac56a47179302 0x19b4526876b8e1a 0x191c21a88550aea 0x214c421884915b6)) (q (w 0x5431289810aca 0x1a6c21a47718e2e 0x1c5c3b8857110aa 0x5442689810aca) (w 0x1c5e1df8a92802b 0x182c31982430da5 0x73432882e90372 0x1acc2ee87430ece)))) (q (q (q (w 0x1dc63368a2514ae 0x213c51bc4990b35 0x564c0801514ab 0x1d7639f875d0af5) (w 0x194432780d1097d 0x29a63b381cc81a3 0x29e630984550bf9 0xf6a540c6a10029)) (q (w 0x2aa63698a8d848e 0x2b4e19a81b90746 0x67c56cc2b507dd 0x1e2c569884115b7) (w 0x1f3c40588490936 0x114a3c5c3210af2 0x2106247848900a6 0x1d4c3c580d10b76))) (q (q (w 0x1cfc3a189590e9a 0x19b435985db0bb2 0x15d44218849144a 0x1dac427878b8ae2) (w 0x210c42484970932 0x1dae33685710aea 0x214c540878b1099 0x5434e885109f2)) (q (w 0x24143b8478b8962 0x19b43b5878b109e 0x15d42b8869d10a2 0x214c40588431092) (w 0x1dae00a84f90962 0x21542b286110869 0x10d652a86470ed6 0x2b823b5c5d31265))))) (q (q (q (q (w 0x213221ac015086a 0x1c5c54a47718d42 0x6741f782b10556 0x1ad419086a51362) (w 0x164c3b888410b76 0x210c424873f0e9a 0x14943d685210a36 0x15e43e7866d0aea)) (q (w 0x15d43a18a688e2f 0x148428d88431092 0xc94352883c8e7f 0x18bc35a860b0372) (w 0x213c52b873f0baa 0x25643a980d10e2e 0x21242ba866d0e86 0x148427c880b1086))) (q (q (w 0x5238bc5930a36 0x11ac539473f8ee2 0x1dc62ea862f0c6a 0x93422c8ac10ab9) (w 0x1b942fe85ff09d2 0x213c30889d5158e 0x214c42188490ee2 0x16e44dd88550aca)) (q (w 0x5432387170e7e 0x146c29084b1108e 0x214442984350b26 0x165c00ac0150d3a) (w 0x1c5e37b876e886b 0x1cfe3a1877314e1 0x1cfe39f84950b31 0x146c29088431092)))) (q (q (q (w 0x1a74428866d0c4a 0x214c21a8981002a 0xde412682388f17 0x14223e7c55d0dca) (w 0x1f3c4a7843b101a 0x154c563443b9096 0x115422c843b0986 0x1a844dd85fd0bfe)) (q (w 0x1eb44c0850b0c22 0x211c42984350a4a 0x1a743c588550962 0x166221ac4351302) (w 0x10d44278499002a 0x10d622c855e802b 0xe0221dc2f90d19 0xecc1c144b18aae))) (q (q (w 0x1b8c33083808987 0x198632b85fe8aa7 0x1b923c5c6070dbd 0x22c39d47ad8c22) (w 0x203617a82e28f9f 0x24ca425c3870706 0xe0a4c0c43f088a 0x13424d8c23702c2)) (q (w 0xf6a52ac55f01c6 0x44c2284a698722 0x29ce35786d494e3 0x141c2a5815114e1) (w 0x8bc1c14a818a9a 0x18243174a95875e 0x2b4e25786529583 0x11342af4adf8aba)))))) (q (q (q (q (q (w 0x4fc06980fa95c3 0x27441ec40d3827a 0x15e42cc40fb8d6e 0x2b9e19083d893a3) (w 0x2ba62c1857f0815 0x17f4302847b1549 0x1c2438e8224954b 0x21043a4895895d7)) (q (w 0x2ab655685e28e93 0x2bb625d810d0a0d 0x12cc24b84950f9d 0x2bb428084890922) (w 0x102a3e7c4171486 0x52297c52f0a56 0x14d42054a438d2a 0x2af45244aef8a6e))) (q (q (w 0x20f408a8507095e 0x211c00a84170d32 0x2bc61ae83ee957b 0x2af4579c6971089) (w 0x290c42687ef002a 0x14340458ad6957b 0x105c57687cf0922 0x23e23e7c495092e)) (q (w 0x65a275c4eb08ea 0x211408a87cf0906 0x212434c8697107a 0x214400a880b1086) (w 0x15942cc8a43109a 0x156a3e7c7ef157a 0x260c3724a5594aa 0xf1c37249838c32)))) (q (q (q (w 0x290622a8a40957b 0x2b5e30c83bb0dc9 0x2bd634283b70dc5 0xdfc1c180e105c5) (w 0x24437a875095ef 0x2bb424788410116 0x5442284af9882e 0x1fbc540854d0832)) (q (w 0x12dc4058849144e 0x15ac240850d0a22 0x2bcc42887cf10aa 0xc043474419802a) (w 0x1fbe1e586e48d1f 0x1a6441e48558c32 0x14443a2883f021e 0x105c28085070b26))) (q (q (w 0x202c4218849096e 0x5457985670ad2 0x290c42688510f9e 0x171c3b5884e944f) (w 0x20fc00f84930932 0x31c227874508a2 0x152c28385110a1a 0x12dc20b84810a9a)) (q (w 0x1f3c40588431092 0x21345138af310a2 0x106600a84191486 0x2a6a240c59d0bfd) (w 0x124c32244b5896a 0x1f3e25b8a6c8ed7 0x202e16e822f06fd 0x1b82424c1050325))))) (q (q (q (q (w 0x1a4c20c484d8c3a 0xebc1f44015802a 0x213e12782388833 0x289e14a87070e49) (w 0x298a521c6190dc1 0x2afc2054a638a2a 0x19ac3624a81929e 0x2afe574855e9537)) (q (w 0x18444c08a170a71 0x2bee33686d495e7 0x2bf61e283c11525 0x1bda57fc4010b19) (w 0x1712580c28d0522 0x65a581c5db03aa 0x67c1f54b05822a 0x1d0c3bd8676960f))) (q (q (w 0xfb415489568cef 0x102a584c3b307d6 0x26063088981142e 0x190250bc11511fd) (w 0x111429c46418c0e 0x2c362f58a2c9617 0xb32587c2df070d 0x1d0c3bd4b118e52)) (q (w 0x2c4e289859a8ef7 0x2c56202861b158d 0x1bda58bc4770815 0x18b41ee4b19866a) (w 0x140a316c59b0d72 0x12dc2804b1b896e 0x2bf657e83ea963b 0x1b8258fc6850dc5)))) (q (q (q (w 0x3942684b218d02 0x1b7c35f863c9647 0xbf41f54b258c36 0x2ca613d83e8964f) (w 0xe0a595c14d0a99 0x8c41c14b2d846e 0x2cc619d886a965f 0x9d2599c233070d)) (q (w 0x177c4f24b35843e 0x8d413a4b378bba 0x2ce259dc0971673 0xf6259cc097054e) (w 0x54c37a4b3d8676 0xe7c1ec4b3f829e 0xbbc36a4b41866a 0x1bba5a1c39f07b2))) (q (q (w 0x1bca5a2c27d0506 0x165a5a3c15102aa 0xccc1ec4b498ada 0xa0c0dc4b4b8716) (w 0xbd41c34b4d84fa 0x344084b4f8706 0xe0a5a8c863001e 0x245a84b5382ca)) (q (w 0x2d561de86e496a3 0xe0a5abc09904ed 0xa6c13a4b598466 0x2d7617a86e296b7) (w 0x2d7e2af80e30ab5 0x116a5b0c2d906fd 0x2d8e30285ff08e2 0x14f629e84010a7d))))))) (q (q (q (q (q (q (w 0x2d4229fc77b1489 0xd641f7477b90c6 0xd4c1f54b51855e 0x24da5b3c3bf16cb) (w 0x5740c449378552 0xfaa5b5c3bd16d3 0x27644354b6d877e 0x2da25b7c5250a2a)) (q (w 0x3540c740ef81de 0x9543724b698316 0x83c0fa4b7184a2 0x7a60f4827096e7) (w 0x2dd61d783ad0ef5 0x2dde1c180e106fd 0x2de61a983590ef5 0x1a325bdc1490329))) (q (q (w 0x15725bec65909d2 0xb1c3284b7f929e 0x2e0e17c82e29703 0x25e25c2c6070c65) (w 0xf4a5c3c1c10536 0x2e2e1288b8985ea 0x264a5c6c0dd0369 0x8c44254b8f847e)) (q (w 0x6cc0d882789723 0x2e5619483dc9727 0xb8a5cbc38f07b5 0x2e661c18387075a) (w 0x213e302884f0bf9 0x2e6e1c785850fb1 0x74e0ed81d31325 0xc425cec71b0ddd)))) (q (q (q (w 0x16a44c94b9f858e 0xaac20c4ba187ee 0x1a3e36d868e8833 0x238a36dc2590c45) (w 0x139c2af4ba3894e 0x13425d2ca7709a2 0x13145bf4ba789ce 0x2a8c5bf44c58816)) (q (w 0x28d22bec4010afa 0xe541b74a358926 0x19b44624aa3857e 0x2eae17a82e49753) (w 0x2eb6375871503c5 0x18125d7c5ed0c79 0x1e225d8c5ff08e2 0x123a5d9c087012a))) (q (q (w 0x2540cb4bb5882e 0x2ee652c8888976f 0x1fe25ddc1150a05 0x51c3f14bbd812a) (w 0x17fa5dfc87d1006 0x12642464bc18c2a 0x2f1620b84909787 0x1b6c1c14bc791b6)) (q (w 0xdba36dcbb10bfe 0x2543fa4bc98722 0x2f3611a82789797 0x2f3e3cf82a31125) (w 0x234400680090ec9 0x181c2b28a9697a3 0xa7414b800897a7 0xa7414b87cc97ab))))) (q (q (q (q (w 0x34004881497af 0x6c41384bd990f2 0x2f6e00680090366 0x225eec7ff0019) (w 0x2f743b04bdf8ffe 0x17c04d4bdd97be 0x9c402f8aa697bf 0x3c5ec4aa784ea)) (q (w 0x2f865bb8aa697b3 0xe0a5edc00f17b5 0x2f8e1148be197c2 0x2f763ff800f17b9) (w 0x2f9637084f10d19 0x3c40c4be78dca 0x2fae12a85fe97d3 0x2234004800d17d1))) (q (q (w 0x2fb624d859897d3 0xe025f7c513110d 0x158a5f8c387049a 0x105c4434bf381ca) (w 0x1a6c34e8bf5911e 0x2fe617d837e97ef 0x2fee108820b04e1 0xeec30c8be515ad)) (q (w 0x2f961dd8af695af 0x1a32267c4e7099d 0x18745c344e793f6 0x8ac30c85fe93f7) (w 0x8a44f7838297fb 0x2fe61798bf893df 0x1fa2273c4e70d15 0x1e92345c56b0ada)))) (q (q (q (w 0x1ee25ffc7e70a4a 0x1f4a600c8c30a4a 0x184431f4c038ada 0x301e2b5854c980b) (w 0x2312604c2e30701 0x302e34587db0af2 0x1e7a606c49b0f41 0x1b82607c7a30cda)) (q (w 0x11e403c4c118cfa 0xfaa23cc0b90182 0xb644864c13875a 0x305e1198bf8982b) (w 0x181260cc23316c5 0x2fec5ed4c1b8466 0xfba60ec3af075a 0x305c1f54c1f86b6))) (q (q (w 0x15542674c17875a 0x2d5a267c6690d3a 0xa6c5ee455583ce 0x253c2c64b578542) (w 0x3086278858708ea 0x209a611c22b1781 0x90c10182ed08ca 0x18c436986d10c5e)) (q (w 0x11640b1855e904f 0x309e20284ac984b 0xa1c614c5d50c61 0xab41598bdc9857) (w 0x30be0208136985b 0xfa2618c3bd16a5 0x5c01b4c338766 0x2ac2cd848f0866)))))) (q (q (q (q (q (w 0x2b144ea40178936 0x308437240378c22 0x179c31f44338dc2 0x1a141db86e0958b) (w 0x8443624c218c22 0x17bc31e86450db2 0x1ffc2758932986b 0x124c2cc4c378bde)) (q (w 0x159461b8c351873 0x30de2f78c04986b 0x1e9a61dc35b1865 0x694069841712b6) (w 0x1a0c499863b16aa 0xac410882130d8a 0x30d42f78c37185a 0x1a5c3fc86990fe2))) (q (q (w 0x27525aac6951002 0x2f7461a8b550d7a 0x2d5c11c4b559842 0x17fc2fe8c0500d2) (w 0x70c3ff89dd0c22 0x1b82610cb550bde 0x1b1417d8c358c22 0x12dc5954c3d8d0a)) (q (w 0x253c2c387fb0f92 0x275440287ff0aca 0x18de31b86de987f 0x1a5c3498c3f0ff1) (w 0x2f743428c3d0bda 0x2d565aa87f31842 0x1f2235fc6bf13a9 0x253c2c387fb1692)))) (q (q (q (w 0x142c3ff85ed0d7e 0x142c2cd46bf96aa 0x1afc5aa89330926 0x2d5634286de8d7f) (w 0x30d2610c4ab0815 0x5942ae4c3d876e 0x31062b587fa987f 0x310e3d786a50f6d)) (q (w 0x311628985150f89 0x1e9a623c5250f6d 0xd241f74c498a4a 0x311c45a4c4b853a) (w 0x1a9449c4c4d988a 0x314628a87c2989f 0x2252629c06104e1 0x2fbe34c86a517de))) (q (q (w 0x1a9440385130ff1 0x129c4e84c558d32 0x6743c487c918af 0xefc5ee4c598342) (w 0xafc1894c5b8786 0x8d44954c5d864a 0x314e62982769257 0x317e15882ab17b9)) (q (w 0x31861ad835517b9 0x9da631c69b1009 0x18ca632c215041e 0x103c5564c678526) (w 0x28e2207c5ab07e2 0xaac3bd4aad8466 0x12644334c698562 0x31b602e807898d7))))) (q (q (q (q (w 0x1bd2637c0f1027d 0x31ba638c7450112 0x27721abcaef06ae 0x16c44ef49dd8b62) (w 0x16962d885a493bf 0x2de2347c4f10d1d 0x6745b34b798696 0x2d460d08b5096cf)) (q (w 0x29f2623c513188d 0xed40774a7d8cfe 0x1f3600787cc81df 0x2e824fdc1c913f5) (w 0x71c56b4ba1835e 0x19de2d7867695af 0x103a2bec4090af9 0x72c1ab440f882e))) (q (q (w 0x27962d689e486af 0x74a59bc5ab166d 0x16ac41541d38352 0x49c00381289057) (w 0x4a60e48b86824f 0x2d25c3c00b1721 0x21c24740b5833e 0x26ea5c8c4170936)) (q (w 0x10ea637c5cf0cca 0x21e45ec443b8cb6 0x14003816a97b3 0x31ce1d286d482d7) (w 0x1e8a63ac5650ab9 0x126c3c34c778936 0x31ee1a283e898f3 0x31f603d81cf04ed)))) (q (q (q (w 0x29fa63fc7690b3d 0x32062d884070b6a 0x320e2d985b50c7d 0x7ca642c41711c1) (w 0x25e2643c1c30d46 0x9da644c1ed03ca 0x2eaa645cc530136 0x1c014831f0d3e)) (q (w 0x2a9a645cc8b1757 0x8ac1384c8d80ca 0x1c1c397833e991f 0x23842ea88ec8e5f) (w 0x17f403482389923 0x2aa64ac5ff1927 0xf7c37040818102 0x178e38b85e28157))) (q (q (w 0x1c5e2ff8bb10c45 0x325e46e85d511d1 0x3464cc00f1725 0x326e14b829d17aa) (w 0x2f54006800f0ec5 0x4264ec29d052e 0x2354004800d001e 0x22cc33688b6993f)) (q (w 0x328e2ab85fc9943 0x30f2652c23317c1 0x7944b14c3d85fa 0x1262248048994f) (w 0x1e2654c02b1399 0xeb45ed4cab88fa 0x79418f4cad875e 0x32c630a8128995f))))))))) (q (q (q (q (q (q (q (q (w 0xc7a4a1c33d1285 0x32ce00380db03e6 0x27d265ac1650345 0x12dc32749f58562) (w 0x1874273884c996f 0x234433688d8909b 0x19b45e848d991aa 0x3400780111282)) (q (w 0x6da46cc8d90012 0x16c4004800d001e 0x32ee16987cc9973 0x32f6473866d11c5) (w 0x1cd265fc16516b1 0x19b44354cc18e16 0x33164cc88049987 0x2ddc1c1806702d9))) (q (q (w 0x33262ea86b4998f 0x2fce0b38bf30701 0x1bd2665c2a31949 0x1bd20a1c1450286) (w 0x5942af4ccd8206 0x33461578bdc999f 0xfac1f783af075a 0x1a7c34c8cc499a7)) (q (w 0x29de22c8a76998b 0x32ea66ac2a704e9 0x335e1c383830772 0xdf61da82d306f9) (w 0x32ea66cc09904f1 0x5d266dc2a9055e 0xb741bf406b80d6 0x337e580874499bb)))) (q (q (q (w 0xebc1178cdd15ad 0x338e2ab8cc699c3 0xdfa672c16106f9 0x181c3184ce785b6) (w 0x33ae4e3890e99d3 0x1e225f5cbeb0e2d 0x12bc63a4ced8512 0x33be2ea85c498eb)) (q (w 0x7a2678c57915f5 0x271c04d4cf3853a 0x33de0b38aa699eb 0xecc40485791871) (w 0x165a67cc3b10f92 0x26d43214cfb8a26 0x20242bc838919f2 0xac41d887c90766))) (q (q (w 0x26d61d783ad17ba 0x202467cc57915b9 0x200c1d887c90766 0x8cc67949b5936a) (w 0xcc4084831499e7 0x33fe163831299fb 0x34065fc8bfb1971 0x1eaa681c3b70701)) (q (w 0x243de800d001e 0x8a45bb4d058f7a 0x3c00481b29a0f 0x342e0f382709a13) (w 0xac461b4d0d8562 0x343e2198642986f 0x2474688c1470fb5 0x6cc4e54d13832a))))) (q (q (q (q (w 0x3c00680091a2b 0x30d42db86851972 0x345e1f482ab186e 0xf1468accb91a29) (w 0x20c1354d198782 0xad42564d1b8d7e 0x16cc2da8c830c7a 0x24201c403080e)) (q (w 0x101e68b83c50782 0xf0468c84030019 0x100e2038d17078a 0x1e6457e81d91a35) (w 0x9ec15a83e3054a 0x100c0078c831192 0xf1434c86950ef6 0x100e61b8d170782))) (q (q (w 0x3012203c1571a21 0xecc1bf47998562 0xd541ad8d1495fb 0x8e44e54c378806) (w 0xd541ad8cb906ca 0x1b82688c25f0806 0x344443c8d158766 0xd5461b80090b6e)) (q (w 0x30de308840306b6 0x16dc2d980ab1809 0xd6c3088c37001a 0x3012055c40306aa) (w 0x2ac00785b307be 0x1b84201835506b6 0x1844055800f0b6e 0x2ae201835b06aa)))) (q (q (q (w 0xa9461bcc8317b5 0xd6c1aa80ab1526 0x1b0460240ab8806 0x45408287b68d83) (w 0x100c36086e09527 0x184405583c50556 0x1f0c29285968157 0x62402c80768807)) (q (w 0x55c3e44059831e 0x41c42e46c1829a 0x1efa549ca930f5e 0x1d8a688c1d9020a) (w 0x2324006800f0012 0x34661e083ea9a2f 0x9aa5e8c00f17a1 0x45442b4d1b83b2))) (q (q (w 0x347634e869f10e6 0x105c68fc0950921 0x348e08a83149a43 0x9ac1338051171d) (w 0x349e1b581949a4b 0x18c2694c1471091 0x9ec6744d2b91de 0x17242268a6099d3)) (q (w 0x34b614383da94c3 0xc5a697c4550c01 0x34ce0638d31858a 0xdbc1b880550449) (w 0x34de23e86229a6b 0x16bc0fe82ef0371 0x47c09181b29a73 0x614039858a8247)))))) (q (q (q (q (q (w 0x16f45cf458b8312 0x16143714d3b8d6a 0x34f645b88a90fb2 0x1fe469fc14706e1) (w 0x280c47888909a83 0x350e15183ec91e3 0x190a6a2c2a907d9 0x6526a3c611056a)) (q (w 0x20c3fc4d498106 0x353612386d29a97 0x20da6a7c5710e85 0x126431a4837873e) (w 0x354e3b885989aa3 0x146c2908745093e 0x2b0624f8ac09aab 0x19e46abcb010ef9))) (q (q (w 0x1ae435a851b05e2 0x1441134d5987b2 0x15d42b887449ab7 0x357e22c86049abb) (w 0x356e1338d5b04d5 0x353a6b0c5211499 0xa1c4224d4f8aea 0x359621786b29ac7)) (q (w 0x7826b3c2d70701 0xc9437b4d69803e 0x2ef41344d6b865e 0x35be65086b49adb) (w 0x24e26b8c44d1785 0x32845c04d7382ba 0xce44f24b819166 0x18cc36785989aeb)))) (q (q (q (w 0x1bbc38981e09aef 0x183e235860e9af3 0x6524a9c09712a5 0x29cc2cb4d7b812a) (w 0xf646b086f71aba 0x25341ec4d7d9682 0xe446c0c6931aff 0x54c3734d83910e)) (q (w 0x1836384860c9b0b 0x207a6c3c1470fb1 0x34ba6c4c2a10536 0x24c44434d2f8c26) (w 0x1c2438e8d349b17 0x22ac5e48a69047a 0xc9c1918391103a 0x22cc16388871b16))) (q (q (w 0x1c2612f8d8310ba 0x21ca38ec0410815 0xc2c0c947098e12 0x55c1b84d8386e2) (w 0x36363fc8d8b9152 0x363e3ec857917d9 0xa8c45889d30f25 0x2cd24e9c27b054a)) (q (w 0x2cd60ca837300f6 0xf0c6c8c359103d 0x6745b383ed07de 0x1ba463e892c9b27) (w 0x1f646c987b71526 0x21744e98b35028e 0x1a6c4578647134e 0x1ba643987090ff2))))) (q (q (q (q (w 0x31344cb86cd0b2d 0x269c4e98d930f6e 0x1c2442e8693131a 0x21cc1cd87d90c8e) (w 0xa5c40f46e98dd2 0x274e6c98b67053a 0x182c3a287210449 0xdbc26e85750862)) (q (w 0x166c2cc86350c66 0x22641b884a702a6 0xa8c45887931156 0xb1c12f827b054a) (w 0x21cc459885d0ff2 0x1ec0e7826e8e43 0x1edc549892d062e 0x1f641b789d3043e))) (q (q (w 0x22cc1638371028e 0x21cc3fc872110ba 0x1e4c2538d768e43 0x9ec15282a31162) (w 0xfa419083129aef 0x1f644e98a931aee 0x1fe439083890736 0x21cc42e88b3058e)) (q (w 0x1ada374c7090dd2 0x15bc4544709989a 0x35de62685968e43 0x1b9a6cac6931299) (w 0x87c1394d978222 0x36661cd8d3e84e7 0x366e17a82f312cd 0x36761e483cb103d)))) (q (q (q (w 0x30126cfcd81110d 0xe241ed4da18bd6 0x207c3408c349b47 0x9ec6ca83dc9b4b) (w 0xe246cf4da7910e 0x1ba43d688b69b53 0x36ae30884408f5b 0x22dc45687ad0b0e)) (q (w 0x110c32247ad8dd2 0x129c3194dad8892 0x36c64a683dc9b5f 0x337a6d9c6471319) (w 0x17546ac4cdf893e 0x22d44a68db31392 0x36a43d688b10d26 0x217440e88ab1b4e))) (q (q (w 0x1eb632388870dd2 0xda6acca3b0f25 0xe3c6cf4da78aca 0x367e44388730fb2) (w 0x18446d4c441129d 0x36de30c881e9b6b 0x2b725b9c02b16e5 0x1eb46cf4db98aca)) (q (w 0x367e1c483d88f5b 0x9c26ddc3690625 0x22c26dec21f039e 0x1ec1394dbf980a) (w 0x370602080c084e7 0x370e13d83db110d 0x1bba6e2c4db0cf5 0x1443734dc78e26))))))) (q (q (q (q (q (q (w 0x24741ba810b0222 0x319a6e4c15711fe 0xa7c4588793094e 0x181c12a881f0542) (w 0x372469e86850dca 0x22d41ee83270dde 0x207445588991392 0x217445982c7116e)) (q (w 0xe341c4827b02de 0x370c3fc88870716 0x774088831698cf 0x7a437788af0dce) (w 0x54c1b7821f047a 0xf641b88323029e 0x2074455889907b6 0x372e0fc88b3058e))) (q (q (w 0x36766e58d9d0dc5 0xdc456fc14115bd 0x22cc1638d8d9b1a 0x1fe46ce866b10ba) (w 0x1ba445b888718ce 0x9d26cec87310ba 0xdd410f891d00f6 0x57c5534dcb82ae)) (q (w 0x22a42ad855d0bf2 0x1b9432984af1b96 0x22cc16386e30cd6 0x1ba445b838910ba) (w 0x21cc6338d9d10e6 0x319e3d687f90dd2 0x217445982c71a81 0x319c3ec8887071e)))) (q (q (q (w 0x22ca633c8730f5a 0x217443982c70f5a 0x1fe42c28d8a8f5b 0x44402686e69a83) (w 0x51c51e81950216 0x350469f87d8809b 0x37243774d418ff2 0x20744558899064e)) (q (w 0x37026c5c88710ba 0x1e4c458819b0956 0x1ec377828f0522 0x22ac44c81951b92) (w 0xf7413d8157103a 0x16142c388a91b16 0xe341c7838b0fb2 0x221c42e88ad1a82))) (q (q (w 0x23fc4544d418ff2 0x1fb43ec4d8b8b0a 0x1edc54983291b16 0x21cc3d68c671a82) (w 0x221c37488b710ba 0x5641ba47ad8ff2 0x319e27686e282b3 0x16426a0c67d0dc5)) (q (w 0xa9445889d3189a 0x16626cec2a30f26 0x113424e4dc18ada 0x1a246e088a914aa) (w 0x22c425386e30d02 0x207c1e08d9d0fb2 0xa8c3c98297053a 0x15942cc449d854a))))) (q (q (q (q (w 0x1e4c253849d1b3b 0x1fe415288b10546 0x12763d686e9116e 0x30126e4c2fd0dc5) (w 0x279c3844dcb8432 0xf1c4e983e90642 0x1eb445a86e9116e 0xf046e483e88e13)) (q (w 0x2cd60a38b349b93 0x373623680b31389 0x2cd26e7c56d15b9 0x127438487d90712) (w 0x21243db4dd190e6 0x21743728db706b2 0x1c243ec81471b92 0xfa443986e9116e))) (q (q (w 0x1fe424e8dd10f5a 0xf1c59a87d88e13 0x1ba445b88730712 0x35da59ac7ad093a) (w 0x11046874d778aca 0x36de456861d1a1f 0x22c46e4c4a70b31 0x68440f87931b6e)) (q (w 0xfa46bb835306b2 0x1ba445b8b3507da 0x1c242b2849d0f5a 0xf0458f449d8ff2) (w 0x1c2614e8297103e 0x356258fc6931165 0xf1440f8c1f0342 0xf1c3ec81470782)))) (q (q (q (w 0x34a43db4b3590e6 0x1274384885d166a 0x1ba445b83c70fb2 0x2cd63fc88730f5a) (w 0xd744598a9319fd 0x2cd41f48d410642 0x21cc384885d0ff2 0x1eb437488b7093a)) (q (w 0x2cd61e2881e8e13 0x15941518dc90f25 0x2562694c0ab1162 0x13840268469085a) (w 0x5c40b985970b32 0xe241e387d9028e 0x217440e88ab1132 0x1eb438487f90aca))) (q (q (w 0x13643986e9116e 0x1f620b8cd8b0ff1 0xd745498171147a 0x21cc694804d07d2) (w 0x1c243fc87ad093a 0x65a026c6e9116e 0x1b9c04781718222 0x360c5a2814f02a6)) (q (w 0xf620b9c3d907b6 0x29a20b9c1730646 0x22640b94469850e 0x211442e881d1156) (w 0x1fe445b88870722 0x172224ec04d10e6 0x1bfc08c80210b3e 0xafc1628b450e1e)))))) (q (q (q (q (q (w 0x7641888315173e 0x1ba62548a7e89c3 0x17142e4842b0bc9 0xb1469983708bcb) (w 0x1d9c2cf8b028e13 0x1eb637386f30dde 0x6e40e686730ca1 0x31c37a86f30ed2)) (q (w 0x2e7c67f81d703a2 0xad43c94d29858e 0x35de19789929a67 0x362e13681d91319) (w 0x4443d64db78c8e 0x1eb615f836d0332 0xc4408883251aed 0x76438487ad062e))) (q (q (w 0x36dc4c682210446 0x20744558899012a 0x191c45a884510ba 0x35de13d8d928f5b) (w 0x1274026884504d2 0xcbc0e883109b6f 0x1b9c6e9c6ef1ba3 0xd9c0cc810b0222)) (q (w 0x1edc6db822306d6 0xe543ec8095125a 0x22643d6839b0732 0x211442e881d1156) (w 0x21cc45b88b5009a 0x53c16283748f5b 0x9b40c883169b6f 0x75c0e88ba09bab)))) (q (q (q (w 0xdbc0a983991baa 0x36de5518db706ea 0x363657d85651b19 0xcbc08581111741) (w 0xb1c0ec8d3b062e 0x1bdc0e88b9e9a77 0x34ec0e687691ad6 0x20744558d8d072a)) (q (w 0xb1c6db82210446 0x22cc6508b810ff2 0x211442e88b50f5a 0x22dc3fc8873009a) (w 0x2e060a78d848f5b 0x1bba69dc36b1af5 0x75c0e88d859702 0xdbc5518dd50732))) (q (q (w 0x35dc1354aa386ea 0x1fe44f881470fb2 0x1da469c8a9c9aef 0x75c6948b3f0de6) (w 0x24b43db8d7703b2 0x88c4f8814f012a 0x1fe41638aa30442 0x34ec44c88ab103a)) (q (w 0x1a4c45982c71546 0x207445588990f5a 0x22dc026884510ba 0x12763fc849d10e6) (w 0x17123d6c10b1b2d 0xd541f54a9d8b3e 0x1bd463f8b029547 0x732162c2c51322))))) (q (q (q (q (w 0x12fa581c6ef0e1e 0x5cc3fc4c7f8e9e 0x221c40e88ab1132 0x134422887310ba) (w 0x19446e2865482e7 0x34e63be81cd1a53 0x34ee37786f70e1e 0x265c2cb84e30cf1)) (q (w 0x2243be84e10a4a 0x6414189910dee 0x2e7c1b3826d04ce 0xe340ec8927062a) (w 0x1a6c45744e18716 0x22d44a684e11aef 0x1274363888702e6 0x21cc42e804d108a))) (q (q (w 0x363644c88ab103a 0x12fc379822302b1 0x194432a866f0196 0x1c3c0e681598e9e) (w 0x37440eb81b90dde 0x22cc1638313173e 0x22ac44c84e11b1a 0x134422885d103a)) (q (w 0xe2c1c6849d0d8e 0x22d4443887302e6 0x138c2a644e1929a 0x194c335867b1a7a) (w 0xdac00c86f30196 0x99c135877d0446 0xc9c1eb81b90dee 0x22cc1638b9f062e)))) (q (q (q (w 0x22ac44c81d90d26 0xe341c486c7103a 0x267c354838f0716 0x21cc443817309c2) (w 0x1274026884510ba 0x13860c887f882e7 0x19ee3ec81470ff1 0x67433d499f878e)) (q (w 0xcc43db899f07ce 0x9ec27083150642 0x7641b9826704da 0x174c2ea8dbe8cf7) (w 0x8413585c704f6 0x9ec602499f8032 0x175400e88b104d6 0x167c2e285c90ba6))) (q (q (w 0x267c18a8d6b0ed2 0x19ec1118221058a 0x76440e88ab1132 0xc944cf8992858b) (w 0xc4418b82230442 0x22ac44c836f1ba2 0xb1233dc1d9103a 0x764384867b058e)) (q (w 0x19ee1e08b34858b 0x1bbc384c7ad0ff1 0xb146bb4993864a 0x2e7c4c98316933f) (w 0x374440e88ab1132 0x19c43284993858e 0x2cd63b381b9039a 0x2cd4379814f0ff1)))))))) (q (q (q (q (q (q (q (w 0x88c110899303ae 0xb1c4f8836f1ba2 0x2264162899f1166 0x2174439881d1156) (w 0x5cc24e804d108a 0x1e6445842c5916a 0x36923ccc5d30baa 0x17543cc88b10cf6)) (q (w 0x1d043bc86788cf7 0x1ad435c859f0a36 0xaac60247798b8a 0x174c2ea867b1162) (w 0x1e660cc87f88cf7 0x21124c9cb3f0ff1 0x35c4302499f812a 0xdbc18b84e1043e))) (q (q (w 0x22cc4dd82c713e2 0x21742dc81d90d26 0x21cc4ce80ab1162 0xb1402688450d52) (w 0x1bca162c173093a 0x35aa69ec08f0112 0xd9c3bc82670486 0x17142cf8769057e)) (q (w 0x884133436783b2 0xd9a6b8c2430ef3 0x1b1c40e88ab0cf6 0x2a721b3c8b50c8e) (w 0x9b233dc6470cf6 0x19ea6c6c37509c2 0xd9c1888d6b0ed2 0x207445588b51ae2)))) (q (q (q (w 0x1274439869303b2 0x211442e82c502e6 0x88c3844367809a 0x374419286ef1b1a) (w 0x22d46b88b9f062e 0xb1c40e88ab1132 0x1cc408083428cf7 0x35442eb870b1a4a)) (q (w 0xbb40ec826b0032 0x98469387f88203 0x2e7c18b8d8d0202 0x1aa405588b11ae2) (w 0xd9c45982c70cf6 0x2074455889903b2 0x134422885d10e6 0xb140b983d5093a))) (q (q (w 0xd9e02985508203 0xb14080867b1319 0x21cc42e804d108a 0x1bdc17889968cf7) (w 0x7340a987690232 0x2cd438181590de6 0x138406382690486 0xdd440e88ab1132)) (q (w 0x90c6b64119858e 0x52c33784be8e07 0xeac3288655029a 0x1d3c3b48735039a) (w 0x1c0c59a8d6b0e16 0x22ac08c8dbb18ba 0xdd41ea86c7103a 0x1bda08cc8b3058e))))) (q (q (q (q (w 0x73432987690ce2 0x1e6459a81590196 0xdac1328b350de6 0xb1c08c82230442) (w 0x75c0e88d771166 0x22ac44c88b50cf6 0x211442e8873103a 0xb140b9849d009a)) (q (w 0xb1c58f41198202 0x1a4c08c414d90ba 0xeae3b48d3882b3 0x80c33dc2071aa1) (w 0xc4417683ab0dee 0x1c0e40e88ab1ae2 0x2a4c1ae81a107cd 0x9ec14487930ff2))) (q (q (w 0x264a270c4e104d2 0xbb41d5881d1132 0x21741ba84e11b76 0x22c435483890d8e) (w 0x33fa270c14d0156 0x1da437a82ed0196 0xbc43288653039a 0x138411182211a76)) (q (w 0x22cc38181d703a2 0x22ac44c814d02b2 0x1b1c42e8873103a 0x211408086a9058a) (w 0x46405588b1009a 0x190a026c173093a 0x2a4c3fc41018c22 0x19a407184ce8233)))) (q (q (q (w 0x22dc4988872829b 0x5ce34f804c82b3 0x166a162cd4f1699 0x1bdc6ae85211aca) (w 0x2bec53486d3048e 0x207445588990722 0x328445988b510e6 0x56419c833502e6)) (q (w 0x14a20acc8b7116a 0x180224ec70d0eb6 0x3082267c24b04aa 0x1a640ac44e18952) (w 0xab440f4159809a 0x125c24445298566 0x1d443a284530822 0x5660ac88868e07))) (q (q (w 0x207c01b85651465 0x1b82384c8730542 0xa846e5470b85f6 0x1cd664482708e63) (w 0x166a385c2fd0e15 0x2e6c454475b8926 0x362438483db006e 0x1232384c87304f6)) (q (w 0x124c632879980f6 0x1c240808c0512f2 0x22b430885fd089a 0x1fe435189df13f6) (w 0x1daa384c8b1009a 0x1c24443476b84f6 0x1a64026470982b2 0x3552384c7091327)))))) (q (q (q (q (q (w 0xa44146838b0dee 0x47449c4b1f8d72 0x127c19c89109737 0xe341c583dd1852) (w 0x22ac610c3db1242 0xf6262ec873103a 0x28da58fc5d5163e 0x2c7c19a8b011aaa)) (q (w 0x317440e88ab1132 0x1b1c43986a3115e 0x56444388b5009a 0x1c264c988450e12) (w 0x4ea58fc6a30099 0x368c3704c5d8082 0x324c4e54d258d02 0x25e413d8d251376))) (q (q (w 0x97c45681c3038e 0x1c240ac8611110e 0x8e4126884c9927 0x26ec4e585fd00d2) (w 0x1c2412f8c9302e6 0x17a20b9c1590c22 0x2c7c0b942398956 0x1b1c1438c2082e7)) (q (w 0x22bc43988ab103a 0x221c0ac88b1116a 0x56658f81730e12 0x1ad435c84df0cf1) (w 0x5664c9815882e7 0x6540cb801f1701 0x247233cc09504da 0x18c2674709812a)))) (q (q (q (w 0x1f9433687e89327 0x2ee65dc8896963f 0xb42610c32b0fa1 0x15ac461482f905e) (w 0x2145824c9391da 0x349e14289c89a4b 0x56e376870502b5 0x219a382c4930179)) (q (w 0x1e3269cc77b0bde 0xfd42834d518936 0x9dc00a4d5587e2 0x9ec03d81cf04c6) (w 0x6b4066882e9acb 0x166c2528d5c905f 0xa3c1ee4d6d8b2e 0xea26bbc3271ae3))) (q (q (w 0x15ac36a43a99982 0x363620b89b89983 0x56a6cbc3230ddd 0xe1a0adc08b0122) (w 0x2e2611983831712 0x2b1266cc23319b1 0xf4a6d2c25904a2 0x2f2c0cb4db785a6)) (q (w 0x89a6dfc7f5002a 0x144c3d04dc58e3e 0x2c4a6ebcbed0b2e 0x2c4a6ecc7e718f2) (w 0x37642bc88ed18ee 0x11240234dd79bae 0x126c24c879c8893 0x376e27f848e9bb3))))) (q (q (q (q (w 0x23926eec59b032e 0x16642cb84a70a26 0x3786039840a9bbf 0x1eba6f1c0950fe1) (w 0x1eca598c9ad1662 0x1e9a3d9c9ad140a 0x26b627c8a930212 0x2eda502c22f1781)) (q (w 0x346844de5820e 0xfc1af813a9a13 0x13f627e854c9bcf 0x37a6007800d02d9) (w 0x135c22f808f18e1 0x15342a78b7b097a 0x15b42cc8597085a 0xacc3e644bd8292))) (q (q (w 0x18443ce4c71855a 0x165c27e81929bd7 0x64c2a3850289fb 0x127c39d45478b2e) (w 0x2f464688bd09bdb 0x37be142808704d1 0x1e326f8c4930201 0xa146f9c7a10656)) (q (w 0x18026fac3db07b2 0x3104404460188b2 0x37de02f816c9883 0x2a126fcc7431699) (w 0x37a41c34dfb8936 0x15cc3a24de99a12 0x48c09d4dfd8aee 0x37fe1ce86f68247)))) (q (q (q (w 0x13f26fcc3351bf1 0xdac1344e0182ae 0x1f8a702c1951c07 0x16ac3594e078202) (w 0xe340dc4e098b5e 0x382e3a183350672 0x2c666fe8b1907b1 0x1fc4706c32b07b1)) (q (w 0x45442f4e0f900e 0x119c55a4e119152 0x37b255ac6d10daa 0x144427e859902a2) (w 0x117c2a74ded8a1a 0xe0a709c5690b32 0x5846b94e15845a 0x385e038818a9ae7))) (q (q (w 0x3866002800702d9 0x22a43ec84bd1165 0x386e44c88ab103a 0x38760068cbb1a05) (w 0x35726f4c7cd1bd1 0x15e43f24e1f906e 0x388e17c87cc9c43 0x385a712c15710ad)) (q (w 0x184c23f4e178796 0x38a607881349c4f 0x2a72066c0cd1a79 0x18443744a9d8e1e) (w 0x184468746e98202 0x46a715cc831a1f 0xe3c3c347018e02 0x38be17483409c5b))))))) (q (q (q (q (q (q (w 0x2d140ca836b0cf1 0xdae1c580951c0a 0x4d233cc2871391 0x105c2e44e05807e) (w 0x38ce16c83809c63 0x61a71ac0510de5 0xed440f4e3789d6 0x308661087e69c73)) (q (w 0x38ee3bd832b193d 0x34004800f0efd 0x29362888a4c9c7b 0x34004800f0eed) (w 0x15a42b387449c7f 0xf3c12b81869c83 0xf3e12a80b884af 0x165a545c6071515))) (q (q (w 0x12cc39d4ded9bda 0x29162ec8a448967 0x3422721c56d0fa9 0x391e10a8e458496) (w 0x37646ee8bb51001 0x21326eec1a11766 0x51c0ca4e49878a 0x1e4c6c788b69c97)) (q (w 0xf141e08cb89b1f 0x33b667688029c9b 0x393e441891d1011 0xae2728c3c116c9) (w 0x2b62729c1c3038e 0x2543f94e558342 0x396604387929caf 0x6ea6c3cd8710e5)))) (q (q (q (w 0x144c2c84e5b88b2 0x200c3c487f9100e 0x35161d78d449cbb 0xfa272fc2b11865) (w 0x41c2a34e618556 0xf245f445478a2a 0x3400488229cc7 0x18445864e65801e)) (q (w 0xfa415a81a29ccf 0x233471f4e6987d6 0x39ae04a8e4a9c7f 0x2eb2736cd871af5) (w 0x18d413585df0352 0x1c2445f4bad8512 0x22ec7324e6f90fa 0x1e8429287849ccb))) (q (q (w 0x39c62cb85990936 0x23b2739cd0915f9 0x202273ac7c70a4a 0x39e63e38e779bca) (w 0x31da73dc5790fcd 0x39f62cd85970ad6 0x39fe47385790fc5 0x1fe273dce7b11d9)) (q (w 0xfba740c7931a92 0x39e445b4e83833e 0x166424c88fc9cf3 0xd2449e48fd8b2e) (w 0x22d465086d49d0b 0xaac6ec4e87916e 0x37945ee4e898552 0x3a366f287889d17))))) (q (q (q (q (w 0x200a747cde50f91 0x3a3c0cf8ad91bca 0x15e424d84991d1a 0x67c1f64ad98b36) (w 0x3a2c7468e890786 0x2b641a2849b1d1e 0xf9a56cc5790b36 0x3a360cf8e8b8552)) (q (w 0x2a660838a990325 0x20ac31e83991385 0x165a747c6b30ba6 0x297256cce7715b2) (w 0x37642cd4e77833e 0x2c1e1e38b069d23 0x14542cb85651531 0x14fe271853e9533))) (q (q (w 0x3252724c1c71c91 0x39244dd8e938c22 0x5dc7344e958d46 0x34241a2803707d6) (w 0x392465d837f0702 0x3a5e1d9895d0156 0x157c2b186671549 0xe042be8b228ccf)) (q (w 0x15f60b28585187e 0xfa474cc2af0345 0x7040e183d107d6 0x393e72788c49d37) (w 0x3a6a746c3c31d19 0x231274dc2af1d06 0x24da74ec88302ae 0x10142a04937833e)))) (q (q (q (w 0x3a7e24c8e7e8a83 0x2412750c49b0f3d 0x313445888af1942 0x28944714ea3916a) (w 0x24143f04ea591ce 0x15c47474ea7963e 0x165c2498465066e 0x3a8c336859b0d6e)) (q (w 0x21cc45a8c4d115e 0x26a445b881d1132 0xc1c35286990d46 0x3a3e34f8de5025a) (w 0x15ac73d8c251185 0x22d2754c8ed0aca 0x1494755c6a50d32 0x39ec49b87a09d5b))) (q (q (w 0x3abe2cd85970936 0x2a52758cea511c9 0x2412759c1950282 0x1e84484879d181e) (w 0xe041588cba9213 0x1f641d8816507d2 0x22c42bc88a90832 0x24142cb8a590642)) (q (w 0x22b44578ca10d6e 0x1a943518eab116e 0x303e747869f1bca 0x303a747c2370c09) (w 0x3982607cde51d5a 0xd2472f4e61878a 0x39247498e5f9d2e 0x4b412f869f13be)))))) (q (q (q (q (q (w 0x290a607cc0f0156 0x175435c4a43878a 0x3ad651b88b09d2f 0xf1430c84e71485) (w 0x186651b8e3e89cf 0x3ad2601cc0310e9 0x303c6f28ead0d4a 0x1e241a48e9a981f)) (q (w 0x4b42cd849b15b2 0x303c35287f9181e 0x14fa56ccc0f18aa 0x165c482849f0946) (w 0x3a5229fc5d50b36 0x1e2c6144ead84be 0xcf43a181b90502 0x1ae4335866f0ce2))) (q (q (w 0x200c2ea89050946 0x165c2b284651d5a 0x1ff43f587f70b36 0x1a7c402852515b2) (w 0x1a6440386a31002 0x129c401433d981e 0x67c169878918be 0x5941f583e90702)) (q (w 0x1fec2bc87c9136a 0x315452c85970b36 0x303c404833d0f17 0x2894405880495b3) (w 0x2f7440383af0a4a 0xc841a2834d0692 0xcf4607880915b2 0x2b6651b88029017)))) (q (q (q (w 0xcf4405869f1cbe 0x303c62a8c0f025a 0x2d9c1e18e3e867b 0x303e12a82b89017) (w 0x21d26c3cd871d01 0x3ab63e98e5f8292 0x2eb25b6cb6d1a09 0xa2431a4bad803e)) (q (w 0x35b275bc5d5094e 0x1a946218c4d1066 0x1e14041819502a6 0x1ea43da87b10f8e) (w 0x1ea619e83070f76 0x20ec46c89c31929 0xfbc1c483c30562 0x97c0ce8b671462))) (q (q (w 0x310e6eb8d868f77 0x2ecc13447bb8f76 0x9ec5f58c95843e 0x1eec621819d07de) (w 0x1ea4352869f13be 0x3a6c5b647bb8d32 0x1e925b6c19f1d1a 0x2db462685970af2)) (q (w 0x2541344b6d8f8e 0x2fac6b6c21f1887 0x68472a83ef04f6 0x1eec35289df16da) (w 0xfba3ddc33d0d32 0x2db60ce8b6718be 0x2db44018c551209 0x1e9c34c88071332))))) (q (q (q (q (w 0x200434f8805067a 0x1b525b6c7bb0d46 0x1f242bc839b198a 0x1eec3f9880916da) (w 0x1e9c49b87a88f77 0xd2c1a483451a0a 0x1ea63dd834d067a 0x9ac0a9814f1759)) (q (w 0xa242538197032a 0x1a7c3e14b6d8106 0x1e942bc839b15f6 0x1ec43e387c50f52) (w 0xcf43dd834b069a 0x97c34f8e948f53 0x1efa3ddc7a90156 0x1a643e286a31d6e))) (q (q (w 0x1eec3e08b070f0a 0xcf43d483c71596 0x1e1475b8b6c975b 0xd243e28d05126e) (w 0x1f045d68345069a 0x1ed43d387b10f76 0xcf418383c71596 0x39ac3d24b6d8f52)) (q (w 0xcf43d887a716da 0x33161578e3c975b 0x1f9a6c3c4991769 0x2db434c88811cd6) (w 0xf0415786189c7b 0xfac1f78dd91d12 0x39b42898ddd0b36 0x1ea412f8e950d4a)))) (q (q (q (w 0x1aa45d6834b16da 0x2db634f86a31c7a 0xfbc1e283c119a1 0x201a668c1a107d6) (w 0x200440186991d6e 0x33443c486a30f76 0x1ea45d6834b16da 0xcf434c87c48f53)) (q (w 0x2db673f85968f77 0x12f445f4bad946e 0x20b446588e30fc6 0x39ec56e4cd19142) (w 0x303672a8c0c9bbb 0x1664606849911c9 0x1ea452d86991cf6 0x34123ddc7bb0696))) (q (q (w 0x87c20c82b106fa 0x65413487c10282 0x9ec3c280831d6e 0xec41f583e9033e) (w 0xdf619e87bf0f52 0x2bec1c48e6911f9 0x1e942bc869f0f86 0x1a8c3e386a906fa)) (q (w 0x3aca1bec7bb067a 0xd2468287a9012a 0xdf619e837d068a 0x293a606c5790fbd) (w 0x375c6c74a4f8342 0x296c71ec6a91b1f 0x39a63d486a50f76 0x39ae1be834b1caa)))))))))) (q (q (q (q (w 0x20ec6848c0d15f5 0xeb41d78beb17a2 0x6841f583ef0712 0x39fa606ca5b1c7a) (w 0x165c2cd8909094e 0x1f6462b88b69213 0x242428987931162 0xd2c60649098d52)) (q (w 0x1a7c4dd87a906fa 0x1a8c73586a50f76 0x1eec5a88e688f77 0x3a2a1bec37d0696) (w 0xebc66247bb875e 0x1f7c1f583ef075a 0x18446514c0d94b6 0x32cc032803702da))) (q (q (w 0x32ec57e83811a12 0x5b61d9895d0832 0x130c0a08bb30329 0x328e28988b08833) (w 0x30cc13d8c950831 0x2bf220cc7a906fa 0x9ec20c8cdb1ada 0x1ea41d9895d1866)) (q (w 0x3384682441986fa 0xd141a5834d0692 0x1ea419e837d0832 0x1e9c1a5878a869b) (w 0x20243d4833d069a 0x684669437d869a 0x26ec0b644198696 0x5b661986a30562)))) (q (q (w 0x5b434c86a51cb9 0x1a7c20c837d14b6 0x1ea41a687a70696 0x31e20b6c25f067a) (w 0x166c19ecc770af2 0x1454458434d8b2e 0x129c3f1437d8f82 0x145443944198f0e)) (w 0x78b8f62 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1116972981198831736),(10,1425454),(11,9740097065692600344590),(27,139104395952309),(33,954875282531164297),(36,1049431082355728518),(38,117660227911766),(44,544755279439118145865691332752),(53,5435913577717680563729572114333706),(64,360314359609622535),(85,139104932995265),(90,66498631687124958158471313),(102,1002751380978961247444312219663),(104,102158511920029105136517204),(105,534854176828936409132123234440),(119,8117409665079062012051),(125,9335043359741414219832),(128,139104395854000),(140,963870386016665623),(145,534855083523260583858530238600),(147,117659959230615),(148,9150670557827942441133),(161,123615100178952994481725446),(166,9003105606939358675099),(172,117660630597718),(173,1825580289944514910987658006249487),(181,102265051635847),(182,12953509935),(184,30238650253319),(185,112434676561689027270869044),(211,80273610948643),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,23757373539),(233,2089335797133173826439968242941962),(239,102158438020457321854566470),(240,10847144907794660253702),(241,10847144912192706764806),(244,1040428282691272873),(248,1035927981531660455),(249,1035923583082487942),(250,1035927981128999046),(251,1035927981531652230),(255,6241755206),(256,891353100192596835057327996998),(274,1342097980676988938),(275,1342104577746755594),(284,1085497268072161425),(299,41875144472763757057525538908229812372),(313,792729752825061391),(354,20771215905378286088261154794421739554),(358,11289668611578937106450),(359,11289920813158069854226),(360,11289920815357093109778),(368,1089973376620331187),(369,1089971177462849682),(370,1089973376486105234),(414,1134992877668769873),(416,614054529363309102598229131288),(422,138548935262296),(427,75263159357832243644145800),(435,409872647812407307),(437,247607957531451177959466221599),(446,1080981568514555993),(468,2515266397298923014271456770277404),(469,123315008933717639837417522),(487,71635238106271946609098888),(510,14794739153262386675778),(513,1089954680828477532),(515,981870484633411611),(519,36271648796553706417479720),(524,1080949682140225564),(527,12027736550504451858438),(537,9335115476167445512380),(538,120960977158283),(541,136355885252787),(544,132506990485680),(548,1049431081818857606),(552,247615514018863101733507317766),(553,1486237360156401674),(564,563012080190840879),(572,435806883542358030672054009992),(576,15839084643),(590,2434136767347830231678982132613144),(600,8154447280511064170674),(601,156546505898354161178027518096747805097990),(602,284756435538809090376894529542),(606,284756435538732513787516280861),(607,12470404365078758055954),(608,12470512453668838203410),(609,1139516821147566234),(610,76473524235186243397812378),(615,13557440685),(624,1085492868750647441),(627,9335169527058481447085),(629,125359158403281),(638,414381199335874586),(660,8892294512816187121750),(662,1026940026482163865),(663,1121521666105204940),(670,136354006220952),(671,307045703955184262902748741698),(672,1117012018358452376),(675,50033617788953),(681,76473524199153047258488986),(682,792729753027223687),(702,76473487301162949479456925),(707,1139536064882999453),(709,5111707026057354508643886771110033),(711,138553297944732),(712,7584022545),(719,23757471843),(720,136355885326525),(722,1859799),(752,13282160193960348811304),(753,2434149150677748454006948261855266),(754,108807751488354105707266086),(756,1085497268072218825),(761,1117024664621465800),(762,1117020816129196200),(768,129757070311563),(774,277331515718200797126260490274),(775,307042076661126502511570075692),(780,1080962878159519832),(785,1135039063399170220),(790,544997683224911928),(795,9335151512112900833489),(800,1085495067505197165),(816,134706483789994),(819,76171292834325781498192026),(827,297140974714950986839901093940),(828,544997681681326127),(829,62126232567849),(837,138548934844507),(838,1117027414004367540),(839,134706416558269),(840,9334921798841869369497),(863,1139547611097038878),(864,85768014356507),(877,9298240001317547622554),(883,14351864145614343323654),(884,9335137993066674520209),(885,14499438098204019736582),(886,14647012050793696149510),(887,14315123789751604543522),(888,2312442300355490579888528234397714),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,3350793),(895,3186967),(896,118477903405421912725274630),(897,1010190205586479565911896899594),(898,6493907013966452818001),(899,14499591230488700059682),(900,50031738871839),(901,139104060121269),(902,14499591248083033849922),(903,3187043),(904,869297544769192109),(905,3186983),(907,1135039062660710570),(909,3186987),(910,8412670172893012959369),(912,8043744255183340355613),(915,3186995),(919,2028399433919380983149711151349784),(920,1139543209292456105),(921,3350841),(922,614091105974070521880817033386),(923,3350845),(924,80273610948675),(925,2028448957264014187361744988487686),(926,3219787),(927,309520072802634976027696758850),(928,3285347),(929,14942313105852063088706),(930,15052993570294320398402),(932,247615211787430718275924312130),(933,3318091),(935,3318099),(937,3187027),(939,80273610948709),(941,1712216),(942,2515266406971510306941989988876316),(944,80273610948638),(945,1035908187906162790),(946,1089951383434608754),(949,132506721067057),(952,20605488386033820290249021572315152450),(955,1080944184179867760),(956,265738769448411174),(957,819754099772031030),(959,702641815480746012),(960,3357699279667662995487),(961,37783396497502685851615297),(965,963872585039945786),(972,9597222986),(981,684627416971264024),(982,117570471175457090184601610),(985,1116998270905163831),(989,7121285486748886106257),(998,1026919683100868776),(999,517970588104065111),(1014,35738087784477),(1015,1139540462862180509),(1029,72542670471362901456396400),(1030,1089975025887764626),(1032,819735405792378934),(1034,837749804301860922),(1036,864771402066083904),(1037,1085489020191482032),(1039,963869287847886934),(1041,981864992377716826),(1043,170160459558587824708729868625326983553058),(1045,2454431560583041301546289728946210),(1047,282270278373146871828672757766),(1049,123615875086320927760302090),(1051,123617277192009961460531234),(1053,1135006073687965820),(1055,123615616849935886723506194),(1056,1486237360424845382),(1060,30238650351641),(1061,8929066404872709161106),(1062,76473708765689468830515373),(1063,1017924578943811722),(1066,139102986281117),(1132,76171477310752275358351477),(1143,1639378441399271468),(1144,8855301942176215605295),(1145,7583907910),(1146,6980165699),(1147,6980165667),(1148,1026940026280878284),(1149,216198623455862801),(1150,136355549216860),(1151,50031738740758),(1152,1117012566838542358),(1153,1040432131049119914),(1154,544999334170386520),(1155,8486484160886587252763),(1156,623994928667391444567322656889),(1157,131951059673118),(1158,103366643826863),(1159,102816082608270),(1160,307042076661049923723839471650),(1161,463901001410535466),(1162,62126769504303),(1163,1080983767806247005),(1164,8855139778499468304443),(1165,94012136865822),(1166,50031738740750),(1167,4464621021529240969264),(1168,544997682688041008),(1169,1094477525801844870),(1170,282280554095039643588122443794),(1171,544971292731129894),(1172,563016481123033141),(1173,129754184671371),(1174,30238650343438),(1175,139104596893867),(1176,68723839295544),(1177,139104396050640),(1178,139104396001482),(1179,106114483200145),(1180,963850593868234838),(1181,55314591967526261657600136),(1182,1085473625417785504),(1183,707150362641645626),(1184,1134987379708313724),(1185,164713282643592123120496281013406914592793),(1186,1139531664957218976),(1187,16980418780),(1188,869298093920985248),(1189,1139516820342284448),(1190,9150548936445525671993),(1191,1139536064883155144),(1192,1117010367546597430),(1193,842269899086766219),(1194,64684652643872754857623598),(1195,7121285487298574753916),(1196,14315123807345938333762),(1197,47833453879321),(1198,16980418748),(1199,1139516821147631770),(1200,846779546229497995),(1201,102816149790886),(1202,129755929600175),(1203,1085473625686343855),(1204,133606502359210),(1205,9187528005075795230806),(1206,1085473625686253728),(1207,1139543209829310624),(1208,1040432130981970062),(1209,1134992872366907451),(1210,68723839205405),(1211,8929061886975671803965),(1212,74962293209726508034556072),(1213,869295345141883022),(1214,1035930179346415643),(1215,869297544702107818),(1216,1139543212178481356),(1217,139102986518701),(1218,1135039063399211180),(1219,1116994424628682904),(1220,35737886384145),(1221,8486484158686758821927),(1222,7651246166),(1223,102816753819802),(1224,16616688732438838669006218255830958086),(1225,97318390063243),(1226,544998782736703544),(1227,66528238559257),(1228,1135043453391888414),(1229,103912238383212),(1230,8053899350),(1231,963865983540518927),(1232,136905438937174),(1233,16711041110),(1234,136355750281302),(1235,8053997654),(1236,7651115062),(1237,563016481592983602),(1238,819738700904062999),(1239,76171218835662161023672476),(1240,103366643654795),(1241,684613667639451678),(1242,106115557187614),(1243,1017924574849499196),(1244,463924642386993199),(1245,16242229475),(1246,124256223715467),(1247,15167873163),(1248,15167996013),(1249,130300517449788),(1250,1085497266260017296),(1251,15167774859),(1252,66524816007216),(1253,139104396001450),(1254,102816149790862),(1255,65288783458239154064924822),(1256,8389263389),(1257,7896075754493575372886),(1258,139104597450972),(1259,864757652734271518),(1260,16710811702),(1261,517967838720778295),(1262,2040035),(1263,1859767),(1264,9335079442422691348680),(1265,1117027414004408500),(1266,2535581007851665260734022372622370),(1267,139102986403957),(1268,139100838338653),(1269,990912328639144083),(1270,139104060407989),(1271,842269349196808334),(1272,517946946456313882),(1273,1103514963975757970),(1274,1085473625686335657),(1275,1044962122311188519),(1276,132506722107441),(1277,9335169526511208620205),(1278,1139544860908855483),(1279,130304007086160),(1280,8560226104488653357120),(1281,1080943079768596527),(1282,132506319282349),(1283,1026942225639637192),(1284,8855301946026721869968),(1285,74962293209726508034818248),(1286,106115020226720),(1287,74960522106096258303393944),(1288,1049464071731683532),(1289,1094477526070542490),(1290,869297544030929050),(1291,409875398806396959),(1292,139102919434394),(1293,6174728217),(1294,6715263390866586460175),(1295,1085495067505336465),(1296,120410617782426),(1297,47830836396057),(1298,563016481593032760),(1299,2271877479334687806636249575604240),(1300,68723839270941),(1301,134705811759192),(1302,1085497268139204777),(1303,1121528813870252208),(1304,869298094524833945),(1305,414381198463688735),(1306,132502963167313),(1307,925784),(1308,134702725243050),(1309,2080587793),(1310,32437673631766),(1311,66527433261081),(1312,139103389311181),(1313,139104597057709),(1314,921064870393356510855351140425),(1315,7584186472),(1316,47832447049754),(1317,1094477526070411403),(1318,712777),(1319,869295894494912657),(1320,1035925232752582790),(1321,8389328925),(1322,8929215044004330766538),(1323,544999334170198057),(1324,8389353560),(1325,869297544769020057),(1326,1085473625686147217),(1327,1810520),(1328,765668566535553062),(1329,47834259185689),(1330,123616539322239865447612450),(1331,396364600662482975),(1332,68723839295536),(1333,563009333223710749),(1334,56630755123282),(1335,15167995979),(1336,16617195862012337758510131421869432850),(1337,4612231004565807792185),(1338,43985431420945),(1339,120410617634955),(1340,132506319544525),(1341,391843957598208031),(1342,1139544312226996437),(1343,129757540466892),(1344,76473745632148873740386504),(1345,1777756),(1346,8389353552),(1347,869297544366366874),(1348,62129319895114),(1349,1121528813870252141),(1350,59927746281517),(1351,1085497266527543352),(1352,12507189738243388162054),(1353,963870386016215063),(1354,106115422855322),(1355,1139540462862344379),(1356,120402361966617),(1357,1121523865061097589),(1358,1751962934190071846),(1359,106115489857593),(1360,4612203982967640916019),(1361,1121502422705283232),(1362,1135039062661112010),(1363,792729753094414482),(1364,563013729458290733),(1365,544999332492271641),(1366,134702725243055),(1367,1139543212044271820),(1368,16617195862012337758510131421869432838),(1369,277331515718236839119298248748),(1370,2535588436399185723618892452528194),(1371,2271889873848535090615370251567138),(1372,106115221422141),(1373,1085473625619144864),(1374,1139540462862344349),(1375,8412701696994047139994),(1376,68727060889677),(1377,132506721845421),(1378,1121528814205984944),(1379,9335169527061367455956),(1380,103366642786331),(1381,869298094457725081),(1382,544757697290793403921059741836),(1383,129757540491469),(1384,11878801468),(1385,116006262300722),(1386,108807788399861599707005000),(1387,1139547061408456877),(1388,16106848286),(1389,1085473625417687185),(1390,925788),(1391,8117553744529989189659),(1392,120960977158219),(1393,9335169527061367455961),(1394,50031738740753),(1395,12415672380),(1396,1026942225773822109),(1397,247603725590029681966163705866),(1398,517961790601289747),(1399,1121521666105114777),(1400,1121502421899804825),(1401,1139547061341593814),(1402,1139547609687875765),(1403,8929070911221921120426),(1404,2332732147272075922218301071310879),(1405,563016481593065532),(1406,1139516821147631786),(1407,995415378108162204),(1408,123616834470152191827386402),(1409,30831298194872739230449698),(1410,47832447049742),(1411,1139516820946133137),(1412,76471679376098848704438396),(1413,1117020815256895700),(1414,1085497268072095913),(1415,1094477525197996179),(1416,14757656497436332810258),(1417,8120885328),(1418,9335169527061703000269),(1419,1067478470241165512),(1420,164713282826123904219621422383042369175581),(1421,517963990832963606),(1422,517963990832963654),(1423,9298248970029465772060),(1424,1139544312226742453),(1425,1089988771796639923),(1426,76473745654662473696542925),(1427,1103488024195801248),(1428,106115490054193),(1429,414381199000559645),(1430,103366643630219),(1431,846779546028163211),(1432,1116992773347090489),(1433,102816284008602),(1434,8194393096125162813400294109806626),(1435,2535600816102142132265419658395682),(1436,132502896386187),(1437,96768768483467),(1438,66524816048153),(1439,123615100291544634567647238),(1440,68727597441077),(1441,68725651284021),(1442,117269494144196338226946082),(1443,122407096840658888262115334),(1444,6107627549),(1445,35738087759897),(1446,122105197422654854925770786),(1447,102816485294234),(1448,106114214731921),(1449,986391685037899933),(1450,1139547610761887925),(1451,1085466478122491934),(1452,103366643802266),(1453,1085463729074946190),(1454,1139544860908757171),(1455,120960977551507),(1456,1094478076094881962),(1457,124259445063818),(1458,869298094323531929),(1459,106115020071065),(1460,8117414157133615882380),(1461,76472675500278829288685715),(1462,1135039057962598488),(1463,100061531258905),(1464,139102986313901),(1465,1049465169229701263),(1466,7121294495598012334134),(1467,103366643761299),(1468,869296444452053046),(1469,50029859676174),(1470,136355885244596),(1471,9335079442422691332250),(1472,117570471193471488694116358),(1473,1103514961828012178),(1474,130299711848496),(1475,8929066404873044705419),(1476,76169411027715291604025498),(1477,9298023808193931911324),(1478,98416425255046),(1479,16616688737389691836617105506075492358),(1480,56630687686673),(1481,788210208669253766),(1482,35737819283481),(1483,35738087718941),(1484,73147133372170714242826386),(1485,64684283546847403920375894),(1486,11031603344631304355874),(1487,517946396499173414),(1488,29922832695026112912244742),(1489,1090003058870067217),(1490,599229175598864247485581377675),(1491,1089992620221554834),(1492,9298140864396686942298),(1493,57128607994349596349423751),(1494,138554572505176),(1495,1121528814205796553),(1496,15168282794),(1497,9664061455),(1498,56630687957006),(1499,3154370582),(1500,1135026965750415424),(1501,396364601467789343),(1502,117653515919375),(1503,1080966175620202523),(1504,132506319167658),(1505,7583907854),(1506,56630687907854),(1507,8855473044873370222606),(1508,562985691509047338),(1509,105557411618831),(1510,96218408665227),(1511,8929021365024385925136),(1512,1089970077414260850),(1513,1139516821147066461),(1514,8412584591307564245127),(1515,68915892971992665942253714),(1516,837768498281513018),(1517,8412526042313250930856),(1518,98967590600734),(1519,85221816000646),(1520,846779546095444138),(1521,846779546095444141),(1522,76473487157030168680571050),(1523,9335169527061367193780),(1524,864790096045736000),(1525,1135039062660751530),(1526,753681),(1527,105565397917760),(1528,102816283992218),(1529,986399381686542483),(1530,1035945574924869696),(1531,133603548258368),(1532,102816753819818),(1533,101716571013289),(1534,139103388950701),(1535,1116978479696125980),(1536,1117012564556595289),(1537,981886983817895994),(1538,139104396050608),(1539,68725584314394),(1540,73146948904729977818398866),(1541,138553096110173),(1542,58337570707439727687114780),(1543,8855504605810728960144),(1544,1139547611231781052),(1545,869297544769216672),(1546,1094478076094881967),(1547,869297544567840928),(1548,1017933375103950986),(1549,124258371461295),(1550,564558995558641345920847175850),(1551,1121502421899878560),(1552,9150404801458388541468),(1553,132506319184045),(1554,120960977182859),(1555,117112015749264),(1556,544997684567400496),(1557,4464621031976145002543),(1558,1085466478122246174),(1559,65289410570967669760229521),(1560,1139531114798727325),(1561,1139516821147680944),(1562,139104597450940),(1563,8892141388229699272872),(1564,1712220),(1565,9335174003719671251113),(1566,1139543209426755765),(1567,990912328639144093),(1568,138553095594014),(1569,26391433527327),(1570,136349643120727),(1571,117657945710681),(1572,83571004612638),(1573,869295345141883040),(1574,136353804386393),(1575,824239005419749462),(1576,1089954680358510679),(1577,96768768655499),(1578,12281651230),(1579,68727060275217),(1580,7121168376112922632222),(1581,869298643206905886),(1582,65289410679054060817121425),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1586,128104850071694),(1587,1139531666568159420),(1588,8892199938323725557814),(1589,131953609809974),(1590,918845935957803149),(1591,15235178663),(1592,8892357563211104788625),(1593,563013731270271005),(1594,120406858768467),(1597,869298094457921712),(1598,96768767614991),(1599,14942268070955837972498),(1600,1876186),(1601,16175112368),(1602,1135033558256771143),(1603,824258249289425030),(1604,614091105974070521880817033383),(1605,3833835984402119874921965525532815),(1606,792729752087707787),(1607,96768768712870),(1608,9298276032309361516649),(1609,1135043460169924701),(1610,94017908244527),(1611,9150675058121249792105),(1612,564555066033151200969620537478),(1613,8412584591307564245134),(1614,69521647212432485109850214),(1615,1116991675178483832),(1616,9298249001915302977622),(1617,1080981566434181209),(1618,103366643810479),(1619,842273747444818089),(1620,842269899086946439),(1621,1067447680156934282),(1622,68915893012529460567990440),(1623,6789226075725204103318),(1624,1117025214175502509),(1626,8080516165936191045776),(1627,522480785270988887),(1628,124806650757288),(1629,8412557571359201657000),(1630,9298249016208954138736),(1631,986391685037940893),(1632,68727262109756),(1633,9150404784419448447030),(1635,8043694750228364476572),(1636,544999334170386488),(1637,869298094726307985),(1638,1012654900665982928595003260938),(1639,990912328102273181),(1640,73148867505710933844811807),(1642,1085463728873414798),(1643,68915671624569631903293594),(1644,842269348726972551),(1646,1094478076094898346),(1647,18777373889420711876228171802628988962),(1649,66800641758581733673107611),(1650,6899906541816393212043),(1651,846779546565165203),(1652,130304007086184),(1653,1017916331868340363),(1654,1080943078694838302),(1655,544997684231815206),(1656,563016481592803357),(1657,1040437629345456297),(1658,124254478786694),(1659,8080516174183870578843),(1660,8389533725),(1661,8120926295),(1662,544983387358937113),(1663,517946396499173398),(1664,8375664084311025746090),(1665,1139513522210095258),(1666,810742502202212376),(1667,846779546028318867),(1668,1026919682631098536),(1669,792729753094529159),(1670,8892199934474763706503),(1671,1139543212178243760),(1672,69518842685763405895426071),(1673,981870484633411598),(1674,1139544861982597307),(1675,1035926881885814886),(1676,1139516820946329760),(1677,463901001410535438),(1678,1094476967924981783),(1679,40686628233247),(1680,463918595341410335),(1681,391843957598109727),(1682,47832447049745),(1683,544971292731105297),(1684,112434676557185976996626482),(1685,110016824886425472465240108),(1686,62126769537071),(1687,132505849667754),(1688,265742617134940179),(1689,8892294519963012218896),(1690,10994529716347483832364),(1691,1135039063398908045),(1692,75264229273503114548084790),(1693,20605468108575674564080548788530642978),(1694,122406174417886809864421391),(1695,270248416590946333),(1696,1139547611231649980),(1697,869298093920878737),(1698,869297544030847121),(1699,1139543210836107409),(1700,25840603840529),(1701,963817602411536399),(1702,563013729122656301),(1703,14942425704639981224002),(1704,100065222467638),(1705,2515318406498269078394590695325762),(1706,5839020054),(1707,112736502093620529255030818),(1708,963849490866102298),(1709,10994520703100713795622),(1710,15053106169082238533698),(1711,124259512172683),(1712,991305),(1713,7895990152011029422129),(1714,3288653839),(1715,846779546430816403),(1716,10847144907794660253719),(1717,123617129618052973334986786),(1719,76171255823690161120264248),(1720,35737886334993),(1721,7896048723000072126550),(1722,170161290326087660115566784930778454589474),(1723,35737819226129),(1724,2069053383298060412922936460328966),(1725,3154370586),(1726,2535600812171546618370355108315170),(1727,74961296887361746305032252),(1728,73450139612843459836649532),(1729,2213875032562933686298),(1730,16616688732437931716369072554770653190),(1731,62129319895054),(1732,8892294512816187367510),(1733,4206244988613455855630),(1734,463924643527843887),(1735,1135043459901784208),(1736,64684652625860011387723862),(1737,7896075755043331186774),(1738,8966081495708430155833),(1739,960671696029278924051612762146),(1740,562982392370028573),(1741,1085473625216540847),(1742,1810512),(1743,12684107832),(1744,1139543212379472041),(1745,12684107824),(1746,1121528813870096557),(1747,139104395632733),(1748,76473450484243694521901232),(1749,139104395796656),(1750,132504641470601),(1751,62129655119889),(1752,74961296887361746305032240),(1753,16308289622),(1754,9335137994166387826864),(1755,623979815212884694359401136284),(1756,1810545),(1757,2250768520160596942870),(1758,96768767647783),(1759,105564793733142),(1760,6107562013),(1761,963875885252526140),(1762,1819486138248028170),(1763,10884029392041627942946),(1764,7584055313),(1765,1139543209292464297),(1766,72846488436348133047541903),(1767,7584047133),(1768,544965794837422121),(1769,7869874537931530052946568073805858),(1770,16624574905800796888358939),(1771,1135043456009371735),(1772,16107307089),(1773,400868200960679950),(1774,1135043456009175153),(1775,1117024655157944337),(1776,8412670170694258139277),(1777,100059182391311),(1778,47831910178841),(1779,75263602025642968384438417),(1780,68916815340722098231640220),(1781,1139541007517220880),(1782,18777373909230775372745597941398454278),(1783,35737282363409),(1784,139104395591761),(1785,9150404794861318774800),(1786,9150404794861318799407),(1787,981870491076804751),(1788,164713282643592123120496317044953048277026),(1789,8389353489),(1790,15052993575241854238749),(1791,1012665177679282903948303024157),(1792,414381199336103967),(1793,2250768515762013560846),(1794,55616823422429918951276689),(1795,9334989346787019325468),(1796,8121000024),(1797,164713282643592123120496317047152742703138),(1798,66524816048183),(1799,1116992767508578334),(1800,8043744286519219970071),(1801,6107537434),(1802,846779545893945483),(1803,76472675437228434505547921),(1804,119857237680263),(1805,73148055830957290370228255),(1806,626466575550026989830371754123),(1807,2535548816574497813508442351271970),(1808,1089956880120168541),(1809,1103507265045233832),(1810,6863008500583537827867),(1811,8892321549808993648780),(1812,55617266144289887205113992),(1813,139104395690160),(1814,5756032705081943482384),(1815,614054529363309102048473317400),(1816,56631426211878),(1817,1094478076094881946),(1818,122406174399872410482499590),(1819,564566249851307184059699069068),(1820,64684505060910222651138134),(1821,74960116241692341310070841),(1823,1080962878159519856),(1824,15052993575243129356354),(1825,864776896603971648),(1826,1026919682966642856),(1827,1049464069583937707),(1828,9335169527061702779053),(1829,32437673631758),(1830,1139535513248047272),(1831,1135026965348057102),(1832,1139516820744831129),(1833,1080963428250927248),(1834,1085473625417654417),(1835,102258474082319),(1836,963849490866233359),(1837,986399930166952070),(1839,8043618117555973234715),(1840,1139543209829400749),(1841,76471642491624498616574016),(1842,981883686357368922),(1843,1139543212379611305),(1847,8855419042361449504799),(1848,136349643571292),(1849,626466575771405937512113602728),(1850,1135043455740772441),(1851,1085473625686122641),(1852,1135024764043100207),(1853,1135043456009175133),(1854,138548129521752),(1856,963849490866233370),(1857,869295894964707473),(1858,1085473625350676640),(1859,76171477310770961686642748),(1863,124258371461259),(1864,16107307096),(1865,9335137993064527020204),(1867,544997684231733304),(1868,7121240442505469853848),(1870,9298140900131283918875),(1871,1135039057962442833),(1872,133050571571281),(1873,623996742129952887602182029398),(1874,76171255940783751968784440),(1875,623994928298123245590529376284),(1876,1135043454868324445),(1877,12281905238),(1878,8043618171433854951451),(1879,9298276011971684794456),(1880,76171477310785256679997496),(1882,131955757350998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570229,get4 s2570229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b23d4c66d1209 0x21c3d0496d8786 0x12610d804898ef 0x34da63cc25b1955) (w 0x97c478425b84b6 0x26b618389ac91e3 0x392264ec8c91939 0x71c2734cab8156)) (q (w 0x2eae0158baa89cf 0x178a4bccc8312f1 0x71c42645e38b56 0x2ace2d68ab2909b) (w 0x183a306c5ad0c19 0x684606460f8b5a 0x26460d68990981b 0xe0a2bec3bd0af9))) (q (q (w 0x126c5da4cb399c6 0xdfc2da87cc998b 0x309a4bfc97f0bfe 0x2c7444c4c278802) (w 0x3422669c3f11146 0x1f347394cdb849e 0xffc23a8a0a99c3 0x1b9437084f10b1a)) (q (w 0xd1468c4ce38396 0x29c3b580a89a33 0x2a60b28a86814f 0x28f23b5c4171001) (w 0x146435b4d37820e 0x341446c8c9f103e 0xbd4643831e9a0b 0x1ae45128c90990f)))) (q (q (q (w 0x1f940418b7a9923 0x35b6402879f1182 0x38f619083491a09 0x39261df83c3193d) (w 0x39761d783ad193d 0x2f42734c4af187d 0x2d4a735c3af075a 0x355444c4b538762)) (q (w 0x39ce12c87169cdb 0x5b473fc29d0029 0x2eac0cf809a9d13 0x9c4629823307a2) (w 0x70c00a81e504ee 0x5b41a483e90382 0x8cc4bf4e899d12 0x3a2e289887292ff))) (q (q (w 0x363c2cd819d188d 0x28c473d4d8f9bb2 0x129c2cd8599188a 0x363c45a88e50f42) (w 0x2eb2622c3e90546 0xd2c6268d8f033e 0x2eb60b68015188a 0x31345d68eaf193d)) (q (w 0x3a2462283450696 0x2c425d6c16d002a 0x324464b40038006 0x14643d44b118d72) (w 0x220c43f887d10f6 0x21ce44087b110e6 0x31161d782330e2d 0x294c4048d370f8d))))) (q (q (q (q (w 0x3a8c4398b6d1d4e 0x6846c74873989a 0x67c6c7487390e6 0x3774472487390e6) (w 0x31144398e4916db 0x5b400a86a31376 0x1f8a439cbad1d12 0x2eb63e088031a6e)) (q (w 0x25e4641861517b5 0x544b382a5068a 0x1a8c0b6887313ea 0x320c6538cac93eb) (w 0xf8c439816d002a 0x39ec2cb4c9193ea 0x294c58f86d29b1f 0x1b4c2bc8b1e9bbb))) (q (q (w 0x181c6ee4b1f8dae 0x1f1c69b88829bbb 0x377445b87e91012 0xf8c1c489791b1e) (w 0xf8464889af189a 0x25ea6c7c87313ea 0xf0c5ed81e51916 0x320c6c7819f077e)) (q (w 0x324400a86a307c6 0x21cc4fa83e102da 0x363e0a383729917 0x4743b088150efe) (w 0x314c18f821f1756 0x2eae1c4827104ee 0x4ea6d6cdad008d 0x2eac0f58dad063a)))) (q (q (q (w 0x366c17f834d0a16 0x26bc4bc825907a2 0x1a8c64581a1033a 0xf841f18c91002a) (w 0xc76439816d13ea 0xa5c14e89bb12fd 0xfb2439c9bb188a 0x544dd8873188a)) (q (w 0x21ce0b6831d0d46 0xa7419083451a09 0x24245b649f5852e 0x17fa484c2a30d46) (w 0x240c12682591376 0x28341f683d1049a 0x241464e43d19212 0xefc71f8c9f11b2))) (q (q (w 0xf4462689f507d6 0x240e3518297053a 0x236464e85131209 0x274c5b3880b193e) (w 0xa5c35189031596 0x38f2405c3d1053a 0xfb41f783c30696 0x21cc1e8880b141a)) (q (w 0xd2e18e816d002a 0x30da1e8cb111d61 0x3a1400a82a5141a 0x96412687349017) (w 0x72415583ed002a 0x5b418e834b1016 0x1f8469b8800863b 0xd2e457887b0f7e)))))) (q (q (q (q (q (w 0x1cd64588bad10f9 0x22043f38d37100d 0x1f4a439c8b50f8a 0x1e4a481c88314a6) (w 0x22da484c7d918ae 0xf0c4a449f58a26 0x1a9434f831c8787 0x25264f28826863b)) (q (w 0x220c3f48e4b1011 0x2b2e0b6801493cb 0x139c4bf829d194d 0xc7456589bb0766) (w 0x1bc23f497f8d3e 0x2c461e08c7a80df 0x2db640f8513193d 0x4346fe807d0de9))) (q (q (w 0x28f46ef81950226 0x201c3d08511028e 0x229446988810fce 0x3ad203ec8b5106a) (w 0x25ec03d834b1b0e 0xf0439a8c4d0c32 0x139c0d182a307d2 0xd2e18e897f1596)) (q (w 0xd2c5838c4d1d21 0x3a5c68b434b863a 0xd141a48e3f193e 0x139c626834b0642) (w 0x6847484345863a 0x129c6a94349868a 0x226445588af0f26 0x1f428d85210a26)))) (q (q (q (w 0xd2e65188e480fb 0x6840ce834900fa 0xc744bf86c7068a 0xd16745888080fb) (w 0xfba03ec69f00f9 0xa8c7484349853a 0x327c74b832107de 0x252c6258e3f1a2e)) (q (w 0xc7403e8d191596 0xc744a58d1916da 0x1f6565807d1896 0x139e36084070ff5) (w 0x17f203ec6a500f9 0x25ec30881011b9a 0x1a7c5ed880b1376 0xa944fd8c831622))) (q (q (w 0xc7403e8acb04be 0x1ea443f407d8d46 0xc76441887d10f6 0x1c5a30cc1e518a5) (w 0xcec48a46c18366 0x206419d87aa8e6b 0x25ee10681f29017 0x224444b87a91125)) (q (w 0x11645d247a9911e 0x2b2e12c8b7692ff 0x353c41b8b4d07b5 0x1acc2ec85971aba) (w 0x3a94583c339066a 0x232c47388db197a 0x5451b882d1142 0x1b6a588c07d0f52))))) (q (q (q (q (w 0x1dda5d5c231137e 0x8cc2ff87171596 0x2c4451b8acb9756 0x35d46154b119376) (w 0x226445789151682 0x1a945f789f5103a 0x54290851b0a26 0x1a941a54bab80fa)) (q (w 0x2eae5888bab175b 0x17543c18d750d69 0x22644578ca11682 0x1a945f789f5103a) (w 0x148428d851300fa 0x26ec5888bab1596 0x1a940ac47838d3e 0x18ac3694acb8a26))) (q (q (w 0x23741c88a690cda 0xe341ed4b1191c2 0x1d0c3a281b91602 0x23d447b890509c6) (w 0x128c7048b110baa 0x165c19c8335093e 0x1ea418e83d10b36 0x20aa588c07d0f06)) (q (w 0x15c435986d3151a 0xf4457d83350aea 0x32f446d88a1105a 0x1ea4473839111c6) (w 0x1e0c18e8b1100fa 0xc7403e8aca863b 0x387218ec69f0f06 0x38721e8c3830776)))) (q (q (q (w 0x28da116c3d1045a 0x1e0e03e83d197de 0x1f8445e84bd11b9 0x20a444f88c71002) (w 0xa1c6d18b2c897b 0x25fa546c0150f53 0x2eae3528b118016 0x6ca546ca8d0f05)) (q (w 0x30ae1c1838105b6 0x1e0c1438a8d1b46 0x26ec4de4783802a 0x19634f8065137b) (w 0x2e6a546c69f1755 0x386c3fc4125824a 0x5a434f86a51737 0x2e6a5d5c01502c2))) (q (q (w 0x313c352816702ba 0x144c3c18bab0d3e 0x2cb23c1c015146e 0x200c5468cd1077a) (w 0x1e0c18e80150d3e 0x274382859a951b 0x286403c83db1406 0x29444bd880319a2)) (q (w 0xd3c08e831f0d3e 0xeec6848b3d0f82 0x340c1a58389077a 0xb6c3528c2b070e) (w 0xc7400a8a8d0eee 0x1e0c466807d1122 0x200c34f8cd080f3 0x540b0816912f7))))))) (q (q (q (q (q (q (w 0x59c0ae897a9407 0x5403c8a030eee 0x2b2c51b40798f06 0x248614389208f07) (w 0x1f43c1497b8932 0x2a362c284349407 0x2cb6076819b0269 0x1f41e8897b0029)) (q (w 0x30de73780149757 0xe3c5cb826106e5 0x2efc622c7e3032a 0x30dc22c855f0b0a) (w 0x1f444880151006 0x2eac03c831d10fa 0x312e7378802986f 0x31144014c7b802a))) (q (q (w 0x224400a8c7b02c6 0x1f461b814110fa 0x165a61bc0791756 0x562622c9171596) (w 0x157422684cb1a42 0x2b2c2cb85650abe 0x1ddc03e8c4b1006 0x5046bd88029897)) (q (w 0x1e400a8c371896 0x33aa03ccbab11b6 0x16d41164bab83ca 0x8c467585ff03ca) (w 0x8c41c382dd1376 0xf6c1248c2885bb 0x138c3a28b010dee 0x3a5c4828339066a)))) (q (q (q (w 0x38242ea88f511ee 0x5ce6ab817291ef 0x10d216ec2dd1405 0x8d46af44358aca) (w 0xc7261bc9bb1407 0x23da16ec07905ba 0x166c2cb849f0946 0xb7603282dc91ef)) (q (w 0xf640078321195d 0x49468183890776 0x1edc45682db1856 0x144c29286a51272) (w 0x49603e83d111ee 0x165c14684a31631 0x22ba1e8c3db0b36 0x7e41e885130d4a))) (q (q (w 0xef41dd8d090fc2 0x30ac1c38d030712 0x223c464876305b6 0x494414889f118e) (w 0xc7403e878300fa 0xe1a092c2dd00f2 0x313a1e8c23305b6 0x20643b188f70a26)) (q (w 0x2c6672188889193 0x46a47bc8f70b2e 0x64c4ac80190dfe 0x1f643fc8e1316f6) (w 0x148435288a91156 0x23dc28985250a36 0x46e18385d511ea 0x15b43528cfb115d))))) (q (q (q (q (w 0x57408d88bd0fc2 0x2324062814102ce 0x1e0c092807d05ba 0x16142ae411b80fa) (w 0xb761de8c2a824b 0x7941ed827b18a5 0x8c41c1822d0712 0x1bd452687448dff)) (q (w 0x20aa3c1c019021a 0x2cf45a586b9071a 0x382c1ee48c98676 0x28605084a507b6) (w 0x2fc078829f1c7d 0x1b40cd81871c2e 0x23243e080a10f3a 0x166c2b285670926))) (q (q (w 0x232c450882d0b2e 0xe3411248f580f6 0x1bd4064837106ea 0x14843a187450e3e) (w 0x6462288f50a36 0x23fc0ab891d1c26 0x2284416825f117e 0x1bfc43e804b1196)) (q (w 0x23d603e8891119a 0x256400c80c90dcd 0x28f42b9819506e2 0x20b43f18bbf071e) (w 0x21f440188cb1142 0x66c02080ba91ef 0x102c35b833b0f82 0x5bc3ae84d509c6)))) (q (q (q (w 0x115c6ec8d6111ee 0x11942af806300ba 0x165c2cd85650926 0x12c46688cb1142) (w 0x1a7461b44578a86 0x1bfc47a84570696 0x233403e88910d8e 0x1e222bc80311b6)) (q (w 0x1bfe08d877707a2 0x38fc190803f1659 0x6241c483c907b2 0x1e74076819b1c2e) (w 0x3f446480a10f82 0x245c47f891d0ace 0x232c450882d117e 0x165c2cd84650aca))) (q (q (w 0x132c53688b08143 0x1594050855d095e 0x1f44488acb0b2e 0x115c37f887d0eee) (w 0x200c46d8079063a 0x19603280798236 0x165a050c38915cd 0xc760ae8167122e)) (q (w 0x20b4458808b0f05 0x384c0c988cb1142 0x159c3528195117e 0x50440188bf0b2e) (w 0x115e08d8079175a 0x1bfe0dc80191c69 0xcd419c823d032a 0x64c5cb83d906e6)))))) (q (q (q (q (q (w 0x115c0af87e3071e 0x3145d6831d10fa 0x1f444880650eee 0x200c46588a1105a) (w 0x19603c81410236 0x1e647287a910a5 0x1e469683891855 0x23b203cc8e510a6)) (q (w 0xc76143811b94d2 0x22044298709100d 0x2e5c3f38a8d1186 0x22544728853050e) (w 0x214c18e888100fa 0x225403c888111ca 0x34aa18ec06500fa 0x34f43b981b90bae))) (q (q (w 0x201c0ab891d1c26 0x31446988a5106a 0x34b41c5838d08d2 0x225442982871102) (w 0x2a2445a445780fa 0x2d7c2ae844d0996 0x23b422b88c30b0a 0xa1c5cb84690fce)) (q (w 0x220403e889510a6 0x239403c831d0022 0x1f4032889511be 0xc762b58adc80f3) (w 0x7941168cd71cf5 0x1e8404b8add04de 0xe241ed827b0526 0x1f444a88d50706)))) (q (q (q (w 0x1e4118806511ca 0xb7418e88ec84df 0xc764728dcf0fce 0xb9c18f81e5001d) (w 0x2a643e28341023a 0xc843528807116a 0xf6c1ec828d0522 0x30ac1c383890452)) (q (w 0x2354183831d1186 0xb6c03e889511ca 0x1e4032826f0022 0x29345588a8880f3) (w 0x647558add0ace 0x230c4038901123a 0x1e444088d3106a 0x1e603288e511be))) (q (q (w 0x293420b81ff0e91 0x28dc56e84dd0932 0x1e421a8adc823b 0x1bda03cc06511ca) (w 0x64283426f871a 0x2b74286854508a2 0x293420b8bb51512 0x20d44618499146e)) (q (w 0x1e400880c511a6 0x19447288df116a 0x1e42a1811c80f3 0x237c46988a5116a) (w 0x1e6352806511ca 0x22d40c981131bd9 0x1a9446988a5106a 0x201c3f388c30ada))))) (q (q (q (q (w 0x194472816102d2 0x47603c804b0282 0xc7625185110b35 0x44c08685670e75) (w 0x384c40389011c02 0x234c45288351186 0x220418e804b0282 0xa341488e2e886b)) (q (w 0x2e5c1b883d908af 0x201c3f38a23071e 0x50445a843502c6 0xc1c08e86a51102) (w 0x1f4032889511ca 0x13f445a411d80f2 0x230c2b686a5086b 0x5740b388070fce))) (q (q (w 0x19408e80110282 0xe2c16744fd80f2 0x15441b98375096e 0x1cac37a805300a2) (w 0x44c2b387430e8a 0x201c4808435123a 0x20d445a8e13063a 0x3140a088d3114a)) (q (w 0xc1c35288c31102 0x4403e889511ca 0x19427e8079023a 0xdc40968456859f) (w 0xe3c4398b9707b2 0x57c35288810fce 0x47400884fd059e 0x19444a88e5060e)))) (q (q (q (w 0x19603c814100fa 0x1a3402d84f50319 0x1b8c1c1838105f2 0x165c73e8565077a) (w 0x201428987ce80b7 0x292c40087fb0ff2 0x2f046db40798d4a 0x8dc4e583870706)) (q (w 0x292c4dd807d023b 0x1bd420a8e40859f 0x44c0868b1d0b2e 0x224c44385131636) (w 0x22144458817111e 0x6b40d78654863b 0x10543a286f5086b 0x2c6c58e8113021a))) (q (q (w 0x66c05f4415896e 0x296402d84931cf2 0x15ac743405b8b36 0x9ec02d851313ea) (w 0x54025831d07b6 0x16c150827480b7 0x16d41c4805d001a 0x271c3028bc119ca)) (q (w 0x8dc2ff89b11396 0x1e4032807d059e 0x19202dca4b1376 0x1f452589bb023a) (w 0x231433686d280f3 0x26c44e586070712 0x230403c82370bfe 0x19452589bb00b6)))))))) (q (q (q (q (q (q (q (w 0x1e604b8cd480b7 0x321a02dc6a500b5 0x2d243ea411d931e 0x225c5f78a58859f) (w 0xf6c6fc83d8863b 0x12dc2808389084e 0x22dc47588391856 0x334c70485670ad2)) (q (w 0x115e2cb859b14b2 0x22ac650856b0e7d 0x14844fa84fd9132 0xc7422b85130a36) (w 0x9ec703431d802a 0xb3c2b6849307b6 0x2e6a167c5970b36 0x30ac1c482cf0a26))) (q (q (w 0x194312831d05ba 0x1f402d86a5002a 0x8cc0da8386859f 0x16c16782dd87a2) (w 0x2c1c51242cf8d3e 0x1004505431d8cda 0xc744628611158e 0x165c2cd85650926)) (q (w 0x211c35288a90a26 0x208445c889b00ca 0x1f444488bd1176 0x16c16e82cf1182) (w 0x2154749405b8d3e 0x115e47587e5059f 0x1f3c64282cf0979 0x144c4dd8457163a)))) (q (q (q (w 0x29642cb85650ada 0x1a940ac8513002a 0xb3e032805b00fa 0x39f222bc3391ae1) (w 0x1e435281590a26 0x26ec16782351396 0xb3e02d806500fa 0x6ac0d683751025)) (q (w 0x27545158932835b 0x165c2cd85650926 0xb3e34f82ce897b 0x2c722a2c2a10c31) (w 0x144c52c88eb190a 0x272c126884c8c33 0x18640ac472b9d26 0x116a30cc07d00b6))) (q (q (w 0x1cfe30885fd162a 0x1cfc3b9c46f08b5 0x1864308873f8bfa 0x1a944dd8065059e) (w 0x12f446242cf8d3e 0x1b4c123882a8c33 0xe445348b410d66 0x165c23285710cda)) (q (w 0x222430c87838b36 0x22f4410889b00fa 0x56428988c110ea 0x9c230cc06500fa) (w 0x18623d4c2a103ca 0x1a7c352805b059e 0x272c1268e9280b7 0x1a40058ba4859f))))) (q (q (q (q (w 0x18665978c2a80d3 0x193c3ea85651cd1 0xb72423ca530b2e 0x14021e8c3d112fe) (w 0x30fc35984af0b76 0x165c42387d50aca 0x224c336888714a6 0x1f4447805b0d4a)) (q (w 0x211e03e889717de 0x19b445188311af9 0x21ce642850090ab 0x1acc36985d30c81) (w 0x30ac03483828c83 0x1ce418e876480d3 0xc763ab8763034e 0x7cc1078a510c7d))) (q (q (w 0x157c06f85f9063e 0x1b5419085650aba 0xb6c1c3866d07b2 0xa0c42a864083e7) (w 0xf6c249827b04fa 0xc740f988cf0b36 0x12bc43941f3802a 0x22dc2cb85650aba)) (q (w 0x1a41c48b1103e6 0x211c02d806507a2 0xb141ed41f38d4a 0x32845a083890daa) (w 0x1a440e88991156 0x1a94290851313ea 0x16c42381f3002a 0xb741198d5e83e7)))) (q (q (q (w 0x7ce02d89bb03e6 0xb160f984bd00c9 0x1bdc6fe8df10b31 0x9f414183d9066a) (w 0x22ac1c483db04f6 0x15f440e88990fb2 0x1a94290851300d2 0x1f4162801517de)) (q (w 0x1a603281f300b6 0xf420f9c6dd1b51 0x1a602d80690d4a 0x11640ac84cb1015) (w 0x16ec19f8501025a 0x1ccc4d5864f0586 0x15742af8745095e 0x15d42b8842f0bb6))) (q (q (w 0x165c2cd86b30aca 0x19b44458885144a 0x2fbc44b888f10de 0x1bda162c3071126) (w 0xfdc6ae88371552 0x10bc257864f035e 0xce43598e090aba 0x166c5128565066a)) (q (w 0x2cb218ec66d0b2e 0x3a8406f84c70e3a 0x1f0c19084590eca 0x2cf41ec855d0abe) (w 0x166c52985650fca 0x21fc1c888d10b2e 0xb144dd8a79063a 0x132c4398158858b)))))) (q (q (q (q (q (w 0x157c25784591282 0xb142cb85650aba 0x1f4032805b00d2 0x16e034807d1596) (w 0x12f2162c2f916b9 0x16c35281590a26 0x16e034807d00ca 0x1a621c843d0275)) (q (w 0x8b202dc69f00b5 0x10c225431d8a8a 0x15e43ea40438be2 0x12dc603433f912e) (w 0x208c3b289411272 0x574605859687a3 0x26ec4df814107a2 0x148427e88a887a3))) (q (q (w 0xf444fa85130a36 0x16c03286250d4a 0x10f61d28cf087a3 0x1dfc3b289411032) (w 0x26fc1e8816502ce 0xf464dd805b00fa 0x10541b3c4b706cd 0x159c66988e111d6)) (q (w 0x1e0c49f441594b2 0x226c45e88c1118a 0x31040ca8bb9082a 0x166c60584651c12) (w 0x5640a081ad0b2e 0x12f611e8924882b 0x16c03e83d10829 0xf4403e8acb0d4a)))) (q (q (q (w 0x1d8c0d38782882b 0x1d944a088190e72 0x34f44f241a7902a 0x2c7c14a88a71012) (w 0x1c1c0dc860d0e4a 0x27c11e82e90672 0xdcc1ed837107b2 0x11947048973067a)) (q (w 0x165c2cd8903067e 0x69c062815f035a 0x2b2c4dd89bf0282 0x189403e83d1082a) (w 0x6ca0d3c05b00ca 0x2f9a0d6c9cb137e 0x18444e5837919c6 0x26ec0d6815d1376))) (q (q (w 0xcf60d3805b00ca 0x16c19e81670359 0x6b603281a71376 0x16c30889bf0e7d) (w 0xcf603281a71376 0xdc372815f0799 0x17f409485570366 0x18444e5872b137e)) (q (w 0x26ec0d381ad067a 0x1a7c02d806500fa 0x4a625d84b280b7 0x2934227850d12b1) (w 0x44c3738d210f9e 0x20d445a8bb7021a 0x23a402588d3114a 0x201c46186a511be))))) (q (q (q (q (w 0x16c429805b0022 0x6b62268d20834f 0x4435288b5174a 0x26da19ec8df10a6) (w 0x1cac22c88ed1d52 0x19419e888106d6 0x201c46988a5106a 0x214c008807d112a)) (q (w 0x1a7c0d3805b1376 0x23b46fd87a0834f 0x2354118831d00f2 0x2ce43d040799186) (w 0x1e444081571476 0x69c00888071186 0x26ec501805b00ca 0x1a7c0d3805b0022))) (q (q (w 0x1e04538850680f3 0x1f3c52684170a1a 0x20d44748eab096e 0x31440388df11a6) (w 0x1a7c02d88c300f2 0x10142388a5480f3 0x16cc2da863c834f 0xcf626589ea863b)) (q (w 0x342208cc9ad0231 0x331c302436b8556 0x6f60de86c087a3 0x6f220ac3a515f5) (w 0x1a4c57b41bd836e 0x11c606c80f8889f 0x1e8a259c7b310b1 0xefc55144bb810a)))) (q (q (q (w 0x165c53983d889fb 0x17c60ec826c8a8b 0x190c2f7861517b9 0x11d440d46418c8a) (w 0x22fa23ac46f099e 0xd641a444cf8932 0x1b0613d8c828693 0x2bfa38ec2a704ed)) (q (w 0x1264401472587fe 0x1ce63ba88ee8e67 0x224239fc19f1a85 0x2cc41ee47579232) (w 0x1dd604a85f08ec7 0x1dfe3cd81d90f19 0x2f2c44785f110b1 0x202e24d8a748f07))) (q (q (w 0x5840ae81b3154d 0xab41598bd8902b 0x5840ae81b69037 0x208e0ce8362836f) (w 0xf6413d838917c1 0x236c0ec8866908f 0x21563ba880290a7 0xea2439c8db10ce)) (q (w 0x211c1ee489b85e2 0xdae158836a908f 0x2f8416c829d0f99 0xecc4ae823315fa) (w 0x2a4c08c87f0914f 0x200453d88648233 0xac0fa48c9915e 0xd6c1aa8bda91df))))))) (q (q (q (q (q (q (w 0x9c45b9827491eb 0x217468d88ae91ef 0xecc1aa8af69207 0x2140cb49179866) (w 0x249611983d09233 0x1d1249fc22904b9 0x323a28ec51d0a46 0x11ac31949418532)) (q (w 0x2012235c49f0b32 0x254247497f812a 0x1be30f806e935b 0x26de24a85690b31) (w 0x3a824f2c49911c5 0x15c37a4a23813e 0x28ae2cc848d1aba 0x65a525c16519ad))) (q (q (w 0x33c39d4a4d8106 0x7f45c74a5189b2 0x9a40638055003e 0xbb40cb819504d6) (w 0x29ce2bc8c7294e3 0xf6a2f1c2070bc5 0x1652538c3dd14e2 0x1a5446e4a758a26)) (q (w 0xd641a98bd0951b 0x2aa67028bd09533 0x30a558c00b1919 0x1cc565c1870266) (w 0x2c1e10f837295ff 0x23ea588c5f90dc9 0x90c37b48fb8512 0x2cbe4ef85fe963f)))) (q (q (q (w 0x32ec138899304f1 0x306218dc2310636 0xa448749939376 0x2d2602d88949673) (w 0x2a025aec4b70a99 0x15425afc4ab0952 0xbec3714b73896e 0x2e3e35f880685f7)) (q (w 0x2e5e00680091931 0x2d6e5cb822b16b5 0x21f25cdcbf915ed 0x9041b94ba5858e) (w 0x2cc42594bad8492 0x2ee616383168967 0x1fba603c90f0029 0x18dc36247ef8c3a))) (q (q (w 0x30ae4a786e28c6f 0x13da61bc4b70a0d 0xbfe17f81bf098e 0x29fa263c6110865) (w 0x2f8a236c5fd08da 0x9343724a7f8536 0x2f8e30e89cb08ea 0x26a5d7cc39175d)) (q (w 0x19c3b94c398056 0x247e48f83dc80cf 0x15440cc84870a0d 0x2f8460e83ee890f) (w 0x365260ec233054a 0x1a544a64c458d3e 0x2b0c40f4c4b8d46 0x362413881e90b9a))))) (q (q (q (q (w 0xe406045cd8466 0x35cc6b34ac38132 0x5b44224c4f9272 0x5b60ac804d13a6) (w 0x24ee01e81211275 0x64a4e9cae70269 0xf44e98ae781fa 0xed40bd8887103e)) (q (w 0x1fe41c483b10772 0x1fe20bdcd730282 0x29624e9c14115ce 0x22c3d64c738a16) (w 0xf645a083a30dde 0x22d444c881d1156 0x7e442e832106be 0x5043fc81950326))) (q (q (w 0x321612386d698f7 0x221c63d8c730279 0x22a44e98d73007a 0x296a63dc16d02ca) (w 0x319c29c4c8786b2 0x1fe221cc4390b0e 0x5e409b4c679ab2 0xcc63380b90872)) (q (w 0x1fe4456819500f6 0x35cc01e817b0282 0xd7c105821102da 0x321c63d88b713a6) (w 0x14a4061443982da 0x16444584c679162 0x142c4568aef0c36 0x22d44a686b69917)))) (q (q (q (w 0x1ec0ca4c8b9916 0x322a646c1410ff2 0x1b9409e87930a16 0x4d40be86e30cd6) (w 0x35cc01e89d30872 0x321c63d88b702f6 0x10fc58b4c8b82da 0x1b946468c8b0176)) (q (w 0x4f4079817902fa 0x31ec45b8439026a 0x22b401e89d3190e 0xf60b6817b1ae6) (w 0x3c40bc83cf103d 0x1b0c17e8360879f 0x188447c80c28873 0x3c40bc881f04aa))) (q (q (w 0x2b9c09a443f915a 0x5042768439087e 0x10fc52f86e2887f 0x10fe2858d730072) (w 0x10fc276cc73116d 0x5ec0b288a90ff2 0x4da21fc16d007a 0x64c03d80fd079e)) (q (w 0x22c21e7c141032a 0x10fc1e746219ac6 0x35cc01c803d0ff2 0xc841ee43cf82da) (w 0x504573813d087f 0x221a361cd730072 0x1b94276443f887e 0x10fc4e9813502fa)))))) (q (q (q (q (q (w 0x59445487f90d86 0x5b46b9803902f6 0x18820bec3cf110e 0x207c061893f09c2) (w 0x22b407980f102f2 0x10fe13d8d730072 0x4d421c86e109d9 0xe40b288a913a6)) (q (w 0xf3c0be843f1ae6 0x5b40bd803d110e 0x10e457381368873 0x221c1e7817d087e) (w 0xf40bd81410ff2 0x5b60b68d730072 0x5b449b8b67103d 0xee471c403d807a))) (q (q (w 0x5ee0cd803c82db 0x65a057c0af1c6d 0x1ec3fc813701fa 0x138433c88b082fb) (w 0x30c42288b5079f 0x1b404b835f0422 0x22b409581bb027a 0x134643888710ba)) (q (w 0xfc0be80ed01e6 0x112c6f044398336 0x86445a83cf0186 0x211409e835f0422) (w 0x10e404c8029005a 0x2174456817d01e6 0x321c443803f0336 0x22ac538417d809a)))) (q (q (q (w 0x221c1e7c899103a 0x30a21cc04d190e 0x138221fc0730952 0x2be0cd80af01e6) (w 0x2bc32285d30d71 0x10fc57788b5129a 0x321c01f819b115a 0x5f4285817b009a)) (q (w 0x22d44a6862c815f 0x221c456807315de 0x5f4285804d190e 0x30a057c0af1162) (w 0xfc0cd80af0eb6 0x61a057c17d0a16 0x10e4422417d81da 0x1ec057827b053e))) (q (q (w 0x25453840af8ff2 0x25343498c088873 0x13469689150712 0x1d6c06044a9910e) (w 0x66c51b88b10a52 0x13b6057803f0386 0xf641c48d9d0311 0xc8410880c10926)) (q (w 0x221c01f819b027e 0x2bc0bd804d190e 0xca310c4ed0a16 0x1cc0dd840b086e) (w 0x84410580b900da 0x3cc01f819b0262 0x1cc508413181da 0x211205cc0b9043a))))) (q (q (q (q (w 0xbc05c829f0952 0x22c4098813d0256 0x70c0cd88ad09c2 0x5ec01f804d190e) (w 0x3cc276850b015e 0x112a05cc62101da 0x4f40dd840b0062 0x84410a806d00e6)) (q (w 0x3b405c80c10176 0x13b4285862101e6 0xfc0cd88ad015e 0xc40b68b588063) (w 0x2be0cd803d009a 0x6140768e151271 0x134018816d00e2 0x2a0a05cc19b007a))) (q (q (w 0x1b4627412b8aca 0xf440f80f1030a 0x134018816d0336 0x2edc3fc40b98172) (w 0x2bc07e88450263 0x138456e88b0815f 0x1c40c580bb0aca 0x22b407980f1103e)) (q (w 0x4ac09b41bb8336 0xe405781bb0312 0x134018816d0172 0x4da01ec19b007a) (w 0x6142b280ad1506 0xc40b6819b0312 0x2b6057803d009a 0x1664249849918cd)))) (q (q (q (w 0x1841c140af8072 0x62c2b280af1272 0x3b4078881f00e2 0x5b401e817b015a) (w 0xc6026819b0062 0xa5c5f0403d8f6e 0x207a056c229075e 0xfa2057c3ad075e)) (q (w 0x23bc13840b986aa 0xac0fb413784ea 0x61605783ea82f7 0x6120ddcbbd1089) (w 0x9aa0c2c3ef055e 0x21740ec8887050e 0x33e445b41f7908a 0x1f64481827b1866))) (q (q (w 0x1340fb8185033e 0x7de0dd88450b72 0x1e4c21bc28904d5 0x211442e81d903ee) (w 0x315c3ec41bb8376 0x1fe40cb811914b6 0x211472c8793009a 0x112e10f826883ef)) (q (w 0x30cc1d98e5315ee 0x396414481f7116e 0x1a6c42286250f26 0x6ee0dd88af009a) (w 0x2eda0fbc1410325 0x6140d084a98232 0x1fe4422804d0376 0x1f64194803c830b))))))))) (q (q (q (q (q (q (q (q (w 0xf642e897507ba 0x221c14383cf0ff1 0x211404a8845030a 0x245442241858ff2) (w 0x35120ddc1850642 0x2f9a1e7c9570342 0x10da276cb9b049e 0xf3c21bc7931cb2)) (q (w 0x22bc0ec84a90d8e 0x614422885d0d36 0xf3e02681bb110e 0x188608c899f032d) (w 0xd741a984ed12ad 0x1b1c0c283cf0c42 0x1340dd88870766 0x9546088b9a8377))) (q (q (w 0x6ec3fc43cf8496 0x13b61a98d908377 0x10da310c4a90ff1 0x396413544378342) (w 0xfb46a2827b0d87 0x13b40268845086e 0x6844844437830a 0x2e6c72283ed1b26)) (q (w 0x10dc0ec88af0d36 0x22b442e835306b2 0x6ec45b8185108a 0x311c5124437809a) (w 0x23be08c83148eb7 0x10de42284370c41 0x13b419088ef10b9 0x6140268437075e)))) (q (q (q (w 0x1a6c3ad88b291f3 0x22d447c81d9115e 0xebc0578c1f09da 0x13421b83df07c2) (w 0x614190884510ba 0x221a0ddc1bb116e 0x61419081bb122a 0x3243784185908a)) (q (w 0xc4418a82eb0377 0xf74148828d07b2 0xebe455881d06ca 0xeba1efc233108d) (w 0x13442e88b3188a 0x27742ff43af910e 0x10de4ee871687c3 0x2bdc1288c4b026d))) (q (q (w 0x8cc21b81c70382 0x253402681850c4a 0x1ce21d7c3af0c8e 0x291c31a82471602) (w 0x12642cd849d0862 0x207445585730aee 0x1b1c191832b1132 0x221c42e8329075e)) (q (w 0x36ba21bc7d915ba 0xa4c1ed83a90492 0x10dc0b780310f26 0xc8c3db83af0d8e) (w 0x20744558329064e 0x221c026836510ba 0x1340c2888707be 0xebe0d08d428493))))) (q (q (q (q (w 0x129c6e48bd30c65 0x269c2ce8cee886f 0x1a6c45388af0e2e 0x2b411986250c8e) (w 0x1bc60268249030a 0x2bc38b8cf31375 0x1ce605682330766 0x1d6e0a08a3b0ff1)) (q (w 0x2f84151879316b2 0x61437887390466 0x926124804d0c4a 0x2d640a081950ff1) (w 0x243c138807b12aa 0x61412f83650466 0x1bc612481cf009a 0x2bd43498da315ed))) (q (q (w 0x9c413d86f1110e 0x9240e7804d0466 0x27745f54739830a 0x73c11982710c4a) (w 0x23e602681850492 0x1b745ac85571831 0x8cc2ff860519d6 0x61447c873913ba)) (q (w 0x92612481cf009a 0x221c124894d07bd 0x61602681850de2 0x9261db8a390dc1) (w 0x2f9a378c2331395 0x81455b470b8e16 0x22c4378804c8e73 0x16e44ce48f9830a)))) (q (q (q (w 0x24264a686b49207 0x174c31c8be1015e 0x1aa40c288b1009a 0x38c2ab89ea926f) (w 0xbd449c845b1666 0x258c5f0802b138e 0x2ec4302863b139a 0x221a071c2330bfe)) (q (w 0x1aa413d82a51b62 0x191249fc1851162 0x7a440f893701c6 0x308c11985ff127e) (w 0x38e0c288b1009a 0x1aa4443894d1451 0x24263548908926f 0x23e44818ca101c5))) (q (q (w 0xfbc0598cf481c7 0x9d46868bfb0c8a 0x8cc152813711ee 0x614458804d11f3) (w 0x221c1ef804c9207 0x38c48186a9129a 0x2bbc5ca87b69207 0x2fe451c86390d8a)) (q (w 0x9ec4568bb10bfe 0x22d445882331b12 0x267e226848c92c7 0x1ec4e9c6050926) (w 0x22c447b82750c8a 0x221c4b18233030a 0x38c0c2804d10ba 0x22c402688f91206)))))) (q (q (q (q (q (w 0x22d2071c0e3030a 0x33dc39048f9927e 0xbd43ec8b330daa 0x23e45f0838902da) (w 0x22d40e188b71942 0x22c44dd85cd0d2a 0x1340718233030a 0x1c8430882488e43)) (q (w 0x38c4dd85cd0466 0x38e0c288b1009a 0x2c342e6c3891b85 0x2f9440f8af71b42) (w 0x184402689bb0492 0x36aa390c1851162 0x2a3c21984e1056e 0x22b440f8685129a))) (q (q (w 0x1b8437284f1110e 0x23e60c288b10c22 0x221c1598def0f25 0x207c1db88f89207) (w 0x240c6d048f9809a 0x22c4071884511f2 0x8bc10f89bb030a 0x1e4a390c04d0e42)) (q (w 0xbe415a8d030eb6 0x34543858be71866 0x184439080ab0766 0x1c860c288b1009a) (w 0x61445885cb0c79 0x3284328475b9376 0xdfc34a82bd116a 0x26ec2ce88b30bee)))) (q (q (q (w 0x2aaa481c04d0e42 0x1f645b387b7189a 0x3a0249fc6a90af2 0x24fc2cc49638282) (w 0x267424988b71942 0x16e442e89030eb6 0x207a3adc7211376 0x2bdc11785f7161a)) (q (w 0x26ec0c288b10eb6 0x3284369475b809a 0x2c3434a8607116a 0x1343ad8389015e) (w 0x22dc4dd81851162 0x349c3c9475b8e42 0x311c49fc0311207 0xcac07188450d6e))) (q (q (w 0x32843ad888710ba 0x22dc53987d90e42 0x1c84650875b110e 0x1c864dd85b9133a) (w 0xca428e883707b1 0x15e43ec80310f6e 0x226440e88ab0aea 0x28431b475b90ba)) (q (w 0x37f231bc6830dc6 0xf6401887d91bfe 0x22d44a68c4d1ac2 0x9f43ad88b70c6e) (w 0x226440e88ab0506 0x22c445684e1108a 0xf542858565030a 0x22dc31b88b4933b))))) (q (q (q (q (w 0x21744ce803d1392 0x16642b288ad09c2 0x614458859b0a16 0x313231bc0e30926) (w 0x30cc0558cab0d22 0x1f640b280b4933b 0x22dc2b585791152 0x18dc44382b5133a)) (q (w 0x1342cc859b0aca 0x2d624981851162 0x5941c08b230ac1 0x15e445487d90762) (w 0x309c2cc85650ad6 0x123422688b70926 0x15862498793010e 0x18ec2b289ed103d))) (q (q (w 0x32ac4ce85990562 0x158624988b10ac2 0x5a31bc9f7115d 0x1be41428d77172a) (w 0x10a42b08745110e 0x16642cd84dd08c2 0x1e4c043848d091e 0x2264455804d016a)) (q (w 0x38c422818510ba 0x21c69940178926 0x9ec10a826911f2 0x404499821f045e) (w 0x614458804d1396 0x2d607188450e42 0xad42b0ce5904d1 0x35bc45a463b84f6)))) (q (q (q (w 0x2bc1f4832106aa 0x32844cd46f9903e 0x17bc10c88b507d2 0x1be645b85d30df2) (w 0x18ec32186070c8a 0x22a665089088c77 0x3f43db80390065 0x24e418883170652)) (q (w 0x1e4c5d080c50592 0x24c043828304fa 0x99c2e2807b011a 0x17c421181f105ce) (w 0x179c2f6881f03b2 0x22a445a85ef12d6 0x614458885d0ba6 0x221c07188451166))) (q (q (w 0x158601e856091f3 0x221c47c864504f6 0x87c11b822f0c76 0x22dc0c288b1009a) (w 0x5c0718845016a 0x38c2b088448c77 0x1a1c2c784f68ac3 0x102c0188aef01ea)) (q (w 0x17bc2f68049103e 0x17445a84d3017a 0x1400589c708b2 0x1e4c2e988f91152) (w 0x158413d82850c8a 0x211405a88b7115a 0x22c45e0801701c6 0x18ec5d88605030a))))))) (q (q (q (q (q (q (w 0xc42024c8870e42 0x1b4436b864907ae 0x2d34246874308ca 0x396468d405d84c2) (w 0x1354208805d007a 0x102c17385c70b8a 0x25ac2f6881f03b2 0x174c45488b50bde)) (q (w 0x217444c881d1156 0x22cc0c288b1115a 0x221c45b80e3108a 0x21c53887f880bb) (w 0x191413d803d0f26 0x22ac443804900ba 0x2d445b8899103a 0x2f0400b80e3108a))) (q (q (w 0x11345d881851162 0x18ec2ff86070c0a 0x18e437c40498e42 0x346c31b405d8c0e) (w 0x2f6248840d04d6 0x9ec05e8a1f1cb1 0x1134024805d0c8a 0x18ec5e086050bfe)) (q (w 0x22c442e804d016a 0x211400b8721030a 0x1a2468a401781c6 0xac46e583e88093) (w 0x22c402683b3103e 0x1a6c4bc405d830a 0x5c0e0861d0556 0x2d60c288b10156)))) (q (q (q (w 0x17434086111a29 0x5c0c288b1016a 0x3624652405d809a 0x13400b8c350d02) (w 0x50a05ac1851162 0x2f60ca81970222 0x1744438d81002d 0x240a05ac0b50712)) (q (w 0x18444568a8f09c2 0x19f433f88b5129a 0x5c0c288b110ba 0x2d4422805d110e) (w 0x22c46cf8c34816b 0x365402e8887030a 0x17602e8017016a 0x61445885ef1afd))) (q (q (w 0x1d0439440b5910e 0x171406482d10b3e 0x38e0ec8311062a 0x1f644438a29116d) (w 0x5c05a8c4502da 0x2d61c4804d00ba 0x39542bc8bed0f25 0x17445b83310f6e)) (q (w 0x22c410c85ef116a 0x38a07ac85d030a 0x3d4071c6b50cea 0x5c323836510ba) (w 0x22d42e9805d116e 0x17ac457804d0bde 0xec43ec81851162 0x2d602680b5015e))))) (q (q (q (q (w 0x2bc2f5823311ed 0x614458836512aa 0x3d602680b5002a 0x221c1c48ad1026d) (w 0x2d400a823301ea 0x3d600b869b009a 0x3d4150820f04e1 0x13405a80150466)) (q (w 0x38a05ac1851162 0x211434d88af06ca 0x191c42e84ed14fe 0x22c402e88b7002e) (w 0x13405a85d3030a 0x7dc4c740e38642 0x1fe4071811906c6 0x22d405a804d07d2))) (q (q (w 0x17449b88b681c7 0x3d449f87d881eb 0xc4a07ac88710ba 0x2d340c98197019a) (w 0x22ac08c8b410ec6 0x22dc42e8899103a 0x253444388b500ba 0x28a43ec40cd8ff2)) (q (w 0x22dc4c487930062 0x3d4066416d80ba 0x329400a40cd916a 0x13407180cd01eb) (w 0x329402640e3816a 0x5b4477420f816a 0x211442e81d90656 0x17ac45788b5041e)))) (q (q (q (w 0xfa444381851162 0x1a4c05a80e30432 0x1a4c00b40e3802e 0x83e60a8d8882db) (w 0xdfc10f89131319 0xaac130c81f05b2 0x5c323885d019a 0x2d402681851162)) (q (w 0x5b4071821504f6 0x3341078014819b 0x22c400b80b501c6 0x173205ac04d030a) (w 0x24340c288b1054a 0x6144588d8905b2 0x982066c04d002e 0x217415882ab015e))) (q (q (w 0x61445880170c8e 0x334422827b009a 0x38e6d98016815f 0x70c0e3803d056d) (w 0x33413d805d116e 0xe1201ec0af110e 0x87c489416d92c6 0x22c4294827b02da)) (q (w 0xf4443827b1b46 0x38c057804d030a 0xf6066884510ba 0xf416c8c710d85) (w 0x33442280e303b2 0x5c456885d04f6 0xf602681851162 0x2be42e8bbd1a35)))))) (q (q (q (q (q (w 0x22dc2cd875b0b31 0x1e4c322849300ba 0x22c405782850506 0x2be01e80b5030a) (w 0xc84066ce550231 0x22c442e8311062e 0x27443ec40e3830a 0xc4419083e90762)) (q (w 0x221c32281d90926 0x17445b82bd015e 0x2d402681851162 0x1882057c85d007a) (w 0xa1436140318062 0x21740ec80310f26 0x1f646228a288063 0x22dc00b88870062))) (q (q (w 0xc2c098403180ba 0x61406688b08263 0x13b40d08aba819b 0x4c418a80cd0c42) (w 0x7640c288b101c6 0x9b2066c04d10ba 0x258c1c3821f1a96 0x13401880cd0f26)) (q (w 0x36cc057885d03b2 0x5741e94031802e 0x248c49c8c1d070e 0x4dc0f380b30386) (w 0x1914456869b1676 0x9c431f8615194a 0x17405a823304ea 0x614458803d002e)))) (q (q (q (w 0x1760268031108a 0x2be13a8ab10135 0x2ccc4918665138d 0x9d4015805d015e) (w 0xf400b823304e2 0x5e0268031108a 0x1cea018c35312cd 0x28cc06584d700a6)) (q (w 0x65400c8e131656 0x165c21681470326 0x14443a2403d8b32 0x844722404d8a1a) (w 0x141202ec3ed07d6 0xe4436b40b5882e 0x38e33686d0819b 0x2562098c61112c9))) (q (q (w 0x1dda0b6c4a1094a 0x7b45bb8cdd137a 0x61611981eb0c32 0x6141db83bb1c7d) (w 0xde438b418583ca 0x233465d89df1666 0x2cba0c2c18503ca 0x6160c2824d04b2)) (q (w 0x83e0c281eb0c31 0x1ddc0b481611249 0x26ec0f5820f01c2 0x8a40c28cdd03da) (w 0x9860c2822906fe 0x25843bb823319cd 0x79446682611976 0x6160f5820f030a))))) (q (q (q (q (w 0x2f1203ec69900f9 0x8cc302807b089a 0x22c44dd88db121e 0x61434f86a30d4a) (w 0xd1c1a78e3e830b 0x141470887fa841f 0xcac4374261963a 0x2c1440242b79102)) (q (w 0x55c43e42d190d2 0x16842ae430b917e 0x1a4c32d86590702 0x13b610f8bc889a7) (w 0x25e227bc0530dcd 0xdd2294c1c10c3a 0xa1c1334561858e 0x108621085d08b1f))) (q (q (w 0x2bf22d0c2a103d1 0x195c3328d150bee 0x17ae22a8abe8b9b 0xc9c1c68d850329) (w 0xf741ed81110646 0xe2c37745ed832e 0x18560c887ad06e2 0x64c1898b811b2d)) (q (w 0x24430ac9910c2a 0x17b41c683270116 0x2f422f6c3db07ba 0x269a30cc2ab0562) (w 0x66c61746218a4a 0x18ee13c80148c6f 0x134406f80d90275 0x114577835f0d2e)))) (q (q (q (w 0x243a022c40107fe 0x196611982750412 0x19d6249810113c9 0x238a33fc50b0d89) (w 0x7a44c946878542 0x1964119829f012e 0x1a260708df6812f 0x172361c9571461)) (q (w 0x281a37cc3eb05e6 0x1c8609a8139088e 0x1f32394c1a10185 0x1ea413887418536) (w 0x31d428142d385a6 0x105c61b475b8b2e 0x1ede2398c6c8f27 0x17fa3ecc0951001))) (q (q (w 0x1ec725481d8466 0x21762b58e00908b 0x32ca2f1c42f0bc5 0x2bf426182c502ee) (w 0xde467b48a98766 0x23be0e38be4915f 0x1a0e20086831855 0x336a47cc5ef0c89)) (q (w 0xd641f349038b6a 0x2c52484c1a1055e 0x102434145818b02 0x69e23d81a68813) (w 0x113a341c3b10d85 0xc74505444f8d32 0x10ce4ae84328d87 0x1ce2486c1ab15d5)))))))) (q (q (q (q (q (q (w 0x9441e747398b56 0x1160e28044879f 0xbfa021c4010085 0xfd452842ff8602) (w 0x24960cd8afe8603 0x4a2130c4f904c1 0x1aa402d412987ea 0x10e255804280b7)) (q (w 0x24de1ac83530011 0x33f2269c4d30cd1 0x17340a6466983b2 0x5361d9838113fa) (w 0x32e249cc5130d6d 0x1fc249fc3bb076e 0x9f439c494d93ae 0x2d9c0ce805c92ab))) (q (q (w 0xecc4ae8ce092af 0x258e2038e5e92c3 0x1dca25dc4bb1011 0x25440447738aae) (w 0x25ae4e3865892cb 0x30624bcc2c50f99 0x2fac13a496b92d6 0x190c723863c9313)) (q (w 0x11b65d8861308da 0x26463dc810510bd 0xf0a12bc2570311 0x8ac09b43c3833a) (w 0x344c75681949327 0x267604a892c9337 0x1eae40887610f56 0x26f6003800b0135)))) (q (q (q (w 0x20ba4ebcc410b31 0x253440349f785d2 0xade15b8856940f 0x219c448832b11c9) (w 0x200466488069417 0x1b944ff83e89423 0xf62b6803c93ff 0x24c2518c46d155d)) (q (w 0x15b45194a518656 0x29ce04a88029467 0x220a073c11f01cd 0x47e4b987d3074a) (w 0x1d024b9c82b0e71 0x2e9c2b147418542 0x240c3024a8f8abe 0xcdc4a14ab18bfa))) (q (q (w 0x200219bc51f0a4e 0x18ea28fc865022a 0x2a22293c1cf03b2 0x1f400b4943889a) (w 0x1264448415982b2 0x2b9e24c887c956f 0x1d2247cc2a111f1 0x1224575c46107e6)) (q (w 0x2c3608a8a3c95ff 0x140c28084170a3d 0x166c24b8d5c8a3f 0x321414a4b178b2e) (w 0xa5624b84991aba 0xdbc02a823d1219 0x9140ba4b2386e2 0x1d1437e86f701d6))))) (q (q (q (q (w 0x154c61f40eb87fa 0x9161de8ca482eb 0x1fe408c85190169 0x181c32145538f4e) (w 0x2cae2ea86348dfb 0xdfa597c0851c59 0x3ab2344c3830d12 0x28ec3c64407880e)) (q (w 0x2e560c981151677 0x36825d3ce2510bd 0x23c45384bbd8542 0x224441688cb1142) (w 0x2d74564865291e3 0x1f43ea4ac9896e 0x2f06198833b0fa2 0x37f217dc2fd05f5))) (q (q (w 0x2f4e2cc859b0a22 0x1725e0cbc10f49 0x2f861c0838305b2 0x1bba5f2c3551825) (w 0xc8c1938b450ef2 0x88c04685f08ef3 0x30260878d3097f7 0x11de5628477145d)) (q (w 0x2602236ca7908d9 0x2fd42484ac58b02 0x2c1434f88589827 0x1a7444387f500f6) (w 0x307e4918b32982b 0x2b3e3088acf155d 0x304a613c4970b31 0x16e434e8bf714c2)))) (q (q (q (w 0x29862f8821f03b2 0x26ec27c8a6f1825 0x26ec5374bf78b72 0x17c410f8a610b72) (w 0x174c2ea8a0094df 0x19b42c986b29403 0x2adc4e5889701c6 0x124c50085ff0c0e)) (q (w 0x1a5c44a8a6f091a 0x224c4dd8bf7110e 0x346c530821f04f6 0x223c5e585b90be2) (w 0x1a9442c86a11403 0x29be1d68e3294c3 0x11225b0c3ad16c1 0x131c49944498436))) (q (q (w 0x304e644827697ef 0x29c2615c49b0b35 0x2ea2617c2850106 0x2ea632a8651096e) (w 0x22e44678cb71155 0x140261bc5af0b52 0x26645084c418a26 0x1e7404188029423)) (q (w 0xd1e1a38e28988b 0x62a172c69f05c9 0x1d603a825d08f6 0x3320c5c2e5063d) (w 0x33653485990c56 0x282212ecb330029 0x1abc66042e58386 0x2cd223dc3d90b2e)))))) (q (q (q (q (q (w 0x1ac44a4462b8e86 0x26aa4a4c3350672 0x189c0714a09895e 0xe643e945958b2a) (w 0xbb43ea86f7181a 0x106431386d3106e 0xc8431287cb0fba 0xbb458f4419840e)) (q (w 0x2cd2313c6d30c66 0x189c3058b3705d2 0x17746ae8d4f0832 0x1f7448286b3040e) (w 0x15c433687d70f96 0x35ac3e844199782 0x1f543058b1f80fa 0x35744a48a570c4e))) (q (q (w 0x1f7420c85210b26 0x15c433687d70f96 0xe6458f87d48833 0x1f2c3ee87d3023e) (w 0x28943f3411f8d8e 0x33240e680d0963f 0x353c4ac87670ea6 0x106458f85130a42)) (q (w 0x1f7434585710aea 0x1f9c33686c70fae 0x2cdc1758b348833 0x19b435a8cc90bbe) (w 0xd941d345df8c16 0x177c4a482ed023e 0x18243a287430e6e 0x1f7457d80e30c16)))) (q (q (q (w 0x148433687d70f96 0x47e20c87e70a36 0x106408f85950d65 0x17fa08fc7e70cda) (w 0xf8c65643a79ce6 0x106603d89cc87c7 0x326c4c48b611375 0x165611989cd054a)) (q (w 0x5a2efc695026d 0xd4040468b8d2e 0x64c03f8b80806b 0x2fac652407f832e) (w 0x2012040c233074e 0x33643cf87379476 0x25d43f247d783de 0x26ec47587d7036e))) (q (q (w 0x1f5e11983830282 0x8cc1c181410e6d 0x33cc7358ca5179e 0x1cde04089bb07aa) (w 0x165c2018c51134d 0x202e226880a9313 0x16642b2833d1ad9 0x41445987c3033a)) (q (w 0x21a47508bb7022a 0x2c7e428880500fa 0x2f0603e899d10d1 0x111c023821307dd) (w 0x2a62109c1350272 0x1f0c1098beb952a 0x20144288b1f1782 0x35c06e80e1000e))))) (q (q (q (w 0x2fac3dd8aa88427 0x26743e147bb8342 0xb5c06b82130f76 0x21a442880e101ba) (w 0x214206ec80500fa 0x84e4028869133a 0x144c52947bb80fa 0x74413f86ee933b)) (q (w 0x1eb410f826d04d2 0x2edc0ca81451732 0x21a446788a31062 0x1e7c04187e500fa) (w 0xfac0d0819d100a 0x203442887bb0f86 0x37417182f305ce 0x5046bd40dd80fa))) (w 0x374402885103a3 0x9fe54688e881bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1116972981198831736),(10,1425454),(11,14362787926),(24,8892199941622327533721),(26,360314360146567175),(27,139104395952309),(30,30226503095057157787475997),(33,72845750544066088493457553),(34,9187568535829147361433),(36,9335115467920034455733),(38,15052993573043837698114),(44,544755279439118145865691332752),(45,126456119214201),(46,8412584595705812050080),(50,1117024664419754118),(51,121510666264731),(52,7416487435122425118868),(53,5435913577717680563729572114333706),(55,72845898136035275971076235),(58,507612242114560930430376452250),(60,9150621008333282427014),(62,1581239),(63,117570471193471488694075409),(64,1135039062660833455),(75,8929206019210272383121),(80,12685090881),(83,8892375487988342292488),(84,986394433817034909),(85,139104932995265),(86,106115422871725),(87,6494042137349443420294),(90,56630755123222),(92,1121502422705283248),(94,123615100273530236058181646),(102,563012082002829371),(104,102158511920029105136517204),(105,534854176828936409132123234440),(110,8929093429219856597106),(113,563016481593196636),(115,64987511238522682488291475),(117,74837288402491638246029221526861266809586339148922898),(119,8117409665079062012051),(122,103366643810350),(125,9335043359741414219832),(128,139104395854000),(140,117659959230487),(141,9298275971832262123568),(142,467997858884264306003884032134),(143,9150287690829002579996),(145,534855083523260583858530238600),(146,1139531116342124698),(147,117659959230615),(148,2332724718724998253256490438705158),(149,1810649),(152,1139543210433405103),(155,8486322025807343861928),(161,123615100178952994481725446),(166,9335151513209727836338),(172,14362820694),(173,1825580289944514910987658006249487),(181,102265051635847),(182,14315123807346273828881),(184,30238650253319),(185,168800160878696225431341351199923669180450),(186,626471110239497791938560762010),(189,1035927981531652239),(190,66496823744058005826723980),(194,1080966727188471920),(197,56221839838157080735432850),(211,1090001416650145997),(214,914287355043897375),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,1022419930287661190),(220,14905419600110310195234),(221,2312442300355490579888528234397719),(222,1135039057291722886),(223,99515601338502),(230,23757373539),(232,10402258975),(233,2089335797133173826439968242941962),(239,102158438020457321854566470),(240,10847144907794660253702),(241,10847144912192706764806),(244,1040428282691272873),(248,1035927981531660455),(249,76473450448211049077776560),(250,1035927981128999046),(251,10402127894),(255,6241755206),(256,891353100192596835057327996998),(263,8855270421928506237040),(265,1089971177059663897),(274,1342097980676988938),(275,1342104577746755594),(278,76472970648196653763477643),(284,1085497268072161425),(290,1139513521874526365),(292,1139540460647653546),(299,5111711971772808855189187672096916),(301,138554573168781),(302,102816283836462),(304,8043600134497370824774),(311,1012665177679282912195445588002),(313,792729752825061391),(319,133048960958566),(330,555391336014360212122896670702211822845968),(347,9150449853955188408377),(354,139102986346675),(358,11289668611578937106450),(359,9335137993064728445102),(360,1089971173032910862),(361,596756014607177867081553363110),(366,6899906538516784431238),(368,1089973376620331187),(369,1089971177462849682),(370,1080969475833340048),(381,139102986379445),(383,544759813944144032382082695302),(384,2028471242300489109506482273075206),(389,8855419042361449373723),(397,564557181948514960797456326795),(398,16175112400),(411,2454419176951112886146214660423705),(414,990912328974688403),(415,1135012669683376192),(416,614054529363309102598229131288),(418,1117010367815032890),(419,55315034689386229911437448),(420,869290946692645017),(421,1117024663345430617),(422,138548935262296),(427,75263159357832243644145800),(435,4243161012349788348427),(437,8892357570357997478059),(446,1080981568514555993),(467,1135039062660849834),(468,2515266397298923014271456770277404),(469,123315008933717639837417522),(471,869298093920821393),(481,869290946961055897),(487,76473745411448850015985837),(488,8338910209402127859868),(495,102816081780792),(496,16712040618),(497,68915893012529460500824225),(510,14794739153262386675778),(513,1089954680828477532),(515,981886983817388059),(516,1139547609620979900),(519,36271648796553706417479720),(522,4612231017210392879133),(524,102816149790735),(527,12027736550504451858438),(528,8560329705973458714759),(537,1139540462124204220),(538,7718191139),(539,9334921798837036515345),(540,30225580753343826241011743),(541,136355885252787),(542,563016481592844317),(543,72845344589573134576918664),(544,132506990485680),(548,128102769434758),(549,94011465785358),(551,1121499673859096746),(552,247615514018863101733507317766),(553,1486237360156401674),(555,66524815892497),(564,563012080190840879),(565,7583932464),(566,1085492869690138804),(568,954879131560116373),(570,132505983885485),(571,1121528813870227632),(572,435806883542358030672054009992),(573,4612231004565942050876),(576,15839084643),(579,3357699279664776953878),(590,2434136767347830231678982132613144),(596,963870386016346143),(600,8154447280511064170674),(601,1116998272919207993),(602,284756435538809090376894529542),(605,138548129792015),(606,2312442299146564760276648040136722),(607,12470404365078758055954),(608,12470512453668838203410),(609,1139516821147566234),(610,76473524235186243397812378),(611,9335137994165582364860),(615,131956025802833),(617,73450582456313818746601626),(624,1085492868750647441),(627,119857236893723),(629,125359158403281),(630,770184260119650354),(635,117570803266390011985125382),(638,1121502422235349149),(654,15052993573043099418649),(655,1035927975759634514),(659,765690008891220007),(660,9335169526511208628397),(662,1026940026482163865),(663,1121521666105204940),(670,136354006220952),(671,307045703955184262902748741698),(672,1117012018358452376),(674,563016480049340476),(675,50033617788953),(681,7896026202250874249246),(682,792729753027223687),(688,517946396431958042),(702,9335142492817742848157),(704,9335169527061702992077),(707,1139536064882999453),(709,5111707026057354508643886771110033),(711,508942495175229478),(712,7584022545),(714,76170813164922374863577230),(719,23757471843),(720,1085494515534741673),(722,1859799),(742,1139544311622803643),(751,9187298300608306823336),(752,13282160193960348811304),(753,297137347494756763937762803746),(754,108807751488354105707266086),(756,1085497268072218825),(757,8412701698643314581658),(758,247607957531442168561255333919),(760,463901001343385614),(761,1117024664621465800),(762,1117020816129196200),(768,129757070311563),(774,33853944681719847509622818),(775,37480722217142522764345388),(778,1115127105272572548936901141727481802067623942),(780,8929309605300572397682),(784,62678136176665),(785,1135039063399170220),(787,67959316872940525714569590282316480546),(789,1349351631349571726971045501525555045890064418),(790,544997683224911928),(795,65289410557456870878118033),(797,93469629595694),(800,9187564030578843320350),(812,102816082632846),(816,134706483789994),(819,76171292834325781498192026),(820,4464575984431777832985),(826,1139543758443790417),(827,297140974714950986839901093940),(828,544997681681326127),(829,62126232567849),(831,1121530463204606041),(833,7121285480150742540412),(835,8929021365028077322352),(836,8043627195683057139855),(837,16711598166),(838,1117027414004367540),(839,134706416558269),(840,9334921798841869369497),(863,1139547611097038878),(864,16175112241),(865,9150670557827942711496),(877,9298240001317547622554),(883,14351864145614343323654),(884,9335137993066674520209),(885,14499438098204019736582),(886,14647012050793696149510),(887,14315123789751604543522),(888,1139543212044017839),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,8412584595705744941216),(894,132505111232621),(895,16616688715104353277841031299877453839),(896,118477903405421912725274630),(897,1010190205586479565911896899594),(898,6493907013966452818001),(899,14499591230488700059682),(900,50031738871839),(901,9335169527061367193785),(902,14499591248083033849922),(903,3187043),(904,869297544769192109),(905,3186983),(907,1135039062660710570),(909,3186987),(910,1085463728604979342),(912,564567458592767445992035500180),(914,121510666248348),(915,3186995),(916,62871263855890825760309384),(917,76473708765689471380701358),(919,2028399433919380983149711151349784),(920,1139543209292456105),(921,16106790942),(922,544997681681260569),(923,76171255940823339421261938),(924,277330306866150144393750085666),(925,2028448957264014187361744988487686),(926,3219787),(927,869298093920854161),(928,8892357563211104788655),(929,14942313105852063088706),(930,15052993570294320398402),(932,247615211787430718275924312130),(933,3318091),(935,3318099),(937,3187027),(939,8855301932278463569979),(941,986372986695770134),(942,2515266406971510306941989988876316),(944,80273610948638),(945,1116992773347090480),(946,1089951383434608754),(949,126449676247070),(952,20605488386033820290249021572315152450),(953,121509659238538),(954,463901001343385631),(955,1080944184179867760),(956,7869822533871926741820353624195106),(957,819754099772031030),(959,8486322008206566809616),(960,3357699279667662995487),(961,8486367065094702358570),(965,963872585039945786),(969,517970588104056854),(972,9597222986),(980,1085468127255675049),(981,6715299470247248052271),(982,117570471175457090184601610),(985,1116998270905163831),(987,111611974221965),(998,1026919683100868776),(999,517970588104065111),(1003,5111766451712712152059024192839728),(1004,126450682683407),(1014,35738087784477),(1015,1139543211641249949),(1029,13623353361),(1030,1089975025887764626),(1032,819735405792378934),(1034,6899875013319594303622),(1036,864771402066083904),(1037,8892168412026620747834),(1038,129757540212911),(1039,963869287847886934),(1041,614076596982460083579682824349),(1043,170160459558587824708729868625326983553058),(1045,2454431560583041301546289728946210),(1047,282270278373146871828672757766),(1049,123615875086320927760302090),(1051,123617277192009961460531234),(1053,1135006073687965820),(1055,123615616849935886723506194),(1056,1486237360424845382),(1058,78619041062941),(1059,842269348994752568),(1060,30238650351641),(1061,8929066404872709161106),(1062,9335169527061702738093),(1063,1017924578943811722),(1065,8855473083357954695207),(1066,8854941615167390474282),(1070,562999987039330335),(1081,8855473083357954695210),(1101,2515308499047396165929477815418908),(1107,9335146982121907019948),(1108,76472048338016765945921697),(1111,8080525187430506422427),(1124,8486466144289054720050),(1132,76171477310752275358351477),(1143,9335142475223409205418),(1144,72542633375181977097068558),(1145,7583907910),(1146,75264044855604722401665196),(1147,8597218666330316988586),(1148,1121528812326477993),(1149,508932599234945041),(1150,136355549216860),(1151,50031738740758),(1152,1117012566838542358),(1153,130304208887976),(1154,544999334170386520),(1155,8486484160886587252763),(1156,869298093518168209),(1157,131951059673118),(1158,30225064158939170161885194),(1159,102816082608270),(1160,307042076661049923723839471650),(1161,463901001410535466),(1162,62126769504303),(1163,626472924439766858985140256938),(1164,2080555025),(1165,94012136865822),(1166,50031738740750),(1167,4464621021529241034800),(1168,544997682688041007),(1169,1094477525801844870),(1170,4462667441652123926058495919726737),(1171,544971292731129894),(1172,563016481123033141),(1173,129754184671371),(1174,30238650343438),(1175,139104596893867),(1176,68723839295544),(1177,139104396050640),(1178,139104396001482),(1179,8412584594056007590023),(1180,66528238821432),(1181,6752269527285920596103),(1182,1085473625417785504),(1183,1139535512979595432),(1184,96218878623889),(1185,111608014364759),(1186,1139531664957218976),(1187,16980418780),(1188,1393961290849851779343701017153408306982101026),(1189,1139516820342284448),(1190,864791192133902366),(1191,1139536064883155144),(1192,1117010367546597430),(1193,842269899086766219),(1194,2271889873847502041422045460684834),(1195,8412584595705207955609),(1196,14315123807345938333762),(1197,47833453879321),(1198,16980418748),(1199,1139516821147631770),(1200,9334921798841533825192),(1201,8043618171432042995739),(1202,138546786983951),(1203,1085473625686343855),(1204,133606502359210),(1205,1017933375103951017),(1206,1085473624679514269),(1207,1139543209829310624),(1208,1040432130981970062),(1209,164715276911536210420766502787198669389858),(1210,68723839205405),(1211,8929061886975671803965),(1212,9335079442970366541992),(1213,66528037314607),(1214,1035930179346415643),(1215,133048557756431),(1216,1139543212178481356),(1217,139102986518701),(1218,1135039063399211180),(1219,1116994424628682904),(1220,133051108442204),(1221,8486484158686758821927),(1222,7651246166),(1223,102816753819802),(1224,8043600154838469697559),(1225,8486322025807343886504),(1226,544998782736703544),(1227,66528238559257),(1228,1135043453391888414),(1229,981886983817388046),(1230,68727597621277),(1231,13623754766),(1232,136905438937174),(1233,16711041110),(1234,136355750281302),(1235,8053997654),(1236,7651115062),(1237,563016481592983602),(1238,43985163116575),(1239,76171218835662161023672476),(1240,103366643654795),(1241,684613667639451678),(1242,106115557187614),(1243,745549),(1244,463924642386993199),(1245,16242229475),(1246,9866182799),(1247,15167873163),(1248,15167996013),(1249,130300517449788),(1250,1085497266260017296),(1251,15167774859),(1252,66524816007216),(1253,139104396001450),(1254,102816149790862),(1255,65288783458239154064924822),(1256,8389263389),(1257,124258841083918),(1258,139104597450972),(1259,138553095487518),(1260,16710811702),(1261,517967838720778295),(1262,2040035),(1263,1859767),(1264,9335079442422691348680),(1265,1117027414004408500),(1266,133057014022225),(1267,139102986403957),(1268,139100838338653),(1269,990912328639144083),(1270,139104060407989),(1271,842269349196808334),(1272,517946946456313882),(1273,1103514963975757970),(1274,1135024762164027481),(1275,282270278373169389826809610246),(1276,132506722107441),(1277,9335169526511208620205),(1278,1139544860908855483),(1279,76472675527315822027350096),(1280,1035933471706898479),(1281,124259512213643),(1282,132506319282349),(1283,1116998272918429726),(1284,950328248973025330),(1285,9150666030035837517881),(1286,106115020226720),(1287,74960522106096258303393944),(1288,76171477256673341741662238),(1289,1094477526070542490),(1290,869297544030929050),(1291,409875398806396959),(1292,139102919434394),(1293,6174728217),(1294,6715263390866586460175),(1295,1085495067505336465),(1296,120410617782426),(1297,133048558034961),(1298,563016481593032760),(1299,2271877479334687806636249575604240),(1300,68723839270941),(1301,20771215873191845066701642312620032006),(1302,1085497268139204777),(1303,1121528813870252208),(1304,9335137994166723362996),(1305,409868251980619805),(1306,132502963167313),(1307,925784),(1308,134702725243050),(1309,2080587793),(1310,32437673631766),(1311,66527433261081),(1312,139103389311181),(1313,139104597057709),(1314,921064870393356510855351140425),(1315,7584186472),(1316,47832447049754),(1317,68916852234211894783967389),(1318,25840603807761),(1319,869295894494912657),(1320,563016478237351991),(1321,8389328925),(1322,8929215044004330766538),(1323,544999334170198057),(1324,8389353560),(1325,869297544769020057),(1326,1085473625686147217),(1327,1810520),(1328,118210385412143),(1329,47834259185689),(1330,123616539322239865447612450),(1331,396364600662482975),(1332,68723839295536),(1333,563009333223710749),(1334,56630755123282),(1335,1094480824873951386),(1336,247607957531392624566368198670),(1337,131948911910927),(1338,66526628208720),(1339,120410617634955),(1340,132506319544525),(1341,391843957598208031),(1342,1139544312226996437),(1343,1085470876840091821),(1344,76473745632148873740386504),(1345,1777756),(1346,8389353552),(1347,869297544366366874),(1348,62129319895114),(1349,1121528813870252141),(1350,136905438937190),(1351,8929210537655118545042),(1352,12507189738243388162054),(1353,963870386016215063),(1354,106115422855322),(1355,1139540462862344379),(1356,8929093428119875035250),(1357,1121523865061097589),(1358,1751962934190071846),(1359,106115489857593),(1360,4612203982967640916019),(1361,1121502422705283232),(1362,1135039062661112010),(1363,792729753094414482),(1365,544999332492271641),(1366,134702725243055),(1367,1139543212044271820),(1368,124258371403944),(1369,33853944717761840547381292),(1370,2535588436399185723618892452528194),(1371,131954280898624),(1372,106115221422141),(1373,1085473625619144864),(1374,1139540462862344349),(1375,8412701696994047139994),(1376,68727060889677),(1377,62870636662092568835793031),(1378,76473708765689471515189465),(1379,9335169527061367455956),(1380,56826413126651923451830359),(1381,36558171682005433899783182154179158156),(1382,544757697290793403921059741836),(1383,1139543212044296410),(1384,11878801468),(1385,116006262300722),(1386,108807788399861599707005000),(1387,1139547061408456877),(1388,16106848286),(1389,1085473625417687185),(1390,925788),(1391,8117553744529989189659),(1392,120960977158219),(1393,9335169527061367455961),(1394,50031738740753),(1395,131953878245434),(1396,1026942225773822109),(1397,247616118703174374730054041670),(1398,517961790601289747),(1399,1121521666105114777),(1400,1121502421899804825),(1401,1139547061341593814),(1402,1139547609687875765),(1403,8929070911221921120426),(1404,2332732147272075922218301071310879),(1405,563016481593065532),(1406,1139516821147631786),(1407,30226576990133590665265222),(1408,123616834470152191827386402),(1409,30831298194872739230449698),(1410,47832447049742),(1411,94012271190042),(1412,76471679376098848704438396),(1413,1117020815256895700),(1414,391845606865494045),(1415,1094477525197996179),(1416,1139531665628430507),(1417,8120885328),(1418,9335169527061703000269),(1419,1837537374155505730),(1420,981890282352779328),(1421,517963990832963606),(1422,517963990832963654),(1424,1139544312226742453),(1425,247606143921320289786875199528),(1426,76473745654662473696542925),(1427,1103488024195801248),(1428,106115490054193),(1429,544997684231667760),(1430,55616380669045303061651592),(1431,47153419920031281007812623),(1432,1116992773347090489),(1433,102816284008602),(1434,8194393096125162813400294109806626),(1435,2535600816102142132265419658395682),(1436,842269348727021703),(1437,819734300642762778),(1438,66524816048153),(1439,123615100291544634567647238),(1440,68727597441077),(1441,68725651284021),(1442,117269494144196338226946082),(1443,122407096840658888262115334),(1444,9150620994039631102016),(1445,35738087759897),(1446,122105197422654854925770786),(1447,102816485294234),(1448,106114214731921),(1449,986394433816969373),(1450,1139547610761887925),(1451,1085466478122491934),(1452,103366643802266),(1453,8892357563210836279438),(1454,517964540790104090),(1455,626472924403067048164169752721),(1456,1094480824873951402),(1457,124259445063818),(1458,869298094323531929),(1459,106115020071065),(1460,8117414157133615882380),(1461,76472675500278829288685715),(1462,9150548929847785488473),(1463,100061531258905),(1464,139102986313901),(1465,517963990765748250),(1466,7121294495598012334134),(1467,103366643761299),(1468,869296444452053046),(1469,50029859676174),(1470,136355885244596),(1471,9335079442422691332250),(1472,117570471193471488694116358),(1473,1103514961828012178),(1474,130299711848496),(1475,8929066404873044705419),(1476,76169411027715291604025498),(1477,9298023808193931911324),(1478,98416425255046),(1479,1139543208419590174),(1480,56630687686673),(1481,788210208669253766),(1482,819734302857355290),(1483,8412526041763293757582),(1485,8929070911222122463402),(1486,11031603344631304355874),(1487,517946396499173414),(1488,29922832695026112912244742),(1489,1090003058870067217),(1490,8855274888140710928435),(1491,8043618185727237677083),(1492,76170369961136558778802226),(1493,8338770595064094990475),(1494,59927343505434),(1495,1121528814205739100),(1496,15168282794),(1497,9664061455),(1498,56630687957006),(1499,3154370582),(1500,517946396431925270),(1501,396364601467789343),(1502,1139543212379463849),(1503,1080966175620202523),(1504,8929093389078822641689),(1505,7583907854),(1506,56630687907854),(1507,8855473044873370222606),(1508,562985691509047338),(1509,105557411618831),(1510,96218408665227),(1511,8929021365024385925136),(1512,1089970077414260850),(1513,15052993571943856226333),(1514,8412584591307564245127),(1515,68915892971992665942253714),(1516,837768498281513018),(1517,8412526042313250930856),(1518,98967590600734),(1519,85221816000646),(1520,73450656126184428645122202),(1521,1139543212044165293),(1522,1121502422638174368),(1523,9335169527061367193780),(1524,864790096045736000),(1526,753681),(1527,105565397917760),(1528,102816283992218),(1529,986399381686542483),(1530,1035945574924869696),(1531,9335137996365880688828),(1532,102816753819818),(1533,463903200903553035),(1534,139103388950701),(1535,1116978479696125980),(1536,1117012564556595289),(1537,981886983817895994),(1538,139104396050608),(1539,102815478431790),(1540,391845606865551379),(1541,138553096110173),(1543,8855504605810728960144),(1544,1139547611231781052),(1545,614091105974070521880817033358),(1546,133603548848192),(1547,869297544567840928),(1548,1017933375103950986),(1549,124258371461295),(1550,8892357570358467223712),(1551,8965959889170763694214),(1552,9150404801458388541468),(1553,132506319184045),(1554,120960977182859),(1555,753737),(1556,544997684567400496),(1557,720913),(1558,1085466478122246174),(1559,30225580753343275612758033),(1560,1139531114798727325),(1561,1139516821147680944),(1562,139104597450940),(1563,133055538446437),(1564,91818885767306),(1565,9335174003719671251113),(1566,1139543209426755765),(1567,990912328639144093),(1568,66526292623430),(1569,26391433527327),(1570,1080943082922696719),(1572,83571004612638),(1574,136353804386393),(1576,1089954680358510679),(1577,96768768655499),(1578,12281651230),(1580,7121168376112922632222),(1581,869298643206905886),(1582,65289410679054060817121425),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1586,128104850071694),(1588,8892199938323725557814),(1589,131953609809974),(1591,15235178663),(1594,120406858768467),(1595,1116971880478531599),(1596,130302598029450),(1598,96768767614991),(1599,14942268070955837972498),(1600,1876186),(1601,16175112368),(1603,869297543762387097),(1607,96768768712870),(1609,1135043460169924701),(1610,94017908244527),(1611,9150675058121249792105),(1613,8412584591307564245134),(1615,1116991675178483832),(1618,103366643810479),(1619,842273747444818089),(1620,842269899086946439),(1622,68915893012529460567990440),(1624,1117025214175502509),(1625,8154375214670621786268),(1626,8080516165936191045776),(1628,124806650757288),(1629,8412557571359201657000),(1630,9298249016208954138736),(1631,986391685037940893),(1632,68727262109756),(1633,9150404784419448447030),(1634,56630687440910),(1636,544999334170386488),(1637,869298094726307985),(1638,1012654900665982928595003260938),(1639,990912328102273181),(1644,842269348726972551),(1647,18777373889420711876228171802628988962),(1652,130304007086184),(1654,1080943078694838302),(1655,544997684231815206),(1656,563016481592803357),(1657,1040437629345456297),(1659,8080516174183870578843),(1660,8389533725),(1661,8120926295),(1663,517946396499173398),(1664,8375664084311025746090),(1665,1139513522210095258),(1667,846779546028318867),(1668,1026919682631098536),(1669,792729753094529159),(1671,1139543212178243760),(1672,69518842685763405895426071),(1674,1139544861982597307),(1675,1035926881885814886),(1677,463901001410535438),(1678,1094476967924981783),(1679,40686628233247),(1681,391843957598109727),(1682,47832447049745),(1684,112434676557185976996626482),(1686,62126769537071),(1687,132505849667754),(1690,10994529716347483832364),(1692,75264229273503114548084790),(1693,20605468108575674564080548788530642978),(1694,122406174417886809864421391),(1695,270248416590946333),(1696,1139547611231649980),(1697,869298093920878737),(1698,869297544030847121),(1699,1139543210836107409),(1700,25840603840529),(1702,563013729122656301),(1703,14942425704639981224002),(1704,100065222467638),(1706,5839020054),(1709,10994520703100713795622),(1710,15053106169082238533698),(1712,991305),(1714,3288653839),(1716,10847144907794660253719),(1717,123617129618052973334986786),(1724,2069053383298060412922936460328966),(1725,3154370586),(1729,2213875032562933686298),(1733,4206244988613455855630),(1734,463924643527843887),(1735,270248416054075421),(1740,562982392370028573),(1744,1139543212379472041),(1746,1121528813870096557),(1747,139104395632733),(1749,139104395796656),(1754,9335137994166387826864),(1756,1810545),(1757,2250768520160596942870),(1758,96768767647783),(1759,105564793733142),(1760,6107562013),(1762,1819486138248028170),(1763,10884029392041627942946),(1764,7584055313),(1768,544965794837422121),(1769,7869874537931530052946568073805858),(1770,16624574905800796888358939),(1771,1135043456009371735),(1772,16107307089),(1773,400868200960679950),(1777,100059182391311),(1778,47831910178841),(1779,75263602025642968384438417),(1780,68916815340722098231640220),(1781,1139541007517220880),(1785,9150404794861318774800),(1786,9150404794861318799407),(1790,15052993575241854238749),(1793,2250768515762013560846),(1798,66524816048183),(1799,1116992767508578334),(1800,8043744286519219970071),(1801,6107537434),(1804,119857237680263),(1807,2535548816574497813508442351271970),(1808,1089956880120168541),(1809,1103507265045233832),(1811,8892321549808993648780),(1813,139104395690160),(1816,56631426211878),(1821,74960116241692341310070841),(1823,1080962878159519856),(1826,1026919682966642856),(1829,32437673631758),(1830,1139535513248047272),(1831,1135026965348057102),(1832,1139516820744831129),(1833,1080963428250927248),(1834,1085473625417654417),(1835,102258474082319),(1837,986399930166952070),(1838,9150454359204419666040),(1840,1139543209829400749),(1841,76471642491624498616574016),(1842,981883686357368922),(1843,1139543212379611305),(1845,8929093430319905046642),(1846,14361845782),(1848,136349643571292),(1850,1135043455740772441),(1851,1085473625686122641),(1855,106114751733806),(1857,869295894964707473),(1863,124258371461259),(1864,16107307096),(1865,9335137993064527020204),(1867,544997684231733304),(1868,7121240442505469853848),(1870,9298140900131283918875),(1871,1135039057962442833),(1872,133050571571281),(1877,12281905238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a641f58a4f1cd5 0x1e7c3ddc1a11a8a 0x362a554c8511a92 0x20c03e886905a2) (w 0x1eec1c3821f0f3e 0x374554814110a2 0x24b443440dd900a 0x37440287c300fa)) (q (w 0x1eee551805c81bb 0x376428897f01b9 0xfba4bfc3b11ced 0x10a44ac46198c32) (w 0x2b744d684dd08c2 0x25424c8a371786 0x2d9c54c86189547 0x67455188e312da))) (q (q (w 0x6547258b810fca 0x2f043e181970222 0x228c4188805012a 0x21fc03e8869119e) (w 0xfba06ec85101ba 0x144c47446199532 0x24544284a99931a 0x2a8e06e88930676)) (q (w 0x138c217849512e5 0x1ae42cd82f10486 0xf6420183dd0d6e 0x224c19d88a31062) (w 0x1f0c55187c30a4a 0x1a6410944e381ba 0x84e3e184e311d2 0x30d2271c69911d1)))) (q (q (q (w 0x125c3a249738d0a 0x14742cb859b0ace 0x2b845e14aa3936e 0xa1c21c4aa98aca) (w 0x214446788a31062 0x2c2a21cc0dd1126 0x24ec1a7821d01e6 0x30c1a3807117a2)) (q (w 0x84c0cd80390056 0xd3e0cd8aca868f 0x4cc3b283470181 0x4ce109819b01da) (w 0x1043a184d50815 0xc8419a8135169a 0x4cc0c4838907b2 0x23a4168834f00da))) (q (q (w 0x24942968aef1166 0x9ec5db80fd11a2 0x233c41888a314e2 0x214404a81950282) (w 0x125424982130336 0x165c2b2859b092e 0x622099c0dd1126 0x2f42050c1390142)) (q (w 0x102c01680710086 0xe421f80c10186 0x11fa021c19b11a2 0xfc2058bd10c3e) (w 0x2fc06180630082 0x3c4021876500da 0x4cc05080ed01e6 0x166c2cb84930aca))))) (q (q (q (q (w 0x3f421c88e311a2 0x228c538827b176e 0x6540a088cf1062 0x3744498851012a) (w 0x1ba038c2130336 0x102c5e880750302 0x1840318041007e 0x1d9403680bf0186)) (q (w 0x3cc07884e10086 0x10e0cd88d101da 0x20dc2c584d50e89 0x309c4758389092a) (w 0x2ba42c383d90b32 0x4e405083210aca 0x1c428580430c6e 0x238c10988d10336))) (q (q (w 0x9ec5db80fd0872 0x20c44518a710506 0x2540ca8141119e 0x10e06e889310a2) (w 0x1bec074839d00d5 0x1b9c3a28dfd169a 0x8424a81430de6 0x25468f848d084e)) (q (w 0x1860a280c704fa 0xe9436a84df01d5 0x36d447540639686 0x1664613849500c6) (w 0x11342af85650b2e 0x1f940a488c100c2 0xa0c0a080c70086 0x2edc538819504f6)))) (q (q (q (w 0x233c4518831012a 0x224c096885111a2 0x238c04f821301ba 0x1ce435a40438872) (w 0x18e4cf856280c3 0x18c035c1410329 0x1e7c4188c2e80c7 0x214406e88930086)) (q (w 0x10e40288a3119e 0x1a544748513146d 0x1be2dc898d11c6 0x306c57b88a9182d) (w 0x2722038c07d0466 0x20c42ea832b02e6 0x295203ac893119e 0x285c46085850812))) (q (q (w 0x1d447489a70d2e 0xf5c0b940758d8e 0x23a464b8c290143 0xe2c03a88690d32) (w 0x17f443f89770c0e 0x10c46788311836 0x201447186c70712 0x224c03789bb11ba)) (q (w 0x233c41880a080eb 0xce423389108143 0x2841ee86310c6a 0x233c418838d0716) (w 0x3294674881c8143 0x10c2ea80a110fe 0x2c4429340a18712 0xda446083170b0a)))))) (q (q (q (q (q (w 0x2d6443f8977142e 0x2924168814100f6 0x1a644d38869022a 0x224c05088e900ea) (w 0x238c36383890086 0x1bc4dd88dd100a 0x329c568889280df 0x212c1c4831b00fa)) (q (w 0x2c4688b591666 0x3f40fb80430462 0xbc59c4075900a 0x2e3406d8b32805f) (w 0x10c03a802f0eca 0x10c583827480eb 0x1f9440281470736 0x2f3a050c87f11d6))) (q (q (w 0x9ec0218a691476 0x201447580a1028e 0x2012050c87f0fca 0x21fc05087e5108a) (w 0x8cc48b87368143 0x65205fc07d0086 0x36e1ed827b0832 0x1b9206ec1f313a9)) (q (w 0x36ac26340e98ee6 0x3ce64b863481d7 0x4ce25c810d090d 0x224c5e782a51745) (w 0x12646ed41498086 0x8ac4b84173946e 0x67c506805c8303 0x55c1b9838900de)))) (q (q (q (w 0x234410f823310fe 0x15245e141f38086 0x7cc13a807b032a 0x23ac3128043100a) (w 0x16642b687e50ad6 0x1f0c628862083e7 0x21fc572880483ef 0x15ac4758043048a)) (q (w 0x1e7c2cc856d0fca 0x1a5454c41f383e6 0x2a6c31342138b72 0x4546b283150642) (w 0x1a64434880505a2 0x142c46788311346 0xe5443f422b8b36 0xe241218ca50372))) (q (q (w 0x20c410286290da6 0x9fa118c043119e 0xafc37b8b370bae 0x1cdc434887f1a6a) (w 0x182c1ed889300fa 0x228c41886330d9e 0x1894021825f119e 0x8ac474424591d6)) (q (w 0x81431482310d56 0x166c26e85d3048a 0x228c6a7871f1aba 0x8ae47588cf0b32) (w 0x21a443f82bf1a69 0x10c12f807d0e6e 0x8cc67b86da8463 0x34d4351887f1376))))) (q (q (q (q (w 0xf6419182e910d2 0x10c12f82311126 0x23a42e28a8c8463 0x8c437b8a5703f6) (w 0x18d436782470d92 0x1c7c2cf822b0c5e 0x20c46a78d5d0ece 0x18942cc88cf1146)) (q (w 0x7ce47581f31182 0x148428889a111d1 0x269a0f9c59b03e6 0x2632115c5210a22) (w 0x228c4d188e90ee2 0x2a22118c6c7119e 0xc8c37b804d08c2 0xf6c1ec828d0522))) (q (q (w 0x237446788a31062 0x23a434c88690d2a 0x137411582310a26 0x201213fc59b0b32) (w 0x21fc0ce87e5161a 0x9fa05fc0bf15e2 0x21a405f889300de 0x8c428988e90d32)) (q (w 0x18940f981f70456 0x2fe2cd859909ba 0x7ce60286bb13a9 0x167c46e84170401) (w 0x353c3b3876d0d2a 0x144447481f311d6 0x166c46788a30a26 0x2fc47185990aca)))) (q (q (q (w 0xf7c498887e8403 0x1862115c32b0086 0x308c1158893033a 0x14943e185a51352) (w 0x27443f289a311d2 0x2fc471859b0086 0x272a118c2011166 0x169410c84f50246)) (q (w 0x17d410d892b158e 0x27540fb86a103e6 0x23ac60286111b56 0x10c10088b30462) (w 0x16642b2859b0a16 0x383205fc0bf11c6 0x6741a44123906e 0x7de4e489a883e7))) (q (q (w 0x166c28980bf04f6 0x238c10980f28403 0x23a41008893054a 0x2fc13d859b0086) (w 0x2d5438d824481e7 0x10c430389590e8a 0x2f4431a863308d6 0xa9414b829d11c6)) (q (w 0x159402188cf1146 0x9ec2cd859909ba 0x2f42100c0f3017e 0x181c34286330d0e) (w 0x23ac3728b710dc6 0x144443483271c3e 0x228c41889a30d32 0x9ec2b28043119e))))))) (q (q (q (q (q (q (w 0x224c1ed83dd0712 0x2fc13d80f30402 0x20205fc59b0b32 0xf6c1c480430fae) (w 0x3ce4758a6910fe 0x1340cd84a10f3d 0xc9c07888370272 0x1a6453f886917a2)) (q (w 0x3cc47c89891346 0x10c46788a31062 0xf7419083890926 0x1d41ed83a50fca) (w 0x142c4758a6910fe 0x7da078c0bf0b26 0x3c607888e90a26 0x3c452c8cbf1181))) (q (q (w 0xe9453487e510fe 0xf6c1c4804311d6 0xce4271886881e3 0x23e403740f3864e) (w 0x124c0218af517a2 0x15f44b58cba80df 0x7ac35289df063e 0x272443486a300b6)) (q (w 0xea411d806f11d2 0x233c418816f01e6 0xf5405f804311a2 0xf7419083db05da) (w 0x1d407883650d8e 0x1df452288dc80eb 0x6e437b86a30e86 0x20c44e4833910d2)))) (q (q (q (w 0xf6c17688cf1146 0x93c22740f387ba 0x23a457a806f0dca 0x1f942b983a101e6) (w 0xf6c1c483d500ea 0x11942b280f10d8e 0x2012037c0bf0b2e 0x1a6403ac8690bda)) (q (w 0x21fc46788a31062 0x1a8c02d40f380de 0x70c0e389788273 0x4840f5818b063e) (w 0x21a43e18139000e 0x3cc47489c90676 0x23442cb856500de 0x3c41ee83210086))) (q (q (w 0x23a428989a880df 0x1bc078c3070d32 0x228c418887f00ea 0x5045ac4075919e) (w 0x10c40289a31492 0x23a403a83db0712 0x1bc07888691392 0x9ec33a80be80df)) (q (w 0x105c4d1407580de 0x1bc13d8a2f11ba 0xa52078c0bf0926 0x1b9c37a82430e46) (w 0x65c02b801f1742 0x1d9440280c5032a 0x1244481809905ce 0x35941388c5304ee))))) (q (q (q (q (w 0x171c2e181cf03f6 0x174c750849b01e2 0x28bc321864511ba 0x233c451883111f2) (w 0x9ec05f849304be 0x10c03a88eb00de 0x1d0c28d859681e3 0x129425081b91a9e)) (q (w 0x3ce5a084570516 0x4860f581ed00b5 0x48413b80990271 0x3cc3cf822b10d2) (w 0x228c41880f111d2 0x9ec05f8043119e 0x279403a88eb00de 0xf8c050406f817e))) (q (q (w 0x23d4506896715b6 0x190c47b824f1206 0x234432288f9145e 0x1e7c4f2807d0086) (w 0x224c05f81490926 0x2fc51186c700de 0x23ac05589e480eb 0x1bc44980bf00ea)) (q (w 0xc8451f87c280eb 0x2f441e083e90062 0x1d447480430c3a 0x52432285d30c86) (w 0x2fc249806f1126 0x67c71084028063 0x23a403788930342 0x9645e8407580ea)))) (q (q (q (w 0x23ac03a8a0d14ba 0x238c3218ea10062 0x1bc0a488930932 0x1f0a018c0bf0926) (w 0x1ec72a8805125a 0x19140188c650432 0x10c750849911c6 0x1f443481490926)) (q (w 0xc605f806f1126 0xaea021c3b31949 0x1be12881c3075a 0xf6203ac1ef19b1) (w 0x23da050c1931b76 0x1ab41ec40bf8c72 0x3ce1cd8afa81e3 0xdba09cc5490919))) (q (q (w 0x5261638b9f1b7a 0x25620c5c69b0061 0xc20fbc5670ad2 0x1a7401842018d26) (w 0xb1c56f85608427 0x8ae042878c8437 0xa5c4b0823316c1 0x1c2021c043053a)) (q (w 0x31bc5e642318766 0x8cc1bf8b5900be 0x1644401423b8766 0x142c0ca82458f12) (w 0x1ec01181a30276 0x6d401781ef121e 0xbdc11889bb0476 0x5040bb837f16ee)))))) (q (q (q (q (q (w 0xecc4fe8b590466 0x305c1f282a30086 0x2ab4152829d12c2 0x2e6a118c29d12c2) (w 0x1f411883e90466 0x23ba118c0430766 0x1f402182310452 0x1fec52687948087)) (q (w 0x1f411788ee8463 0x93e4c383e88477 0x1f4497824b0cfa 0xf3c507427f8766) (w 0xecc03e83eb07da 0x303c127428b838e 0xecc03e8a971a82 0x2924403424f8382))) (q (q (w 0x1b84335893910d6 0xc841ae82550282 0x5c1f583ed17c2 0x1f411d83b312ba) (w 0xc8449c8016852b 0x19ac52142bb80fa 0x45452642bb8576 0xaec43588070f42)) (q (w 0x1f400a801706ba 0xaee14a81a10086 0x1b84659865f0c05 0x30cc1258255152e) (w 0xa540ce82bb0e22 0x68a12ac23b0766 0x3984154824f02ee 0x285414580431866)))) (q (q (q (w 0x93e11d825504fe 0x93c1b1867d1485 0x71c0e0823b04aa 0x2b24118423b80fa) (w 0xc41d981a30b0a 0x46400b80150aca 0x30ec157866b0086 0x2bdc02e823b12c2)) (q (w 0xecc4ae869300fa 0x142c748424f8d0a 0x84410a82af0d8a 0x8ec12789611876) (w 0xcc3d542558156 0xdec54787250846 0x49e09385f9046e 0x7c409388a90c09))) (q (q (w 0x67c05880b70d2a 0xb5c61983eb181e 0x1a4c12a81c305e6 0x10c03e801513ba) (w 0x2ac1d9824f1a2a 0x13cc06a80f68163 0x3561aa8304816f 0x3544b08e991875)) (q (w 0xdfc3dd8177016e 0x257412780b10702 0x1642058c23b0766 0x29343d388030a2a) (w 0x1e142a38788816f 0x2ac00a8231016e 0x5c1c08119196a 0x2bdc4ae805d0086))))) (q (q (q (q (w 0xabc1d9869300fa 0x2c457a89611876 0x6340d140b78476 0x2c06b861700ee) (w 0xabc05b8b8306f6 0x258457b805d1876 0x2c44fe8a9715ea 0xecc4ae807d0d26)) (q (w 0x394c61940778476 0xecc03e8af71736 0x201c33488008163 0x53205bc7a70fe2) (w 0x2da06ac68105b2 0x1dc02180150952 0x219a05bc07d002e 0x1fc207bc7c10212))) (q (q (w 0x1f441e8119176e 0x103428241278086 0x2e6c38585f70ba2 0xfa410582190d36) (w 0x5de03e83b3055e 0x520c6c5f91151 0x297c4bc420b976e 0x25740c9814112be)) (q (w 0x8ec03b8c4d0766 0xbe4258858c8433 0x2a5c370804908de 0x862024c3b3031a) (w 0x2dc626811902ee 0x2b6403e801700ee 0xfa20c6c077189a 0x25840c682b5187a)))) (q (q (q (w 0x5c626811902ee 0x1f403b823b0766 0x2c6c3fd4177816e 0x86658d87b8831b) (w 0x542be8bb70319 0x1f402180170346 0xc403b8c4d02ee 0x19ac52f89fc831b)) (q (w 0x35606a818c849f 0x8ec06a8e6712c1 0x35603e8119016e 0x1dc62681770489) (w 0x151c11840d581aa 0x5c34d80310432 0x2a4c03b8c4d016e 0x354021801500fa))) (q (q (w 0x16140ba40b782ee 0x68c05b857d02ca 0x1ada05bc3b302ee 0x5c5248807049e) (w 0x263c0a08321024e 0x1dc03e8a0f189a 0x1de1d980b707d6 0x12630880490bf9)) (q (w 0x25840f882b90b9e 0x1f436386830412 0x1a441f581a11866 0x1dc02183b30476) (w 0xac40248960816f 0xfac61986c70d06 0x1dc1d9823b0d22 0x181472d83d08093)))))))) (q (q (q (q (q (q (q (w 0x545d9844b16ee 0x1b1206ac2b904f6 0x2bbc2fc855b0db2 0x113c20481a709a2) (w 0x854729895d0d26 0xecc1f581a10572 0x1dc3488c330086 0x27cc4fe41278476)) (q (w 0x1a9c210894f13c2 0x1c1d9895d00fa 0x2df436c855a82eb 0xdec2fc8175029a) (w 0x49c15c82151ca6 0x2dc06a80071c32 0x1b1c3418c330342 0x8ec34883eb0092))) (q (q (w 0x2de03b80430766 0x181432d8cb313f9 0x1f405b837f15ee 0x12472986c70d06) (w 0xfac0d08c330086 0x1dc1d9823b0d22 0x11bc392840a8093 0x1b8427885fd0aae)) (q (w 0x1a0c4ae8049152e 0x1dc1d9823b0d8e 0x2f9c64a8a388093 0x30cc13d80150dc2) (w 0x8ec34883eb0342 0x2de03b80430766 0x2dc30885f70161 0x68402485cd13ba)))) (q (q (q (w 0xecc11d869107d6 0x65a024c0770086 0x2c63c681151766 0x2de3c484371005) (w 0x5403e88fb0161 0x2c12058c4c3043e 0x1f40588867188a 0x2c613d80b7002a)) (q (w 0x2c41b582f91869 0x68402484c312be 0x1dc3488c3307d6 0xecc4ae80430476) (w 0x237a021c07d002e 0x11a024cc77176a 0x142409d8069004e 0x11e2db8e22804f))) (q (q (w 0x704730882312dd 0x1de055807d038e 0x2c632184410865 0x10a05bc64d0401) (w 0xa9471540d58d42 0x53632b8030824f 0x1e820bac6610dbd 0xf6c44a41778546)) (q (w 0x9c413d8bd7031b 0xe0c1c48387161e 0x26920d3c8d5169e 0x21ac4038919022a) (w 0x7d410489530f42 0x69e0d38a13000a 0x39720f8c115134d 0x9c2104cbd51a16))))) (q (q (q (q (w 0x32a4138421584f6 0x22541c1838915a2 0xe0c5a788d50412 0x69e1c381a71246) (w 0x7ac44a821507b5 0x69c1c4880d00fa 0x23b2104cb59000e 0xcf42b286dd0dae)) (q (w 0x1ec2488417116a 0x181c12c8c9f0cb2 0x306c60c881d089a 0xb5c0d389bb11be) (w 0x2d641c482090022 0x25ac5ad80808413 0x8b210ac8d5138e 0x26ec46a82151756))) (q (q (w 0x8240d38b87169e 0x69c4dd82091406 0x1bd41d541a79666 0x2dec0c980910216) (w 0x4402581691186 0x18144dd85b900ea 0x25d447689791966 0xb9c16c886b0062)) (q (w 0xa7c15e8c9f1976 0xdfc5bb827b0532 0x235441a88a5194a 0x201c44a81410fce) (w 0x12c1c480da8097 0x201c44a81410466 0x1a746268a588097 0xecc04b8a4f11da)))) (q (q (q (w 0x329468088c31cba 0x12c15180ad19ee 0x27bc64f404b8466 0x25e1198b4f0cb2) (w 0x201c3508b051169 0x94413881ed10d6 0x2d3c1c181a7193e 0x36e04b807b0466)) (q (w 0xe1c4de86a31019 0xa7c34d80970706 0x8cc06d81a703d2 0x25c0a08a3a812f) (w 0x4404c87a1100e 0x36e04b805f01c2 0x9ec0378bd50319 0x235404d89bd154e))) (q (q (w 0xdfc1c4809700be 0x3062037c23301b6 0x5740b3804b8096 0x17c03780990022) (w 0x2054025406f812e 0x17c04c82a719ee 0x12e03780970466 0x2a9c13d82a50319)) (q (w 0xe24037804b137a 0x25c11980db06fe 0x22443ab83da8097 0x2a842a6405f90fa) (w 0xa8c578406f86e2 0x36e123860c812f 0x21040ff84630da1 0x14c04886f50ea2)))))) (q (q (q (q (q (w 0x4ca029c489091e 0xc8c591413382a2 0x323a0c6c203058e 0x21c3bf41a78536) (w 0x7b64b48030810f 0x378c1638ab906e1 0x1f41aa8be51cae 0x1b843998b848413)) (q (w 0x85640183c10d0a 0x8845cf867b0371 0x20241cd836f04ca 0x8240a586f3042a) (w 0x1ff43fb87eb0f92 0x23404980951006 0x2f9472b82c709fa 0x52e03e8de305ce))) (q (q (w 0x200c67c821512c9 0x10a104c19f0f92 0x25410442158d2e 0xc413d82b50296) (w 0x27a42cb414b9766 0x166a104c5251556 0x201c3d387330a4a 0x31244034219812a)) (q (w 0x52c0d08218845b 0xc20a5cbb3056a 0x1a7c01842198992 0x8ee16c80308463) (w 0xc2122c6810061 0x191c346424f8b46 0x966491803084ab 0xc213fc6630061)))) (q (q (q (w 0x1974018428b8cca 0xa6632382e2852b 0xc2154c64709a1 0x191c35342b1899a) (w 0xaee32382e08573 0x26ea15fc2df0061 0x191c4f142d18c8e 0xb7e3238ac685b3)) (q (w 0x2b8a170ca7d0061 0x191c58a42e38c8e 0xc16262803085f3 0x1a3a18dc647170d) (w 0x191c56b433b8c8e 0xd3e323884c868f 0x23621aac6471979 0x304401843638c8e))) (q (q (w 0xe563238be686f7 0x2bda1cecd1d0061 0x199c01843a18c8e 0xeae323872a874b) (w 0x20321e7c6470b01 0x229c01843d18c8e 0xf96509803087c7 0x2e0a1f6c6471735)) (q (w 0x191c02244038c8e 0x1026323884a808b 0x23ba206c4d30061 0x191c03844198c8e) (w 0x1086537803080e3 0xc2211cb610061 0x191c61b4437982a 0x10fe60f80308873))))) (q (q (q (q (w 0xc2225c6471589 0x5d4018444f9642 0x52e323814a8063 0x21f20bacdf30f21) (w 0x14dc62e44578eae 0x119e614886688c7 0x11be31985e30c61 0x21f223fc4a319bd)) (q (w 0x294c4364487946e 0x52247c50b0fa2 0x2ab416c44a587be 0xe244e144b193fa) (w 0xa944b3863f0973 0xaf45ba837e898b 0x1674168865119e6 0x174c11984c50102))) (q (q (w 0x330c51283210d66 0x4ac28584b110da 0x142c52944b190d6 0x142c51b44c58fa2) (w 0xbe4264c867098f 0x21b409588630a5a 0x2cc407d44cd898a 0x2164262886d099a)) (q (w 0x4ac285886b0962 0x260423340fb8d2e 0xbf430b8c3304f6 0x27f454b82d90c0e) (w 0x21ac43184c510da 0x1cd44c0886685fb 0x21ac431852d0f5e 0x28dc433446790b2)))) (q (q (q (w 0x119c17cc2f90963 0x219417e84c510da 0x3ec00a86970d42 0x1fc207dc50b0256) (w 0x113422a885f1466 0x27b437283cd1306 0xf5407d88570256 0xbf643687d10c2e)) (q (w 0x14bc29684b307b1 0x1f441c783d510c6 0xbf2233c0fb10ae 0x150217ec467098a) (w 0x2604258446787fe 0x21b4233850b10c6 0x1f44096850b14a6 0x21b405584b0898b))) (q (q (w 0xbf442c850b14a6 0x3ca17ec4c50fa2 0x185c17140f38af2 0x21ac079886d0256) (w 0xbf43d7852d0a66 0x1f4443180fb10ae 0x2c944c040fb95e6 0x1594431886701f6)) (q (w 0x28dc285859b0926 0x123c28585970a16 0xb8e17b838081f7 0x5940c480d901f2) (w 0x289217ec4e501f6 0x123e285886b0966 0x131600b8a930eb5 0x61c24784730a5d))))))) (q (q (q (q (q (q (w 0xec41da886d08e2 0x30fc27282fd077a 0x3ec0b28863199e 0x59428584c514be) (w 0x14c42f5418781f6 0x3ec0b288630a5a 0xc8451242fd830e 0x111c5b5813510da)) (q (w 0x1394154853901da 0x1d6c2b280fd187e 0x3ec0b2850b0b2e 0xbf40c3886b002e) (w 0xaa4239817c888f 0x14d45108583157e 0xbf42238aef0a6e 0x3ec4318165030e))) (q (q (w 0x5541b3819482fb 0x165c21381f70dce 0x2c6c08681130b36 0x5c154c261030f) (w 0x142c42d880f10c2 0xbe217ec85f0fe2 0x29642cb886d0aca 0x218c17e852d0a66)) (q (w 0x2b3217ec85f0a16 0x1014233807315ea 0xc0c3714367877a 0x2da40c784ef01f2) (w 0xb8a07cc0fb077a 0x1b9a0bcc3bd02f2 0x64c0ca80ff0116 0x4c0bc81890282)))) (q (q (q (w 0x216c40780ef1022 0x1ebc07c806d077a 0x10bc0fb406d81f6 0x19ac16c86b300da) (w 0x2184435859b0dc6 0x5f442f850b10b6 0x1b62b280fb077a 0x159403683670a5d)) (q (w 0x151c00b80fb10c6 0x165c0be885f0f5e 0x11f4566406d8a16 0x14ac2c486e515ea) (w 0x162077c3bd0a5e 0x1b8c16c8303038e 0x1b407784670256 0x5c07d8863077a))) (q (q (w 0x5f442f87af0a8e 0x16452c886c80b3 0x142c0be885f05fa 0x279c35b40598fe2) (w 0x142c1e383eb0642 0x3be63483ee80db 0x177430582c30c55 0x3bc4338b37120a)) (q (w 0xfac1c483bf0da6 0x81c42d880f10c2 0x15d42b886b30642 0x1b44368cc3144a) (w 0x3ec28588591506 0x9bc1ed40ef90d6 0x3e6251847f0e8a 0x21b407c89d510cd))))) (q (q (q (q (w 0xce4335866f0cda 0x218435c86b3066a 0x21ac42b885b101e 0x142c2cd859708ca) (w 0xe3453283dc81f3 0x19c407886ad0e8a 0x24cc43640f18cde 0x203c43086f71aba)) (q (w 0x27e41ed417990b6 0xce42648179071a 0x10bc07886b7066a 0x124c23280f90ba6) (w 0x21ac077859b0b2e 0x142c42d880f10c2 0x3be095805910ae 0x124c51b864310cd))) (q (q (w 0x219207cc50b0b36 0x24c4436412b8316 0x126c0ba417990ae 0x5f628989390b36) (w 0x5f43d0849b0091 0x93c024417d8bd2 0x1ecc0d280d28093 0x13ac22180491272)) (q (w 0x84c00b817d0926 0xd8400a86e10cd6 0xab4155829b04a2 0x7040e383070882) (w 0x253c2c2861d05c2 0x39144e540498392 0x36ac0e481c1038e 0x12602481c9129e)))) (q (q (q (w 0x12437282510a51 0x1b9412681ed0c3a 0x126100861d0092 0x253a069c2d11395) (w 0x18740e48565175e 0x369412680d282fb 0x12430e817d0dca 0xb444fd83aa81a7)) (q (w 0x124069834f0776 0x18fc2e585fe82fb 0xd3c128824d02fa 0x12630e804901a6) (w 0x34e0e383bb0729 0x18741bd82d1159d 0x1fbc02486950796 0x20e0418d1a82fb))) (q (q (w 0x27240c7cbed0f21 0x6945f687a0834b 0x724687827b055a 0xf2c372856502fa) (w 0x190a03bc0770c3a 0x187437287250866 0x1dc02483c50556 0x704114813682fb)) (q (w 0x1245f18aae834b 0x1c9437241c785a2 0x7242f38da517ee 0xf6443742078c3a) (w 0x139c4f84229856e 0x34c1a783890452 0x71c103861d02fa 0x34e183804900ee)))))) (q (q (q (q (q (w 0x7b20bec32b0d69 0x187429480b1049a 0x34e069820101a6 0x1b8427884750b19) (w 0x187406982510dca 0x27fa03bc0770092 0xc42069c5990aca 0x2f720e3c3131ad2)) (q (w 0x1a8440041ed8692 0x8a63638b08840f 0x77a126c6dd13d5 0x358424a89590ea6) (w 0x218443589511626 0x84c00b854310b6 0x33ec26c8a6c84df 0x5c435895104de))) (q (q (w 0x62c43282010426 0x9bc20b812a84df 0x2b52095c213002e 0x46405a426f8eda) (w 0x1a54285801710ca 0xaae4318aef0a5e 0x21846a78cc304dd 0x3542137c86b10b6)) (q (w 0x3ec03682ad833e 0x21ac2cb85650b36 0x217c52c886d0556 0x3c444d406d8a16) (w 0x1adc1028243085e 0x12cc3b18b3d0d72 0xaa400b852d0f5e 0x21ac3f8806d10b2)))) (q (q (q (w 0x166c1558a590ad2 0x2184285885f0b2e 0x5bc431885b101e 0x10bc3ae406d81f6) (w 0x123c25989950d72 0x3ec0b7885b10c2 0x142c2cb859b08ca 0x14b407782ad10d6)) (q (w 0x1b42a180fb10c6 0x1b6285859b0556 0x3542077c2ab01dd 0x1b429e80ef0336) (w 0xaac285859b01f6 0x216414283da80db 0x185c3728389078e 0x3be436883d0b12))) (q (q (w 0xf243bd82b301f1 0x219c3f7861b0dca 0x1b407d85890932 0x21b407d80ef0f1a) (w 0x3be285859b00da 0x1e3403984551c4d 0x124c26388670936 0x165c2cd885f0aca)) (q (w 0x1b407d850b14b2 0xa9c23b407381de 0x119c34b853a81df 0x3c6036840507fe) (w 0x66c3c6850b1855 0x1e32078c0fb01e2 0x126424d886701de 0x166078805881df))))) (q (q (q (q (w 0x2b0c0af81631021 0x1e34153819b124a 0x159451b849b10ce 0x142c2cd84930b2e) (w 0x14ec078c07301f6 0x3e6036840507fe 0x4344ac84f716e5 0x159c0ab84270042)) (q (w 0x217c1308b1b123a 0x5c2cb859b01f2 0x216c40788610a16 0x215c3f8806d08ba) (w 0x22c48e40f980b2 0x3ec37a8aa281f7 0x218447f810301fe 0x215c3f8885b101e))) (q (q (w 0x3e429987af00b2 0x28dc53c886680b3 0x217c2cd80ef05a2 0x1cc036850b00b2) (w 0x1b4078846680b3 0xbe4436407380b2 0x1594039885f14b2 0x1b428580590b2e)) (q (w 0x1b617a82ba80b3 0x1142039c5651ce1 0x12dc32940ef8a22 0x145405a8d1681e3) (w 0x7240e281cb0d2a 0xd743de81090f7a 0x3e62db85b30d8a 0x223207dc6c11199)))) (q (q (q (w 0x40e190832b07d6 0x8041098b6d0b2d 0x58e0e481c50396 0xe244f881470ffd) (w 0x16dc37083c70fbe 0x58c03e88630b6a 0x58e43c89470aca 0x58c1e685851901)) (q (w 0x16dc37081c90396 0x19fa0b1c9470b6a 0x3ec1ed42618642 0x2fa42b2838915ba) (w 0x7140e581c912c2 0x16d42db86e102c6 0x15c423f40fb928e 0x142c46685970b36))) (q (q (w 0xc8c13d86c51906 0x16dc1ec83db0642 0x227441285b30b4e 0x7140e580fb1076) (w 0x58e34c88630392 0x9ec2cd826107b9 0x16dc31e8c830926 0x244a130c5b50b66)) (q (w 0x233440e8015050e 0x21e41d0821f04c2 0x16c40b183890722 0x3ec100883b0b6a) (w 0x7140e486951a2e 0x58e34c88630396 0x72c2d889431561 0x3e2130c8cd038a))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c40f859b0a16 0x218c0e281cb0392 0x3e60b1888d0d32 0x72c40f82611a2d) (w 0x124c18e81c9038a 0x3e634a869701f2 0x124c18e84991199 0x986589881e82c7)) (q (w 0x7240e281cb0d42 0x1ad2154c0f911aa 0x21e42dd83b10206 0x113410f821b0912) (w 0x6740688ab10bfe 0x14941fe87bd0eaa 0x15c42ba87df0a42 0x2c4c4e8859b0aca))) (q (q (w 0x169c2d883630b32 0x3e446a889d0b6a 0x2a1445d807d10c6 0xaa468b80fb1076) (w 0x72c0e281c902c6 0x84c5b6859a8207 0x7240e281630206 0x982081c0f90396)) (q (w 0x71407c88d50426 0x1ad2130c1c90396 0x38ec091c1230bb6 0x14843a286a510c6) (w 0x166c2b88575115a 0x9841b185991626 0x20942d382a91a2e 0x235407d883b113a)))) (q (q (q (w 0x7140818be901f2 0x3e60b181c90396 0x3ee19585130c59 0x346a081c47f0b31) (w 0xa24041416384f6 0x7164fa88ec8107 0x1fd40e4ca071229 0x383c3fa41cb9006)) (q (w 0xa261ac893c84c3 0xaa607c83c317b5 0x9a2155c0f908d9 0x102a043c267010e) (w 0x3e44a742ad81f2 0x3e07c800e85b3 0x22006c0f90019 0x3e4540400981f2))) (q (q (w 0xbd607c8ae885c7 0x1f3217cc0f915dd 0x3e418242fd81f2 0xc1607c8b7e8607) (w 0x2f6a18ec0f917a9 0x3e464d434f81f2 0xd8e07c8cba86c3 0x34221b3c0f91959)) (q (w 0x3e455f437b81f2 0xdae07c836a877f 0x2d6a1e2c0f916bd 0x3e427043cb81f2) (w 0xffe07c8b9687fb 0x292a202c0f91bd1 0x3e460e440b81f2 0x17607c805c885f))))) (q (q (q (q (w 0x1c82219c0f91c89 0x3e4169444181f2 0x110e07c895685a7 0x1d02223c0f9126d) (w 0x3e4518445581f2 0x3ae07c80ea88bb 0x1652233c0f91825 0x3e406e446d81f2)) (q (w 0x11c607c86f881bb 0x130207cc0f90895 0x141c26b80cf1522 0x13c0488417016a) (w 0x402067c1970326 0x242c2b2803716ae 0x166c2cb88090926 0x7b2225c513133a))) (q (q (w 0x7b60ce83c316ce 0x2b44da8c6107d5 0x26d466541a38346 0x242c65f89d68787) (w 0x68c6308967042a 0x68e1e189b5015a 0x8541e1c9d11011 0xfa44b382a31216)) (q (w 0xd740f687c9136a 0x19420d1c7f30346 0xdfc2ce8999057a 0x97c48d80810846) (w 0x1c21aec7f3075a 0xd7402183e30b4a 0xa7414b8bdd075a 0x1c60d187f3054a)))) (q (q (q (w 0x39b20d1c30d07b9 0xaa214ec899022a 0x6220f9c1f316ce 0x35520c4c2f502be) (w 0x1a8444c42a9822a 0xe2471542a98552 0xcac1ee8e0d04f6 0xfd41fb89da86bb)) (q (w 0xaa615487f687c7 0xa76109829d0fed 0xf7444243e387c6 0x2fc322827b054a) (w 0xf8c4388233103a 0xaa414e82d1060e 0xfcc1f88488853b 0x172214ec29d0926))) (q (q (w 0x210c0ec83f107ee 0xa76154889f053a 0x1b14100866b0c9d 0xca445287b505f2) (w 0xa9430988850656 0xfd41fb86450c7a 0x170a14ec29d0642 0x227c1fb83f10ba6)) (q (w 0x124c24443298552 0xfcc1f88329053a 0xa744dc8842853b 0xaa444f83f707e2) (w 0xfd41f88c40853b 0xfcc1f888f28553 0x34fa14ec29d1142 0xaa44524329871e)))))) (q (q (q (q (q (w 0x216c35286991132 0x59c0d8429d853a 0x6c60f58a0305ba 0xaa613d84990c65) (w 0xb7604581550329 0x3fe14e80ff1999 0x1bda1f1c3fd0c85 0x521f8c27d0506)) (q (w 0x19640fa43f39cae 0xa620fac015121e 0x2d3c1ff42c5858a 0xfd6119865913de) (w 0x140a1fbc1c11325 0x13c4fb43018602 0x292458283171a46 0xa7408143ff853a))) (q (q (w 0xa3414883a90ada 0x34b450583d88207 0x68c4308a7088e7 0x2edc04a826b0352) (w 0xa1c50381a3853a 0x1b9a23ac3d5122a 0x11de14e8093011a 0xa746bd80550f59)) (q (w 0x11dc136880308fb 0x272406482eb168a 0x239450583150622 0x232c416886710a6) (w 0x11ce1ea847308ea 0x272a23acacf006d 0x7fc39d447f846e 0x12442a58551009e)))) (q (q (q (w 0x12dc28b850f08a2 0x38c4414448f853a 0x1e220d7c1a9035e 0x2c4c40344c19722) (w 0x25e0d08096898b 0x125c16e87ad03ed 0x131e14e859b0b2e 0xfd222ec47508b9)) (q (w 0x2c14524807b0282 0x132650d87c088eb 0xe82266c56519f5 0x22421dcc3b9045e) (w 0x115c1ec44d18546 0x292445844d39122 0x50440186a109ab 0x1bfc72544e190ce))) (q (q (w 0x17c161823d0406 0x64c1b8837309a6 0x21f440188cb105a 0x17e14e84570fc6) (w 0x504062807d0462 0x2392269c15f02ce 0x2e7c19784e38d2e 0x22c437386ef03aa)) (q (w 0x392c524811100a2 0x15841cb83930326 0x20b406282c706e2 0x21f440181411196) (w 0x236c0af87e302ce 0xe4e14e84d310ce 0x200c0a0821309a9 0xe4e1c984d310ce))))) (q (q (q (q (w 0xe4e1c986a309c1 0x1d6a1cbcd7b0029 0x22c41c980f706fa 0x1fc0b640f78426) (w 0x94c71f407f853a 0x2ec1ab813f0422 0x1e740cd80410182 0x2efc17a80ed00fe)) (q (w 0x64c249850d00f6 0x20b42cc8597032e 0xbe443e85651196 0x22c440181151006) (w 0xe4c510855d0426 0x1fe43380f70562 0xe4c40181150eb5 0x2ee109834b1162))) (q (q (w 0x2392060ca3d0fc5 0x1fc05d40f799f6 0xe1a03fc23110ce 0x1c12c840d0bf6) (w 0xe4c158856300fe 0x1dbc2f0407f8016 0x1414242859a8177 0x41c0cb837d027f)) (q (w 0xdc2083c8b10f82 0x1f443e8457177e 0xc644a0820e82db 0x66c12b85830882) (w 0x1c0058b8d01ae 0xe4c09282d500fa 0x37645da420f81ca 0x9e20c0c18111b6)))) (q (q (q (w 0x60471f81e509da 0x83c3ce89bd010a 0xe4c0b6812511ce 0x22c443e80e5057a) (w 0x200c03e889105aa 0x2bec1a888e482db 0xe442b285830882 0x4940cd88e704ae)) (q (w 0x29cc47883290fc6 0xe4c401816d002a 0x2c5c680d7057a 0x1fc43e80e5000e) (w 0x5b603e889105aa 0x219c3ce8d251005 0x66e0cd80c08303 0x4d402081890181))) (q (q (w 0x2c5c680d70336 0x3da020c803000e 0x45402040c18aca 0x219c43e81811006) (w 0x1fc15d82f300da 0x165a020c8b102da 0xe4c2ae856506fa 0x200a020c04101ca)) (q (w 0x109403487c1020a 0x282c1898a830a12 0x1a842ae85650d2e 0x219c1c9800707aa) (w 0xa8c6ec859880d3 0xe4c2ae856507d2 0x58a07bc0691122 0x236c1f583e90296))))))) (q (q (q (q (q (q (w 0x5403488910d42 0x1b415d82f301ee 0xaf402086a510ce 0x1c0058b8d01ae) (w 0x1292020c07f01ca 0x1a84433832b08e6 0x3452034c69711ca 0x2152036c4c30bf2)) (q (w 0x20438b8015043e 0x1a44488a9500da 0x1fc35088db05a2 0x39416d88670ac6) (w 0x2c12034c0410726 0x54036c80314e6 0x219c09ac23301ef 0x33cc168416385b6))) (q (q (w 0x188c0b180f70bfe 0xb5c03f8a951c7e 0x39416d88671442 0x177c47241638726) (w 0xf4c5c584150382 0x224447385650fc6 0x1104083880282db 0x5b41dc817f1a02)) (q (w 0x3dc5108b590102 0xb5c4f580d700fe 0x22c40b182db10ce 0x2e34072804100d2) (w 0x4d41c980070016 0x22c402082db10ce 0x3dc433410780d2 0x239207bc8b105b6)))) (q (q (q (w 0x1b7470685ff13ba 0x3dc5ac82330712 0x27ac08380431122 0xe4c07282db10ce) (w 0x1122034c0690082 0xc8409d86c508c6 0x165c1ec850b06fa 0x298c02287c081ef)) (q (w 0x1f41d688671c7e 0x22c41c480f71122 0x2efc02f4045895e 0xd2c1aa86b680bf) (w 0x379c26440f791ca 0x9545f686bd0f3a 0x8bc2b284f1008e 0x2e3406b807f13d6))) (q (q (w 0x1a407280070016 0xe4c1c188b105ae 0x13c434b843a808f 0xe040348047067a) (w 0x87c43940478726 0xe4c35086a5070e 0x1a6406089ea81af 0x35c458811510ce)) (q (w 0xe4c12e8803176e 0x35e19d855c8183 0x157c351844d178d 0x29cc458806d10ce) (w 0x219a036cb33002a 0x200c03e8107960a 0xc841af80f6826b 0x70c03f83d3165a))))) (q (q (q (q (w 0x239207bc03f0382 0xcec16c84cd008a 0x70407b806d0aca 0x36406f807f000e) (w 0x4d46f287c111e2 0x54401804714e6 0x30426588b11666 0x47408340458726)) (q (w 0x22c406f8047000e 0x200c1c980c10996 0x38fa036c01514e6 0x2ccc022806d17e2) (w 0x35c03440458726 0xe4c023804501ca 0x106020804580fe 0x125420b81ff0b31))) (q (q (w 0x1bd438c804d03c2 0x54c048813f0de6 0xa745db8193032e 0x1a61c4836e808f) (w 0xc4c18b81fd008d 0xb1c465882d018a 0x45403f804510fa 0x192036c8031162)) (q (w 0x1b443386a30d32 0x306352806d800e 0x414189833109c5 0x219c16388030f82) (w 0x541c483ae81af 0x28ec6bd83710f3a 0x39c0768bbf00be 0x30443382c701ae)))) (q (q (q (w 0x11443e8393018a 0x132c020880300fe 0x33fc43e404180da 0x1b614e86ec808b) (w 0x1bd203fc29d0de5 0xa7441940c1853a 0x35e14e8770818b 0x1d0a06cc29d0eb9)) (q (w 0xa744ac40df853a 0x3b614e874481cf 0x1b9a07bc29d0e19 0xa743754107853a) (w 0x4d614e883e823b 0x2be209dc29d0ced 0xa743a44163853a 0x60614e8b4682db))) (q (q (w 0x74a0c4c29d167d 0xa74415419b853a 0x70e14e88268383 0x2aca0a1c29d0285) (w 0xa746a741d3853a 0x83e14e8d5c83cb 0x34f2108c29d0e05 0xa743d64253853a)) (q (w 0x95e14e8b8084ab 0x37f212cc29d0c1d 0xa7455a4279853a 0xaee14e882e8563) (w 0x14fa0adc29d02b5 0xa7453842d5853a 0xbd614e851c85b7 0x185218cc29d1455)))))) (q (q (q (q (q (w 0xa7405e4329853a 0xcee14e85ec817b 0x1321a8c29d0939 0xa7401e404d853a) (w 0xcde14e8336807b 0x2f4a1aac29d162d 0xa746174357853a 0xdf614e894886bf)) (q (w 0x387a001c29d0005 0xa740fb4393853a 0x14e14e805283ef 0x33a0c3c29d030d) (w 0xec465240cf853a 0xebe03e8bee853b 0x258a1dcc07d18d1 0x380c1ed440d82de))) (q (q (w 0x1f22212c195082b 0xb2418b43c38786 0x144428680d88877 0x11062cc859b03fe) (w 0x39a10cc2190ab9 0x12ec5da4449820e 0x115e45b849b013e 0x4d4231c1ff0099)) (q (w 0x140a242c10f09fe 0x42455583130c96 0x26438e41098662 0x105c4be81948133) (w 0x56a24ec4910ed6 0x56e3c9841715da 0xe2c37782551005 0x132641688cb10fa)))) (q (q (q (w 0x7ca265c2a709a1 0x126403141f3854a 0x1444286845080c7 0x1f3c25b81330f02) (w 0x8d43004451882e 0x13365d28866846b 0x7da119c2330029 0x235c16e8d6104aa)) (q (w 0x1662268c56b1072 0x118624a848d08c2 0x134e444815710dd 0x7da09cc1390b31) (w 0x123400e8429020e 0xb740a885490912 0x122608e870083ef 0x954263851b01cd))) (q (q (w 0x7ec51344d585ba 0x2724493838b071a 0xcc451244e19c1a 0x139e33586d289cb) (w 0x47e3f4811f0fc5 0x1942275c2410c19 0x52276cdd11606 0x137c09d44ef854e)) (q (w 0x1bc23d8b43092e 0x15ac5428a591982 0xb6a037ce130722 0x1d34229413b850e) (w 0x26dc26a406d80da 0x13540c944f191fe 0x13d6048818889e7 0x13de2cd8a350d71))))) (q (q (q (q (w 0x3445cf85bd0399 0x1da413c85690752 0x6e437b874f01be 0x80c0fe826681a3) (w 0x43427f813484cf 0x9e614d8014826b 0x52056c0ad0029 0x2dc18b43a98cb2)) (q (w 0x65a27ec1d91b1a 0x93c22e413f827e 0x11d623a8014849f 0x5227fc8470029) (w 0xf7c3f943f587ea 0x140e4aa86b287bf 0xc020c3c1871639 0x109c00e804f08ca))) (q (q (w 0x14140c981970b2e 0x2c6c41088b90b36 0x77c3a980e6803b 0x166c0ff8571092e) (w 0x1dac28241df8b2e 0xa5c1fb4301827e 0x15c5e2429780fa 0x29b4094808b032a)) (q (w 0x166c08981ff092e 0xfde20b80b50b2e 0x6620c6c3d70319 0x1c5408e808b02a6) (w 0x33fc18b832f03c2 0x30ac3c64199858e 0xcbe08a8bb883c3 0x126420b81ff02c5)))) (q (q (q (w 0xd2c46f816395ba 0x6bc51b83d78a26 0x236c46583f68a0b 0xf5e0d7850507ae) (w 0x14164328d250f35 0x14263c6822b1989 0x24640ea8797008d 0x14142848115065e)) (q (w 0x14165ca814f035e 0x1264286851115d5 0x121c544841715ba 0x142643e887b10ee) (w 0x201c503862d1005 0xd141fb450f8fea 0x5643f988771026 0x45440783f68a2f))) (q (q (w 0x69228ec11510c2 0x28dc46d41a58536 0x4d42318adc8a4b 0x20b40c388be88c7) (w 0x149e28e8300830f 0x1492251c4a30b35 0x2d3228ec3010a3a 0x634498452580fe)) (q (w 0x220a295ca690a53 0x14b6462886d142e 0x9b2234c4690a55 0xf7a297c1ab0352) (w 0x254425843df94a2 0x215c01e87d08a63 0x4547088861101e 0x14ce20381590326)))))))) (q (q (q (q (q (q (w 0x14d6289885d05a9 0x219443082d510d5 0x9141e48c348a6f 0x7864a881e0848b) (w 0x2192095c1150255 0x2d60ac8951016a 0x144c41a80cf11bd 0x21840ef43c9827e)) (q (w 0x71e6e381c683bf 0x217a09ac1350099 0x203c42b87d1007a 0x120c2a7403d90c2) (w 0x13843f344838b32 0x15b416387cb0fba 0x14e62418b191806 0x22243ed838f13e1))) (q (q (w 0x1a8c01e853910ea 0x18946bd81951476 0x84c2994539880e 0x1122299c6a30a72) (w 0x13dc0cb851b0122 0xf746b0827b09aa 0x21dc40982b71102 0x55c0a88ba7136e)) (q (w 0x32e20a8c2dd09a6 0x56229cc7ef13da 0x15945ae853b8d42 0x184422e8bbd0a72) (w 0x215c6b084d48a73 0x13564db88771102 0x14cc35181510a71 0x1861d1806082a3)))) (q (q (q (w 0x19b45a083dd1ac2 0x204c15b88811c1a 0x134c0ab8ba71d3a 0x15ac268886c8a67) (w 0x6540c984831926 0x16e40a8853309a3 0x38420a8c6a30c4a 0x217c1958cff0d42)) (q (w 0x54443a88891186 0x146c07641518d46 0x15ac52c847b106e 0xa0c24981011c9e) (w 0x358416d813904f6 0x134c43b8881136e 0x2542978d7b123a 0x78a09cc151002a))) (q (q (w 0x1c542f0866f02fa 0x30408e876f01da 0x347a08ec283003e 0x1d2c03f84530042) (w 0x474136836d166a 0x53c141827d023b 0x35ec5db841502a6 0x22244618d6108c2)) (q (w 0x14bc09c88b910ea 0x16e40a88015012a 0x56209cc18b0c4a 0x5f608a81518426) (w 0x220415b8a251105 0x2a14160810286db 0x272426a83d90626 0xadc43e851b0932))))) (q (q (q (q (w 0x204c243888110ae 0x954377410390ee 0xe341c580510522 0xdd419d891d11fe) (w 0x21ac47282c706e2 0x114e0ab88d3106a 0x11ee2788521098d 0x20b44658a0b008a)) (q (w 0x11609c845310ce 0x1264263cb130a75 0x11609c8453008a 0x40a07dc0fb0a75) (w 0x11609c86a3008a 0x230c45f80fb10bd 0x11609c86a3008a 0x3ee44082b70c59))) (q (q (w 0x23fc351847b10b1 0x21bc444888b102e 0x23fa022c045112a 0x1140c5410388f6) (w 0x16ac2d68630808b 0x54c0a7811c8273 0x9f4141852f032e 0x4766b084611af6)) (q (w 0x11ee24a85750b31 0xccc37b82f506a9 0x13a4182433388f6 0x38ac6d582ad01ba) (w 0x235c08e40dd879e 0x1b4c2ba860c823b 0xe443368b4115f6 0x1054141827d023a)))) (q (q (q (w 0xe4a08ec0950a5e 0xf645f68521051e 0x204c43b836d1392 0x220c15b88571102) (w 0x220442b878f06ba 0x369c5f6428f8d46 0x5d61ee81751c76 0x9ec3518bbd0536)) (q (w 0x1141e78611138a 0x545d984248537 0x18444e2827b0536 0xa6e1478045079e) (w 0xc1653489c910d9 0x1fc38f411b8236 0x14a44764225844a 0x14ea1c9c8d310d6))) (q (q (w 0x21b4163832b14f6 0x1a8c35081e0884b 0x46c1c9842514a2 0x46e351828f0536) (w 0x234c41a835f0f41 0x47608e8d7a83c3 0xa3c14d811b03c2 0x189402285430b72)) (q (w 0x206c6d08bd88237 0x12411c82d9006e 0x272444040498c22 0x14841cf806083c3) (w 0xadc409836d07b2 0x78444088830cda 0x1142dc88570092 0x12608d86a30c4a)))))) (q (q (q (q (w 0x30143bd85cb17f9 0x35ec00a82a7177a 0xe242ae814113e2 0x275401b86e509d2) (w 0x184411c82d9055a 0x104c2454061879e 0x1fc0f28091092e 0x113432a81cd0ece)) (q (w 0x15942ae855f095e 0x23b4469852a83c3 0x11f43bc423990d6 0x2edc1ec8bc9061a) (w 0x23b416383910472 0x8e6469883510d6 0x24c41018d4d144d 0xe443368b4114d2))) (q (q (w 0xa3e430880f10da 0xe2c51381fb173d 0xcac04f8625071a 0x272470688d71072) (w 0x474147832b1262 0x12403082390a86 0x1894351811b013e 0x31fa024c5b9008a)) (q (w 0x194c1898b350196 0x291c35580d105d6 0x146c146829104b2 0x2c4c4e483d90a42) (w 0x204c43b80fb0b32 0xadc42b84991102 0x150c2dc86c70d46 0x186024887d008a)))) (q (q (w 0x247c1078b411601 0x220c51b85990a42 0x220443e849900c2 0x18602488771026) (w 0x63469d838b07b1 0xcec143828d0522 0x20d443588e5058e 0x73432a409f91a6)) (w 0x4c0c487690197 0x161461284af0eee 0x20b40a08bbf024a 0x418082))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,143617366974359995321851920390),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1116972981198831736),(10,1425454),(11,14362787926),(14,8043298378478862458902),(19,4381532852081048213366829793575056),(23,102816082485383),(24,1139540462862155890),(26,360314360146567175),(27,139104395952309),(30,8043618185734082969631),(32,344405636606171524156202045232168999051291),(33,139102583791803),(34,9150625511933514039327),(35,2028456379765134453063313912938514),(36,614091105789440953202309079071),(37,1116995523670302840),(38,1837523629521952844),(41,309520071990888152693945393170),(44,119309226369078),(45,126456119214201),(46,869298094256513184),(47,72542633564357355266506770),(48,614088082036018818246244778015),(49,986403774698610702),(50,1117024664419754118),(51,121510666264731),(52,103907808657450),(53,10402127886),(54,27203635184217025241235462),(55,562999985562935322),(56,869292046606090270),(57,136354274148496),(58,1040434330005020807),(59,139104395567159),(60,9150621008333282427014),(62,1581239),(63,1823976541990764550),(64,1135039062660833455),(65,4169428061659701960721),(67,8486322008206633984042),(75,1121502421832638609),(76,1085463728604979335),(79,41210936098284923888942787503592005663),(80,2398342472750273388566),(83,8892375487988342292488),(84,986394433817034909),(85,139104932995265),(86,106115422855214),(87,6494042137349443420294),(88,1139543212715114672),(90,74961887282253502278451222),(91,136895842115635),(92,1121502422705283248),(93,15053047625036465766440),(94,15089684368967696883726),(95,72846525437937515333279914),(96,1841990940500246534),(98,15089828484155772616714),(101,1594337496853528626),(102,563012082002829371),(103,34458186293667913147867158),(105,9334921799391557591120),(106,139103724642491),(107,2515318406498269078399538766151752),(108,307039356319764441765379637276),(109,33853944681719847845167138),(110,76473708761173773769719923),(111,1824012830304206920),(113,563016481593196636),(115,1747451636638908488),(116,9335115462422140510346),(117,1139543210903175344),(118,1837523629186318408),(119,2028466292354126579842684035416070),(120,522480784801194034),(121,563016481592795165),(122,103366643810350),(123,1769969634775760968),(124,9335169526510470766707),(127,15089589791725851959306),(128,139104395854000),(129,36573695802017279820185631),(131,1751918947952836614),(132,4464630028179209642009),(140,117659959230487),(143,9298276037809067155484),(144,100617059360889),(145,67959316885320832617320655019689041954),(146,1139531116342124698),(147,1139543209829433519),(148,2332724718724998253256490438705158),(149,8080493622094966546455),(152,1139543210433405103),(153,50033617788947),(154,247614909666656279058337488919),(155,8486322025807343861928),(156,7584129072),(157,34155844045687832680062990),(159,48384350347286),(161,15089589791726120427526),(164,53199192941416428486459447),(165,58337349314986192985776143),(166,16443531378),(168,12483182678),(172,14362820694),(173,19109741743016439309604697009566171151),(177,34760786742001492612628511),(181,102265051635847),(182,30226466282645351352041542),(184,30238650253319),(185,62128245628942),(186,42041866001024804185132386236274057264),(187,9150454352606544199696),(188,9297996782740225589302),(189,1035927981531652239),(190,837732206544936983),(192,14942272545964605792262),(194,1080966727188471920),(195,594277109557407124334551162911),(196,15089702383366206349318),(197,1892466),(198,284756434579470302256195575854),(199,105562780696640),(204,164715775311125497603479633633888740458502),(205,255045873156951779398740230154),(209,819690869530943519),(210,8892366574258851537069),(211,132502896615590),(214,914287355043897375),(215,15435751459),(216,8338914712451731021991),(217,94018043199622),(218,98416089710726),(219,1022419930287661190),(220,14905419600110310195234),(221,2312442300355490579888528234397719),(222,1135039057291722886),(223,99515601338502),(224,299613227610234533879222730786),(225,20771540473460427820889876541177536546),(226,1135043459901522009),(227,16949685325883951595234815622439567394),(228,74960485185548572250464286),(229,9150666030035836985374),(230,23757373539),(232,10402258975),(233,4132561611054912176172),(239,450647957438004398381582565430),(240,2442141233948646695905379636861450998813704202),(241,10847144912192706764806),(242,1824026575273435208),(244,1040428282691272873),(246,869290945887281182),(248,540494631138484247),(249,1085473624813707417),(250,8486344547101800710190),(251,247616118740090380872858198043),(255,6241755206),(256,2039922),(259,14429241374),(260,1139514067938369561),(261,11677196310),(263,1837537374155546696),(264,123314234080380806385729546),(265,1761394),(266,139104932602043),(268,990912328974418034),(269,66499000275189672045895722),(274,13904270432720198832308230),(275,1342104577746755594),(276,9334921798840191492241),(277,819734300642762767),(278,136349643120670),(280,1499250),(281,12550758446),(282,129757070352523),(284,623996739915803103569832796191),(285,102816485367922),(290,1139543209023873138),(292,1139540460647653546),(294,76473302833720013427794067),(295,1139543212379816050),(297,14942074387581001416719),(298,14351814606019314769930),(299,14351832620417824284678),(300,4575283473772280610860),(301,138554573168781),(302,102816283836462),(304,1116998272918454302),(307,31339235852329),(311,41209759577400027235224257388106809398),(313,792729752825061391),(316,132503030833198),(319,15235440754),(324,1085473624411078809),(325,15235178610),(330,134705409843314),(331,126456790638765),(332,819754100241612915),(334,869297544232296605),(340,11879194732),(341,132506319429812),(344,309520072802634976027696832584),(347,9150449853955188408377),(348,1117019165787865203),(349,34456525915544701768908806),(351,102816350888050),(354,9335043393282626437235),(358,11289668611578937106450),(359,9335137993064728445102),(360,15436898419),(361,72844680538322124993282214),(362,37481165033591828967620696),(365,30225543783293934528356366),(366,6107160587),(367,9335169523761758765171),(368,1139540462795399282),(369,9335174027361318961352),(370,1080969475833340048),(378,1837523629521862681),(380,136903761952921),(381,139102986379445),(382,98968060395688),(383,544759813944144032382082695302),(384,126449743486998),(385,9335038901779036323954),(386,9297978734806611484720),(389,8855419042361449373723),(396,2535548812645488755624815850799110),(397,6899902034917157068915),(398,869293696008708231),(404,136123747942639491146247041674447245361158),(407,4243142982560062423071),(409,309515235365168893407090982937),(411,299611715936415142285970522137),(413,30225543832837929415491615),(414,990912328974688403),(415,1135012669683376192),(416,614054529363309102598229131288),(418,1117010367815032890),(419,1139547057717354611),(420,869290946692645017),(421,1117024663345430617),(422,138548935262296),(423,810744701695393960),(424,297135835857889432578000748568),(426,224308761493592),(427,1837523629387677725),(430,1139543204996587575),(432,869293696008708238),(433,842273747646120104),(435,7121294495597609738408),(437,1085473625149415595),(445,98967590625448),(446,170161290386944797283166628070484345298978),(458,9335169523759611019379),(459,11677196314),(462,837732206746263575),(464,6936818044912748806259),(466,76171182059276399673557106),(467,1135039062660849834),(468,102815679758382),(469,76473708761177622731669619),(471,12281651264),(476,1085473625149415478),(479,986399382491603098),(481,138548934737950),(482,76473745654671269923790993),(484,74961886831840756607737878),(485,1085466477988216974),(487,9335169526510470668403),(488,851280397144834163),(491,614090803521191601555058122783),(495,52895116839129746579578910),(496,16712040618),(497,1085497266796888209),(498,842273747041992818),(502,6936818046562150465651),(504,123616354697173141394153506),(505,102266258800655),(506,102814673125422),(507,34760417793608120027856927),(510,132505379938449),(511,282276625233713352284165029894),(513,1103481976277581939),(514,8043622688235273388188),(515,981886983817388059),(516,6899902032168378056819),(517,8080516178031825715357),(518,981886975428763675),(519,36271648796553706417479720),(522,2398342468351689973774),(524,9334894774494520754291),(527,12027736550504451858438),(528,869297544567668850),(529,869297544567799922),(535,1085473625619161248),(537,98967926169768),(538,7718191139),(539,105562713768000),(540,119861129666661),(541,517944196267687955),(542,563016481592844317),(543,6899870498173819601010),(544,37480390162240046914650140),(545,869298093652418713),(547,869296444452053127),(548,247613398103517339262421909510),(549,6457009010670976614429),(551,1139540460714762354),(552,284757342565251230067086057478),(553,5030631847935023776678176929308703),(554,1085466478256726191),(555,1135024762163879953),(558,139104396001498),(560,630798),(561,2292159900122305414181799197925399),(563,74962293209700666021634190),(564,37783175123055852743254071),(565,7583932464),(566,9298194947179332100238),(567,2434168959531839468935591106019362),(568,869298094189404320),(569,9150666050926558060591),(570,842220962765455391),(571,1751926095852224527),(572,435806883542358030672054009992),(573,1024077),(575,1139543212044017803),(576,15839084643),(577,50583641997327),(578,247616118666294397380174561303),(579,131953878302778),(580,212942008510136900825406062598),(583,20106906160966786723153420287257755654),(590,8486340029204830699534),(593,7584022601),(594,102808699732014),(596,963870386016346143),(600,131953609867318),(601,1116998272919207993),(602,284756435538809090376894529542),(604,130304812490868),(605,138548129792015),(606,2312442299146564760276648040136722),(607,12470404365078758055954),(608,648574977029038110),(609,1139516821147566234),(610,136345280970782),(611,127006076248144),(612,39880612679051971493057484462653366282),(613,797233351043711040),(614,8855274924974552252467),(615,131956025802833),(616,76171477202666978376146970),(617,8043645209524696244251),(624,20106845313730116643365882750908514320),(625,131955824722032),(626,4612231017210124361753),(627,134698563895356),(629,33853944681719847442513954),(630,164715941728402772009561597957872185344034),(631,132503030603822),(633,2454419177555575822974026829258778),(634,15089702383366206349327),(635,1085464275340427320),(638,75259432692148651298250774),(639,842266593169178670),(641,164715941667555539572456375688543833808930),(642,69519949891265581921296415),(644,8855473085555501883450),(647,9150666030035837321246),(651,9150548933142494634042),(654,72544035498870016882434079),(655,1035927975759634514),(658,2028401908288117789427740214116358),(659,69519949760654595725123615),(661,37783175064489815731265582),(662,76170370253907369942245407),(663,3154403342),(664,1117024663346004022),(666,2454453846526764071802749114081311),(667,614087779435349809391328755766),(669,15503671382),(674,563016480049340476),(681,7896026202250874249246),(682,792729753027223687),(688,517946396431958042),(711,508942495175229478),(712,7584022545),(720,1085494515534741673),(754,108807751488354105707266086),(760,463901001343385614),(761,1117024664621465800),(774,33853944681719847509622818),(797,93469629595694),(800,9187564030578843320350),(828,544997681681326127),(836,8043627195683057139855),(837,16711598166),(863,1139547611097038878),(865,9150670557827942711496),(877,9298240001317547622554),(884,9335137993066674520209),(887,14315123789751604543522),(888,1139543212044017839),(891,15089887040847405711394),(894,132505111232621),(896,118477903405421912725274630),(898,6493907013966452818001),(899,14499591230488700059682),(900,50031738871839),(903,3187043),(905,3186983),(907,1135039062660710570),(909,3186987),(915,3186995),(916,62871263855890825760309384),(919,2028399433919380983149711151349784),(920,1139543209292456105),(921,16106790942),(926,3219787),(927,869298093920854161),(935,3318099),(941,986372986695770134),(944,80273610948638),(949,126449676247070),(954,463901001343385631),(956,7869822533871926741820353624195106),(957,819754099772031030),(959,8486322008206566809616),(961,8486367065094702358570),(965,963872585039945786),(969,517970588104056854),(972,9597222986),(980,1085468127255675049),(987,111611974221965),(999,517970588104065111),(1004,126450682683407),(1014,35738087784477),(1015,1139543211641249949),(1029,13623353361),(1032,819735405792378934),(1036,864771402066083904),(1038,129757540212911),(1051,123617277192009961460531234),(1056,1486237360424845382),(1060,30238650351641),(1063,1017924578943811722),(1065,8855473083357954695207),(1111,8080525187430506422427),(1124,8486466144289054720050),(1145,7583907910),(1147,8597218666330316988586),(1149,508932599234945041),(1150,136355549216860),(1151,50031738740758),(1152,1117012566838542358),(1153,130304208887976),(1154,544999334170386520),(1155,8486484160886587252763),(1156,869298093518168209),(1158,30225064158939170161885194),(1161,463901001410535466),(1162,62126769504303),(1164,2080555025),(1166,50031738740750),(1167,4464621021529241034800),(1168,544997682688041007),(1171,544971292731129894),(1172,563016481123033141),(1176,68723839295544),(1177,139104396050640),(1178,139104396001482),(1183,1139535512979595432),(1186,1139531664957218976),(1189,1139516820342284448),(1190,864791192133902366),(1192,1117010367546597430),(1197,47833453879321),(1199,1139516821147631770),(1203,1085473625686343855),(1205,1017933375103951017),(1206,1085473624679514269),(1209,1139547611097170101),(1213,66528037314607),(1214,1035930179346415643),(1215,1085473625619013777),(1218,1135039063399211180),(1221,8486484158686758821927),(1223,102816753819802),(1224,8043600154838469697559),(1227,66528238559257),(1228,1135043453391888414),(1229,981886983817388046),(1230,68727597621277),(1235,8053997654),(1236,7651115062),(1237,563016481592983602),(1238,43985163116575),(1239,76171218835662161023672476),(1240,103366643654795),(1241,684613667639451678),(1242,106115557187614),(1243,745549),(1246,9866182799),(1247,15167873163),(1248,15167996013),(1250,1085497266260017296),(1251,15167774859),(1252,66524816007216),(1253,139104396001450),(1254,102816149790862),(1255,65288783458239154064924822),(1256,8389263389),(1257,124258841083918),(1258,139104597450972),(1259,138553095487518),(1260,16710811702),(1262,2040035),(1269,990912328639144083),(1272,517946946456313882),(1274,1135024762164027481),(1280,1035933471706898479),(1281,124259512213643),(1282,132506319282349),(1283,1116998272918429726),(1284,950328248973025330),(1285,9150666030035837517881),(1286,106115020226720),(1288,76171477256673341741662238),(1291,409875398806396959),(1292,139102919434394),(1294,6715263390866586460175),(1295,1085495067505336465),(1298,563016481593032760),(1299,2271877479334687806636249575604240),(1300,68723839270941),(1302,1085497268139204777),(1307,925784),(1309,2080587793),(1312,139103389311181),(1315,7584186472),(1316,47832447049754),(1320,563016478237351991),(1321,8389328925),(1324,8389353560),(1325,869297544769020057),(1326,1085473625686147217),(1327,1810520),(1328,118210385412143),(1331,396364600662482975),(1332,68723839295536),(1333,563009333223710749),(1334,56630755123282),(1337,131948911910927),(1338,66526628208720),(1339,120410617634955),(1340,132506319544525),(1341,391843957598208031),(1346,8389353552),(1347,869297544366366874),(1348,62129319895114),(1349,1121528813870252141),(1353,963870386016215063),(1354,106115422855322),(1358,1751962934190071846),(1359,106115489857593),(1362,1135039062661112010),(1363,792729753094414482),(1364,986372988373540878),(1371,131954280898624),(1373,1085473625619144864),(1374,1139540462862344349),(1376,68727060889677),(1384,11878801468),(1385,116006262300722),(1389,1085473625417687185),(1390,925788),(1395,131953878245434),(1398,517961790601289747),(1400,1121502421899804825),(1405,563016481593065532),(1406,1139516821147631786),(1407,30226576990133590665265222),(1410,47832447049742),(1417,8120885328),(1425,247606143921320289786875199528),(1427,1103488024195801248),(1428,106115490054193),(1429,544997684231667760),(1431,47153419920031281007812623),(1437,819734300642762778),(1440,68727597441077),(1441,68725651284021),(1442,117269494144196338226946082),(1444,9150620994039631102016),(1445,35738087759897),(1446,122105197422654854925770786),(1447,102816485294234),(1448,106114214731921),(1449,986394433816969373),(1452,103366643802266),(1457,124259445063818),(1458,869298094323531929),(1459,106115020071065),(1463,100061531258905),(1465,517963990765748250),(1467,103366643761299),(1468,869296444452053046),(1470,136355885244596),(1476,76169411027715291604025498),(1479,1139543208419590174),(1481,788210208669253766),(1482,819734302857355290),(1486,11031603344631304355874),(1487,517946396499173414),(1488,29922832695026112912244742),(1491,8043618185727237677083),(1492,76170369961136558778802226),(1494,59927343505434),(1496,15168282794),(1497,9664061455),(1498,56630687957006),(1499,3154370582),(1501,396364601467789343),(1503,1080966175620202523),(1505,7583907854),(1506,56630687907854),(1508,562985691509047338),(1509,105557411618831),(1518,98967590600734),(1519,85221816000646),(1522,1121502422638174368),(1524,864790096045736000),(1529,986399381686542483),(1530,1035945574924869696),(1532,102816753819818),(1533,463903200903553035),(1535,1116978479696125980),(1536,1117012564556595289),(1539,102815478431790),(1540,391845606865551379),(1541,138553096110173),(1548,1017933375103950986),(1552,9150404801458388541468),(1553,132506319184045),(1556,544997684567400496),(1557,720913),(1558,1085466478122246174),(1560,1139531114798727325),(1561,1139516821147680944),(1562,139104597450940),(1564,91818885767306),(1569,26391433527327),(1578,12281651230),(1580,7121168376112922632222),(1581,869298643206905886),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1589,131953609809974),(1594,120406858768467),(1596,130302598029450),(1598,96768767614991),(1603,869297543762387097),(1609,1135043460169924701),(1615,1116991675178483832),(1624,1117025214175502509),(1628,124806650757288),(1632,68727262109756),(1633,9150404784419448447030),(1636,544999334170386488),(1644,842269348726972551),(1654,1080943078694838302),(1655,544997684231815206),(1656,563016481592803357),(1659,8080516174183870578843),(1661,8120926295),(1663,517946396499173398),(1665,1139513522210095258),(1667,846779546028318867),(1672,69518842685763405895426071),(1675,1035926881885814886),(1677,463901001410535438),(1679,40686628233247),(1681,391843957598109727),(1684,112434676557185976996626482),(1686,62126769537071),(1687,132505849667754),(1692,75264229273503114548084790),(1697,869298093920878737),(1698,869297544030847121),(1699,1139543210836107409),(1700,25840603840529),(1709,10994520703100713795622),(1712,991305),(1717,123617129618052973334986786),(1724,2069053383298060412922936460328966),(1725,3154370586),(1729,2213875032562933686298),(1734,463924643527843887),(1735,270248416054075421),(1740,562982392370028573),(1744,1139543212379472041),(1749,139104395796656),(1756,1810545),(1759,105564793733142),(1760,6107562013),(1762,1819486138248028170),(1764,7584055313),(1769,7869874537931530052946568073805858),(1770,16624574905800796888358939),(1771,1135043456009371735),(1772,16107307089),(1777,100059182391311),(1781,1139541007517220880),(1786,9150404794861318799407),(1798,66524816048183),(1800,8043744286519219970071),(1804,119857237680263),(1813,139104395690160),(1816,56631426211878),(1830,1139535513248047272),(1831,1135026965348057102),(1832,1139516820744831129),(1834,1085473625417654417),(1835,102258474082319),(1837,986399930166952070),(1841,76471642491624498616574016),(1842,981883686357368922),(1843,1139543212379611305),(1848,136349643571292),(1850,1135043455740772441),(1855,106114751733806),(1857,869295894964707473),(1863,124258371461259),(1865,9335137993064527020204),(1867,544997684231733304),(1870,9298140900131283918875),(1871,1135039057962442833),(1877,12281905238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570229 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c0208a490a75 0x1062dc8045099a 0x1d1c10d880f0e0d 0x22c048841f121a) (w 0xe2c06c846103fe 0x1ac435583d90fda 0xa4412c8a470b56 0x146c48f8565051a)) (q (w 0x24842cc8b130a42 0x27c0208499146e 0x1142a185b90d46 0x10636380610092) (w 0x21ac472846911d9 0x24c4473404591a6 0xdf4436409f9416 0xcac3578861101e))) (q (q (w 0x235c1c581c681a3 0x24c41ec82c71072 0xa3414880d102f2 0x248418285210a36) (w 0x11404f8499146e 0x18402485b90d46 0xa440e340418082 0x9b2022c38d0716)) (q (w 0x62a024c1e300aa 0x11ec02640418082 0x64c048818900c3 0xca204fc197027e) (w 0xa34148808b0122 0x21b2068c33b032e 0xb7a06ccafb1c1a 0x45409f40fb8c22)))) (q (q (q (w 0x216435081590a26 0x10602088950d46 0x27a08dcadd10f9 0x2b74472411d822a) (w 0x1341aa413f99f6 0x16ac2d68a4682f3 0x1160228e0c838f 0x78e2b8824703a5)) (q (w 0x3584076851b06a9 0x5043ad40ed88f6 0x163c41641ff8326 0x13d40c9428f8352) (w 0x42c060429b832e 0x7fa156c29b0222 0xb660ac8513022a 0x239416fc0950275))) (q (q (w 0x2d12175c8d3106a 0x65420a852f04ae 0xd7e10c81588627 0xdb602082d108b9) (w 0x1a943c783451855 0x215c02d81210132 0x2cbc1ed43939102 0x1ec233827b054e)) (q (w 0x17f42268041093a 0xeac35281590c22 0x6ca209c04105a2 0xa84256815f0aaa) (w 0x13a41bd86c3024a 0x3ec4ea80370802 0x272c1e784130b0a 0xeac30882351846))))) (q (q (q (q (w 0x363a0afc04105a2 0x5041b941b3871e 0x1b942748389024a 0x1f442c280fb13aa) (w 0x87c1c9815f0366 0xb4430883ab1396 0xf3207dc36d0082 0xff42ab816b05fe)) (q (w 0x40406e8e2b138a 0x220207cc0f90c22 0x5d20afc0fb06ba 0x3e413d82a1054e) (w 0x3ec03b8a41060e 0x17f422e83ab046a 0x3e602082d10c22 0x16144ea866b0435))) (q (q (w 0x117410f815f01f2 0x3ec02082d11396 0x247c123825881f3 0x291c6b084990ace) (w 0x21f4440811b146e 0x21f443d88750baa 0x3e436380411102 0x642288eaa81f7)) (q (w 0x237c480886b123a 0x57e46988351186 0x10e42898a37030d 0x126406b416b82b2) (w 0x219c56e8d610a36 0x1a9443288610962 0x3e4363815f02d6 0x114c461415f8082)))) (q (q (q (w 0x95c0e386ee82d7 0x9cc2b041758616 0x7c0fd8175032a 0xe2c1c681cf0352) (w 0x3834493827b0142 0x540b589c90656 0x57c18382c708e6 0x1bba0afc04101f2)) (q (w 0x5ae0ab82571172 0x65207dc15f01f5 0x95412b815f8116 0x4441ec838b0dde) (w 0x3440c6828d0522 0x564352886b0676 0x20d446982eb02c6 0x5d6472888111be))) (q (q (w 0x148406b41878a86 0x46c51b818d8a36 0x46e43e849910ee 0x3e407d81870d8e) (w 0x5620d9c04110f6 0x2d2c244423587ae 0x28ec0a984c8848f 0x2e7c270838d03aa)) (q (w 0x282c2668e0d0142 0x8d4352847310ce 0x10441688cb11b6 0x8d6352823484e7) (w 0xa44088838b1af1 0x3447068927051a 0x20a443282c71392 0x63456e42eb918e)))))) (q (q (q (q (q (w 0x71c24c818d946e 0x25ec11a82eb05ff 0x61c2a186c704e6 0x1040d980f901f6) (w 0xcac33c804481f3 0x20a443282c71392 0xac2022c8db118e 0x2a1452c8d610a36)) (q (w 0x21d433680fb8ad6 0x61e43b88811106 0x230c476815700dd 0xa9c09082768367) (w 0x1bc03d84bb002a 0x9ce0ab891d0e12 0x6241b9833909d5 0xe444988b410da6))) (q (q (w 0x2314336847b01da 0x189413988211172 0x61c0d9805b0026 0x55c26842738c4a) (w 0x2314528885e8563 0x61c13981b30562 0x61e07c80410c4a 0x1a9442b82b70245)) (q (w 0x21ec28b866d01da 0x21dc40988811106 0x562091c04101f2 0xc7c35281cf1c62) (w 0x9ce35281588367 0x20d446980fd013e 0x19443398b2285d7 0x1b4a0d9c1b3057a)))) (q (q (q (w 0xdb6591864901b6 0x327c5e4821f0f51 0x6cc1b682e70586 0xb4412f8c2305d6) (w 0x237c41a88d30c4a 0x80c190839108f6 0x194a0d9ca691262 0x19cc1618b4318ea)) (q (w 0x9f40a083330682 0x80c0d980151af6 0x20d4476893114d2 0x1bda0d9c30711a6) (w 0x1b4c0c48339175a 0x3b41c889311682 0x231c41488e10cda 0x26422b87a28587))) (q (q (w 0xbae02d81210d4a 0x53c1898bc5048d 0x35ec04a844d02a6 0xbac00a884f176e) (w 0xc1c16888d71072 0x16c00982c3000a 0x1b540f186d2848f 0x19b423d839114d2)) (q (w 0x6cc3128d61048e 0x1bbc12b8a3a8367 0x7740fd81d9144e 0x3834493838b071a) (w 0x21b446b8839058e 0xce406d41e391c2 0x24c45a086d3101e 0x19b4528847b0722))))) (q (q (q (q (w 0x6cc11c830503c6 0x61c07c86250246 0x19b466040db8082 0xdf435a41238722) (w 0x19b4482851b0a42 0x21f4441887b0baa 0x61e43b88131102 0x238447682ff11cd)) (q (w 0x3342b581748367 0x241445f40cd91ca 0x217a0baccc1117a 0x78e45c88bf08d2) (w 0x144c0ac86a50246 0x334336839102ea 0x150c11a41238082 0x1040c381b30246))) (q (q (w 0xdf2091c0f901b6 0x2414430880f0a42 0x1142b88a0b0656 0x19b41c8854507b2) (w 0x61c0d980cd0246 0x11606d80f90082 0x1b942658565031d 0x33630886251c56)) (q (w 0x3743ea82a11cc5 0xdcc0a084d3028e 0x32c410f80cd0712 0x21bc16883ab1396) (w 0x2fa2066c041008a 0x33444b40db8542 0xbfc44840cd808a 0x104066888f112a)))) (q (q (q (w 0x28242ae40cd808a 0x38c369856506d2 0x216207cc1410cda 0x30415680131692) (w 0x205c0a9814f01da 0x33444a886f1116 0x2162091c041008a 0x5641078d6b0d4a)) (q (w 0x1ad435985130a42 0x15d42b883990382 0x205c07186d31252 0x5d6336886f1116) (w 0x3b404582cb0181 0x181c2ff821f06ea 0x64c0ca801902ea 0x222c40b82d10246))) (q (q (w 0x2254066888f10de 0x215a022c041008a 0xc2a066c35d0462 0x220474e80cd05fe) (w 0x7dc56e412390f6 0x11409141758932 0x75449341238082 0xe2c1b4811102d6)) (q (w 0xcac70680a10486 0x2860ab88211392 0x22f40508231174d 0x10409181571186) (w 0x11406640a1808a 0x36e410c40cd9102 0x220443b82d5068a 0x220c43d80cd10fa))))))) (q (q (q (q (q (q (w 0x33a066c0450082 0x8c4091c86b022a 0x56446f88350a86 0x23b43f385850432) (w 0x23220b5c1470282 0x38342c283690432 0x504432897d0656 0x15742578a6c830f)) (q (w 0x144c0d9ccfb0aca 0x8c40c3821302b2 0x61e02280410282 0x84c0ac81c50365) (w 0x5ac0c388e10282 0x1140508141019a 0x11410940a18082 0x5ae0228230819b))) (q (q (w 0x61e50c8dab0605 0x27543728295059d 0x395c0ca41b38c22 0x7160f8886a8383) (w 0x22c148828d0651 0x136422441d58676 0x33ec28f808b1ac2 0x25445898cfb08ca)) (q (w 0x29240868861101e 0x65400c821302b2 0x5ac0508193038a 0x542050c041008a) (w 0x18c47241c58256 0x21ac6c183d880c7 0x230c0ab816b03e3 0x7de05088810722)))) (q (q (q (w 0x16c07680130181 0x5540ee82ba83f7 0xadc5248d2314f6 0x10443d887510ae) (w 0x43425e4155808a 0x21840c9837106e6 0x24c45288339174e 0x5ac0aa8391060a)) (q (w 0x7dc06681591682 0x55605086c7008a 0x124422f805700d9 0x1b4a036c113176a) (w 0x7fa0eec5af0b5a 0x3340ac8115068a 0x3360b5815510ae 0x150c41a812311bd))) (q (q (w 0x1040b5821302b2 0x1402091c04502aa 0x314257820f084e 0x1d6c2b281910aba) (w 0x203c4a88cfb1626 0x5040a9812314a2 0xe44109815903ba 0x2840aa816b019a)) (q (w 0x32425e4123808a 0xdc41b98193066a 0x77409181f11b06 0xe4453483d90406) (w 0x114050816b019a 0x40c11888588143 0x2254444888b102e 0x33602280a110de))))) (q (q (q (q (w 0x40e2b584831239 0x16140d987ef01b5 0x36e1228187024a 0x3b40fd82ad10b1) (w 0x53c3ea80db112e 0x205c0a0814702a6 0x71206dc86f1116 0x225406d81930462)) (q (w 0x33402280a10082 0x36e5898150819b 0x225402280cd156e 0x44c24740458142) (w 0x1f3c20b81330f26 0xfe423280d68143 0x35e34a8044819b 0x15ea091c52f05b5))) (q (q (w 0x13740c8875f08c2 0x166c2cc80d1055a 0x54c0ab88211172 0xf72068c40d174e) (w 0x2440cb41338522 0x3fe0a9818901fe 0x1cf407b84291081 0x4ce193813282a3)) (q (w 0x1120aac09102e1 0x11440ac416b8d32 0x21d442b81550d2e 0x5c643b881310f6) (w 0x24c404a83230625 0x217c462852b02aa 0x1a5c0ac41879172 0x55c037852d0367)))) (q (q (q (w 0xb4422e8171030e 0x5d452481b280df 0x21d443e8857090e 0x1120b8c8771026) (w 0x3440ca41878d2e 0x217c45f815503aa 0x78c41088b9099e 0x43421a80ee81a3)) (q (w 0x12dc5b9851d0a1a 0x61c00c81590872 0x34447f891d02ae 0x35c022806f02e2) (w 0x1be022820102d6 0x5e2068caa50abd 0x27c23d81130312 0x3be41688cb11ce))) (q (q (w 0x272c749824b1c55 0x1341fb4171859e 0x5ce0b9819682f3 0x44c0c488cb02f1) (w 0x11840cb819502e6 0x5bc24a844083ab 0x2bb4465805f02f2 0xd5c220405f882e)) (q (w 0x105c02f8499038e 0x11ec0ee817880bf 0x22c060805f0722 0x105c57681d50122) (w 0x33c2318a3680bf 0x21ec43e8ae7082e 0x347a0b7c1af10ee 0x43403641d5889a)))))) (q (q (q (q (q (w 0x18441e28100821b 0x4a424a835683c7 0x141c045815b0182 0x29240aa851115da) (w 0x149c20b8115160a 0x21dc409887b10ae 0x11c2d48d288253 0x53c0fe83230efa)) (q (w 0x29241978a7b0536 0x78a023c2c7022a 0x4a40b88505054e 0x35c168869702b2) (w 0x56e022806f02d6 0x11c1c881dd013d 0x57c0604047822a 0x13457681130312))) (q (q (w 0x149c20b847b013e 0x11c432886110da 0x1a5c0ac8129035e 0x11435480d702b6) (w 0x203c02f404d82d6 0x6a4023405f90ca 0x564094805f065e 0x11435480d7030e)) (q (w 0x1340b5806f0a86 0x27c23d813480bf 0x203c43684b118d6 0x80204fc86110ae) (w 0x33a06bc04500be 0x203c10981590256 0x133a067c54310ca 0xd3a089c59b14b2)))) (q (q (q (w 0xd244a582a31ca2 0x45429d41298342 0x8ac39f8014826b 0xac448e8d7b078e) (w 0x215c5d3885f007a 0x144112403d80fa 0x654028c1ab047e 0x444085856113e2)) (q (w 0x9dc0cc817682b7 0x5418b81cf0352 0x1ec0428091029e 0xb1c0cb8193176e) (w 0x4a4441415f8b72 0xcc406087b101da 0x73c18b83150592 0x543c782a304ee))) (q (q (w 0x1ec04580850122 0x204c43b8197176e 0x4a609a815f1102 0x62a09ac51303fd) (w 0x36643d241298252 0x1a54094415f8f8e 0x21b46a3878c8253 0x189413784930936)) (q (w 0x14c44a88b1319f6 0x35842dc86a102b2 0x1a54094807d10d6 0x19b44cb41298316) (w 0x5de46187b9118a 0x194a0c3c1f3080d 0x161455e41998cd6 0x194426d84be835f))))) (q (q (q (q (w 0x83c56e41dd8caa 0x78456e41e38182 0x53c0a98141058e 0x238446d8829118e) (w 0x237c10982d883c3 0x4a403e88650402 0x1b8c257819883e3 0x7841e38585024a)) (q (w 0x25f40a081f1058e 0x4a4483807d10ca 0x86c3668e748333 0x23f46ec85650b36) (w 0xdbc1c484430e7e 0x1a5c08f82c7043e 0x2a240ac41e1828e 0xa5c38b819903c2))) (q (q (w 0xb440a080d1089a 0x3b427141e18252 0x239c07782ad02b2 0x54c0f0882d1196) (w 0xdbc1c4844281df 0x1c5c34b821f02ee 0xb1c09482d1052e 0x5de0ab80ef080e)) (q (w 0xcbc288801b03c5 0x564708801d160a 0x3a7441088b902ee 0x54c0ab80ef0616) (w 0x78a00ec07d029e 0x2f0c04888f30852 0x21b4068844d0962 0x21844078867174e)))) (q (q (q (w 0x4a403e82d1003a 0x760a781530282 0x84c0ac81150791 0x3be09480918402) (w 0x78600e817782ae 0x8040f082130a61 0x1b8a00ec07d003a 0x16140928b6716fa)) (q (w 0x4963f387c5078e 0x33624f80cd0b31 0x50408282ff0249 0x34a092c6c7028e) (w 0xa8c1b08dd90782 0x1ec19081cf04ee 0x4940cb8cff062e 0x202c6f54125858e))) (q (q (w 0x16140d7873f0abe 0x1a5c0928bbf078e 0x740a0819902b2 0x1cb41738342824b) (w 0x145413b825706c2 0x73c0d4801b03fa 0x29ec09a81ff00f6 0x49408a8b05065e)) (q (w 0x123200dc3d5058e 0x1e3422684a70456 0xf1c2c2873f0abe 0x1f400d88670fa2) (w 0x6e00e81470282 0x33fc73283591321 0x34c2b2832105f6 0x1cfc3ca84a71b92)))))))) (q (q (q (q (q (q (q (w 0x217c1858407078e 0x4a414b807d0036 0x14da00dc01d02ae 0x804077886712a2) (w 0x74363801b0426 0x6e0ab812900fa 0x27c42b0810b00a1 0x3dc380401d8032)) (q (w 0x2b0428d83370a42 0x330c2ea86b31992 0x21840ac869710d6 0xe6404f807d101e) (w 0x87c1ba83730192 0xb4414b871710da 0x7443388650032 0x6c0948193032a))) (q (q (w 0x21aa028c07d04be 0x58c36389d905fe 0x2194407886700a2 0x1f40c98195003a) (w 0x150c00d825f0252 0x1440e2819280a3 0xf2028c01b00fa 0x65400e81590d2e)) (q (w 0x217c228825f0326 0x744328861101e 0x1f40c981950032 0x14400d825f0252) (w 0x27e0be8192807b 0x26a200dc01b007a 0x219c42f886b0a6a 0x1f400d886510c2)))) (q (q (q (w 0xf410080510252 0xbbc56980628037 0x8841018ba1064a 0x7642f88d1b173e) (w 0x1da43ac81dd039a 0x64429781890d2e 0x4442a18153029e 0xb1c5db811502b2)) (q (w 0x546bd801b002a 0xf1c1d3403d8036 0x68468d827b07ce 0x6444c8821f0642) (w 0xc5c6ea8b9f0f2a 0xc2c203898b0106 0x5403e8157120e 0x35ec163812905a2))) (q (q (w 0xf600d8015007a 0x5401e817d176d 0x2aa456e403d8036 0x540a08ba71bc6) (w 0x18e29084a280a3 0x219c00a80511af5 0x6e01e801b00fa 0x118461580ff05e9)) (q (w 0x1e3440788610456 0x1460c38990807b 0x17e422380730abd 0x73c13b82710136) (w 0x9c2039c321173e 0xdbc10f82751872 0x271403989670712 0xa9453c8a030d2e))))) (q (q (q (q (w 0x4540ac8051058e 0x50414b801b00fa 0x14609482d102ae 0x1ce0cb8c7d062d) (w 0x1cfc6a181a102bd 0x4dc56d89ae8107 0xdbc0a4821f0642 0x4a403e80830712)) (q (w 0x1172041c2c7054a 0x14404180ab01ba 0xb441638073020a 0x4a40a0801b054a) (w 0x1460ab81290122 0x14412f815b0325 0x2b6a028c051013e 0x21ac01e84f70642))) (q (q (w 0x1ebc5b782a50d2e 0x1f40a387d103e6 0xf41fb8158807b 0x203c430812910ca) (w 0x1f440f987af16de 0x2d201ec07d028e 0xf410982010232 0x1f40a387d103e6)) (q (w 0xf6028801b0252 0x30471580ed10d9 0xdd41b980c90712 0x640458275043e) (w 0x203c430819500f6 0x1f434b886b0326 0xf4028801b054a 0x2de472a8b3a8033)))) (q (q (q (w 0x64c03e811900fa 0x14414b801b0032 0x165a00cc03d0252 0x194c25f84d709b2) (w 0x88410181b905de 0x7642f88d1b173e 0x1d640ee85a9039a 0x14bc0c4807f0ed2)) (q (w 0x55c16381110322 0x82c08a814f02a6 0x1e5c6e9403d802a 0xbb41f482b50f42) (w 0x9541328b9f0642 0x8841c48d49032a 0x15844f881ab0446 0x4540ac8697058e))) (q (q (w 0x6c00c8015007a 0x14600c803d0326 0x56409482010791 0x64c02881768107) (w 0x2762028c05102fa 0x7542fe409189f2 0x3e40c486070042 0x3140bc409f81da)) (q (w 0x27c435809102b2 0x2e9c6f18bb708c2 0x21b4407886102a6 0x5443282d102e2) (w 0x20a048c0151af6 0x2e9c10981590256 0x64028809102ae 0x6e03e81290036)))))) (q (q (q (q (q (w 0x6600d8019072d 0x159443a816f06bd 0x21dc51b8add02ea 0x6e0a0887d1026) (w 0x14618a82e90575 0xc5a041c0190739 0x13c0ec808f00a2 0x20c00d819280a3)) (q (w 0x299a00dc0190252 0x5641a283ff083a 0x80413b8213039e 0x1ec0288015054a) (w 0x4a443d8193032e 0x6c03e801910ae 0x1fc6e2401b8106 0x17c468d8055047a))) (q (q (w 0x14608581110322 0x4a443d88130382 0x20e00c807d10ae 0x137402b80c10421) (w 0x2b745e1846102ea 0x204c43b8191090e 0x444094887d10f6 0x1f400c88570216)) (q (w 0x246076811a811f 0x1e3c06080971102 0x23c0ca8a3b0116 0x4a443d881310ee) (w 0x4143d8810b0222 0x5400c807d10ae 0x30404840838106 0x1cc34b82c91102)))) (q (q (q (w 0x1e3c28482a302b2 0x24640aa801502ea 0x65c0278e57090e 0x204c43b80830326) (w 0x21f400d885710f6 0x20e094807d0032 0x37444080ed1105 0x266c05e81410d2e)) (q (w 0x1f4c4098877032a 0x2d4450683ca8117 0x1ec042878f0342 0x6c15281f30116) (w 0x1ec408a81590106 0x6403e8857020a 0x540288d7a810b 0x4a443d8813010a))) (q (q (w 0x21603e801910ae 0x2dc0ac878b1775 0xcb444085e50d2e 0x6843b687b10662) (w 0x24640aa878f00fe 0x73c18a832107de 0xa9403982770592 0x6c42b887b1026)) (q (w 0x13c03d80830c4a 0x640428193032e 0x65c1f9812900fa 0x1e9a00cc019010a) (w 0x3cc4cb87c903da 0x6e40488071332 0xd3a027c51502b1 0xa941f78a0d0e62))))) (q (q (q (q (w 0x962039c0ab0756 0x18d431982410862 0xfbc1c4827b06de 0x6344038c6107d6) (w 0x15943fe86c7128a 0x20e51b859909ba 0x7b434b804f0f4d 0x6e00c87f30036)) (q (w 0xfbc3d389cf18b5 0x3f4190812f07d6 0x540ec8317173e 0x643f982c70036) (w 0x28dc04183c30a16 0x200440182c70e66 0x2bfa027c0190fe6 0x126456e8417038e))) (q (q (w 0x1ca041c5110a1a 0xa245ee407380ee 0x1f243d3896d16ce 0x201c4cc80f3132e) (w 0x130400a40859012 0x1e9c57882a5056a 0x1a5c0ac876b12b6 0x643f98801010a)) (q (w 0x13e02782d100e6 0x644038733098d 0x30d2045c04f0d2a 0x1cc7268cb9164e) (w 0x1fca039c0771cce 0x1cc34a8019010a 0x1312027c04f0116 0x1ccc4eb40738e66)))) (q (q (q (w 0x44c51b88e6810b 0x22e09f8c930a26 0x79406f84d70b2d 0x26ac32881cd0ece) (w 0x1ff44038d611332 0x36a047c80908f6 0x201a048c0190e66 0x6402780910402)) (q (w 0x395419084f6812f 0x154c24d8789056a 0x144c403807d0b36 0x804109880702b2) (w 0x646318801012e 0x334073404f809e 0x25e03182d50a36 0xf1c2278c5f0161))) (q (q (w 0x1f402787f0813f 0x15e4535404f8032 0x63410381588163 0x200c3fe880700e6) (w 0x32a05ac6c70e66 0x37c0b6876709f6 0x1a5c0ac80830a22 0x1f246e08577016a)) (q (w 0x166426e87fd033a 0x644018a370e66 0x2de28a81b2816b 0xb1c05a87a7045a) (w 0x644018a370fe6 0xd468d841e816b 0x5b400a8ced1766 0x1454291801b0e8e))))))) (q (q (q (q (q (q (w 0x67c3d381510f12 0xf0c62c8a850aea 0x1ff402780b51012 0x28dc399859909ba) (w 0x201a00dc0191006 0x80400d80190122 0x274473a401b8036 0x8b42cd40358b36)) (q (w 0x2ac6a381a10926 0x87c03481268123 0xb1c16885ff02e2 0x5344ea40698c22) (w 0x33ec225856502e2 0x27c10987c902b2 0x18443f9809100d2 0x13c00c8077171e))) (q (q (w 0x297c01b40698036 0x399c0ac8bdd0a26 0x1dc5c780690d42 0x1bf201bc0190036) (w 0x1f241e180b10926 0x1a640482b5033e 0x1e9c403822d09c9 0x24405b8c2a8123)) (q (w 0x1a43c488090f4e 0x13c00d87f3006e 0x126c1e1409f8032 0x1e2404f819d0157) (w 0x6c3f9803700d2 0x30aa04fc019009e 0x1a43c48201045a 0x13c00d87f3006e)))) (q (q (q (w 0x244a04fc09f0032 0xa940e980150442 0x1b5432184df04f6 0x124c21684a10c0e) (w 0x2c42bc839b14a6 0x27c0ce87c90786 0x1e2440486251002 0x6c3f9803700d2)) (q (w 0x201a034c019009e 0x3cc05884931516 0x27c0ce87c90786 0xdc404806918c6) (w 0x643f9801b009e 0x67405587888037 0x2ffc61540378342 0x15e4738404f8f0e))) (q (q (w 0x13e1a6804f1cea 0x52034c5190211 0x7bc00a409f83d6 0x2c60f380148157) (w 0x5205ac2710029 0xa9400a40b78542 0x27612f809c817b 0x52062c29f0029)) (q (w 0xc6c00a40c99726 0x36e18e80148197 0x52073c1e90029 0x306400a40ef954e) (w 0x3de611801481e7 0x5207cc3670029 0x33dc00a40ff9a0e 0x42612f8dbe820b))))) (q (q (q (q (w 0x52088ccd90029 0x97c0b841138f52 0x49650180148237 0x52093c8f70029) (w 0x10bc00a412996b2 0x2be05780148257 0x5209ac1850029 0x1bc400a413f903a)) (q (w 0x4de09b8014828f 0x520a4c25f02f5 0x168400a41318262 0x53e4578014829b) (w 0x520a8c9cd0029 0x25ac00a415385a6 0x55e22a801482ab 0x520acc43f0029))) (q (q (w 0x11b400a40818102 0x57e5c4801482b7 0x52017c02f0029 0x1d400a40bf817e) (w 0x12e025801480eb 0x520b6c1a70029 0x69400a41218242 0x1c6038801482df)) (q (w 0x520b8c1b10029 0x26400a417787be 0x5614e80148133 0x1fc201ec25f0079) (w 0x6600c807d0036 0x6e200dc0bd0169 0x33406f828d05e2 0xf7409986b51c1a)))) (q (q (q (w 0x1fac74b851b0a42 0x175400c87f50ffa 0x281c40088071006 0x1b1c1838019008a) (w 0x5e61ae8806819b 0x33400c80450fea 0x3344988808819b 0xc1c3f987f5140e)) (q (w 0x25a066c019008a 0x5a04bc5d5153a 0xc1c6c6817b8426 0x15942498a7482fb) (w 0x19ac2e989d51266 0x61628986b70d72 0x1a5c00b8a1702c5 0x1fd443783070402))) (q (q (w 0x64448888f102e 0x1a5c0664163819a 0x62600c805e830f 0x2b7404184850f25) (w 0x20044018733146e 0x5c0c487eb0ffa 0x8040b18307030e 0x12143454163819a)) (q (w 0x16bc2d48650830f 0x302408b81068313 0x1fd401e8d7a820f 0x740c9403d8032) (w 0x14ac4048e4f1d3a 0x1fca00ec2c70312 0x13600c886f009a 0x2dc219838912e5)))))) (q (q (q (q (q (w 0xb8c10f8dab06de 0x45e53c86111396 0x205c3fa811d112d 0x202441c8046823b) (w 0x1a5c00b811d0a56 0x1aa41838189022e 0x6402682c705a2 0x225a023c163019a)) (q (w 0x1fd444484d30206 0x1174026801d0032 0x760b182d1008e 0x802023c33f031d) (w 0xf400ec0cd003a 0xc5a01ec163009a 0x24c45fd8779020e 0x1fac400880903b2))) (q (q (w 0x41e08a8bb68207 0x33434b80170206 0xf418381630236 0xb4402682c70312) (w 0x334100801d02c6 0x201c289850e803b 0x136350801c807b 0x104183803d002d)) (q (w 0xf60268019003a 0x136498835d1011 0x132066c6a1002d 0x1fd41838807129a) (w 0x6145128808809b 0x1343f941038a26 0xf400c801d0082 0xf6a00ec01d0d2a)))) (q (q (q (w 0x6ac147403d8526 0xc8c1d1846e8083 0x19e414389151a5a 0xe7c14181ba809b) (w 0xf641ee8311062a 0x2ee41b80ba822f 0x1143f8807304e5 0x1fc208ec01d0032)) (q (w 0x7400c885900be 0x1fc208ec11d0d32 0x7400c885901ae 0x26206bc11d0462) (w 0x7945a640998242 0x29a45a0839115f6 0x47408d8808823b 0x1ff43f587f305a2))) (q (q (w 0x1fc402d80990fea 0x201c06b8d61003a 0x1fc41188019008a 0x16e00e8019008a) (w 0x6402286a30fe1 0x166a02dc05b003a 0x11400e87f118aa 0x16c3c4849b0032)) (q (w 0x2162022c019008a 0x16e00e80190d32 0x5ac037805f019d 0x11402d801d0032) (w 0x7434c87f08033 0x11200cc019008a 0xd9400cc0190d2a 0x10240358760803b))))) (q (q (q (q (w 0x1b7419e40458032 0x2f1400b804516ee 0x49409f81f500f6 0x8cc1688605089a) (w 0x30a444a40458032 0xb1457e405b9122 0x4142ab827b00b6 0x20402280070812)) (q (w 0x4fc30382330c0a 0x34a022c01905a2 0x223c1d9849907da 0xb44040804511b6) (w 0xb12022c0190466 0x2bf4070805b8aae 0x10a02fc0190986 0x223a035c0190426))) (q (q (w 0x10dc31d81cf012e 0x1ac4458891112a 0x1be00c82330d8e 0x56412e84590749) (w 0x39fc05a81050162 0x8cc05684231972 0x223a04bc0190102 0x10dc31d81cf19de)) (q (w 0x167404b8891112a 0x114119806f0102 0xebc2c840458032 0x19409081110f22) (w 0x11403e8135112a 0x103c1a840458032 0x18cc21582050d62 0x4b40e385770ae6)))) (q (q (q (w 0x291c4798a3715ba 0x282c2598c210932 0x113400c83d5094a 0x20430286071862) (w 0x11411982d1027e 0x20c45a40658032 0x282c51b821305fe 0xf542a186c7094a)) (q (w 0x2b440a7406f8032 0x20e1bf83870712 0x129204bc0190466 0x1bc43288df0656) (w 0x1be00c8065008a 0x25c037828b0101 0x11600c8065008a 0x641ea8a0b0949))) (q (q (w 0x181c15480b480cb 0x8cc168813f02e2 0x8c400c8045026a 0x11d43fa4045808a) (w 0x1022037c01910b2 0x93202dc01900b6 0x6402d8b7701ca 0x1a5c00b806f0106)) (q (w 0x4fc040860500be 0x64022823305a2 0x11434c80450402 0x16e5a98018808b) (w 0x6202fc2150031 0x8ec00c406f85ae 0x25e1d680188107 0x6204cc3b70031))))))))) (q (q (q (q (q (q (q (q (w 0x8bc00c40ad876a 0x34e11b8018819f 0x6206bc2330031 0x59c00c40e182d2) (w 0x46e0b280188223 0x6208ec3770031 0xec400c412182c2 0x4d60ae8018825b)) (q (w 0x620aec37f0031 0xe1400c41618706 0x5961c0801882c7 0x620b3c3bd0031) (w 0x741134169870e 0x61600e82cc82d7 0x620c6c3b30031 0xeec00c418f857e))) (q (q (w 0x6661bc80188323 0x620d2cabb0031 0x2a5400c41a79362 0x6be4f580188353) (w 0x620d8cb770031 0x32c00c41b38db6 0x6e626180188197 0x620ddcc330031)) (q (w 0xd1c00c40f381e6 0x71660380188383 0x620e3c98f0031 0xd8c00c41cf97f2) (w 0x75653b801883a7 0x6207cc0f90031 0x746ad41e197e6 0x7964da801883c7)))) (q (q (q (w 0x620f3cd030031 0x2bf400c40ff81fe 0x416082801883d3 0x620f5cd450031) (w 0x6dc00c41ed94b6 0x7be27f8018836f 0x620f8ce8f0031 0x101400c41f387ca)) (q (w 0x7de1f6801883eb 0x620fdc3a10031 0x97400c41298252 0x7fe205801883fb) (w 0x62101c2490031 0x2a1c00c4205990e 0x4ae0958018840f 0x6209fc13f0031))) (q (q (w 0x3d400c4147828e 0x4c6098801881eb 0x62105c3a90031 0x24fc00c420f894a) (w 0x53e0a780188423 0x620a8c1510031 0x102400c415382a6 0x8665028018842b)) (q (w 0x6210dc4190031 0x1a2400c415582aa 0x88e4bf80188443 0x62112c4210031) (w 0x257c00c42278846 0x5660ac80188457 0x62001c01d0005 0x56c00c40818102))))) (q (q (q (q (w 0x2a6054801882b7 0x620afc15f0031 0x10c00c402f805e 0x1d603a80188087) (w 0x62116cbe50031 0x12c00c422f969e 0x5be0b780188097 0x1c2114c2290031)) (q (w 0x35400c4071803a 0x5c60b8801881ab 0x62119c3f50031 0x11d400c423588fe) (w 0x5600a8018846f 0x45a00cc01d00a1 0xf43c6401d803a 0x1f4201ec85910ce))) (q (q (w 0x146435886d133a 0x201c50385131d2d 0x11a08bc8031002 0x2f413d84ef07b6) (w 0x5a41c4811b029e 0x11e168814702ba 0xf4c0c1817f0185 0x4ac0af417f943e)) (q (w 0x5fc1fe80b30afe 0x3c0d780b5041a 0x8bc4de80e502ae 0x3961198129042a) (w 0xd342858027009d 0x2dc01782f70572 0x6d414c81f709de 0x44408e81050ab2)))) (q (q (q (w 0x2fc02380e50236 0x4fc0a381250c0a 0x35c022816f05a2 0x11e10889ca804f) (w 0xf6c42c8a490fe9 0x2f41098017009f 0xe240a0814f04f6 0x7c205bc15d02d2)) (q (w 0x56472d81d504fe 0xbf405a80ef0162 0x2dc041818f02ae 0x35c022816f004e) (w 0x35c07281fc804f 0x5c1c4804e8107 0xbe408c8300809f 0x57420186c50a16))) (q (q (w 0x9ec05e804f03ee 0x20c0a08111020a 0x34bc1f08147017e 0x1a5c00b816f01ae) (w 0x9c022820113ba 0x54c1688170804f 0x20e06b81fd03e6 0x6fc017809f063d)) (q (w 0x57402383d3039e 0x444082827903a6 0x44c0ff808301c2 0x114013807d01ae) (w 0xbe06580f2804f 0x13ca022c2d1004e 0x223c16a8175136e 0x222c44488170fea)))))) (q (q (q (q (q (w 0x552023c06310b2 0x19444840638516 0x7d4031816880cb 0x644117802702ce) (w 0x18e02280d702c2 0x31ac42f8a8510d9 0x18c14580808107 0x11602280d702d2)) (q (w 0x1fd2031c9bf01e5 0x18a04fc7f11392 0x116022802705a2 0x83c19582ff10c9) (w 0x8dc4d34047808e 0x192058c80710d6 0x11e363806b008e 0x2c4023808b02f5))) (q (q (w 0xf2022c045004e 0xba01ec197022a 0x8044ee802f80c6 0x7f2022c045004e) (w 0xb44145803100ce 0x35c4e586110262 0xbe168802e8063 0x12c6058cfb002d)) (q (w 0x2f40ad80150426 0x83a00ac02f0062 0x21b447688970656 0x84c11b8016808f) (w 0x1abc0f74065805e 0x217c42c8a5901f6 0x11c032886110d6 0xc406b8625002a)))) (q (q (q (w 0xa2c05781fc802b 0x191401581550166 0x56c0958127026e 0xc406b80bd0036) (w 0x5dc3fa401b805e 0x11c3f88807140e 0x11400d8031002a 0x9c0178201004e)) (q (w 0x18c4e38232802b 0x8c401382d101e6 0x64407f4015802a 0xbcc1f4401b801e) (w 0x201a013c3d10532 0xb941e9402b813e 0x8c01281c4805f 0x202451487c88047))) (q (q (w 0x96403894d0fea 0x6c07380c51379 0x8541178233002a 0xf4130401b81ae) (w 0x9442e780b48063 0x8541178129001e 0x5406b801b0102 0x6c06280e68037)) (q (w 0x32c10a80070136 0x62c06b80150466 0xcfc57d401b802a 0x33c43e8403d912e) (w 0xf2022c86b10da 0x3da01ecc0b01b2 0x8bc17e816d0b9e 0x5400d814d03fa))))) (q (q (q (q (w 0x15bc36a401b81ae 0x1fec40489990f92 0x65403d8032808f 0x7ea019c19301fa) (w 0x4840df81bd02ce 0x383440c4065826a 0x6f40ae80d50712 0x540088811036a)) (q (w 0x6c070811101ae 0x7ec350804e8023 0x9ec0a080d505ca 0x35c03a801b020a) (w 0x36a027c011002a 0xbe128802f012e 0x7ec1728b9500e1 0x13c3508017005e))) (q (q (w 0x46c082801100ea 0x35c00d8141002a 0x3145ef820a8023 0x173c0e2402f81ce) (w 0x844033c221009f 0xbc032801100c6 0xbe00a801b01ae 0x112038c6a10029)) (q (w 0x5c31d807b160a 0xe2402380710b9e 0x35c032801100c6 0x19c01780150036) (w 0x18c06b801500ca 0x7ea017c01b0022 0x11606a816705ca 0xc61c4812d0061)))) (q (q (q (w 0xcc3fd899901e1 0x114018815d057a 0x1ec01686a1002e 0x386401180ef0c76) (w 0xbc00380750156 0x6c0a080150022 0x80c65c401181ae 0x322011c9cb0c22)) (q (w 0x10f43fa402d8136 0x5c5ca88090f92 0x2ac31d804b0d42 0x13bc13c8023005a) (w 0x4440708105017a 0x53400d81410236 0xb600a80d70022 0x12a011c21b0045))) (q (q (w 0x54407c8389007a 0x6dc0a6802301ea 0x35c008802d00c6 0x13a017c0150036) (w 0x18c01784ef17be 0x4400a801b005a 0x57415e8ba8805f 0x1a8465c8017015a)) (q (w 0x386431d816d0096 0x1674011802f0156 0x53400d802d00c6 0x62c00a80d70022) (w 0x1a5400a86a3002a 0x15b46004011802a 0x562cc859b17fe 0x6ec00a82170e09))))))) (q (q (q (q (q (q (w 0x2d440cf82af18f2 0x214c47d877e802b 0x2ecc043826d19da 0x78404e80150037) (w 0x441ca89030bf2 0x2c003818d043e 0x63423882990d2e 0x172003c22b0086)) (q (w 0x124c3cc4015833e 0x1edc22680c308f2 0x23f474f80348047 0x47c01181a1005b) (w 0x302c39488fc8047 0x17f4068825b130a 0xec011c2d10046 0xdec0698007055e))) (q (q (w 0x34c0de8207019e 0x4410f80070036 0x4b400a402f8532 0x47a00ac21f0036) (w 0x2c011803f005a 0x3c008801b055e 0xbc00a821f019e 0x12a2003c011000e)) (q (w 0xfa40f28b510d2e 0xdec00d835b055e 0x1c10f8011019e 0x6e416881b2800f) (w 0xabc1f44007800e 0x1e0c008400b86b6 0x9a448987d8802b 0x640ca401b850e)))) (q (q (q (w 0x8e5e58019832e 0x440038a0110b1 0x1c14381a2800f 0x2e740f1402d8022) (w 0x244c099802f847e 0xb440087f103b2 0x34b448a82ed0082 0x4400382870272)) (q (w 0x20b45398018800f 0x236c433802d9006 0x8a003c0070022 0xc64478023902e) (w 0xce42c8de30275 0xd616083230621 0x38aa016c02d11b5 0xee0dc818d06d6))) (q (q (w 0x9ec6fa80dd0dd1 0x2984168801107b6 0x18441ca83890572 0xf600880070076) (w 0x540d1827b1b55 0x117435f821f05c6 0x8644e582ab0c22 0xb4401d803d0022)) (q (w 0x1dd40084015800e 0x6ac04a80188077 0xee00880198076 0x274405180a5014d) (w 0x1ad43f0879b0ba6 0x3444186820516a2 0xf60cb826904da 0x58201fc0950021))))) (q (q (q (q (w 0x87c020c5ff0972 0x345c336803f007a 0x4401d88df11c2 0x14a01ec2d10432) (w 0x174c2df86450926 0x4b40a287d0807f 0xc8409783e90912 0x31c40786b50d66)) (q (w 0x193c25a8d1e8087 0x17642de85bf007e 0x218440781db0086 0x65c0ca826d018e) (w 0x21b4661886b09f2 0x330c020821f1bc6 0xf443283b910da 0xae416880150022))) (q (q (w 0x2d44048403d800e 0x10410f85f11766 0x1fc44cc880917ba 0x54008803d1002) (w 0xf600382d10432 0x1ad401fc4310175 0xcac70681f9144a 0x23844478d170cda)) (q (w 0xec41488c711be 0x1c10c80150c4a 0x1ada01dc03d05a2 0xcac70686b5007e) (w 0x87c23b85f0807f 0x10615e82c902c6 0xe241cf86ef124e 0x27c1ec81f904fa)))) (q (q (q (w 0x25343fa8bdd03b2 0x1ff440088071012 0x54008803b0fd6 0xf416880070432) (w 0x170402b8d1e8077 0x5aa021c8610336 0x10c022c26d00aa 0x1c6c39381850ca2)) (q (w 0x48c063827d168a 0x21844078197032a 0x2d04021cde310b2 0x21b442c886b1986) (w 0xf401d88650fe2 0x1a2a01dc0150022 0xec0088095160a 0x87c4e98640807b))) (q (q (w 0x200468d85f104f6 0x16640c3859a808f 0x2ecc61686410926 0xf402387fd0fd6) (w 0x4416880070076 0x5a42fc83be8097 0x124c25583c313ae 0x2ecc61686410c7e)) (q (w 0x11c0258317057a 0x20045ee81d90bde 0xb440088219007a 0xf6003803b002a) (w 0x1b14303838909cd 0xee41ad8a2d07d2 0x10440108318808f 0x9ec3228493135a)))))) (q (q (q (q (q (w 0x65c0ca80c70246 0x378c407886110b2 0x8643bd8d39008e 0x21b402c87f10c4a) (w 0x5401d803d10ca 0x1e00382d10022 0x9ec1f5814b04d1 0x5610f80970376)) (q (w 0x177426c846501bd 0x18cc31880e30ece 0x1944140860b039a 0x62433689ab09da) (w 0x11ac0a182f48043 0x1efc3f0884914a6 0x2e40d0819f04f6 0x1e6c01088df045a))) (q (q (w 0x20a446d88e111f6 0x62404b82e70032 0x2ca448940218026 0x6d400a80211002) (w 0x87c06982bd00de 0x25c11781c702ca 0xc2010c011000e 0x8bc10f802d0036)) (q (w 0x6e0108011000e 0x2454193802f0b1d 0x764016c2871a5a 0x1ff440088030fea) (w 0xb9c010801b0fd6 0x1cba00dc011000e 0x70c304860b066e 0x3324482826709ae)))) (q (q (q (w 0x21ac66185d51356 0x294a010c861101e 0x67c3d787d116de 0x21b4010822d0342) (w 0xaf447d878d002a 0x8bc0e38165043e 0x219c17383d5012e 0x21943f888670066)) (q (w 0x1c00d880f10c2 0xad404340158022 0x87c037802704f6 0x4404b816102ca) (w 0x4200dc015000e 0x6c44788010346 0xc3c0c081dc8043 0x65c58281950216))) (q (q (w 0xbe3a781d704c6 0x22412982550875 0x1c3c0e6802f04da 0x440108b4d168a) (w 0x231c414800705ce 0x8600d888f1002 0x84017c21f045d 0x4400c8021800e)) (q (w 0x4401789128033 0xc5c087868a805f 0x87c2f884770592 0xb9c0178b45045e) (w 0x4401081d9000e 0x643fa87fd0fd6 0x1045a2402f8036 0x940158927015a))))) (q (q (q (q (w 0x1ff43fa802f100e 0x1c17380190fd6 0x4401081d90036 0x87c13d89128033) (w 0x6404c89cb1c56 0x1c16880110042 0x28741344019802a 0x2e410f801b856a)) (q (w 0x48a010c09702c2 0x218401088591bc6 0x2e2010c0110fe2 0x2f1400b402f812e) (w 0x440cd80570d2e 0x31c022886510c2 0x378c0088197032a 0x21645a2827d0e36))) (q (q (w 0xb9c010827b005e 0x21844078015000e 0x8600880190fe2 0x71c10f801b07d1) (w 0xb9c021809702c2 0x21b466180110fe2 0x25c0e383e88037 0x330c00d827b0086)) (q (w 0x1c173886d0042 0x6443287f1002a 0x378c134401b8022 0x272c715821f04f6) (w 0x4400c801b0132 0x1e00a800705a2 0x5040088d7b1001 0x52c1f44015800e)))) (q (q (q (w 0x346c10f81cf07d6 0x6600880971226 0xd4c6bd80911011 0x6413d83e90172) (w 0x1c0a08011002a 0x35ec3f84015812e 0x50400880150033 0x7440034015800e)) (q (w 0x7941f4401b8022 0x317c10c8bdd06b6 0xfa41ac80908043 0x2704369402f8fe2) (w 0x266401783890332 0x2f7462f88090042 0x5410c80070036 0x26cc508402185a2))) (q (q (w 0x33b40058909100e 0x664067891306f6 0x2e4018801043e 0x1fc400581e503f5) (w 0x4401080150036 0x19b401f400b800e 0x5c34b8024802b 0x113422d8bc50236)) (q (w 0x17c410f8bb10c0a 0x20041688007137e 0x8600d800b0022 0xd52012c4fd0a0d) (w 0x1fac08780c100c2 0x94503402f8ffa 0x7643b5802f062a 0xb2403f40259002)))))))) (q (q (q (q (q (q (w 0xac5038b4d0622 0x24c01280170d2e 0x76401a8021011a 0x1ff440088090fea) (w 0x2c008801b0fd6 0x1c0a080110032 0x24d40cc80e88017 0x664e58611046a)) (q (w 0x7a2010c1a10451 0x9b413d821f004e 0x87c0d8402584d6 0x6340ec85f1004a) (w 0x82402f8806804b 0x945d980210f4e 0x634008801b1002 0xd745c740218016))) (q (q (w 0xb44018219004b 0x1fd43fe87eb006a 0x6c40081d90042 0x2e00582d10022) (w 0x1c00881d10fe1 0xa3c40b40078016 0x1dc012400b8356 0x6e00380d50fea)) (q (w 0x1fd400d81c91005 0x1a54008800701aa 0x454066401b800e 0x1c0088bb70043) (w 0x65a00dc01b004b 0x1a010c0070042 0x4ec43340278d2a 0x35442c8861101e)))) (q (q (q (w 0x2643bd402d8022 0xbe6d0810101d6 0x704017827b05b5 0x1fc40088de3005a) (w 0x35442c8861101e 0x6e00d8027000e 0xc2410f84810ca1 0x181c365826904d6)) (q (w 0x13414389151a5a 0xf0c15e80a8805b 0xbe0428733011e 0x200c01687f50d2a) (w 0x4401087eb1012 0xb6003801b0b72 0x1fd401582830029 0x5640387fd0fd6))) (q (q (w 0x7940818037153d 0x1a843fc80690f4e 0x20240138807002a 0x4401686250042) (w 0x8600d80070b72 0x16e434a802f0395 0xae003801b0022 0x1a843e4899d0ff1)) (q (w 0x9c40380150446 0x94404802b0c4a 0x16e400880211766 0x14c200ac01b000e) (w 0x140a010c6950d42 0x330c4a88b411ac2 0x68c350869510d6 0x44436880f0b72))))) (q (q (q (q (w 0x2de40f640258c4a 0x21640d4869500a2 0x5c6bd8141004a 0x445db86a11526) (w 0x2d041f840218042 0x8400340258346 0x1e00d80150fe2 0x1a9400340158d46)) (q (w 0x8634c80068037 0x22445e58173110d 0xa1c09c82de804f 0xd2c1fb88da8057) (w 0x2c01588cb1162 0x44003807d004e 0x2e01080150036 0x2fd46bd80a10219))) (q (q (w 0x222c44a88870212 0x28da00dc88f1796 0x2c003880318aa 0x1fc38980488017) (w 0x14bc1418b4d168a 0xae0b5826c804f 0x9c38d8001003e 0x613e80c7168a)) (q (w 0x1f440b86a50035 0x8400a8011000e 0x24d40d68eaa8037 0x4416888ed11be) (w 0x87c13d8268803f 0x444e5801901ba 0x27d41fb402788ba 0x14bc35288d7116e)))) (q (q (q (w 0x25401388e1003e 0x79a00fc2d10022 0x7c003402d83a6 0x7e00a80210016) (w 0x237c16d8b410001 0x1b2000c52f118e 0x22d2017c0c7082e 0x2542a1802f0d4a)) (q (w 0x4c29240318022 0x1b1c64980791686 0xc446182dd11a6 0x50429788d305b6) (w 0x2edc6bd8001018e 0x4e0088307012a 0xfec26c860d01c5 0x1c9c0c289ab097e))) (q (q (w 0xa0c5a68b450e9e 0x2d0429782db04fa 0xc435288aa8063 0x2542978307005e) (w 0xbe5db8d7b018e 0x2d140cd871b0055 0xae29782db04fa 0x6242e1841b0005)) (q (w 0xb7401585ab0b52 0x40098b41005e 0x2edc6bd852f018e 0x443128307012a) (w 0x8400a801b003e 0x30b2000c00b000e 0x3745d982b3005a 0x1c00c845d004e)))))) (q (q (w 0x86401080110002 0xe005801505a2 0xa0c005c6f701d9 0x1fd43fe87eb04fa) (w 0xce4005401380fa 0x4c1ed83dd0746 0x1fac00188091682 0x1c03e87f50ffa)) (w 0x401088070022 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,46),(11,14362787926),(14,20771499876441781772478168083892322338),(17,7084013630254150443039),(18,8295956175851229507233188497604639),(45,120409476645021),(53,16980123762),(57,136355548684318),(62,1581239),(65,1135039062123921462),(66,138554573013022),(75,12953559221),(79,864791192133828638),(84,120409476710557),(112,14698111115),(118,224308761665636),(131,47832447180831),(136,14698111123),(139,74962256289195869042565150),(140,117659959230487),(150,12953559197),(164,1035927981061693487),(188,9335169526500134674462),(190,513466988946186287),(197,1892466),(209,819690869530943519),(210,132504104575136),(211,12617752715),(212,12953428122),(222,1135039057291722886),(239,450647957438004398381582565430),(242,12953559070),(245,106114483224721),(250,981883686357368988),(256,2039922),(258,106114214764697),(265,1761394),(273,132504104444049),(274,106115020046450),(275,106115020177522),(280,1499250),(295,1139543212379816050),(368,1139540462795399282),(430,1139543204996587575),(497,1085497266796888209),(545,869298093652418713),(547,869296444452053127),(558,139104396001498),(568,869298094189404320),(572,435806883542358030672054009992),(761,1117024664621465800),(949,126449676247070),(1032,819735405792378934),(1192,1117010367546597430),(1197,47833453879321),(1206,1085473624679514269),(1283,1116998272918429726),(1326,1085473625686147217),(1429,544997684231667760),(1448,106114214731921),(1457,124259445063818),(1458,869298094323531929),(1459,106115020071065),(1468,869296444452053046),(1499,3154370582),(1506,56630687907854),(1569,26391433527327),(1585,15503081502),(1589,131953609809974),(1628,124806650757288),(1725,3154370586),(1771,1135043456009371735),(1777,100059182391311),(1834,1085473625417654417),(1857,869295894964707473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570229 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2a402d812d08e1 0x1e00082008007 0x84a005c0010461 0x40c540138002) (w 0x1fc43b5895a802b 0x46400a8bb70f4e 0x8c40088013002e 0x9f400e40198002)) (q (w 0x1fc200ec3dd0037 0x6c04f401f82f2 0x400887fd0fd6 0x4035401b8fe2) (w 0x5c08380108043 0x4c00b8117004f 0x2caa015c007002a 0x219c432828718d6))) (q (q (w 0x44015885910d6 0x9a015c007002a 0x7440440278026 0x281c400801f03b2) (w 0x9c3f587fd0fea 0x1c01580110002 0xf8c3c6401d802a 0x68c008827b050a)) (q (w 0x4008861105c2 0xb40ef886c805b 0x21644a88865082e 0x4c00b801d0fe2) (w 0x1c00a85430002 0x7600082310056 0x93a015c00b0055 0x8c42c402d8002)))) (q (q (q (w 0xac0168023911e 0x237a017c011003a 0x4008886b02fa 0xb4003845d0b3a) (w 0x35ec2a48bc48063 0x21946f189510b2e 0x5c018835d10be 0x1c01680110026)) (q (w 0x76015801d005e 0x1c00e801f0fe9 0x94076401d8056 0x203c430886b10da) (w 0x740088023004e 0x6a00fc007002a 0x2004403880903b2 0x1fd43f88a0718c6))) (q (q (w 0x4400e8007003e 0x84005c00b0002 0x384112800c8037 0x17ca006c00b0002) (w 0xa410e813d088a 0x1f400c80110292 0x3a0c23c401d8016 0x111c00482af003a)) (q (w 0x2c0d080050072 0x340de40058032 0x8940028b51001e 0x2c00c80010352) (w 0x640d081ea8013 0x9ec621400d8016 0x25c11383e7043e 0x440008447000a))))) (q (q (q (w 0x1600580190342 0x3400281071021 0x2c03e80170022 0x4c00480e10222) (w 0x1cc00d8015000e 0x1f40098017000e 0x41c0f240058016 0x395452e81a516f2)) (q (w 0x640d08011000a 0x2c03e8013002e 0x2604b8b64800b 0x2c00c819d0005) (w 0x1400d8dd68007 0x1f40038013002e 0x7d2001c00b0006 0x6845a881eb0012))) (q (q (w 0x20a002c0190016 0xc00d8085004e 0x12003c00b00fa 0xc00580070446) (w 0x69c65c8b62800b 0x25b45b38443040a 0x2c00c812d033a 0x8040028dd68013)) (q (w 0x1f40008213002e 0x6c00380090016 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h59 h61 h64 h79 h95 h97 h103 h112 h117 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570229 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3975 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),(R u98 Z1736 98),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨(R u39 Z307 39),Z4063,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1186,(R u39 Z1959 39),Z2998⟩,⟨Z515,(R u82 Z1332 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3424⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),Z2363,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z1782,Z2799⟩,⟨⟨Z363,Z4095,Z363,Z363⟩,Z1215,(R u48 Z2026 48),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z546,Z1394,(R u48 Z2240 48),Z3525⟩,⟨Z820,Z1514,(R Z2513 u53 53),Z3916⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,(R u18 Z1083 18),(R u98 Z1837 98),(R Z2908 u119 119)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,Z1239,Z2089,Z3112⟩,⟨Z618,Z1418,(R Z2275 u112 112),Z3637⟩,⟨(R u82 Z906 82),Z1539,Z2610,Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R u34 Z1910 34),Z2948⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1283,(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z652,Z1442,(R Z2327 u125 125),Z3756⟩,⟨Z940,Z1644,Z2670,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R u98 Z1742 98),Z2767⟩,⟨⟨Z314,Z4069,Z314,Z314⟩,Z1192,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3010⟩,⟨Z522,Z1343,(R Z2218 u111 111),Z3489⟩,⟨Z720,Z1500,Z2375,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R u34 Z1801 34),Z2872⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4114,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1222,Z2053,Z3071⟩,⟨(R Z563 u79 79),Z1400,Z2247,Z3559⟩,⟨(R u18 (R u1 Z833 1) 18),Z1525,(R u34 (R u18 Z2551 18) 34),Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),(R u98 Z1841 98),Z2921⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,Z2102,Z3194⟩,⟨Z622,Z1425,Z2285,Z3661⟩,⟨(R u82 Z912 82),Z1545,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4047,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z1918 34),(R Z2963 u125 125)⟩,⟨⟨Z478,Z4165,Z478,Z478⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3318⟩,⟨Z664,Z1453,(R u48 Z2331 48),Z3774⟩,⟨Z950,(R (R Z1654 u95 95) u128 128),Z2679,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3984,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R u39 Z1752 39),(R u117 Z2781 117)⟩,⟨⟨(R u39 Z318 39),Z4075,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1200,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3017⟩,⟨Z529,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2228 48),Z3496⟩,⟨Z735,Z1504,(R Z2379 u112 112),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R u34 Z1813 34),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,Z1226,Z2065,Z3091⟩,⟨Z594,Z1404,Z2258,Z3585⟩,⟨(R u82 (R u65 Z859 65) 82),Z1529,(R u98 (R u82 Z2577 82) 98),Z3924⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u39 Z1867 39),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R Z2114 u97 97),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z631,Z1430,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3670⟩,⟨Z922,Z1551,(R Z2643 u119 119),Z3944⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1937 98),Z2969⟩,⟨Z497,(R u18 Z1306 18),(R u98 Z2160 98),Z3324⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2341 48),Z3813⟩,⟨Z965,(R u34 (R u1 Z1663 1) 34),Z2692,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3988,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u39 Z1764 39),(R u117 Z2788 117)⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,Z1211,(R u48 (R u39 Z2019 39) 48),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z534,Z1369,Z2233,Z3505⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1509,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨Z172,Z4015,Z172,Z172⟩,Z1070,(R u98 Z1827 98),Z2898⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,Z1231,Z2077,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z614,Z1412,(R Z2270 u112 112),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),Z1534,Z2594,Z3930⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4035,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u117 Z1898 117),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R u34 Z2122 34),Z3220⟩,⟨Z638,Z1437,Z2320,Z3706⟩,⟨Z935,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2655,Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4058,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1944 98),Z2990⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2170,Z3359⟩,⟨Z702,Z1481,(R u48 Z2345 48),Z3847⟩,⟨Z970,(R u34 Z1719 34),(R u117 Z2736 117),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3977 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),(R u98 Z1737 98),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z308,Z4064,Z308,Z308⟩,Z1187,(R u39 Z1962 39),Z3003⟩,⟨Z517,(R u82 Z1334 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3428⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2364,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R (R Z1793 u97 97) u103 103),Z2805⟩,⟨⟨Z369,Z4097,Z369,Z369⟩,Z1216,(R u48 Z2028 48),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z547,Z1395,(R u48 Z2241 48),Z3545⟩,⟨(R (R Z825 u79 79) u112 112),Z1515,(R u117 Z2525 117),Z3917⟩⟩,⟨⟨⟨Z186,Z4020,Z186,Z186⟩,(R u18 Z1087 18),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1242,Z2091,Z3113⟩,⟨Z619,Z1420,Z2276,Z3639⟩,⟨(R u82 Z907 82),Z1540,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4043,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,(R u34 Z1911 34),(R u123 Z2952 123)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1285,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z653,Z1444,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z941,Z1646,Z2671,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768⟩,⟨⟨(R u39 Z315 39),Z4071,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1196,(R (R (R u39 Z1980 39) u47 47) u167 167),Z3013⟩,⟨Z524,Z1344,Z2223,Z3491⟩,⟨Z721,Z1501,(R Z2376 u112 112),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1053 117),(R u34 Z1802 34),Z2875⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4116,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1223,Z2056,Z3085⟩,⟨(R Z564 u79 79),Z1401,Z2252,Z3560⟩,⟨(R u18 (R u1 Z836 1) 18),Z1526,(R u34 (R u18 Z2557 18) 34),Z3921⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,(R u82 Z1103 82),Z1850,Z2922⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,Z2103,Z3195⟩,⟨Z624,Z1426,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3663⟩,⟨(R u82 Z914 82),Z1546,(R u123 Z2622 123),Z3941⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4048,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z1922 34),Z2965⟩,⟨⟨(R Z483 u2 2),Z4166,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1293 18),(R u98 Z2154 98),Z3319⟩,⟨(R Z665 u79 79),Z1455,(R u48 Z2332 48),Z3794⟩,⟨Z960,(R (R Z1655 u95 95) u128 128),Z2680,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u82 Z1008 82),(R u39 Z1753 39),(R u117 Z2782 117)⟩,⟨⟨(R u39 Z319 39),Z4076,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1202,Z2011,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z530,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2229 48),Z3498⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z1506,(R u48 Z2446 48),Z3907⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,(R u117 Z1064 117),(R u34 Z1814 34),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z388,Z4121,Z388,Z388⟩,Z1227,Z2067,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z606,Z1406,Z2259,Z3587⟩,⟨(R u82 (R u65 Z862 65) 82),Z1530,(R u98 (R u82 Z2583 82) 98),Z3925⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R Z1877 u53 53),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,(R Z2116 u97 97),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z632,Z1432,Z2307,Z3697⟩,⟨Z924,Z1552,Z2647,Z3945⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,(R Z1178 u119 119),(R u98 Z1938 98),Z2972⟩,⟨Z498,(R u82 Z1316 82),(R u98 Z2161 98),Z3325⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2342 48),Z3816⟩,⟨Z966,(R u34 (R u1 Z1666 1) 34),Z2694,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u39 Z1765 39),Z2793⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4083,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1212,(R u48 (R u39 Z2020 39) 48),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z536,Z1381,(R u48 Z2235 48),Z3517⟩,⟨Z814,Z1510,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3912⟩⟩,⟨⟨⟨Z173,Z4016,Z173,Z173⟩,Z1076,(R u98 Z1828 98),Z2901⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,Z1234,Z2080,(R u123 Z3099 123)⟩,⟨Z615,Z1413,(R Z2271 u112 112),Z3632⟩,⟨(R u82 Z901 82),Z1535,Z2597,Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),(R (R Z1900 u97 97) u103 103),(R u123 Z2942 123)⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1273,(R u34 Z2125 34),Z3222⟩,⟨Z643,Z1438,(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨Z936,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2656,Z3951⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1182,(R u98 Z1948 98),Z2991⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2172,Z3372⟩,⟨Z703,Z1490,Z2354,Z3848⟩,⟨(R u18 Z971 18),(R u34 Z1723 34),(R u117 Z2745 117),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3978 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R u98 Z1739 98),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨(R u39 Z309 39),Z4065,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1190,(R u39 Z1965 39),Z3004⟩,⟨Z518,Z1337,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3445⟩,⟨Z718,(R Z1498 u125 125),Z2365,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1046 u53 53),(R (R Z1795 u97 97) u103 103),Z2859⟩,⟨⟨Z372,Z4099,Z372,Z372⟩,Z1217,(R u48 Z2029 48),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z548,Z1398,(R u48 Z2242 48),Z3546⟩,⟨(R (R Z827 u79 79) u112 112),Z1516,(R Z2538 u97 97),Z3918⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,(R u18 Z1088 18),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,Z1247,Z2096,(R Z3123 u128 128)⟩,⟨Z620,Z1421,Z2281,Z3641⟩,⟨(R u82 Z909 82),Z1541,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R u34 Z1916 34),(R u123 Z2953 123)⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z654,Z1447,Z2329,Z3771⟩,⟨Z948,Z1649,Z2673,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),Z1746,(R Z2776 u53 53)⟩,⟨⟨(R u39 Z316 39),Z4072,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1197,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3015⟩,⟨Z525,Z1349,(R u48 Z2224 48),Z3493⟩,⟨Z722,Z1502,(R Z2377 u112 112),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R u34 Z1810 34),Z2878⟩,⟨⟨Z380,Z4117,Z380,Z380⟩,Z1224,(R (R Z2059 u103 103) u112 112),Z3086⟩,⟨Z565,Z1402,Z2253,Z3581⟩,⟨(R u18 (R u1 Z838 1) 18),Z1527,(R u34 (R u18 Z2560 18) 34),Z3922⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z1852,Z2932⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,Z2109,Z3196⟩,⟨Z628,Z1427,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3665⟩,⟨(R u82 (R Z916 u66 66) 82),Z1547,Z2624,Z3942⟩⟩,⟨⟨⟨Z275,Z4049,Z275,Z275⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z1932 98),Z2966⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3321⟩,⟨(R Z666 u79 79),Z1464,(R u48 Z2333 48),Z3799⟩,⟨Z961,(R (R Z1656 u95 95) u128 128),Z2690,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),Z1754,(R u117 Z2783 117)⟩,⟨⟨(R u39 Z320 39),Z4077,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1205,(R u48 (R u39 Z2013 39) 48),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z531,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2230 48),Z3500⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z1507,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,(R u117 Z1065 117),(R Z1824 u164 164),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z395,Z4122,Z395,Z395⟩,Z1228,Z2070,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z612,Z1407,Z2265,Z3602⟩,⟨(R u82 (R u65 Z864 65) 82),Z1532,(R u98 (R u82 Z2586 82) 98),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4033,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u117 Z1886 117),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,Z2117,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z633,Z1433,Z2309,Z3703⟩,⟨Z926,Z1606,Z2652,Z3946⟩⟩,⟨⟨⟨Z293,Z4055,Z293,Z293⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1942 98),Z2978⟩,⟨Z501,(R u82 Z1319 82),(R u98 Z2163 98),Z3327⟩,⟨(R (R Z697 u16 16) u142 142),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2343 48),Z3817⟩,⟨Z967,(R u34 (R u1 Z1668 1) 34),Z2697,(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,Z1766,Z2794⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4088,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1213,(R u39 Z2021 39),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z541,(R u123 Z1387 123),(R u48 Z2236 48),Z3521⟩,⟨Z815,Z1512,Z2488,Z3914⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,(R u18 Z1077 18),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,Z1235,Z2083,(R u123 Z3100 123)⟩,⟨Z616,Z1414,(R Z2272 u112 112),Z3633⟩,⟨(R u82 Z902 82),Z1536,Z2598,Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,Z1905,Z2946⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,(R u34 Z2128 34),Z3223⟩,⟨Z650,Z1439,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z937,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2664,Z3953⟩⟩,⟨⟨⟨Z302,Z4061,Z302,Z302⟩,Z1184,(R u98 Z1950 98),Z2992⟩,⟨Z512,(R u82 Z1329 82),Z2174,Z3417⟩,⟨Z704,(R Z1494 u95 95),Z2361,Z3849⟩,⟨(R u18 Z972 18),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3973 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u98 Z1740 98),Z2753⟩,⟨⟨(R u39 Z310 39),Z4068,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1191,(R u39 Z1971 39),Z3007⟩,⟨Z519,Z1341,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3488⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2374,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u53 53),(R u34 Z1800 34),Z2871⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4101,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1218,(R u48 Z2031 48),(R u123 Z3068 123)⟩,⟨(R Z561 u79 79),Z1399,Z2243,Z3553⟩,⟨Z830,Z1521,Z2541,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4024,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1840 98),Z2912⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2097,Z3177⟩,⟨Z621,Z1423,Z2283,Z3644⟩,⟨(R u82 Z910 82),Z1542,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z1917 34),Z2958⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,Z1288,(R u98 Z2148 98),Z3317⟩,⟨Z663,Z1452,(R u48 Z2330 48),Z3773⟩,⟨Z949,(R Z1653 u95 95),Z2678,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u39 Z1751 39),(R Z2778 u53 53)⟩,⟨⟨Z317,Z4073,Z317,Z317⟩,Z1199,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3016⟩,⟨Z528,Z1355,Z2226,Z3495⟩,⟨Z723,Z1503,(R Z2378 u112 112),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1058 117),(R u34 Z1811 34),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,Z1225,Z2064,Z3087⟩,⟨Z575,Z1403,Z2257,Z3582⟩,⟨(R u18 (R u1 Z840 1) 18),Z1528,(R u34 (R u18 Z2561 18) 34),Z3923⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u39 Z1854 39),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R Z2112 u97 97),Z3197⟩,⟨Z630,Z1428,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3668⟩,⟨Z917,Z1548,(R u123 Z2635 123),Z3943⟩⟩,⟨⟨⟨Z283,Z4050,Z283,Z283⟩,(R Z1176 u95 95),(R u98 Z1936 98),Z2968⟩,⟨Z491,(R u18 Z1303 18),(R u98 Z2158 98),Z3323⟩,⟨Z671,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2339,Z3800⟩,⟨Z962,(R (R Z1657 u95 95) u128 128),Z2691,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1010 82),(R u39 Z1763 39),(R u117 Z2787 117)⟩,⟨⟨Z329,Z4078,Z329,Z329⟩,Z1210,(R u48 (R u39 Z2016 39) 48),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z532,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2231,Z3503⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z1508,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3910⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4014,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u117 Z1069 117),(R u98 Z1826 98),Z2897⟩,⟨⟨Z396,Z4123,Z396,Z396⟩,Z1229,Z2076,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z613,Z1410,Z2269,Z3604⟩,⟨(R u82 (R u65 Z866 65) 82),Z1533,(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z1887,(R u123 Z2940 123)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,(R u34 Z2119 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z634,Z1436,Z2311,Z3704⟩,⟨Z934,Z1617,Z2654,Z3947⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4057,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1943 98),Z2989⟩,⟨(R Z507 u66 66),(R u82 Z1322 82),Z2166,Z3328⟩,⟨Z701,Z1479,(R u48 Z2344 48),Z3823⟩,⟨Z969,(R u34 (R u1 Z1669 1) 34),(R u117 Z2733 117),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1770,Z2795⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,Z1214,(R u48 Z2025 48),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z542,(R Z1388 u95 95),Z2239,Z3524⟩,⟨Z817,Z1513,(R Z2511 u53 53),Z3915⟩⟩,⟨⟨⟨Z184,Z4018,Z184,Z184⟩,(R u18 Z1081 18),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,Z1236,Z2086,Z3111⟩,⟨Z617,Z1415,(R Z2274 u112 112),Z3635⟩,⟨(R u82 Z903 82),Z1538,Z2604,Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u34 Z1906 34),Z2947⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z651,Z1440,(R (R Z2326 u111 111) u125 125),Z3749⟩,⟨Z938,Z1643,Z2665,Z3954⟩⟩,⟨⟨⟨Z305,Z4062,Z305,Z305⟩,Z1185,Z1955,Z2997⟩,⟨Z513,(R u82 Z1331 82),Z2179,Z3422⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2362,Z3854⟩,⟨(R u18 Z973 18),(R u98 Z1735 98),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3974 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
