import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723570860061) (lf 3326211) (lf 141838208024582)) (node (lf 14161191059) (lf 14027432139) (lf 3285391) (lf 14161191059)) (node (lf 1319063) (lf 139103053717661) (lf 2064508) (lf 1319063)) (node (lf 16308920467) (lf 111225898279995991999184944) (lf 16308920467) (lf 16308920467))) (node (node (lf 13356032135) (lf 1581121) (lf 3424567) (lf 13356032135)) (node (lf 1677910023) (lf 12396716465226405969936) (lf 3424633) (lf 1677910023)) (node (lf 106113677893785) (lf 13208364209366475784230) (lf 106113677893785) (lf 106113677893785)) (node (lf 1499191) (lf 133605898215603) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 14228750536) (lf 3293509) (lf 11476787339)) (node (lf 84626873552489231146975240) (lf 14564368595) (lf 100065759117336) (lf 84626873552489231146975240)) (node (lf 15772115115) (lf 136905372803273) (lf 15772115115) (lf 15772115115)) (node (lf 66524816023607) (lf 13872528070710125199448) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1187983) (lf 14027399305) (lf 3440987) (lf 1187983)) (node (lf 102814874558611) (lf 5973385241) (lf 138550679928886) (lf 102814874558611)) (node (lf 35737416572945) (lf 62129722712109) (lf 35737416572945) (lf 35737416572945)) (node (lf 32439015923739) (lf 139104597409980) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 9799024774) (lf 12953559227) (lf 3514795) (lf 9799024774)) (node (lf 12013756563) (lf 14832771277) (lf 3457393) (lf 12013756563)) (node (lf 1237135) (lf 1859683) (lf 136355146301546) (lf 1237135)) (node (lf 1089973376620322962) (lf 132507057856689) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 84122371432583) (lf 96718788228421268288176160) (lf 3391803) (lf 84122371432583)) (node (lf 10268893331) (lf 114912656949392) (lf 3375485) (lf 10268893331)) (node (lf 56628540153895) (lf 127558852821158) (lf 56628540153895) (lf 56628540153895)) (node (lf 11437260579666835947542) (lf 133605831098546) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 13624500363) (lf 581639) (lf 3457359) (lf 13624500363)) (node (lf 7969822190145161576596) (lf 16443449557) (lf 131951596797976) (lf 7969822190145161576596)) (node (lf 4094009387) (lf 1925227) (lf 4094009387) (lf 4094009387)) (node (lf 12953526455) (lf 136905574121688) (lf 12953526455) (lf 12953526455))) (node (node (lf 44533509398543) (lf 1663051) (lf 3318163) (lf 44533509398543)) (node (lf 837755303000948874) (lf 12691900403601361141784) (lf 131953878499386) (lf 837755303000948874)) (node (lf 16174817457) (lf 131957302051020) (lf 16174817457) (lf 16174817457)) (node (lf 11584834533905444192282) (lf 909375) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 79187223900077411688054791) (lf 16980091067) (lf 3473689) (lf 79187223900077411688054791)) (node (lf 86321931657363) (lf 15906480269) (lf 3391859) (lf 86321931657363)) (node (lf 35736342732817) (lf 133606435250403) (lf 35736342732817) (lf 35736342732817)) (node (lf 2007219) (lf 132506990543024) (lf 2007219) (lf 2007219))) (node (node (lf 109961364447366) (lf 106115490054320) (lf 3350935) (lf 109961364447366)) (node (lf 100615582834823) (lf 679955) (lf 3359103) (lf 100615582834823)) (node (lf 15503515783) (lf 66528037642343) (lf 15503515783) (lf 15503515783)) (node (lf 100617327796375) (lf 139104933028083) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 112159850864778) (lf 7047159881) (lf 3408215) (lf 112159850864778)) (node (lf 1269787) (lf 5973368855) (lf 128653330300956) (lf 1269787)) (node (lf 11879669927) (lf 13355938164155175485482) (lf 11879669927) (lf 11879669927)) (node (lf 136901614297241) (lf 2072701) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7674638256168252850316) (lf 7181262859) (lf 3359079) (lf 7674638256168252850316)) (node (lf 121506572230797) (lf 119311240331416) (lf 131954281152576) (lf 121506572230797)) (node (lf 32439284424723) (lf 7584211047) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366643826858) (lf 8658067521) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 11208351879) (lf 16980091037) (lf 3309867) (lf 11208351879)) (node (lf 14295441557) (lf 1504262754050555918) (lf 3309941) (lf 14295441557)) (node (lf 12953329821) (lf 1892455) (lf 12953329821) (lf 12953329821)) (node (lf 1548437) (lf 1666395641519816786) (lf 1548437) (lf 1548437))) (node (node (lf 2885902347) (lf 178126521466952) (lf 3522881) (lf 2885902347)) (node (lf 1253401) (lf 7852433491) (lf 3473791) (lf 1253401)) (node (lf 58827831877675) (lf 13282196222757367775272) (lf 58827831877675) (lf 58827831877675)) (node (lf 100617260679318) (lf 16712114389) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1140973575) (lf 15638012103) (lf 3539287) (lf 1140973575)) (node (lf 3959644171) (lf 188022394503190) (lf 126456051843126) (lf 3959644171)) (node (lf 11812552846) (lf 129758144315562) (lf 11812552846) (lf 11812552846)) (node (lf 136902151184537) (lf 14020102025498824769596) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 3422773267) (lf 6241755211) (lf 3342697) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 190221686226970) (lf 1917034) (lf 8117414157133615890572)) (node (lf 12282388627) (lf 909415) (lf 12282388627) (lf 12282388627)) (node (lf 1548349) (lf 3162371) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 68723839311917) (lf 3350935) (lf 1138823)) (node (lf 10403111059) (lf 14832738507) (lf 3375473) (lf 10403111059)) (node (lf 1319055) (lf 139103053652125) (lf 128658296356966) (lf 1319055)) (node (lf 102816619585683) (lf 111225898279995991998988336) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 7305658333200028598407) (lf 96716463925156082222497824) (lf 3506487) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 132505178579089) (lf 3449251) (lf 3691192343)) (node (lf 864779649611399312) (lf 128108608643239) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 31339772796951) (lf 134156727894226) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 13624270987) (lf 1630279) (lf 3342661) (lf 13624270987)) (node (lf 101715094462601) (lf 14832804051) (lf 102264782405656) (lf 101715094462601)) (node (lf 15771984011) (lf 131957033582792) (lf 15771984011) (lf 15771984011)) (node (lf 66524279136297) (lf 13872528070710125199416) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1171595) (lf 15638143177) (lf 3473755) (lf 1171595)) (node (lf 102814874558603) (lf 8120901705) (lf 105565599039546) (lf 102814874558603)) (node (lf 62125695639569) (lf 139104396091627) (lf 62125695639569) (lf 62125695639569)) (node (lf 11584834534455804051498) (lf 139104597278908) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 1105927) (lf 106115557187741) (lf 3547567) (lf 1105927)) (node (lf 14161240211) (lf 15906513101) (lf 3482023) (lf 14161240211)) (node (lf 87971266216078) (lf 63229100089443) (lf 138554169589866) (lf 87971266216078)) (node (lf 1515699) (lf 132506789224625) (lf 1515699) (lf 1515699))) (node (node (lf 110510650499207) (lf 96718788228421268019740704) (lf 3440955) (lf 110510650499207)) (node (lf 100615582834835) (lf 1728595) (lf 3391869) (lf 100615582834835)) (node (lf 56628540137479) (lf 127558852591782) (lf 56628540137479) (lf 56628540137479)) (node (lf 11437260579666835849238) (lf 2007157) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 7453250302387237781643) (lf 13423403142) (lf 3490127) (lf 7453250302387237781643)) (node (lf 7969822186296669536392) (lf 16443482325) (lf 136349643374616) (lf 7969822186296669536392)) (node (lf 7315234859) (lf 59930565173291) (lf 7315234859) (lf 7315234859)) (node (lf 12416639129) (lf 136905574121656) (lf 12416639129) (lf 12416639129))) (node (node (lf 97316510998665) (lf 630859) (lf 3514795) (lf 97316510998665)) (node (lf 1286173) (lf 136903762026649) (lf 1572928) (lf 1286173)) (node (lf 16174686353) (lf 138554371817676) (lf 16174686353) (lf 16174686353)) (node (lf 103916399583387) (lf 210015311740990) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208302727) (lf 139100906021021) (lf 3178789) (lf 11208302727)) (node (lf 10268876947) (lf 7449698375) (lf 3424627) (lf 10268876947)) (node (lf 35736342700049) (lf 15705358563) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548473) (lf 132506722107568) (lf 1548473) (lf 1548473))) (node (node (lf 1138699) (lf 106115490054304) (lf 3375425) (lf 1138699)) (node (lf 12282159251) (lf 133604958691475) (lf 3383707) (lf 12282159251)) (node (lf 126456052375686) (lf 66527500755017) (lf 126456052375686) (lf 126456052375686)) (node (lf 101167352135846) (lf 16712114419) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 112160656171146) (lf 99135754527527676485877768) (lf 3424599) (lf 112160656171146)) (node (lf 1946378251) (lf 5973270551) (lf 102266795671606) (lf 1946378251)) (node (lf 11879669903) (lf 130307900334251) (lf 11879669903) (lf 11879669903)) (node (lf 12953526425) (lf 68727329366109) (lf 12953526425) (lf 12953526425))) (node (node (lf 7674638256168252850312) (lf 13691871370) (lf 3424615) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 5570650139) (lf 136352327729216) (lf 6936696433977169445004)) (node (lf 63225878470707) (lf 925807) (lf 63225878470707) (lf 63225878470707)) (node (lf 103366643826842) (lf 8658034801) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13355835527) (lf 4362592315) (lf 3277107) (lf 13355835527)) (node (lf 1237015) (lf 1504262753647902734) (lf 3342709) (lf 1237015)) (node (lf 10805780625) (lf 13208364209916567371846) (lf 10805780625) (lf 10805780625)) (node (lf 2007229) (lf 1666395641519685682) (lf 2007229) (lf 2007229))) (node (node (lf 10403029131) (lf 1679561) (lf 3547567) (lf 10403029131)) (node (lf 48930482233367) (lf 6241853525) (lf 3506559) (lf 48930482233367)) (node (lf 58827831861259) (lf 136905372803303) (lf 58827831861259) (lf 58827831861259)) (node (lf 1515577) (lf 16980549845) (lf 1515577) (lf 1515577))) (node (node (lf 9731956875) (lf 13490512009) (lf 3178841) (lf 9731956875)) (node (lf 10537361555) (lf 188021991850006) (lf 128655075131446) (lf 10537361555)) (node (lf 11812520078) (lf 129207784521898) (lf 11812520078) (lf 11812520078)) (node (lf 1116998273120780440) (lf 14020102025498287898684) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 5570256915) (lf 7315497035) (lf 3359083) (lf 5570256915)) (node (lf 10805797007) (lf 190221015138330) (lf 1966192) (lf 10805797007)) (node (lf 16308953267) (lf 1974385) (lf 16308953267) (lf 16308953267)) (node (lf 35738222026797) (lf 3187075) (lf 35738222026797) (lf 35738222026797))))) (node (node (node (node (lf 1204359) (lf 68723839311901) (lf 3449251) (lf 1204359)) (node (lf 12013723795) (lf 15906480331) (lf 3408241) (lf 12013723795)) (node (lf 1269911) (lf 138553297895628) (lf 138553901154406) (lf 1269911)) (node (lf 133603213631667) (lf 111225898279995991730552880) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1122313) (lf 96718788228421268288241712) (lf 3522871) (lf 1122313)) (node (lf 3691175955) (lf 132505178546321) (lf 3506553) (lf 3691175955)) (node (lf 19596148776) (lf 128108608413863) (lf 19596148776) (lf 19596148776)) (node (lf 31339772698647) (lf 134156727894194) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 11476885643) (lf 598087) (lf 3490121) (lf 11476885643)) (node (lf 6789122479188201341064) (lf 16443416787) (lf 105563317338136) (lf 6789122479188201341064)) (node (lf 129205167022219) (lf 136355080093896) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524279136281) (lf 13872528070710125068344) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1171591) (lf 14564270217) (lf 3490139) (lf 1171591)) (node (lf 12550627475) (lf 5973286937) (lf 1523770) (lf 12550627475)) (node (lf 62126769446929) (lf 132507057873101) (lf 62126769446929) (lf 62126769446929)) (node (lf 11584834534455804051482) (lf 139104060407996) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 1543626759) (lf 139101174472891) (lf 3383707) (lf 1543626759)) (node (lf 14161436819) (lf 14027432077) (lf 3506545) (lf 14161436819)) (node (lf 1318945) (lf 194620672491619) (lf 1318945) (lf 1318945)) (node (lf 1548467) (lf 132506990739664) (lf 1548467) (lf 1548467))) (node (node (lf 110511187435657) (lf 106115557171377) (lf 3506491) (lf 110511187435657)) (node (lf 10268893319) (lf 696403) (lf 3416479) (lf 10268893319)) (node (lf 12282290311) (lf 127008761233574) (lf 12282290311) (lf 12282290311)) (node (lf 11437260579116744491030) (lf 68727597867123) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 86321394720907) (lf 5973352521) (lf 3244369) (lf 86321394720907)) (node (lf 7969822190145161576584) (lf 14832803989) (lf 100066027552796) (lf 7969822190145161576584)) (node (lf 4094042157) (lf 13355938164705535475786) (lf 4094042157) (lf 4094042157)) (node (lf 16711622839) (lf 136905573990584) (lf 16711622839) (lf 16711622839))) (node (node (lf 6493974569610265067656) (lf 876619) (lf 3309923) (lf 6493974569610265067656)) (node (lf 33537051025429) (lf 136903761928345) (lf 126456722931776) (lf 33537051025429)) (node (lf 131954281685136) (lf 138554573168844) (lf 131954281685136) (lf 131954281685136)) (node (lf 102816351084699) (lf 8658067577) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13355786375) (lf 12953559197) (lf 3309861) (lf 13355786375)) (node (lf 117108257235091) (lf 1504262754050588742) (lf 3506547) (lf 117108257235091)) (node (lf 10805813401) (lf 16242229475) (lf 10805813401) (lf 10805813401)) (node (lf 1515669) (lf 1990771) (lf 1515669) (lf 1515669))) (node (node (lf 1812062219) (lf 106115489988768) (lf 3408193) (lf 1812062219)) (node (lf 12282159239) (lf 16242082003) (lf 3408255) (lf 12282159239)) (node (lf 7046832169) (lf 66527500754985) (lf 7046832169) (lf 7046832169)) (node (lf 101167352135830) (lf 16980549875) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1171471) (lf 14027399367) (lf 3473751) (lf 1171471)) (node (lf 3959660571) (lf 188022394601542) (lf 105565330604086) (lf 3959660571)) (node (lf 11476983951) (lf 129758144512202) (lf 11476983951) (lf 11476983951)) (node (lf 16711688377) (lf 14020102025498824900700) (lf 16711688377) (lf 16711688377))) (node (node (lf 1204243) (lf 1679437) (lf 3457383) (lf 1204243)) (node (lf 8117288054694580748428) (lf 190221686292554) (lf 138551351017536) (lf 8117288054694580748428)) (node (lf 1378133375436873746) (lf 7449960551) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103366643761306) (lf 8658034753) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 11208417415) (lf 4362592311) (lf 3359031) (lf 11208417415)) (node (lf 1677910035) (lf 7583965261) (lf 3252619) (lf 1677910035)) (node (lf 12953329817) (lf 13208364209916567371814) (lf 12953329817) (lf 12953329817)) (node (lf 2007189) (lf 1666395090623021106) (lf 2007189) (lf 2007189))) (node (node (lf 11476770955) (lf 1745097) (lf 3178821) (lf 11476770955)) (node (lf 31337759301641) (lf 7852466261) (lf 3539327) (lf 31337759301641)) (node (lf 1342104577746755594) (lf 132506789404873) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 35737953558569) (lf 2039929) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 9731956875) (lf 14564335817) (lf 3359067) (lf 9731956875)) (node (lf 10537361547) (lf 1777753) (lf 131953610063926) (lf 10537361547)) (node (lf 11409866894) (lf 1941613) (lf 11409866894) (lf 11409866894)) (node (lf 1531963) (lf 139104664527069) (lf 1531963) (lf 1531963))) (node (node (lf 10134659219) (lf 6241787981) (lf 3391851) (lf 10134659219)) (node (lf 1319067) (lf 1810525) (lf 1982578) (lf 1319067)) (node (lf 12550824083) (lf 62129722695761) (lf 12550824083) (lf 12550824083)) (node (lf 35738222026781) (lf 3260675) (lf 35738222026781) (lf 35738222026781))))) (node (node (node (node (lf 1204363) (lf 68723570745373) (lf 3482023) (lf 1204363)) (node (lf 14161207443) (lf 13758980237) (lf 3441009) (lf 14161207443)) (node (lf 1269903) (lf 121510263619740) (lf 131957099724906) (lf 1269903)) (node (lf 133603213598867) (lf 132507057856721) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13745036271623) (lf 96718788228421268288241696) (lf 3359035) (lf 13745036271623)) (node (lf 3691175943) (lf 131955422757064) (lf 3187075) (lf 3691175943)) (node (lf 1368103) (lf 127558852821190) (lf 1368103) (lf 1368103)) (node (lf 11437260579666835947558) (lf 134156727763122) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 13624369291) (lf 843847) (lf 3359055) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 14832836821) (lf 1245208) (lf 7969714099905612644488)) (node (lf 128655344099466) (lf 136355549880520) (lf 128655344099466) (lf 128655344099466)) (node (lf 66524816023577) (lf 13872528070709319761976) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 44532435656719) (lf 15638012041) (lf 3539291) (lf 44532435656719)) (node (lf 12550627467) (lf 8120901657) (lf 128655343566906) (lf 12550627467)) (node (lf 12953460881) (lf 139104396091597) (lf 12953460881) (lf 12953460881)) (node (lf 11584834534455803985946) (lf 1056831) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 2617434119) (lf 12685107357) (lf 3424519) (lf 2617434119)) (node (lf 7748434236364146507923) (lf 15906611405) (lf 3359091) (lf 7748434236364146507923)) (node (lf 35736342732825) (lf 194621209395299) (lf 35736342732825) (lf 35736342732825)) (node (lf 1466517) (lf 132506990739632) (lf 1466517) (lf 1466517))) (node (node (lf 109960827576454) (lf 106115557105825) (lf 3522875) (lf 109960827576454)) (node (lf 12282175639) (lf 942163) (lf 3473789) (lf 12282175639)) (node (lf 15503646887) (lf 1908841) (lf 15503646887) (lf 15503646887)) (node (lf 101717107859607) (lf 1675407238955417684) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 112710479126669) (lf 7047094345) (lf 3359063) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 5973368903) (lf 1277980) (lf 7969822190145161560200)) (node (lf 7315365933) (lf 13355938164705535279146) (lf 7315365933) (lf 7315365933)) (node (lf 136902151184567) (lf 136904768684216) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7674566190327676371080) (lf 614411) (lf 3342691) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 136354006204616) (lf 128655746220096) (lf 121506840682651)) (node (lf 1466419) (lf 7584211051) (lf 1466419) (lf 1466419)) (node (lf 846779546229620890) (lf 8658067569) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 10134610055) (lf 16980123837) (lf 3326245) (lf 10134610055)) (node (lf 10537345173) (lf 1504262754050588686) (lf 3539315) (lf 10537345173)) (node (lf 10805813393) (lf 16242262243) (lf 10805813393) (lf 10805813393)) (node (lf 2007225) (lf 64329148424243) (lf 2007225) (lf 2007225))) (node (node (lf 2885804043) (lf 106115221553312) (lf 3440961) (lf 2885804043)) (node (lf 819738705199775878) (lf 14228807826) (lf 3441023) (lf 819738705199775878)) (node (lf 1400875) (lf 66528037642281) (lf 1400875) (lf 1400875)) (node (lf 101167352037526) (lf 16980582645) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1140973579) (lf 14564270279) (lf 3490135) (lf 1140973579)) (node (lf 3959644179) (lf 188022394601494) (lf 1490998) (lf 3959644179)) (node (lf 11812552870) (lf 129758144512170) (lf 11812552870) (lf 11812552870)) (node (lf 16711622809) (lf 14020102025498824900668) (lf 16711622809) (lf 16711622809))) (node (node (lf 3422740499) (lf 5436448843) (lf 3506535) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 190221686292506) (lf 1884262) (lf 8117414157133615939732)) (node (lf 12550856883) (lf 909419) (lf 12550856883) (lf 12550856883)) (node (lf 102816283967642) (lf 8657969217) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355901063) (lf 4228341815) (lf 3408183) (lf 13355901063)) (node (lf 30238247673863) (lf 7583965201) (lf 3375481) (lf 30238247673863)) (node (lf 12953329809) (lf 13208364209916567142438) (lf 12953329809) (lf 12953329809)) (node (lf 1098981675520901268) (lf 134706483585203) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 10403045515) (lf 1745101) (lf 3227973) (lf 10403045515)) (node (lf 48932092846103) (lf 7852499029) (lf 1179664) (lf 48932092846103)) (node (lf 12550758539) (lf 136904835915977) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558553) (lf 66528306077785) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 9731956871) (lf 15638077641) (lf 3391835) (lf 9731956871)) (node (lf 12550643867) (lf 8120901717) (lf 136351656640566) (lf 12550643867)) (node (lf 1450033) (lf 68727060930667) (lf 1450033) (lf 1450033)) (node (lf 33539064422427) (lf 139104597410012) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 10403094675) (lf 7315529805) (lf 3457387) (lf 10403094675)) (node (lf 10805764239) (lf 8389369885) (lf 2031736) (lf 10805764239)) (node (lf 16308986035) (lf 111225898279995991999184976) (lf 16308986035) (lf 16308986035)) (node (lf 68723839311931) (lf 3293443) (lf 68723839311931) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c2286c25d0481 0xcc427f450f8966 0x12cc219451189ee 0x10e620584388a27) (w 0x121a28ac4a30941 0xc9a243c4a10946 0x12c41f544a18622 0x12cc24f4517881a)) (q (w 0x146e25984b08a33 0x109a28ec50f093d 0x101c23a44278966 0x127a28fc32108eb) (w 0x14861f5851b8a36 0x120a28cc5190839 0x149625885238966 0xfaa293c14102b9))) (q (q (w 0x102c25e45298976 0x874269452b87d6 0x61c004452d8436 0x14c60e081a68a5f) (w 0xc2299c1ff0449 0x148c23845358026 0x14de1b1838c88e3 0xe9a29cc33b071d)) (q (w 0x1034254453b8762 0x14f610d8228881b 0x112a29fc48b0891 0x1014210444b88d6) (w 0x12ac2568434880b 0x10d6259845c8843 0x10a222ec4090859 0x11742324429895a)))) (q (q (q (w 0x15061f8850088bb 0x36c2a1c0dd0011 0x12de25b83ea8a8b 0x1072295c52b0849) (w 0x1024211441d8966 0x114e25184528813 0x127c2a3c4b3089d 0x152e09781b88a93)) (q (w 0x13fa2a6c4ad0955 0x153e26b84eb0382 0x105a2a8c43d0471 0xb62201c1250806) (w 0xecc1e64417889e 0x7cc02281f0889f 0x39c07280088aa7 0x13ac10e84d68aab))) (q (q (w 0x15660b482308aaf 0xd5a2adc3b10749 0x12b422f455d8622 0x13fa2afc45108bf) (w 0xfcc27f456187da 0x13ac1fa84fe8ac7 0x159e23a84548acb 0xf322b4c2d9063e)) (q (w 0x6340d9456b8336 0x4bc195456d825e 0x15c6097815c8adf 0xfac11485130961) (w 0xc7a258c2050453 0xc2c27c45138662 0x15d609f81588ae7 0xe441c7825f0689))))) (q (q (q (q (w 0x12ee23584ba8aef 0x6d22bcc56309f5 0x98c1c9457b8306 0x101c244457d84ba) (w 0x133c17f8500880f 0x15fe145836c8913 0x124a243c487078d 0x160621584938946)) (q (w 0x160e01e804100d9 0x123a23dc52308f5 0x108411345858966 0x12b420f442187b2) (w 0x103424745878922 0xe0c23d834e881b 0x62c0c981f288f7 0x129e25383f8891f))) (q (q (w 0x162609280010826 0xba248c4ad0921 0x314064858b84ca 0xfec1fc80008b1b) (w 0x2d4059800887f3 0x12162a6848487f7 0xf1a2c7c3ad0735 0x57228cc1ab0a32)) (q (w 0x7042654591828e 0x46411944cb837e 0x102e205842e8b27 0xd6a217c3ad07b1) (w 0x131a023c045008e 0x153c0e28595823a 0xd6a0d0c4ff0342 0xd5a021c0410086)))) (q (q (q (w 0x148c223459786c6 0x148e0a08158888f 0x16661d581f907c5 0xf7a243c4870709) (w 0x122c23f459b86c6 0xf940cd83de88ff 0x1644022815c8b3b 0x16860b981e48b3f)) (q (w 0x78a23ec4ad08f9 0x8341f145a38816 0x169e09381aa8b4b 0x13ca2d4c35f07b5) (w 0xd7c1c145ab838a 0x11ce25184728b5b 0xf3a2d7c3450719 0xf122d8c3c9032e))) (q (q (w 0x50c0ae45b385ce 0x16de23f834e8b6b 0x16e611b81930469 0x8e400084a70879) (w 0x5c60b88588887b 0x8ca253c18503ed 0xb241ef45898ad6 0x16f612b824a8b77)) (q (w 0xea22dfc2cb0745 0x5e40da45c1830a 0xfac28d83c482f3 0x170e22f84b48a37) (w 0x10f22e2c3eb05ea 0xcaa2e3c26b04de 0xc212ac25f04aa 0xe4a12dc01504b6)))))) (q (q (q (q (q (w 0xab421e45c98676 0x66c0f842b18562 0x6441d445cb8322 0x14ac0d445cd8746) (w 0x173e08d810a8a57 0x102422b405b80b6 0x12e41f544098352 0x1126224848b0973)) (q (w 0x62c1e6448b8536 0xfac25d84568ba3 0x91c1bc82d90977 0x175625a83ea8ba7) (w 0x12d220bc4b3082d 0x12ae1f584ab095a 0x110c11c43d587aa 0x12b60bd83a68887))) (q (q (w 0x12f222bc46b08ad 0xfac0f484b38816 0x109621d8424896b 0x8d221dc20103c9) (w 0x10940d645d78232 0x8400f81b68bb3 0x177618885cc8bb7 0xc6a292c52507d5)) (q (w 0x7541e645df8662 0x178e04381b48bc3 0xe9221fc43f0471 0x92a2f2c44f0316) (w 0xc9c2f3c3290042 0x17ae1a383268bd3 0x12b22f6c33b0791 0x110411c44ad8766)))) (q (q (q (w 0x110623584648473 0x9ca232c4b307d5 0x12ce1ab83550092 0x8c2232c46503c9) (w 0x170c17b45ef83f2 0xcbc1c745c387d6 0x17ce12382948be3 0x17d60da801d0365)) (q (w 0x16d22fbc1cf0799 0x86c29945b580c6 0x14c610e85308a67 0x12c2116c22d0ad9) (w 0xffc00044b187e2 0x1006200800087ff 0x42000c3fd0001 0x104c0924011881e))) (q (q (w 0x49620a812487fb 0xfaa129c44504a5 0x128c00843eb897a 0x94e23582528023) (w 0x2207c49d087d 0x11a41ff40018902 0x8e6234823887ff 0x14ca200c4310801)) (q (w 0xb7c11c441387e2 0x23415b423985c6 0xdd413685f2882b 0x10ee06a843a8863) (w 0x175221fc1fd044d 0x9b42e2444588be 0x11ae28b843288d3 0xf161e2854905ad))))) (q (q (q (q (w 0xea2240c2c30b7d 0x7ca162c3a5058a 0x80c201449d81be 0x128e184834c8407) (w 0x11ba25ec087056d 0x11ac11544018802 0x14ce15583a688df 0x3a22a4c1270655)) (q (w 0x28c1e2456d800a 0x1236220848c878b 0xc6c17a844108ed 0x89a2dfc26d048e) (w 0xdd42df446b88d6 0x10ec1cb82f68b7f 0x64004439787b2 0xf160e283c48877))) (q (q (w 0xc322e2c3630965 0x11fc22a430d8802 0x91c18582d5069a 0x8a2200c2af04da) (w 0x3541cb445583fe 0xa0c1aa439785fe 0x128e1ae84a28be7 0x902234c37708d1)) (q (w 0x16ea180c3010606 0x7ca181c2ef058e 0xd8c2ce45bb8322 0xe4412f838e8bf3) (w 0xb64006829a8bf7 0xed41d2400d8492 0x9f413c82948bfb 0x9f610a859284f3)))) (q (q (q (w 0x11e22c9c28700dd 0x96419444798806 0x6340fa4259865a 0x98c29b45ff83ee) (w 0x38c0fa425d84ba 0x180612382d481c7 0x166628d8599044d 0x180e0dc818b036d)) (q (w 0x17a2302c2dd0799 0x902303c32704ae 0x8da304c2ed05d6 0xa24286460b83b2) (w 0x8441f1450d858e 0x12dc24983988c1b 0x183e19d85b08733 0x7ca308c1cd0799))) (q (q (w 0x22309c20f02ee 0x7ec1fe41838306 0x185600f85bc83f7 0xde425d82af0c01) (w 0x18461d986108977 0xe9a30bc18503e5 0x69a30cc3b302fe 0xecc2f6461b82de)) (q (w 0x18760c983e08bdb 0xe9230fc19307c5 0xe5a20ac3a3082a 0xd9412043978402) (w 0xd8c12e83028c43 0xc0e11e830684bb 0xc7619a81290639 0x6d219ac11d046d))))))) (q (q (q (q (q (q (w 0x14841e34623815e 0x5d620d81748a43 0x125220dc13b06a1 0xabc16b449588ae) (w 0x189e15782d48c4b 0xf12297c52f03e5 0xb6a314c3ad055e 0x79a2afc2f50abe)) (q (w 0xedc1e6462b88ba 0x18be1db83e28c5b 0xf8a318c3b707c1 0xed41f04633876a) (w 0x79e20581e68c6b 0x18de120828f0719 0xbda31cc19b0795 0xc442f5463b81aa))) (q (q (w 0x7404380088c7b 0x56c09883128c7f 0x4fc0fa46418282 0x137e0e384de8c87) (w 0x562322c14103ed 0xdbc2d64647826e 0x19260a281f68b5b 0x192e16482c10745)) (q (w 0x562326c05f02b5 0x5040fa464f82d6 0xc8c1c5815a8ca3 0x194e16082b68717) (w 0x19560a1813302b9 0x7d232bc16b02b5 0x12f232cc14101be 0x5fc0f844bd8582)))) (q (q (q (w 0xd5c14282728cb7 0x74c119465d86b6 0x7ca330c2150cbf 0x96c0374663830e) (w 0xf1c28e831e84b7 0x199608f82368a3b 0x199e0fa808903e1 0xa7414a827b06fd)) (q (w 0x143c24184770896 0xa761a185b084f7 0xcb419781270a31 0x2140044669864e) (w 0x19b609f85fe8cd7 0x48a337c12f036d 0x44429e412382d2 0xa3c183453d83fa))) (q (q (w 0xe6a338c3e307c2 0x12441cd467382e6 0x19de0b981a68ceb 0x6600c801b0659) (w 0x19e60018007016d 0x6dc0d980b50cd5 0x19f61d384fc8cf7 0x188233fc0ad0011)) (q (w 0xd041c646218afa 0x192c1d88414871b 0x17461d883a50ba2 0xa161ab828506b5) (w 0x1052340c29f0709 0xfaa341c5e50c96 0x10622d1c1ff0b46 0x10ea09ec13d07fe))))) (q (q (q (q (w 0xfe0ac8157007e 0x7d220cc10702b1 0x199c01f443b81ce 0x111c14b41f583ea) (w 0xf9c14f826d0b5a 0x65c1d2444787d2 0x1a1e03280088d0b 0xe3c1c9828b06d5)) (q (w 0x1a1e03186868d13 0x6c345c2590495 0xc44194401b865a 0x62c0c981f08d1b) (w 0x1a4604583a68d1f 0x7ca349c2430659 0x1a560c5819301fa 0xe9c34bc2c3056d))) (q (q (w 0x1a6e0e985568d33 0x1a6a34ec55509c9 0x11d418f469b8396 0x138c10f84d488eb) (w 0xd8c1c744e38a5a 0x55c03281328a5b 0x9b414a469f82b2 0x1a8e13682968d43)) (q (w 0x18a617383e70c51 0x14a352c3b107c1 0xa360368073051a 0x74c353c2090465) (w 0x9bc13582b08d53 0x1a9e0ea86a684d7 0xda2355c1d5046d 0xf840a08369851e)))) (q (q (q (w 0x65c34786ad87c6 0x8cc0c581f08d5f 0x8cc0c581f28d63 0x1ad6073866c8d67) (w 0x2a408546b78012 0x1ade35b86b981ca 0x54c104817d03dd 0x21410481f283df)) (q (w 0x8d235dc0e50216 0x194031800903de 0x155c10586b283df 0x50432e420b81be) (w 0x155c10486b28d7b 0x1ac610486b08d67 0x1ac21adc14106b5 0x57235fc4f90282))) (q (q (w 0xeac29946c180ca 0x1afe35f85568a67 0xa7c2d6848d05f1 0x12fc280848904da) (w 0x11ea246c3e709f6 0xfa41f3826d053e 0x12341f0835d08f7 0x1ac409b84fb097e)) (q (w 0x82c1048233032e 0x57c35f86b301a2 0x82e2ab816902ce 0x82c01f81eb0469) (w 0x1aec105c5570d66 0x874270448d8aae 0x3940f744f589ea 0x155c246820b0412)))))) (q (q (q (q (q (w 0x82e348866283df 0xda61f0836907c5 0x123610486af0465 0x6600c813102b5) (w 0xa2c12f8387054d 0x5c00e815a84bf 0xa2418340178cd6 0xd0a144c2cb0602)) (q (w 0xa9e1e583cd04c6 0xe02154c23f0551 0xa241f242cb8662 0xd8c1f0428987c2) (w 0xe1e13682f8860f 0xf12331c2a50481 0x158428043c585ce 0x15062a084ea8ac3))) (q (q (w 0x147e185851f0971 0x135a335c69b0191 0x73c1e74691843e 0x16260e785888d5f) (w 0x1ac627f82e7098d 0x13ac34882dd0b12 0x86c27546b38436 0x73e0e786b08d77)) (q (w 0x6d235fc1910365 0x1b1608086c38322 0xb740e786b10bee 0x73e35d86b30d22) (w 0x6d2020c04102ad 0xb74057866b031e 0x13ac26b869b023a 0x73e0e7821f0436)))) (q (q (q (w 0x142020c04102b5 0x3e41f2803b0522 0xb24310403b81ee 0x1461e786890796) (w 0xabc31284950739 0x87e059857a81f3 0x1256072817d03e5 0x125400480e70c85)) (q (w 0xf3c358457b8412 0x155408545f785ba 0x2410f85568c43 0x188407e866d0af6) (w 0x172a2bdc555091e 0x25c06746218282 0x19ae1dd82408c87 0x19b611d823f05e1))) (q (q (w 0x16b2090c1210cc1 0xfb421745ad87de 0x16a61f785a8885f 0x1082330c3730d01) (w 0x86c22a442187e2 0x168e10d85a288ab 0x82a28fc3750a3d 0xfc422a4187830e)) (q (w 0xfc61f885a28417 0x179a22ac12d0c05 0x15b22d1c4a10622 0xc94099456d8006) (w 0x1040a340218042 0x724118432582ae 0x1a0611d836a8bcf 0x9ca359c0b302f1))))) (q (q (q (q (w 0x51c0ac46c78502 0x6bc08082368d93 0x6be348815b0d76 0x8c4365c18d0369) (w 0x1aec34881af0392 0x8c407f86ca835f 0x6bc34881c90b72 0x91c28240ff8d76)) (q (w 0xd163408344835f 0xea2340c12f054d 0x1a040db46cb8116 0xfe022803e8d9b) (w 0xd1a2b4c3e90ad1 0x42a367c32904b2 0x1b460318159008a 0x14761f483e70a39))) (q (q (w 0x144a369c29f097d 0xae42a846d587d2 0xfe412982d50782 0x28405e8457093e) (w 0x11dc287827b013a 0xcc36a85690a3a 0x13dc2638009048e 0xce1f483e70a22)) (q (w 0xca05ec4810829 0x11e419c4033839e 0x85c0e4823284a7 0xae619d83ca84f7) (w 0xce633d812d0011 0x59c27543c18d66 0x11de07f821b0da6 0x6ca23cc6c30795)))) (q (q (q (w 0x1a040d9448182f6 0xdb224fc17b0766 0x121a28ec357050a 0x57c0e783e907ce) (w 0x13b2243c47701fe 0x1a2c19645518392 0x7240e684f28ad3 0xbc2279c6910436)) (q (w 0x2bc35783cb0592 0x1abe31284fc8d17 0xcbc1c284830a8e 0x73c1f483e70d16) (w 0x127c04d847702be 0xdec35d84f301fe 0x98c31c449f8d22 0x127c08085890466))) (q (q (w 0x13fc35d84f30d22 0x13fc0c88680893f 0x13cc24f81b7036a 0xca24fc37b0d22) (w 0x47424f83bd08ee 0x6d4093818d0466 0x1a440e4866f036e 0xf02019c0070006)) (q (w 0xce34880330392 0x1b521e0c26d05f5 0xe14241850f048e 0x6dc27681270662) (w 0x86c1f483e70cde 0x11dc07f815f0d22 0x13b2279c49f0066 0x62c19881b9025e)))))))) (q (q (q (q (q (q (q (w 0xcc27981bb090e 0xce24f86910436 0x105e12384170905 0x105a276c24705b1) (w 0x13dc0e780330136 0x8ca0e7c691025e 0x14441c244178202 0x57c1f483e7039e)) (q (w 0x4bc24f83bd08ee 0x105a0e7c69101fe 0x1aec0198417831a 0x127c24381bb0366) (w 0x1aea23bc1cf0d22 0x86c2a881b3082e 0xcc43488033039e 0xc5a10dc49f08ee))) (q (q (w 0x242da81c90902 0x1aec0e7821b0d9e 0xef401980b3016a 0xce348837b093e) (w 0x13ea059c26d06a1 0xcc07f86bb02d2 0x23c16080ca8067 0x20c0f94095812a)) (q (w 0x3fe1a9838e8107 0x73e2d484850b59 0x7c210dc05f02b9 0xabc2df4351830a) (w 0xd161a28688882f 0x10ba23bc12f0365 0x12ac217440d881a 0x14cc1ec442f87da)))) (q (q (q (w 0x145c22084a905ee 0x28c28c43d98a52 0x6a2240c1c505ce 0x8440f941a982e6) (w 0x105e1858416890b 0x8c41f083890795 0xf2a243c217076e 0xdd4200449f8762)) (q (w 0x121e0ea84868803 0x1a82254c0330ced 0xfbc25c44ab86ee 0xcc23244f38066) (w 0x3cc027830488cb 0xabc339450f81ee 0x14ce0b382348a33 0x193a2a8c21f0671))) (q (q (w 0xde414c458980c2 0x18ac17c45a9848e 0x18ae0a181588b7f 0x1742ba46738086) (w 0x79e0f383ea80bb 0x19822bac15f0825 0x36c085467782ca 0xb1415b46818152)) (q (w 0x154323468b8752 0x17861d985e08c8f 0x16e2348c1d504f9 0x62c2ac46a1823a) (w 0xcc28b46b3831a 0x99c13083928d77 0x314009858a8d87 0x4e0c981990192))))) (q (q (q (q (w 0x67a2c5c2190c65 0x26c0854633812e 0x168601985a08dab 0x168236bc3b107c5) (w 0x174236cc433084e 0xd8c1c845d18622 0x1b7618885688db7 0x5a151c2a30cc5)) (q (w 0x4bc33781b30082 0x198e0c882a6802f 0xe7230ec1970c39 0x17ec14446df8616) (w 0x7c12546e18722 0x166a371c259065a 0xaf41d7459b85fa 0xe4a1e3c3c3078e))) (q (q (w 0x6ca152c33d054a 0xe3a19ec18d0326 0xabc1cd405180a2 0x38e09f80e28727) (w 0x56a1cdc48f0369 0x1b960af8055024e 0x5860de81610455 0x1a0a0dec1410435)) (q (w 0xba10dc39f0742 0xfbc27d426784ce 0xb1c13182f08743 0x13021f7c3cd0796) (w 0x1312260c4cb09be 0xf32262c4cb0b56 0x6d2265c3b703ae 0x83c2dd44df8396)))) (q (q (q (w 0x16ee0b784648b57 0x1162373c33b079d 0x5dc24245d98bb2 0x1bae04b80c48dd3) (w 0x113a349c3090d25 0x37402d444f83ae 0x5cc157839c8ddb 0x49c04d81aa8ddf)) (q (w 0x35c06c83fe8de3 0xffe1d983ca81af 0x31a31ec23b0c79 0x66c1d2401d803a) (w 0xcec2a446f3831a 0x197e10b865e8a93 0xf8a37ac11d0d51 0x73431646f787de))) (q (q (w 0x184e06f86128df3 0x5e237dc3310a41 0x98401840ab8156 0x792018c06d00e2) (w 0xcc0f4406d8066 0x78e01981e282f3 0x1a020f2c3f70ced 0x73423c41e9822a)) (q (w 0x20e042808284c3 0x582165c3f30595 0xcc2df4161843a 0x12d601984b488f3) (w 0xe5a0f3c03303cd 0xdc42ef43978066 0x6a601981a88b7f 0xaa2165c3710595)))))) (q (q (q (q (q (w 0xd7c27c42a9847a 0x1404244842e8bbf 0x16a2217c4ff09fa 0x40ba45a9853e) (w 0x5d61a285768003 0xba1a2c37909ed 0x5a42dc402f8d86 0x1a061b886fa8cef)) (q (w 0x1b7a101c2030885 0x10cc2cc46c3855e 0x2342f145998a2e 0xde41bb8502811b) (w 0x22604486ca8a07 0x5722c0c5810b41 0xeb421045e380c6 0x131426a4205840a))) (q (q (w 0xddc1b985068843 0x11162228386898b 0x11e606a820108f1 0xf6601985bb07b1) (w 0xc1611d823d0609 0x44e2638113097d 0xf6610080d507b1 0x13560e181290355)) (q (w 0x13e2283c5df09f5 0x5ac15245bb86ee 0x177e1b185fa854b 0x13aa181c23b0605) (w 0x38c29741138226 0x17ee0bf81f28a5f 0x22326c1310c99 0x386071852f01c2)))) (q (q (q (w 0x7d2071c5070a01 0x89e113815f03f2 0x8aa1d0c3a10a01 0x74c2ac4227844e) (w 0xf9c20482d68a5f 0x11e617f84788813 0xe141c1814f04a5 0x73435f82b8829f)) (q (w 0x1be078806e84a7 0xfa078c0e70c91 0x4b40c1403f800e 0x7da324c1b7036a) (w 0x2d42aa813f02ee 0x1b7e07d85268d97 0x15ea37dc12f0659 0xeb42d946fd8262))) (q (q (w 0x170e15785c28b67 0x18c62b286310a81 0x64c2ce850d0799 0x18c42a085650336) (w 0x6340c986228c63 0xaac157867c8c47 0x1b40d182d68dff 0x10e420584530446)) (q (w 0x1bfc31d846708c2 0x12fc088862309ae 0x13ec1f383ef02d6 0xbf40fc815f07ee) (w 0xb7426780d5031a 0xc042728193079a 0xe441f083df0422 0xfdc27d838d0a82))))) (q (q (q (q (w 0x15941db856509d6 0x13da036c6310a82 0x88e12182470656 0x109427b85490355) (w 0x157c2338243048e 0x135c17e80a305ea 0x62c0e683e30dfe 0xe361f381bb0326)) (q (w 0x10041efc6f309f9 0xb7427b831307c6 0xe341e682b907de 0xfdc27d80b9076e) (w 0x132a1c6c4f904da 0xd8c1c644018c12 0xd9c20084c706ba 0x150403683f709f6))) (q (q (w 0xbea036c4eb0aca 0x18741e6438d855e 0x160428c43f7876e 0x63e0c780c88803) (w 0x9ca233c33b0c0d 0x130421042838506 0x10260b984088843 0xfe2260c1730359)) (q (w 0x39c37444cb806a 0x152615782da8a83 0x13ac272843f099d 0xdd427c455f80da) (w 0xa261b1828886eb 0x15961aa82810965 0xe12113c141044d 0x5941c143858a4a)))) (q (q (q (w 0xbfe17f83d88707 0xf66184801b02b9 0x1752292c45705b5 0x6341d345818cea) (w 0x1b411346078336 0xa403942218442 0x16dc25c405f80be 0x16de33f810a844f)) (q (w 0xffa311c1930c71 0x22c15b43ff83aa 0x1bcc0f983a9058a 0xedc1b442c582fe) (w 0x5f407284848753 0x18e624a80088c63 0x1a5a33ac6fd02b5 0x19fe2d283a7030e))) (q (q (w 0x61e0c3817f0d31 0x89e1bb826d044d 0xf0626d82af0781 0x134e01981ef09a5) (w 0x1972218c4490861 0x81c1fe46998622 0xff60bb81b8840f 0x12d2374c5070595)) (q (w 0xa042c944b582e6 0x1276109849c8503 0x1ba0a2c1450875 0x15fc2b2406f81de) (w 0x10ee2b984f681df 0x178a2a4c2470a91 0x1b4c27d4573827e 0x154c04180088aff))))))) (q (q (q (q (q (q (w 0x8240bb85f5036a 0x4040da45538392 0x14cc0c986648b27 0x5ec26f416782ce) (w 0x4dc134847889bf 0x19da23cc35706aa 0xdd2299c2a70202 0xcc18a842f08f2)) (q (w 0xdd627b84cf0a02 0x15841ba834505fd 0x133c23b81b50a66 0x8540c6819b0a02) (w 0x72427281f9042e 0x5ec2c942158aa6 0x11e636283e086eb 0x198c28e86e909fd))) (q (q (w 0x4040db81b502a2 0x11e428084f3080e 0x13ec27b831506e2 0x19ba0dbc15f06ea) (w 0x179c11981b70202 0x13940e482150ab2 0x101c27941b78aa6 0x13dc27f83710596)) (q (w 0x57c0cd822d054e 0x8dc119850109f6 0x154c272827b0cee 0x8560e481b706ba) (w 0x57c35d84830595 0x179c1b884ff0ac6 0x63427b84fb0d9a 0x6d433786b30322)))) (q (q (q (w 0xd740e482150202 0x6de2a984e5036e 0x1b9c164857d05e1 0x28c16c41c98572) (w 0x8b637e8526842b 0x1bfa11bc3b106d1 0x64c30b427b82de 0x962153c185036a)) (q (w 0x5dc0d942c98262 0x2ae0e580aa82ef 0x16ca16cc3710a25 0xcc21f437187da) (w 0xfb61bb843086eb 0x2ca1fac3f50b31 0xfcc34040b386ee 0x14619d80508863))) (q (q (w 0x1a9221fc20d0cfd 0x84412083e3051e 0x133a23cc3b1067e 0xbfc26744f381aa) (w 0x16a2289c50109ca 0xdac1c845338892 0xdb61b684b28aa7 0xd52070c21301c1)) (q (w 0x89a109c291050e 0xa1e1d084f901c6 0x5e2148c6d3052d 0xabc0b982fb08ba) (w 0xb1c2868636852f 0x164e2b382da8ac7 0x133c2758111097d 0x16661d986828223))))) (q (q (q (q (w 0x8e05680650045 0x16a6014811b018d 0x11c616584710b7d 0x16820c4c0850311) (w 0xb6a22ec63b08ba 0x2fe1578627017e 0x187a14fc29f0705 0x7f40f34383832e)) (q (w 0x9fc1a645b381aa 0xa2c2e4427784ee 0xc44044428b8a72 0x43e08784ce8113) (w 0x17122f1c44b0535 0x196a2f3c3630be6 0xa400e45f38412 0x603b8000803b))) (q (q (w 0xb5a2fac4390441 0x21c153461f88ae 0x6142e0868b0116 0x22e09886ce810f) (w 0xb62058c0b108a9 0x1354094852105a6 0xfac21283310386 0xabc20441c387e6)) (q (w 0x38c1bf84fa854f 0x18a427f833b0afe 0xfa41f383d1098e 0x101c27b84d7065e) (w 0x47424482f508c6 0xabc1e88119023e 0x7c0bd854a85b3 0xcc637d812f0ad2)))) (q (q (q (w 0x7c1bfc18b0a95 0x4bc37d85690bb6 0xc9c30a85b0803f 0x7e18b801e864f) (w 0x1392198c3110661 0x6c42bd43f38066 0x18c00181f702ba 0x4b42aa41f7827e)) (q (w 0x1b2c1fd44098372 0xe6e0c1839a88ab 0x11541cd81830811 0x60c09683fc8307) (w 0x39c0fb412d88aa 0x601b80008307 0xfcc2ab81830259 0x2b42b6810a806f))) (q (q (w 0x17cc18a412d80ca 0x50429181690a3a 0x3ec104865083ef 0x514333800881f7) (w 0x149c0fb822f0262 0x7bc0a080fb0a46 0xf4401984e5036e 0x5a434440fb806e)) (q (w 0xbd403d82f883ef 0x16402b8435027a 0x111c23d81490906 0x12fc13681cf0b5a) (w 0x3ec01984f90a0e 0xdec2bf81190912 0x6dc1f981ef023e 0x57c02bc03707a2)))))) (q (q (q (q (q (w 0x1a8c323834e80b3 0x15fc1f4853f08fe 0x9b402c811f06f6 0x6dc1f981ef06be) (w 0x9c0604149806e 0x3b410383f9013e 0xbd41ed807b01a6 0x104423184af070e)) (q (w 0x135c02b81630292 0x9b41af84bf099e 0x43407d83e709f2 0x7bc08c8489023e) (w 0xdc1e881b707e6 0x12bc2f783da804f 0x13e40dd835f0292 0x122407d83e7004e))) (q (q (w 0x6dc1f981ef0232 0x9e02c803707a2 0x6dc1f9859503dd 0xb62013c027006e) (w 0x46424480fb082e 0xf440db83f303de 0xe9a02bc26d006e 0x1acc0cb80e5056e)) (q (w 0x16610485590bf6 0x16411f82a90aa5 0x5a40db81ef023e 0x13f402b868880b3) (w 0x5a407d84f900b2 0x9c1e883f309f6 0x7dc27d4057806e 0x3ec0138057065e)))) (q (q (q (w 0x13fa013c3d1006e 0xde26b84c70902 0x15e27c85bb0889 0x48a02cc1310d81) (w 0x6aa03dc15b0cae 0x172c1e5409f838a 0x852060c1410d1e 0x177c14440d385ce)) (q (w 0x3ee0e881b481db 0x16d433d83fb06fd 0x2bc337411f825e 0x5260b483348247) (w 0x182a0b1c1690d41 0x3b436d41b5823a 0x73e107865881db 0x220dec1310379))) (q (q (w 0x2bc30141f7808e 0x8560db84ea840f 0x8be1bb84490955 0x12ca0bbc12f02ed) (w 0x17a212fc25f0716 0x1cc07fc25f01fe 0x83c04140738a6a 0xb742d886b08107)) (q (w 0xa262a2810a84bf 0x10fa154c17307e1 0x7d424781ed076a 0x1ab20fac20d0462) (w 0x7d40b485f3076a 0xa0c1ad41f5841a 0x16941068651008e 0x51610681448507))))) (q (q (q (q (w 0x51400481310dbd 0x5043338283062a 0x7d410683690ca2 0x12320a2c169091a) (w 0x8340c881f301fa 0x8d20a2c14502d2 0x8340a282310d2a 0x131c05186ae828b)) (q (w 0x836104806c83eb 0x8d603681b709ad 0x117211bc23709f9 0x187a100c0d50402) (w 0x14ec27e42838556 0xb9e0ea806c85b3 0x1b42bc81690dc1 0x139415384fc85f3))) (q (q (w 0x51435883a70146 0x131c03681b709ae 0xd9c0dd82410586 0x14bc2ac81970d66) (w 0xa9e17c857900da 0x1b40b485d70605 0x65c1f182a70af2 0xa9e2bc806d0ab2)) (q (w 0x4741f742f985ce 0x1b415383e30466 0x85c17c82a7076e 0xbe62b082a780da) (w 0xe820dac06d036a 0x1b40da833582d2 0xcd403641b5854e 0xa9c1d0434f854e)))) (q (q (q (w 0xbe4355806c86b7 0xd3c0ac8103069e 0xb9c2b5823086f7 0x1b41ad816905f2) (w 0xb9c303823086b7 0x1b42be82f10582 0x6d41d082f906b6 0x13da160c34f054e)) (q (w 0x131c0e480a309da 0x78c2168457036a 0x7e410684e502e6 0x1b417382350462) (w 0xb741bd813705f2 0xe8416084fd06b6 0x1b41538335054e 0x11a41e9839880db))) (q (q (w 0x9c25c847f069a 0x12ca0dac06d04da 0xadc045823f0712 0x1a2c2e6868d0436) (w 0xc4400280190262 0x12cc1c48158800b 0x8fc0a180430bd6 0x60420a8009047a)) (q (w 0x1b7401083110322 0xc4431e836c8043 0x60605184c68087 0xe12106c06d0a51) (w 0x14aa118c06d06e6 0x12d40b980d10daa 0x13f211ac06d0066 0xc442cc42a78aba))))))))) (q (q (q (q (q (q (q (q (w 0x5ee0bd84fc8583 0x13f20bfc17f09f9 0xed427e42e78766 0xbe61d284fc85e3) (w 0x13f219ac3a309f9 0xe5418b43118622 0x8ae036822a862f 0x13f2112c06d0449)) (q (w 0x1b41e1434f8762 0xace15984fc86b7 0x13f215ac3950569 0x1b41c0437b873e) (w 0xe0603683d686ff 0xc520c2c18509f9 0x1b42954315872a 0xe1e25684fc870b))) (q (q (w 0x13f21c5c5dd09f9 0x1b428b439b8942 0xe86036851a873f 0x12da1d1c06d07d5) (w 0x1b42ea43a580da 0xec603684b8874f 0xf121d9c06d08d1 0x1b41cb43b580da)) (q (w 0xf0e20a84fc872f 0x12ea1e2c61109f9 0x192c27e43d180da 0xf5e036853c87a7) (w 0x147a1edc06d0cd1 0x1b41cc43e780da 0xfae03686608733 0x13f21f7c68509f9)))) (q (q (q (w 0x168c27e43fd8ab6 0xd461a884fc8823 0x13f220ac6a509f9 0x1b41ea44178bfa) (w 0x10fe24f84fc87ab 0x13f2222c61909f9 0x1b423244478b9a 0x1156036848a8893)) (q (w 0x13f2114c06d0451 0x1a2c27e445d8dae 0x11a62e884fc88cb 0x79a1e3c06d078d) (w 0x1b40b041e780da 0x10be1ca842e82c3 0x13f223dc06d0a41 0x17b427e44818bf6))) (q (q (w 0x13f403682fe8917 0x86e10d84fc85ff 0x53a246c06d0b85 0x129c27e414f80da) (w 0x11be036846e893f 0x13f2250c5e109f9 0x1a6427e42c5858a 0x12ae03684b4894f)) (q (w 0x174a1bac06d06e9 0xffc27e44ad80da 0x61e0c384fc87ff 0x89a257c61709f9) (w 0x181c27e422780da 0xfb603683ec896b 0x13f205ec0bd09f9 0x144c27e447988f2))))) (q (q (q (q (w 0x1b42c044b780da 0x12ee03685328973 0x622070c0e109f9 0x162c27e4189872a) (w 0x13b62cc84fc89ab 0x11aa289c06d0b65 0x1b414f446b80da 0xcc619884fc853f)) (q (w 0x7a044c08909f9 0x1b401b401f872a 0x15e0368056806f 0x13f228bc5e509f9) (w 0x1b7427e4087810e 0x1b6036822e8a37 0x13f20fac39503e9 0x113c27e422f8c6a))) (q (q (w 0x113e26f84fc872b 0x13f2002c00509f9 0x10c27e40218042 0xb0616084fc8087) (w 0xec226fc1970d7d 0x14223ac24708ea 0x12da028c48702d2 0x10a427280eb072e)) (q (w 0xdcc1d3854d08be 0x3ae280802709f6 0x14021cbc02709e9 0x8742754487804e) (w 0x10be243842e843b 0xe9a25bc0270a15 0x169c19644f588be 0x7060e0820489fb)))) (q (q (q (w 0x816262833b0a05 0x6d61a4843b0369 0x1952114c22909d5 0x16d228fc00300c6) (w 0x15a2290c3170646 0x4bc294c143062e 0x14ae03180030ae2 0x13341ae82190dc1)) (q (w 0x11041e080d5044e 0x15a40a88377041a 0x136c09b8003062e 0xd9c33540038286) (w 0xca21b3c3e507c6 0x5cc1c243c18712 0x13c426484dd037e 0x19f41d583a087cb))) (q (q (w 0x189422983a48993 0x8941cf8432899b 0x13c60b7867c89bb 0xd7c1cf848306fd) (w 0x1b621afc4e109b6 0x139c06a837503fa 0x157a06ac4d109de 0x5a407643758a9e)) (q (w 0x138622b862486ff 0x139e16e86f90d61 0x43e263810f09d5 0x14be00486870c55) (w 0x13c2299c19d0191 0x8f420844f18756 0x158c29b83048a77 0x5ac14543058a1a)))))) (q (q (q (q (q (w 0x1c402680088517 0x13a202fc16b00be 0x41428744e986e6 0x18b41dc819b0192) (w 0x3ea1dcc3cd012e 0x14ca07dc0af031e 0x3ac267418f8236 0x143609986e701d7)) (q (w 0xa742b485210011 0x66c0f9850d0cae 0xb417381910c5a 0x414056819d019e) (w 0xf3407d818f0152 0xb608d8061079e 0xa1a067c397050d 0x181426640fb890e))) (q (q (w 0x8240f980a30322 0x13ec07584c706e6 0x3f408e81b709ae 0x144243811903aa) (w 0x85c37b405183aa 0x4740ea8051076e 0x114c0fa84d680a3 0xdfc2dd4119874a)) (q (w 0x7ce1b984fa831f 0x1ac40db8119031e 0x14410b83f3023a 0x115c0fa4119828a) (w 0xc5c03d86ce831f 0x404081822d0dfa 0x131c1b884fe80f7 0x63c25285010342)))) (q (q (q (w 0x46408e81b709ae 0x144358411980a2 0x1a9c028c11d0232 0x6861d683b48233) (w 0x13fc08c820109c9 0x140426382af0342 0x12240db84d7099e 0x6860f783f28233)) (q (w 0x3aa100c2af0765 0x14408c86a902c6 0x1a4435884cc8233 0x135c26385bb0146) (w 0x6dc09081a1036e 0x108a0b1c0510232 0x131c05181a909c2 0x1ac40dd84e509ae))) (q (q (w 0x58c348827d039e 0x4660db81190242 0x131a0b1c0a30999 0x68608c80510cbe) (w 0x1442dc816903e5 0x8260b184d682d3 0x135c27280a30351 0x85c11981bb0353)) (q (w 0x6840b483a5080a 0x4640a28051036e 0x14608c814507e6 0x163a08cc1e90011) (w 0x13fc0b981ff081a 0x72c0eb84d709d6 0x1bba0b4c2af00a2 0x135a0d0c4a90b0e))))) (q (q (q (q (w 0x344200427d8396 0x65427f80f7075a 0x4540ff81d70326 0x5a417e848909d6) (w 0x131c280827d00a2 0x894275416989ca 0x9f6019839f0866 0x135a14ec1d7098d)) (q (w 0xcc1d284050952 0xc5c19481270b76 0x65c30e83070712 0xca60dd81cb0326) (w 0x12340ef823509ad 0x46c03081f304fa 0x72c1c1816d05fa 0xca40af80330376))) (q (q (w 0xd4c367423580a2 0xb0c15a427d82ae 0xd4c1a385e88587 0x41c06d81590606) (w 0x4c429780a9011e 0x106213ec36904fa 0x1c054808f028e 0x41c01f86c88607)) (q (w 0xc10080d4807f 0x554085810d022a 0xe0198051028e 0xbf4001868702b1) (w 0x35426b4003807e 0x3cc08882af0766 0x5640a38583007a 0xc08481010186)))) (q (q (q (w 0x3b41928303007e 0x65417e82c304fa 0xe0c0cb818b0c3a 0x14411a81cb0326) (w 0xa7426380330376 0x1222001c16909ca 0x50402b82fd0706 0x123c34780d101be)) (q (w 0x7b42b8403d8d36 0xecc27c40c38a96 0xf426340d5855e 0x30418b40038006) (w 0xf6373833b08ce 0xa401140c189f6 0x1842e7869d0262 0x5840a782288047))) (q (q (w 0x8c2bf84bf02ca 0x26c3138243048a 0x133422984330906 0x13ac26b83a5073e) (w 0x77402883190aae 0xdcc01e83bd0246 0xee401640238182 0x594118402d8236)) (q (w 0x3b61db83968183 0x12fc27580c109f5 0xcbc016857f01da 0x8c16e83cd079e) (w 0x8e01e812300a2 0x314064826505dd 0xeec24280fd020a 0x19c2016c191033a))))))) (q (q (q (q (q (q (w 0xf8c24e819f059a 0x264177403d8422 0x1422060c0c5019a 0x134427784db0382) (w 0x122415783b30a16 0xcb400a80c1022a 0xc5c05681310592 0x3060918051072e)) (q (w 0xad42e7802f0129 0x17fc047815102aa 0x394054809302fa 0x1ad406085690012) (w 0x62047c3170046 0x5f400481310782 0x84401683e1007a 0xc5c01186b5011e))) (q (q (w 0x240988526805b 0x5042ff810701ca 0xc5a016c6b5005a 0x19404581310a4e) (w 0x2407285fe807b 0x844217408f8282 0x554333820f03f2 0x3543188488812b)) (q (w 0x2a404a81e90af6 0xc5c26286cf0012 0x8c016803d011e 0x43435b40238d6a) (w 0x4441078666805b 0xb403081550d0e 0x33a016c0510262 0x7ac0ce80990ce2)))) (q (q (q (w 0x42c09b80c501be 0x1b8c2b4815d002a 0xc5c016801b065a 0x8c086812300a2) (w 0x55c030816c802b 0x540a080510a4e 0x6c098808e8037 0x44200ac6b5002a)) (q (w 0x6e0a08589039e 0x67c0be86870b6d 0x37c2d58097041e 0x64004402d821a) (w 0x444030816b0d72 0x5400d8317005a 0x131c35a8023021a 0x46200ac00300a2))) (q (q (w 0x294186401982aa 0x124c16d86ef014e 0x10ac137829308ae 0x12ac0bc8297085a) (w 0x2200dc173055e 0xddc00d40238126 0x135c26784f30a26 0x4dc00dc4eb09ca)) (q (w 0xc0918319005b 0xf605c801500a2 0x1b641eb408f822a 0x24e26784f303fa) (w 0x13ac27284d7097e 0x454047815902be 0x48c00a80510206 0x892047c0b90006))))) (q (q (q (q (w 0x5b421982b90a9e 0x168420084270756 0x25626b84eb02be 0x1b9c0cd830501ed) (w 0x5b404b82b90676 0xcbc1f540998b76 0xeac15c83cb09f6 0x2641cf84b90906)) (q (w 0xf6204cc4bf02be 0x161429886ef024e 0x153c1128433083a 0x254068809909fe) (w 0x12fc0498173055e 0x2560af84eb09ae 0x13e2060c59702d9 0xd74113816d060e))) (q (q (w 0x3042dd40cf87c2 0x30606783ab0972 0x5b404b825d0191 0x684093815d0212) (w 0x12fc0498309062e 0x7fc280815f09ae 0x1394271808f012a 0x48c2a784eb002a)) (q (w 0x33e02880b90006 0x15c04b82fd0075 0x3040ef816d0b2e 0x24c0b982af019e) (w 0x14040fc815f097e 0x138c047809503fe 0xc09184d709d6 0x14405c801509ca)))) (q (q (q (w 0x15e09880088077 0x41c06e80db02ba 0x5cc049803b0132 0x13ac27284d7097e) (w 0x144001812309c6 0x23c05c8015055e 0x14a4004403b82be 0x2e400a84e48127)) (q (w 0x26604b80c8812b 0x125c31386930739 0x5cc0bc840b08b2 0x30615782dd09ae) (w 0x32403f809901d1 0x42c06880450182 0x2e400a80030246 0x3060a98151026e))) (q (q (w 0x30405480ad0125 0x23c01d8151012a 0x18940b985d88077 0x18ca04ac2dd09ae) (w 0x78c1c981f90756 0x6b420f84290922 0xb426b813702e6 0x26c02884e30632)) (q (w 0xc09180150312 0x2b404981270172 0x2e400a84e50152 0x46c01480cc805b) (w 0x194098815b0076 0x8a049c0b90006 0x23c01d80c90da2 0xb404980b90006)))))) (q (q (q (q (q (w 0x11403f80088183 0x46c03085cf0192 0x2e400180930182 0x36c00d407f805a) (w 0x6e09b80450012 0x55406282670655 0x4540f4809100c2 0x24e03085ce808b)) (q (w 0xf436880450011 0x6c049808f0076 0x5402883190b7a 0xc091807f005a) (w 0x1bac096401b8172 0x56c01d811b0052 0xb400d80650262 0x6e05c80150006))) (q (q (w 0x1122016c1e90a85 0x133c0b9837303fa 0x13ac27284d709f6 0x173c068802d007b) (w 0x1394279803c805b 0x25427484cc807b 0x7cc27a404585ba 0x3d413482fd05ea)) (q (w 0x190c03580090096 0x57409382af008a 0x25c0ac816b0236 0x26c0548105007a) (w 0x56401d816b005a 0x144001812309c6 0x6c02c80b9002a 0x424011858c802b)))) (q (q (q (w 0x5403180610206 0x2e4001801b00b2 0x1ac419d825e802b 0x6fc2fa84588037) (w 0x13ac26b81f50b76 0x6ec2fb40238226 0x5940f2846f065e 0xb61b9839f0906)) (q (w 0x1040c583fb0371 0x19d200bc12f002e 0x138c0f781030202 0x8c21281a88077) (w 0x6fc0fa84cd08b2 0x131c26b80a309d6 0x6c01684fa8047 0xec27584bf0046))) (q (q (w 0x5c02880150226 0x1ac4307816c802f 0x5c00a805105ba 0x114c11180be8037) (w 0xe94197846f025e 0x8c427584c70046 0x15fc27d811306e6 0x5c0af8051002a)) (q (w 0x14ac33d402d8036 0xdc42804041825e 0x137c28a830709fe 0x10dc2dd8253067a) (w 0x6ec001822b08de 0x8c10a812f0082 0x57c02880150226 0xe00b802d0036))))) (q (q (q (q (w 0x135c00bc11f003d 0xe0288003043a 0x5ac10883a900f5 0x134c01d822d022e) (w 0x14410e84e3072e 0x6e0018061002a 0x2200fc1bd0011 0x7c18b83a90116)) (q (w 0x5ac35a8211092a 0x12a4261401f8006 0xe941048127080a 0x135c18b84c50d9e) (w 0x45c01e40238d62 0x954015806e805b 0x22c1a9859d0602 0x8c004813100b2))) (q (q (w 0x36c06e80610842 0x54001816b007a 0xd4c02c402b80a2 0x964180403b8012) (w 0xf8401d865d02a2 0xac1d483b70c5e 0xf410c80dd01b6 0x14400f802d0216)) (q (w 0xc0b580610036 0x13c12d832c803f 0x1474077836d02a2 0x124c377402b82d6) (w 0x135c0b981790856 0xc240048059026e 0xac02b8590805b 0x37406d84e5005a)))) (q (q (q (w 0x45c08580d101be 0x7c0018061002a 0x133c1b984b0805b 0x43c27584fb0a02) (w 0x57c0b5801f005a 0x6c001801500a2 0xa1c1088638803f 0x4dc01e805d0a46)) (q (w 0xa22016c06102b2 0x108a01dc061022e 0x108427284a9031e 0x158c2d840418d62) (w 0xcec07f836b0706 0xa2c2e485390392 0x135a022c2a502b2 0x1840ad81270082))) (q (q (w 0x14400a8003003e 0x17a419780368083 0x1140208523062e 0x49c01d802d054a) (w 0x6c00f864d02b6 0xc030801500a2 0x14c11d85348037 0x19340ad8031051a)) (q (w 0xb618b86e2803f 0xf42ff81510282 0x184028801f02d6 0x19e408281010006) (w 0xb200fc0150036 0x5cc07c402d839e 0xee16e803789ae 0xde27286b1006d)))))))) (q (q (q (q (q (q (q (w 0x135c28083730551 0xdc1fb84eb09f6 0x4dc18483530076 0xc04317403d89ca) (w 0x964022c2190083 0x51c01e86cf0056 0x26c028815d005a 0x5400d86790202)) (q (w 0xc0b58061003e 0xee01d85b0805b 0xc0432e833f0612 0x8641db83e30752) (w 0xc24191803a8097 0x1014260835e8077 0x131419783a507ca 0x12c01d802b064e))) (q (q (w 0x5ac0af86790136 0x1972015c151024e 0x108401b80230612 0x17fc27184e50056) (w 0x1440b5802d02a2 0x40404d800300c2 0x5400d8679020a 0xf740cf4023803e)) (q (w 0xdb41aa821901ee 0x1f4082809b007a 0xc40278273010a 0x2dc00f8083028e) (w 0x8c0ac81010c9a 0x6c33c800300c2 0xae028801503b6 0x56c0ac82a500e5)))) (q (q (q (w 0x86419f8040805b 0xf4015836d064e 0x13c0418147005a 0x19340ac80b70062) (w 0x40433c801f0046 0x144030801b0136 0xe00b8003002a 0x83200bc2af0971)) (q (w 0x28c04f401b8a4a 0x1841368290803f 0xdbc106844b00aa 0x8e272803309f2) (w 0x8c0ad86f10215 0xdbc1d2840509ae 0x8e272803309f2 0xc24015c0e30699))) (q (q (w 0xc623c8312805b 0xde195813101c1 0x5bc16b82ab05b1 0xee106838508ae) (w 0xc41208257006d 0x1054163828f0ce2 0x11a41a7821108ba 0xde051803a8063)) (q (w 0x95c01b856f09ad 0xb1c3048241098e 0x10fc1e481bb05ba 0x10541478033069e) (w 0xcec11b403788ba 0xde2dd84e5006e 0xf0a01dc4730749 0x60c324403d87a6))))) (q (q (q (q (w 0x119410d80208083 0x1202025c311088e 0xacc120404f841e 0x12d41e683410ca6) (w 0x14617381930c46 0x14e243814507e5 0x11da02cc5e70bf1 0x17600183f3030a)) (q (w 0x1522020c04107e5 0xfca035c3210ace 0xc2c035406f8aa2 0xfa401381af0a0a) (w 0x4fc2a0849f096e 0x1741f9864500de 0x1040d881270136 0x9c0738338804f))) (q (q (w 0x1ba013c3f3043e 0x9e1f980270ae6 0x1061f980b50aa9 0xa6a02ec55507e5) (w 0xc2c05986c30002 0x8741f4803304da 0x11fc249824700a6 0xe3423184610a7e)) (q (w 0x2c06884f904da 0xc6418a86bd00ba 0x13e2000c3f301ce 0x114422f82fb04da) (w 0x34415780010a92 0x39c18c83150d7a 0x614204400187e6 0x61f980410002)))) (q (q (q (w 0x2d403280c309ed 0x6000805d07e6 0x4013848f07e5 0x402985568003) (w 0xc6c37f85928003 0xf3419780a30316 0xb9c2d884c70612 0x91c26b839509da)) (q (w 0x2e160834509ee 0x9e18982e70a2d 0x64c17c83a90059 0xb9c24583cd0316) (w 0x9b423e802709f2 0x2c2dd84f9074e 0x344049400b8002 0xb4403682fb0afe))) (q (q (w 0x49c0d5809b05a6 0x413686b10d9e 0x5bc1d582f8804f 0x49c19781a706b6) (w 0x18415286570bd2 0xb600084050a2a 0xa6c03380690455 0xec429f826d00da)) (q (w 0xce00083a30872 0xcc12182d309f9 0x13fc013802d097e 0x10141d3845f09f2) (w 0x9e00085bb074a 0x1e401c81e10279 0xb4c167838505f6 0x41d3845f0492)))))) (q (q (q (q (q (w 0x141c1be83c6805b 0x8e42c4849909f6 0x1b40198277097e 0x2cc09b814b005a) (w 0x13e413684ff069a 0xe9428a83a708fa 0x13ea016c0010b76 0x5642c4815f0596)) (q (w 0x100a01cc1370696 0x113415081c306c2 0x89c13f8443081e 0xcc02a84bf0072) (w 0x13dc12383ed0536 0x14fc0168309004e 0xec41368473080e 0xb8c2dd84f9074a))) (q (q (w 0x9e00084ff05be 0x12cc23682750471 0xb61a48309061e 0x2420b81e901d5) (w 0x1c4014819102d6 0x8fc10982810786 0xd5c2b284b30092 0x18408d82c506aa)) (q (w 0x13fc01d85be8053 0x13ea019c00109ee 0xc842df81270cae 0x13dc12383a508e6) (w 0xb40148311068a 0x403086b109fe 0x57c23884fa8053 0x13dc0ac8589048e)))) (q (q (q (w 0x13fc184831106a6 0x1402016c35d00c2 0xdec34b83f107c6 0x1194223816f031a) (w 0x1ac428984cf03d2 0xacc297403989ca 0xa940b583650482 0xdcc00284fb0716)) (q (w 0x186c232403b868a 0x19740ae8007024e 0xe9401c8405026e 0xa401682c50076) (w 0x426b802700c2 0xb620985008053 0x56427d815f0b8a 0x10e409b829f050a))) (q (q (w 0xec41d18039080e 0xb142728029097e 0xee00084d7004e 0x1c1c4853b056d) (w 0xf0a020c65d02b2 0xacc04080cb032e 0x544004863f005e 0x13ec1c580410286)) (q (w 0xd141b980050a36 0xa435882dd0076 0xbe1ae84d7004e 0x4ac05380250021) (w 0xa6c04885c7018e 0x144c123853f099e 0xd1427b83a50762 0x4dc0aa80750a36))))) (q (q (q (q (w 0x424081865d0012 0x402a806500c6 0x13ec0a883908023 0xd141b980050a36) (w 0xd5c2b281370072 0xb142728011005e 0xb7c17186b105ba 0x4626b802709fe)) (q (w 0x264209861d0a01 0x241c780ad02be 0x4540f484fb065e 0x10e426785bf0636) (w 0xe941d1851308e6 0xb7409b814109ca 0x435884ff09d6 0xcc2d784fa804b))) (q (q (w 0xd1436382730476 0x13ec2f8831a805f 0x54c1d284bb08e6 0xbc1ac802500aa) (w 0x13dc1238345097e 0x9e410140258002 0xc741df83d50702 0x1534239853f0636)) (q (w 0x41d383a50762 0x13ec0b28470805f 0xd74017850106c6 0x147c27b8247004a) (w 0x441848311068a 0xb7c0138029097e 0x2c27f854f05c6 0x4626b84eb05ba)))) (q (q (q (w 0xd4012c2790879 0x171c22a82f505f6 0x415782e305be 0xbec265845a804f) (w 0xa62e382e90536 0x13741fc81fb09c9 0x1b9413780550a4e 0x10ec09381a50252)) (q (w 0xc6c18f82950532 0xe942398251049a 0x29c05283b10a7e 0xabc27b82470036) (w 0x1914272402f8002 0x146406884f902de 0xaf424683b3002e 0x9c01780290576))) (q (q (w 0x6c05180a5014e 0x91c22f84910a7e 0xd1427b83a70762 0x13ac00882af0006) (w 0x1af2008c00109ae 0xb741e240178d6a 0xbe000820c804f 0x1a7a019c0010745)) (q (w 0x4dc0d1822502be 0xe7c0f384490866 0xa4c17d40358002 0x4110403985aa) (w 0x12600083848077 0xe82029c001073d 0x41d2405d8002 0x1a600083a680cb))))))) (q (q (q (q (q (q (w 0xf42035c0010765 0x41ed406f8002 0x1ce00083e680e3 0x10c203ac0010731) (w 0x423d40798002 0x1f600083f480f7 0x12b203fc00108dd 0x423540818002)) (q (w 0x1b6000806c8107 0x6a042c00108e9 0x4264401b8002 0x23e00081628117) (w 0xdd200fc001003d 0x13c402440018002 0xc160409180ba 0x7340468652812b))) (q (q (w 0x106a046c3c5070e 0xc441f7409984e2 0xa9c020838a813f 0x18c0a180150622) (w 0x24c00a80888083 0x178c01740158152 0xd9a031c379048e 0xd12044c2190602)) (q (w 0x128400840a58006 0xbd406c80248153 0x27405085c7071a 0xc27b82470a92) (w 0xabc26382e105ca 0xbc22084570896 0x13e405f803a804b 0xc27b81b5048e)))) (q (q (q (w 0xbc22b82af098e 0x9427280530866 0x6dc27584e70a02 0x91c00184f6804b) (w 0x28c00dc2af0036 0x96263802509ae 0x9426380bb0035 0x2a435880270037)) (q (w 0x6e358801b05ba 0xde427d860f09ed 0x6c35882dd06e6 0x9603784f68037) (w 0x1362013c01b0006 0xc44288403b80de 0x1f429680bd09f6 0xeac0af81ff0a02))) (q (q (w 0x17403f8083065e 0x1f627f84e500f6 0xb5c17b80a101ad 0x7fc1d782ad057e) (w 0x1a740838640813b 0x139404384af06a2 0x100c092849b013a 0x4d40af814d03f2)) (q (w 0x1fc04184570882 0x6c017807b00ba 0x13ac27f81c7004e 0xcc42dd407f836e) (w 0x1fc0138083868a 0x104411e83c280ff 0x5ec37f40878622 0xbc22b84f70c02))))) (q (q (q (q (w 0x26413b82b0813b 0xaac12783350612 0x15bc12182d500da 0x21c27c826d001a) (w 0x11f419783ab013a 0x1ec02e844b08ae 0x139427f802f00d2 0x20c27f81c70036)) (q (w 0x43c3098027042a 0x1c2006c1b700fe 0xa0c048406d8622 0x49c28d4071805e) (w 0x1164212801f000a 0xd14036824301a6 0x135c0e280a300e2 0x71405180710b76))) (q (q (w 0x9c00d84ff09ae 0xaac1c5400d801a 0x3600684c6803f 0x21427b406d811a) (w 0x180c1308127065e 0xbc22b86250136 0x1fe001801b001a 0x6c03f808f0075)) (q (w 0x12201dc0a50006 0x28c0df82d704f6 0xbc22b84eb09ae 0x202024c2e70036) (w 0x1fe27b84d70146 0xc03680490019 0x3404a85ba8093 0x9c04640498092)))) (q (q (q (w 0x20427b4027801a 0x6c01384d70302 0x85c01b40278092 0x3aa01bc14508d2) (w 0x1a441ff84450676 0x28c16b82ab006e 0xc032845309ae 0x9c0db800d0036)) (q (w 0x6dc00d807e806f 0x81200dc037004e 0x3400183ff0582 0x156200dc01b004e) (w 0x19b4131834300a2 0x3425083ff03aa 0x131c01d801b004e 0x6e0e88176801b))) (q (q (w 0xd14272820b0a01 0x24339815f09d6 0xc18a80590156 0x92013c00d0162) (w 0xde00180258022 0xc18a8017004e 0x11c02d816c802f 0x2400680af0ce6)) (q (w 0xc54058800d0156 0x5c012800d0006 0x81c00640178006 0x13dc1238073024e) (w 0x5e00b800309f2 0xda012c01100dd 0x7dc0854017802e 0xc5405880ab0d0e)))))) (q (q (q (q (q (w 0x2bc00b810d0006 0x9440144017801a 0x3c03b82bb077e 0x1b0c039831b00ea) (w 0xabc2a4806f00d6 0x11042488473048e 0x1a4032844b08ae 0x13dc00680b9005e)) (q (w 0xc00b843b09f2 0x9400180170a06 0x3aa001c00309ee 0x74c08e81490cbe) (w 0x34001800f8242 0x5c37a800c802f 0x5ec0d940038006 0xc006812f0396))) (q (q (w 0x75c17382b8802f 0x32012c003001a 0x7c2dd40278242 0x151c21a80530072) (w 0x4272843309e6 0x600b80110006 0x144c2dd80150a5d 0x5ac09b84eb099e)) (q (w 0x139409680610c9e 0x34000810d0222 0x146c00c84a68003 0xc0068041000a) (w 0x542c640198b76 0xe6c010804b013e 0xb5416b82430136 0x341c580050556)))) (q (q (q (w 0x2f200ac0170006 0x135410c822f0946 0x15d4344401f8006 0x13e4136801f0a02) (w 0x11f419783ab002a 0x1ec02e843908ae 0x454019802f00d2 0x13fc272800d012e)) (q (w 0x44275854f0032 0xf8a000c001002e 0xc1ef82f1017a 0xdb411d824a802b) (w 0xc4400280150086 0x4ec0b840058006 0x112405383370272 0x1c403d81fd0a26))) (q (q (w 0x13fc27d84f309f2 0x13ac2a784e5099e 0x4426b84c50006 0x1bb402b859e8033) (w 0x3403081e90126 0x13425a80f2803f 0x41416b80090556 0x7a400f809b015a)) (q (w 0x25c08a800300c2 0x8c27d401f801a 0x7c0b6803f0a9e 0xbc22b8019022a) (w 0x5c0088005098a 0x113a000c001001a 0x16001800d015e 0x4b403081330cad))))) (q (q (q (w 0x14006810d0222 0x16a41e982a28033 0x2402f8353015a 0x193c0b581e90aee) (w 0x3408a800300c2 0x18c0338294803f 0x180400f826b097e 0x29c2258457012e)) (q (w 0x91c01780190666 0x13fc03e807b00e2 0x135c2a784f7068a 0x4006851f09d6) (w 0x6600280110006 0x13ac2a7802d09c9 0xcc0ba843902be 0x641898503002a))) (q (q (w 0x1e200ac001000a 0x13dc27f84fb0a9e 0x5400080050022 0x3ea000c00d001e) (w 0x1c15b84b50752 0x1840ae8591026e 0xf4191832502da 0xb0401282eb0796)) (w 0xc1ca82e703ae 0x2c001001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031802),(1,115),(2,15503720634),(5,136903694663794),(6,152),(8,12886392921),(9,6973621448971180490896),(11,1892535),(13,1121523313359118489),(14,65288156192370657376477319),(18,16712081639),(19,1581213),(21,896344759624742098838682878026),(23,3506286),(24,76473745609630325713363058),(26,4665404852262042462308232549580823),(34,139104932659357),(39,102814874550386),(49,6912819214),(52,3407982),(53,7181402194),(64,6912933910),(68,139104395788445),(69,63475173115656506729758776),(70,16711606386),(73,84672664223889),(74,16712032487),(120,129205167079563),(150,837757502091370631),(179,12953321617),(191,12550824050),(195,1098999817731268722),(354,15168135282),(376,16980549746),(383,563012632966553629),(392,129208120270962),(418,1884271),(423,139104933027954),(458,136903694426226),(510,1139547610090455154),(544,3514715),(548,495428948319420442),(549,3514703),(555,3514711),(574,3416427),(580,16912711773),(602,14094409842),(606,14564352151),(633,10469466139),(679,136352328237113),(703,16107307089),(710,55616491349509745386061958),(717,1139544862318485597),(733,1917039),(768,188023401283666),(774,139104597278907),(784,16443596987),(797,1558296054108479517),(802,129205167079578),(809,14564352146),(830,134154512908402),(890,12953542809),(895,16376021075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x1bfc189859b0c75 0x14040b7834f07fa 0x13cc0fe82ff0892 0x13942758003099e) (w 0x141a2802f0882 0xc04640078002 0x2c1768088801f 0x3e001800d001e)) (q (w 0x56001808d0001 0xbcc085805500c5 0x180404d803501a2 0x5400884d70102) (w 0x454007850103fe 0x1394275800d000e 0xd1427b802f08ae 0xd2003c001000a))) (q (q (w 0x13ac26784f303fa 0x20426b84e5068a 0x1427b80150022 0x24c2bf8294801f) (w 0x7fc01a80d105e6 0x26c00780450a02 0x2c040860105da 0x1c00a801109ae)) (q (w 0x91c017844b08ae 0x13ac27b834509ca 0x40068003000a 0x66425e858c800b) (w 0x4b41198395096a 0x4740b381d9004e 0x340018001000a 0xbc40c3860c8003)))) (q (q (q (w 0x13a002c0030422 0x72003c0df0006 0x2400981990ca6 0x3f40ae81f10cfa) (w 0x18840728107020a 0xc4c07886450282 0xc00682c502fe 0x22c155806a8013)) (q (w 0x153c24484f90b76 0x5c00283110022 0x400182c502fe 0xc4015400589fe) (w 0xc16280250612 0x4034847d09f2 0x2c27c85bb04da 0xc002801b012a))) (w 0x40038001001a 0x437a80010012 0x1a 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1510,Z3327,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z441 65),(R u98 Z1932 98),Z3823,(R u65 Z441 65)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2374,(R (R Z4140 u48 48) u112 112),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u90 Z1271 90),Z2881,(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z130 65),Z1606,Z3575,(R u65 Z130 65)⟩,⟨(R u43 Z521 43),(R Z2037 u48 48),Z3860,(R u43 Z521 43)⟩,⟨Z815,(R Z2620 u59 59),Z815,Z815⟩,⟨Z1341,Z2958,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3639,(R u65 Z232 65)⟩,⟨Z586,(R u98 Z2145 98),Z3923,Z586⟩,⟨(R u87 Z1064 87),Z2690,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1401,(R Z3092 u59 59),Z1401,Z1401⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u98 Z1838 98),Z3737,(R u87 (R u79 Z334 79) 87)⟩,⟨Z650,(R u43 Z2227 43),Z4049,Z650⟩,⟨Z1199,Z2757,Z1199,Z1199⟩,⟨Z1464,(R (R Z3225 u125 125) u128 128),Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 Z1527 90),Z3337,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),Z3829,(R u65 Z449 65)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2488,Z4160,(R u111 (R u79 Z768 79) 111)⟩,⟨(R Z1287 u81 81),Z2898,(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨Z172,Z1630,Z3591,Z172⟩,⟨(R u79 Z539 79),(R (R Z2059 u103 103) u112 112),Z3873,(R u79 Z539 79)⟩,⟨Z926,(R (R Z2642 u119 119) u123 123),Z926,Z926⟩,⟨(R Z1364 u59 59),(R (R Z2964 u123 123) u125 125),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 (R u39 Z1764 39) 43),Z3684,(R u65 Z239 65)⟩,⟨Z614,(R u98 Z2157 98),Z3936,Z614⟩,⟨(R u18 Z1081 18),Z2700,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u90 Z1421 90),(R (R Z3118 u123 123) u128 128),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨Z363,Z1852,Z3756,Z363⟩,⟨(R Z669 u109 109),(R Z2249 u48 48),Z4061,(R Z669 u109 109)⟩,⟨(R u87 Z1217 87),(R (R Z2802 u86 86) u114 114),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R Z1473 u61 61),(R u63 Z3245 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨Z113,(R u90 Z1533 90),Z3436,Z113⟩,⟨Z486,(R u98 Z1950 98),Z3835,Z486⟩,⟨Z791,Z2525,Z791,Z791⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2909 u119 119) u128 128),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1654 u95 95) u128 128),Z3613,(R (R Z191 u66 66) u84 84)⟩,⟨Z546,(R u45 (R u43 Z2077 43) 45),Z3880,Z546⟩,⟨(R u87 Z962 87),Z2652,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1381,Z2992,Z1381,Z1381⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1813 34),Z3718,(R (R Z296 u66 66) u86 86)⟩,⟨Z618,(R u43 Z2174 43),Z3956,Z618⟩,⟨(R u87 Z1156 87),(R Z2726 u61 61),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1430,Z3177,Z1430,Z1430⟩⟩,⟨⟨Z403,(R u39 Z1868 39),Z3784,Z403⟩,⟨Z706,(R (R Z2271 u107 107) u112 112),Z4075,Z706⟩,⟨Z1247,(R u63 Z2811 63),Z1247,Z1247⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3268 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1545 90),Z3524,(R u65 Z126 65)⟩,⟨(R u90 Z501 90),(R (R u39 Z1983 39) u47 47),Z3848,(R u90 Z501 90)⟩,⟨(R u79 Z806 79),Z2594,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2933 u59 59) u61 61),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u1 Z211 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3619,(R u1 Z211 1)⟩,⟨Z565,(R u34 Z2125 34),Z3884,Z565⟩,⟨Z1032,(R Z2671 u50 50),Z1032,Z1032⟩,⟨(R (R Z1393 u95 95) u123 123),(R u90 Z3007 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1828 98),Z3724,(R u39 Z307 39)⟩,⟨(R u45 Z638 45),(R (R (R u43 Z2195 43) u47 47) u59 59),Z4044,(R u45 Z638 45)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1439,(R Z3200 u61 61),Z1439,Z1439⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1910 34),Z3800,(R u1 Z423 1)⟩,⟨Z723,(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R Z4136 u48 48) u112 112),Z723⟩,⟨(R u90 Z1264 90),(R u63 (R u39 Z2823 39) 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z1500,Z3317,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1515,Z3328,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u98 Z1936 98),Z3826,(R u65 Z443 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2375,Z4153,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1273,Z2883,Z1273,Z1273⟩⟩,⟨⟨Z139,Z1627,Z3578,Z139⟩,⟨(R u43 Z522 43),Z2053,Z3861,(R u43 Z522 43)⟩,⟨(R Z829 u112 112),Z2624,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1344,(R (R Z2959 u123 123) u125 125),Z1344,Z1344⟩⟩,⟨⟨(R u65 Z233 65),Z1746,Z3641,(R u65 Z233 65)⟩,⟨Z599,(R u98 Z2148 98),Z3924,Z599⟩,⟨(R u87 Z1065 87),(R (R Z2696 u84 84) u114 114),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1403,(R Z3093 u59 59),Z1403,Z1403⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z1839 98),Z3738,(R u87 (R u79 Z340 79) 87)⟩,⟨Z652,(R u43 Z2231 43),Z4050,Z652⟩,⟨Z1201,Z2781,Z1201,Z1201⟩,⟨(R Z1469 u61 61),(R (R Z3226 u125 125) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z1529,Z3339,Z88⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),Z3830,(R u65 Z450 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2499,Z4161,(R (R u79 Z771 79) u95 95)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2904,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z174,Z1631,Z3593,Z174⟩,⟨Z541,Z2064,Z3874,Z541⟩,⟨Z937,(R (R Z2645 u119 119) u123 123),Z937,Z937⟩,⟨(R Z1366 u59 59),Z2965,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z244,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3686,Z244⟩,⟨Z615,(R u98 Z2160 98),Z3938,Z615⟩,⟨(R u18 Z1083 18),Z2707,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u90 Z1423 90),(R (R Z3119 u123 123) u128 128),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨Z391,(R u45 (R u39 Z1854 39) 45),Z3763,Z391⟩,⟨Z671,Z2265,(R (R Z4070 u48 48) u112 112),Z671⟩,⟨(R u87 Z1218 87),(R (R Z2804 u86 86) u114 114),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1481,(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1536,Z3488,(R u65 Z117 65)⟩,⟨(R u90 Z488 90),(R u39 Z1970 39),Z3837,(R u90 Z488 90)⟩,⟨Z794,(R (R (R Z2537 u81 81) u97 97) u114 114),Z794,Z794⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2910 u119 119) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z194,(R (R Z1655 u95 95) u128 128),Z3614,Z194⟩,⟨(R u79 Z550 79),Z2100,Z3881,(R u79 Z550 79)⟩,⟨(R (R Z967 u81 81) u84 84),Z2655,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u90 Z2995 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1824,Z3719,(R (R Z298 u66 66) u86 86)⟩,⟨(R u45 Z627 45),(R u43 Z2179 43),Z4034,(R u45 Z627 45)⟩,⟨(R u87 Z1158 87),Z2733,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u90 Z1432 90),Z3194,(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z404,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3787,Z404⟩,⟨Z718,(R u45 Z2294 45),Z4077,Z718⟩,⟨Z1248,(R u63 (R u39 Z2814 39) 63),Z1248,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3269 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z1557 63),Z3559,(R u65 Z127 65)⟩,⟨Z512,(R (R u39 Z1984 39) u47 47),Z3849,Z512⟩,⟨(R u79 Z808 79),(R Z2615 u59 59),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2935 u59 59) u61 61),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),Z3620,(R u65 Z225 65)⟩,⟨Z572,(R u34 Z2128 34),Z3885,Z572⟩,⟨Z1043,Z2678,Z1043,Z1043⟩,⟨Z1394,(R u90 Z3010 90),Z1394,Z1394⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1829 98),Z3725,(R u79 Z328 79)⟩,⟨(R u79 Z645 79),(R (R (R u43 Z2196 43) u47 47) u59 59),Z4045,(R u79 Z645 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R Z1445 u84 84),(R Z3201 u61 61),(R Z1445 u84 84),(R Z1445 u84 84)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1911 34),Z3801,(R u1 Z424 1)⟩,⟨(R u79 Z752 79),(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R Z4137 u48 48) u112 112),(R u79 Z752 79)⟩,⟨(R u90 Z1265 90),Z2859,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1502,Z3318,Z1502,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1516,Z3333,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u98 Z1937 98),Z3827,(R u65 Z446 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2376 u109 109) u112 112),Z4157,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1274,Z2884,Z1274,Z1274⟩⟩,⟨⟨Z141,Z1628,Z3579,Z141⟩,⟨(R u43 Z528 43),Z2056,Z3863,(R u43 Z528 43)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2630,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1349,(R (R Z2960 u123 123) u125 125),Z1349,Z1349⟩⟩,⟨⟨(R u65 Z237 65),(R u43 (R u39 Z1751 39) 43),Z3658,(R u65 Z237 65)⟩,⟨Z612,(R u98 Z2151 98),Z3925,Z612⟩,⟨Z1069,(R (R Z2697 u84 84) u114 114),Z1069,Z1069⟩,⟨Z1404,(R Z3094 u59 59),Z1404,Z1404⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u98 Z1840 98),Z3739,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u79 Z656 79),(R u43 Z2232 43),(R (R Z4056 u48 48) u112 112),(R u79 Z656 79)⟩,⟨Z1202,Z2782,Z1202,Z1202⟩,⟨(R Z1470 u61 61),(R (R Z3227 u125 125) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1530,Z3341,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u98 Z1944 98),Z3831,(R u65 Z452 65)⟩,⟨Z777,(R (R (R Z2511 u17 17) u33 33) u50 50),Z777,Z777⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2906 u119 119) u128 128),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z185,Z1643,Z3595,Z185⟩,⟨(R u79 Z543 79),(R u45 (R u43 Z2065 43) 45),Z3875,(R u79 Z543 79)⟩,⟨(R u87 Z960 87),(R (R Z2646 u119 119) u123 123),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1367 u59 59),Z2966,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z275,(R u34 Z1810 34),Z3691,Z275⟩,⟨Z616,(R u98 Z2161 98),Z3944,Z616⟩,⟨(R u18 Z1087 18),(R Z2721 u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u90 Z1424 90),(R (R Z3120 u123 123) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z400,(R u45 (R u39 Z1866 39) 45),Z3773,Z400⟩,⟨Z677,Z2269,Z4073,Z677⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2805 u86 86) u114 114),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z1490,(R u63 Z3265 63),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u90 Z1538 90),Z3495,(R u65 Z118 65)⟩,⟨Z489,(R (R u39 Z1979 39) u47 47),Z3840,Z489⟩,⟨(R u79 Z804 79),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2912,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1656 u95 95) u128 128),Z3615,(R u1 Z205 1)⟩,⟨(R u79 Z555 79),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3882,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2656,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u90 Z2998 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u98 Z1826 98),Z3721,Z300⟩,⟨(R u45 Z628 45),(R (R (R u43 Z2191 43) u47 47) u59 59),Z4035,(R u45 Z628 45)⟩,⟨(R u87 Z1167 87),(R (R Z2747 u119 119) u125 125),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u90 Z1433 90),(R Z3198 u61 61),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨Z406,Z1905,Z3789,Z406⟩,⟨Z719,(R (R (R u45 Z2297 45) u47 47) u61 61),Z4078,Z719⟩,⟨(R (R Z1256 u17 17) u26 26),(R u63 Z2817 63),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3271 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1560 63),Z3572,(R u65 Z128 65)⟩,⟨(R u43 Z516 43),(R u39 Z2014 39),Z3854,(R u43 Z516 43)⟩,⟨(R u79 Z809 79),(R Z2616 u59 59),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2938 u59 59) u61 61),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z3632,(R u65 Z226 65)⟩,⟨Z573,(R u34 Z2131 34),Z3886,Z573⟩,⟨(R (R Z1044 u17 17) u23 23),Z2679,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1399,Z3071,Z1399,Z1399⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1836 98),Z3733,(R u87 Z329 87)⟩,⟨(R u79 Z646 79),Z2223,Z4046,(R u79 Z646 79)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2753,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1447,Z3220,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1916 34),Z3803,(R u65 Z434 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2329,(R (R Z4138 u48 48) u112 112),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u90 Z1267 90),Z2871,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z1503,Z3323,Z1503,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1520,Z3335,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),(R u98 Z1938 98),Z3828,(R u65 Z447 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2377 u109 109) u112 112),Z4158,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1280,Z2897,Z1280,Z1280⟩⟩,⟨⟨Z146,Z1629,Z3589,Z146⟩,⟨(R u43 Z532 43),(R (R Z2058 u103 103) u112 112),Z3866,(R u43 Z532 43)⟩,⟨Z917,(R (R Z2641 u119 119) u123 123),Z917,Z917⟩,⟨(R Z1363 u59 59),(R (R Z2961 u123 123) u125 125),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u43 (R u39 Z1763 39) 43),Z3680,(R u65 Z238 65)⟩,⟨Z613,(R u98 Z2154 98),(R (R Z3931 u48 48) u112 112),Z613⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2699 u84 84) u114 114),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1413,(R Z3096 u59 59),Z1413,Z1413⟩⟩,⟨⟨Z362,(R u98 Z1841 98),Z3741,Z362⟩,⟨(R u79 Z658 79),(R u43 Z2233 43),Z4060,(R u79 Z658 79)⟩,⟨(R u87 Z1216 87),Z2793,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R Z1471 u61 61),(R u63 Z3236 63),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1532 90),Z3343,(R u1 Z102 1)⟩,⟨Z455,(R u98 Z1948 98),Z3833,Z455⟩,⟨Z789,(R (R (R Z2513 u17 17) u33 33) u50 50),Z789,Z789⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2907 u119 119) u128 128),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1646,Z3596,(R (R Z190 u66 66) u84 84)⟩,⟨(R u79 Z544 79),(R u45 (R u43 Z2076 43) 45),Z3877,(R u79 Z544 79)⟩,⟨(R u87 Z961 87),Z2647,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1375,(R (R Z2990 u26 26) u50 50),Z1375,Z1375⟩⟩,⟨⟨Z288,(R u34 Z1811 34),Z3716,Z288⟩,⟨Z617,(R u43 Z2172 43),(R (R Z3952 u48 48) u112 112),Z617⟩,⟨(R u18 Z1094 18),(R Z2724 u61 61),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1427,(R (R Z3122 u123 123) u128 128),Z1427,Z1427⟩⟩,⟨⟨Z401,(R u45 (R u39 Z1867 39) 45),Z3774,Z401⟩,⟨Z701,(R (R Z2270 u107 107) u112 112),Z4074,Z701⟩,⟨Z1235,(R u63 Z2808 63),Z1235,Z1235⟩,⟨(R Z1494 u95 95),(R u63 Z3266 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1539 90),Z3496,(R u65 Z125 65)⟩,⟨(R u90 Z497 90),(R (R u39 Z1982 39) u47 47),Z3841,(R u90 Z497 90)⟩,⟨(R u79 Z805 79),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2922,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1657 u95 95) u128 128),Z3616,(R u1 Z206 1)⟩,⟨(R Z562 u107 107),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3883,(R Z562 u107 107)⟩,⟨Z1023,Z2665,Z1023,Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z3004 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 Z1827 98),Z3722,(R u39 Z304 39)⟩,⟨(R u45 Z637 45),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z4041 u48 48) u112 112),(R u45 Z637 45)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R u90 Z1436 90),(R Z3199 u61 61),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1906 34),Z3791,(R u1 Z420 1)⟩,⟨Z720,(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R Z4135 u48 48) u112 112),Z720⟩,⟨(R u90 Z1262 90),(R u63 (R u39 Z2820 39) 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3273 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z1566 63),Z3574,(R u65 Z129 65)⟩,⟨Z520,(R u39 Z2021 39),Z3858,Z520⟩,⟨(R u79 Z811 79),(R Z2619 u59 59),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u90 Z1337 90),Z2948,(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z3635,(R u65 Z231 65)⟩,⟨Z575,(R u34 Z2134 34),(R (R Z3909 u48 48) u112 112),Z575⟩,⟨(R u87 Z1063 87),Z2681,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1400,Z3085,Z1400,Z1400⟩⟩,⟨⟨(R u87 Z332 87),(R u98 Z1837 98),Z3735,(R u87 Z332 87)⟩,⟨(R u79 Z647 79),(R u43 Z2226 43),Z4048,(R u79 Z647 79)⟩,⟨Z1182,Z2755,Z1182,Z1182⟩,⟨Z1455,(R (R Z3224 u125 125) u128 128),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1917 34),Z3806,(R u65 Z437 65)⟩,⟨(R u79 Z755 79),(R u45 Z2339 45),(R (R Z4139 u48 48) u112 112),(R u79 Z755 79)⟩,⟨(R u90 Z1268 90),Z2880,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1504,Z3325,Z1504,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
