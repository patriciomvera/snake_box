import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132505178546321) (lf 141838208024582) (lf 141838208024582)) (node (lf 10404224881745549475850) (lf 1135037413930401964) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15906349229) (lf 3490145) (lf 15906349229) (lf 15906349229)) (lf 35738222026781)) (node (node (lf 900812294115631238) (lf 14564368537) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1269911) (lf 2072821) (lf 1269911) (lf 1269911)) (node (lf 106114751783085) (lf 85771570872336) (lf 106114751783085) (lf 106114751783085)) (lf 106115557073053)) (node (node (lf 9731956875) (lf 193520221159456) (lf 9731956875) (lf 9731956875)) (node (lf 161630893957126) (lf 139104597410012) (lf 161630893957126) (lf 161630893957126)) (node (lf 8855301943827363070096) (lf 105564793733166) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1745097)) (node (node (lf 12013756563) (lf 16175145129) (lf 12013756563) (lf 12013756563)) (node (lf 58827831894059) (lf 3359035) (lf 58827831894059) (lf 58827831894059)) (lf 12953526453) (lf 15705137290))) (node (node (node (lf 9799024774) (lf 14228807826) (lf 9799024774) (lf 9799024774)) (node (lf 102814874558611) (lf 1657386792527724592) (lf 102814874558611) (lf 102814874558611)) (node (lf 1360113478899417102) (lf 3375473) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 35738221912093)) (node (node (lf 11476787339) (lf 190221686226970) (lf 11476787339) (lf 11476787339)) (node (lf 2214830105) (lf 16980549845) (lf 2214830105) (lf 2214830105)) (node (lf 97318524493969) (lf 105562780467216) (lf 97318524493969) (lf 97318524493969)) (lf 139100905906333)) (node (node (lf 11745222795) (lf 15638225063) (lf 11745222795) (lf 11745222795)) (node (lf 95668787273862) (lf 3227907) (lf 95668787273862) (lf 95668787273862)) (node (lf 12550824083) (lf 1917034) (lf 12550824083) (lf 12550824083)) (lf 13423403142)) (node (node (lf 99516339658901) (lf 129758144512202) (lf 99516339658901) (lf 99516339658901)) (node (lf 102815948431499) (lf 3473729) (lf 102815948431499) (lf 102815948431499)) (lf 12953526425) (lf 14832771277))) (node (node (node (lf 11208351879) (lf 16443449557) (lf 11208351879) (lf 11208351879)) (node (lf 837755303000948874) (lf 132506990739632) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96768768688270) (lf 3252619) (lf 96768768688270) (lf 96768768688270)) (lf 106115557187741)) (node (node (lf 7453250302387237781643) (lf 8389369885) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362346521) (lf 16443449529) (lf 4362346521) (lf 4362346521)) (node (lf 132503030849681) (lf 1245208) (lf 132503030849681) (lf 132503030849681)) (lf 1441187618913452064)) (node (node (lf 792713258540826760) (lf 15570878630) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15637749927) (lf 3547567) (lf 15637749927) (lf 15637749927)) (node (lf 16443154611) (lf 138550948364346) (lf 16443154611) (lf 16443154611)) (lf 15638077641)) (node (node (lf 1253401) (lf 1941613) (lf 1253401) (lf 1253401)) (node (lf 129205167022219) (lf 3408207) (lf 129205167022219) (lf 129205167022219)) (lf 1414163272303001642) (lf 183623811153990))) (node (node (node (lf 84122371432583) (lf 729159) (lf 84122371432583) (lf 84122371432583)) (node (lf 846763051944411276) (lf 16376414418) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737416622097) (lf 3416479) (lf 35737416622097) (lf 35737416622097)) (lf 103916399599773)) (node (node (lf 112710479126669) (lf 138553297895628) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417385) (lf 15571026104) (lf 1417385) (lf 1417385)) (node (lf 106114751733905) (lf 102265050841116) (lf 106114751733905) (lf 106114751733905)) (lf 12953551032)) (node (node (lf 3422773267) (lf 16175145129) (lf 3422773267) (lf 3422773267)) (node (lf 15637881001) (lf 3359023) (lf 15637881001) (lf 15637881001)) (node (lf 16443220149) (lf 138554169589866) (lf 16443220149) (lf 16443220149)) (lf 1663051)) (node (node (lf 972878684850667668) (lf 139104396091565) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992683) (lf 3490139) (lf 12684992683) (lf 12684992683)) (lf 103366643826842) (lf 925777)))) (node (node (node (node (lf 1138823) (lf 131955422757064) (lf 1138823) (lf 1138823)) (node (lf 10537361555) (lf 1135039063399170220) (lf 10537361555) (lf 10537361555)) (node (lf 15906218125) (lf 3514795) (lf 15906218125) (lf 15906218125)) (lf 68723839311931)) (node (node (lf 1812062219) (lf 14564270233) (lf 1812062219) (lf 1812062219)) (node (lf 1269903) (lf 2007253) (lf 1269903) (lf 1269903)) (node (lf 97318524526737) (lf 95667175669776) (lf 97318524526737) (lf 97318524526737)) (lf 139101174472877)) (node (node (lf 9731956871) (lf 193519952724000) (lf 9731956871) (lf 9731956871)) (node (lf 96218610196615) (lf 139104597409980) (lf 96218610196615) (lf 96218610196615)) (node (lf 168228769128466) (lf 131953073193006) (lf 168228769128466) (lf 168228769128466)) (lf 1745101)) (node (node (lf 14161240211) (lf 1630362445917470794) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 3506491) (lf 102816082665643) (lf 102816082665643)) (lf 12416622745) (lf 14027432139))) (node (node (node (lf 2617368583) (lf 14564368595) (lf 2617368583) (lf 2617368583)) (node (lf 102814874558603) (lf 1657386792259289136) (lf 102814874558603) (lf 102814874558603)) (node (lf 1360113478899384334) (lf 3408241) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 68723839311901)) (node (node (lf 13624270987) (lf 1810525) (lf 13624270987) (lf 13624270987)) (node (lf 2214830097) (lf 16980549813) (lf 2214830097) (lf 2214830097)) (node (lf 132503030849705) (lf 131951059927056) (lf 132503030849705) (lf 132503030849705)) (lf 9298010295745849426076)) (node (node (lf 11745222791) (lf 15571108038) (lf 11745222791) (lf 11745222791)) (node (lf 3825541159) (lf 3293443) (lf 3825541159) (lf 3825541159)) (node (lf 102266662445202) (lf 1966192) (lf 102266662445202) (lf 102266662445202)) (lf 14027399367)) (node (node (lf 954862087519248530) (lf 129758144512170) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 129205167038635) (lf 3506497) (lf 129205167038635) (lf 129205167038635)) (lf 12416524441) (lf 15906513101))) (node (node (node (lf 13355835527) (lf 14564368533) (lf 13355835527) (lf 13355835527)) (node (lf 103914386186389) (lf 132506990543024) (lf 103914386186389) (lf 103914386186389)) (node (lf 96768768655502) (lf 3219847) (lf 96768768655502) (lf 96768768655502)) (lf 139101174472891)) (node (node (lf 86321394720907) (lf 8389369885) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362346513) (lf 16376463576) (lf 4362346513) (lf 4362346513)) (node (lf 106114751766673) (lf 102264782405656) (lf 106114751766673) (lf 106114751766673)) (lf 1441187618913386528)) (node (node (lf 936828446616682632) (lf 15168225446) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416589993) (lf 3244315) (lf 12416589993) (lf 12416589993)) (node (lf 12685090997) (lf 128655746220096) (lf 12685090997) (lf 12685090997)) (lf 14027399305)) (node (node (lf 119307280507029) (lf 68727060930667) (lf 119307280507029) (lf 119307280507029)) (node (lf 1053937981860438154) (lf 3490127) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1414163272302936090) (lf 183623811153934))) (node (node (node (lf 92919001325703) (lf 680007) (lf 92919001325703) (lf 92919001325703)) (node (lf 990878240020267148) (lf 16376414386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 62126769446959) (lf 3473789) (lf 62126769446959) (lf 62126769446959)) (lf 139100906021037)) (node (node (lf 1171471) (lf 121510263619740) (lf 1171471) (lf 1171471)) (node (lf 1482921) (lf 1711436585663037532) (lf 1482921) (lf 1482921)) (node (lf 132504104607913) (lf 105563585773596) (lf 132504104607913) (lf 132504104607913)) (lf 12953551024)) (node (node (lf 5570256915) (lf 1908937) (lf 5570256915) (lf 5570256915)) (node (lf 15637749897) (lf 3506479) (lf 15637749897) (lf 15637749897)) (lf 1515577) (lf 876619)) (node (node (lf 972878684850667656) (lf 132507057627309) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15906218155) (lf 3318163) (lf 15906218155) (lf 15906218155)) (lf 103366643761306) (lf 663569)))) (node (node (node (node (lf 1204359) (lf 114912656949392) (lf 1204359) (lf 1204359)) (node (lf 10537361547) (lf 1974385) (lf 10537361547) (lf 10537361547)) (node (lf 1433647) (lf 3539297) (lf 1433647) (lf 1433647)) (lf 68723570860061)) (node (node (lf 11476770955) (lf 119311240331416) (lf 11476770955) (lf 11476770955)) (node (lf 1237135) (lf 2007221) (lf 1237135) (lf 1237135)) (node (lf 132503030849709) (lf 1179664) (lf 132503030849709) (lf 132503030849709)) (lf 139101174472861)) (node (node (lf 96216999387271) (lf 1859683) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745435815) (lf 139104597278908) (lf 11745435815) (lf 11745435815)) (node (lf 102816485367955) (lf 1523770) (lf 102816485367955) (lf 102816485367955)) (lf 14228750536)) (node (node (lf 14161436819) (lf 1630361895557480490) (lf 14161436819) (lf 14161436819)) (node (lf 96218878664843) (lf 3375425) (lf 96218878664843) (lf 96218878664843)) (lf 106115288604825) (lf 14832738507))) (node (node (node (lf 9597689991) (lf 14832804051) (lf 9597689991) (lf 9597689991)) (node (lf 12550627475) (lf 132507057856721) (lf 12550627475) (lf 12550627475)) (node (lf 96218744414351) (lf 3457393) (lf 96218744414351) (lf 96218744414351)) (lf 106115557187765)) (node (node (lf 11476885643) (lf 1024093) (lf 11476885643) (lf 11476885643)) (node (lf 4362346525) (lf 16443416757) (lf 4362346525) (lf 4362346525)) (node (lf 106114751783057) (lf 138548129792016) (lf 106114751783057) (lf 106114751783057)) (lf 9298023808193998979228)) (node (node (lf 97316511015049) (lf 15571108006) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653543) (lf 3482023) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 2064508) (lf 12416622771) (lf 12416622771)) (lf 14564270279)) (node (node (lf 10268893331) (lf 129758144315562) (lf 10268893331) (lf 10268893331)) (node (lf 102816082649227) (lf 3522881) (lf 102816082649227) (lf 102816082649227)) (lf 864792845361676440) (lf 15906611405))) (node (node (node (lf 13355901063) (lf 16443482325) (lf 13355901063) (lf 13355901063)) (node (lf 121506572230805) (lf 132506722107568) (lf 121506572230805) (lf 121506572230805)) (node (lf 96218677297294) (lf 3375485) (lf 96218677297294) (lf 96218677297294)) (lf 103916399665309)) (node (node (lf 95118293049483) (lf 139103053717661) (lf 95118293049483) (lf 95118293049483)) (node (lf 434217) (lf 16376463544) (lf 434217) (lf 434217)) (node (lf 132504104607917) (lf 138548666662936) (lf 132504104607917) (lf 132504104607917)) (lf 1441187618644951072)) (node (node (lf 936845489248256140) (lf 1908841) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879653513) (lf 3195173) (lf 11879653513) (lf 11879653513)) (node (lf 16443187381) (lf 131954281152576) (lf 16443187381) (lf 16443187381)) (lf 15638143177)) (node (node (lf 828746454143238280) (lf 132507057873069) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1053944578930204810) (lf 3359067) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 102816351084699) (lf 183623408467982))) (node (node (node (lf 92919001391241) (lf 1777753) (lf 92919001391241) (lf 92919001391241)) (node (lf 990895282651873428) (lf 16376283314) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 62125695688721) (lf 3383707) (lf 62125695688721) (lf 62125695688721)) (lf 106115557138589)) (node (node (lf 1140973575) (lf 193520221225040) (lf 1140973575) (lf 1140973575)) (node (lf 1482925) (lf 1711436585662906428) (lf 1482925) (lf 1482925)) (node (lf 132503030800529) (lf 138548935098396) (lf 132503030800529) (lf 132503030800529)) (lf 12953518256)) (node (node (lf 12013723795) (lf 1908905) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123400) (lf 3309875) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1405154423310975000) (lf 15705145547)) (node (node (lf 972878684850651272) (lf 139104127393965) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685025453) (lf 3375457) (lf 12685025453) (lf 12685025453)) (lf 102816283967642) (lf 7583965201)))) (node (node (node (node (lf 1204363) (lf 1728595) (lf 1204363) (lf 1204363)) (node (lf 12550643867) (lf 1657386792527921232) (lf 12550643867) (lf 12550643867)) (node (lf 1360113478899417126) (lf 3359083) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 35738221977629)) (node (node (lf 10403045515) (lf 190221686292554) (lf 10403045515) (lf 10403045515)) (node (lf 10335993998) (lf 16980549813) (lf 10335993998) (lf 10335993998)) (node (lf 106114751783081) (lf 102264245534736) (lf 106114751783081) (lf 106114751783081)) (lf 139100905971869)) (node (node (lf 11745239183) (lf 1925347) (lf 11745239183) (lf 11745239183)) (node (lf 11745419399) (lf 139104060407996) (lf 11745419399) (lf 11745419399)) (node (lf 12550840499) (lf 1572928) (lf 12550840499) (lf 12550840499)) (lf 1630279)) (node (node (lf 86321931657363) (lf 130307900334251) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204361732267) (lf 3408193) (lf 129204361732267) (lf 129204361732267)) (lf 12953526441) (lf 15906480331))) (node (node (node (lf 11208302727) (lf 14832836821) (lf 11208302727) (lf 11208302727)) (node (lf 12550627467) (lf 132506990739664) (lf 12550627467) (lf 12550627467)) (node (lf 96768768688294) (lf 3506545) (lf 96768768688294) (lf 96768768688294)) (lf 106115557187757)) (node (node (lf 13624369291) (lf 761885) (lf 13624369291) (lf 13624369291)) (node (lf 2214797329) (lf 16443580601) (lf 2214797329) (lf 2214797329)) (node (lf 132504104607919) (lf 85772107743256) (lf 132504104607919) (lf 132504104607919)) (lf 1441187618913452080)) (node (node (lf 114908697059465) (lf 127558517047462) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524455) (lf 3514795) (lf 12416524455) (lf 12416524455)) (node (lf 12685058227) (lf 105565599039546) (lf 12685058227) (lf 12685058227)) (lf 14564335817)) (node (node (lf 10268893319) (lf 129207784521898) (lf 10268893319) (lf 10268893319)) (node (lf 129205167055019) (lf 3359055) (lf 129205167055019) (lf 129205167055019)) (lf 1531963) (lf 15906480269))) (node (node (node (lf 13356032135) (lf 729171) (lf 13356032135) (lf 13356032135)) (node (lf 121506572230797) (lf 16443531443) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450033) (lf 3391869) (lf 1450033) (lf 1450033)) (lf 139100906021045)) (node (node (lf 95118293082253) (lf 139103053652125) (lf 95118293082253) (lf 95118293082253)) (node (lf 160532187676712) (lf 16376332472) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030833297) (lf 1277980) (lf 132503030833297) (lf 132503030833297)) (lf 106115490054320)) (node (node (lf 936845489248239752) (lf 1974505) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15637815465) (lf 3309863) (lf 15637815465) (lf 15637815465)) (node (lf 12685058197) (lf 138551351017536) (lf 12685058197) (lf 12685058197)) (lf 14564270217)) (node (node (lf 972861642219094152) (lf 139104127639725) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11879686315) (lf 3391835) (lf 11879686315) (lf 11879686315)) (lf 103366643826858) (lf 1712209))) (node (node (node (lf 110511187435657) (lf 729113) (lf 110511187435657) (lf 110511187435657)) (node (lf 990895282651873420) (lf 2007157) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 62126769446929) (lf 83572547584016) (lf 62126769446929) (lf 62126769446929)) (lf 139101174472885)) (node (node (lf 3154255887) (lf 193520221224992) (lf 3154255887) (lf 3154255887)) (node (lf 12081004712) (lf 1711436585126035516) (lf 12081004712) (lf 12081004712)) (node (lf 8855234388183685070992) (lf 1425454) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679561)) (node (node (lf 14161207443) (lf 16175145161) (lf 14161207443) (lf 14161207443)) (node (lf 1400875) (lf 3211577) (lf 1400875) (lf 1400875)) (lf 106115288703129) (lf 13691871370)) (node (node (lf 3959660571) (lf 1080994218401956012) (lf 3959660571) (lf 3959660571)) (node (lf 15906250925) (lf 3408225) (lf 15906250925) (lf 15906250925)) (lf 1548349) (lf 132505178579089)))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (w 0xd0608e811f0681 0xd04191811b0651 0xd060e781c48647 0xbb21adc31d05c9) (w 0x91c12542d185a2 0xd7618e82d885db 0xb62170c31d05c1 0xd7418442d986b6)) (q (w 0x444015826c86bf 0xd86073812504ea 0xb0a1b1c14d0295 0x2fa1b2c0f901f6) (w 0xc6417f436782be 0xc0c1804369862e 0x9041b6c2eb06d7 0xbce18182f286df))) (q (q (w 0x67c05f437185b6 0x6e407e813b06e7 0xc641734375837a 0xc7417a42e7862e) (w 0xb8a1bcc2fd06ef 0xc52167c2f9059e 0x21400442e386ee 0x5941b342f98106)) (q (w 0xdee09081ba86cf 0x2fa18bc319062d 0xc4c16a437d81a2 0x2fa05bc0b705be) (w 0x48405f42d5824e 0xc4e15082b685bf 0xdf216fc12705bd 0xdf615b82b9054a)))) (q (q (q (w 0xdfe0bc802d02ed 0x9b21b6c36d0365 0x2dc0ae40ef81de 0x576123826a816f) (w 0xbf4177c31d05dd 0xbde18c82f68703 0x6ea18cc2a10565 0x60419e4383826a)) (q (w 0x75414a41818306 0xb341864385839e 0xc1e18e8306870f 0x96012802900a1) (w 0xa4418ec1eb0501 0x2fa1c4c0d9052a 0x84c035438b81ee 0x75e0eb802080d7))) (q (q (w 0x84e08482d90365 0x3d216cc3170615 0x3de08a811301ee 0xae014802b04dd) (w 0xb3618682cd05d1 0x442174c04b0011 0x442185c0fb01fe 0x442186c0f901fa)) (q (w 0xb408a438d819a 0x53c0a5402d81ee 0x1bc03680088297 0xd7e1af8108871f) (w 0x46c1a181190655 0x9cc15f4105820a 0xe4613982888687 0x5021c9c1850675))))) (q (q (q (q (w 0x40413f4141817a 0x6ea1cac2c1058a 0x7221cbc1bd02a6 0xdb411f4399839a) (w 0xe6e0fe824286db 0xa62181c303061d 0x36415b4215842a 0x404160430f8566)) (q (w 0xe7e08080be873b 0x2fa1d0c2570529 0x31c062800901ca 0xe361c681148747) (w 0x29a180c3030601 0xe040f840418082 0x4e40de43038486 0xe960d281b88703))) (q (q (w 0xafa1d3c1910371 0x7e414442e785ce 0x93406782b88753 0x5c0e443ab84ba) (w 0xebe12583ad849a 0xb021d8c2570565 0xd6c17a42c18542 0x21c0c8817885eb)) (q (w 0x17602e800886b7 0x21d9c257051d 0xb2400042cb8596 0xbec16540018622) (w 0x85610682148593 0x1fc15f82e30451 0xec215fc1850462 0x6840dd42cb8546)))) (q (q (q (w 0xb9e17381b285c7 0x82202fc05f0411 0x97405f42fb80ca 0x24600280908623) (w 0xa54138811705cd 0x2fa173c257051e 0x2fa1dac16102ce 0x3f409f43b7833a)) (q (w 0xa1a09fc1bd0372 0x54c05f43b984e6 0xaa615483948777 0x8d611a82370389) (w 0x9a21dec2730575 0x4e405f4269848e 0xda411f419f833e 0x22c0bd43bf857a))) (q (q (w 0x5c064408b81e2 0x65c0cd80be802f 0x56c14f82b48193 0xb4418b81b1057a) (w 0x7dc120830505fe 0x92a078c25705ce 0xeac00bc24d002e 0xf0612f81c485cf)) (q (w 0xf0e12581cd075d 0xf1611182210389 0xd021e3c1690379 0x2fa1a0c20f03d2) (w 0x5a415c43c982d6 0xb9e12b82e68797 0x92a1e6c1830365 0x60c07843cf84aa)))))) (q (q (q (q (q (w 0xede0d083b687a3 0xa721dcc1f90771 0x1421e9c2a5028e 0x9e416143d5806e) (w 0xa6417d829a87af 0xaa615481c485f7 0xa221ecc06f0011 0x4cc0cf42898602)) (q (w 0xdca0cfc1bd0372 0x34c14a43738346 0xf760a4817c87b7 0x90a173c24705cd) (w 0xa1e14383018602 0xf7e12e816b0571 0xed2167c2cf02e5 0x59c15c43e184f2))) (q (q (w 0xf9607f82c287c7 0xe6a1f3c18d017d 0x2fa144c1fd0512 0xa2a1cdc1390266) (w 0x8cc1b643e984aa 0x91c13742338316 0xb36166839087d7 0xf3a1f6c14f02f9)) (q (w 0x82c14c43cf848a 0xe3405f43ef8422 0x116022811287e3 0x4421f9c24707dd) (w 0xc2c14843f5824a 0xfde10582088617 0x2fa1fcc14f0589 0x78c0ef43fb818a)))) (q (q (q (w 0x17e105805e83c7 0xff611f8379044d 0x9bc13581e703bd 0x10060b281bc87ff) (w 0x57c0dc44038272 0xb8a202c19d02bf 0x5240bc42e38266 0x6760ce81b8880f)) (q (w 0xf9a204c0c5021d 0x1840bb43e7831e 0x3841af406182f6 0xb341e6435f8722) (w 0x914132411f823e 0xf360ea8250859b 0x8ea166c3070599 0x3841a4423b83da))) (q (q (w 0x4400982528817 0x82e10581c484a7 0xa3a163c27d058d 0xa8417d425f84be) (w 0x66c161428f87de 0xd8c0a680bf04ee 0x19414782b7061e 0x9de150829b0532)) (q (w 0x79e13581e704dd 0xbea143c1f9050d 0x34c15a428f87de 0x103613a826a87df) (w 0x9bc0bd802f03bd 0x3ac0f3826b0202 0xd8c187814d017e 0xa3c14d8065056e))))) (q (q (q (q (w 0x46c1a5402f8532 0x9c030800881d7 0x5ec088810f0022 0x2fa013c0e30023) (w 0x124174406181c6 0x44c07282e883bf 0x5e2137c125021e 0x932174c17d01f2)) (q (w 0x834104440f848e 0x1046162829d041b 0x104e071830d02f5 0xcf6116822f0679) (w 0x7c220ac2ef03e5 0x76c0f941f183b6 0x106609180be882f 0xb0a20dc0d30715))) (q (q (w 0xfc192441d8542 0x1ec0358074883f 0x9fa00dc06f0036 0x1b4053406b83da) (w 0x59c0de427f811a 0x101c031829c8843 0xb0c03582c48847 0x30e061804480d7)) (q (w 0x7ac0e8828d0405 0xa36073840c8407 0x902206c1c30409 0xa407a442583f2) (w 0x7c03b40f58226 0x10a612b8290884f 0x712215c1db0451 0x2d40a1442d8402)))) (q (q (q (w 0xb2416b82dd0182 0x5c40b9800b00b2 0xd7417081070212 0x2e07081af05ca) (w 0xb84084802302e5 0x6bc00582e506ba 0x734176400b81c2 0x974126405983aa)) (q (w 0x3060668016816b 0xd62083c24704ed 0x5140bc414383b6 0x5ec076805c828b) (w 0x5a41d3405d82f2 0x5ce15681c482e3 0xf140b1806900f9 0x6be0e1822480fb))) (q (q (w 0x2b411941c3837e 0x6e05d801a8467 0x6a13bc1490845 0x91c1d6401b800a) (w 0xc04842ad85da 0xafe0ed82be8123 0xbea0d7c1af0409 0x79c1414205842a)) (q (w 0x99c14841e784d6 0x9cc0778348842b 0xb641c840ef84e2 0x73c15c42838686) (w 0x3fc13541d183a2 0xbcc0fa41e783ce 0x9ae1ce82c483eb 0x1082164c2a10569))))))) (q (q (q (q (q (q (w 0xf841ba42d78276 0xb761da837485b3 0xdd414882af07ad 0xb6416e81a3026a) (w 0xb662058344855f 0xb7605580a9063d 0x7ca170c4170691 0xf8a172c10906e2)) (q (w 0xe411c42ed84ba 0x8218fc09d0132 0xd52010c1d3009e 0xf22027c1050646) (w 0x4cc0dd410582c6 0x74e16782288267 0x40e08180ff00a9 0x8a60918129017d))) (q (q (w 0x2d2167c2570569 0x29a05ac247018a 0x1022041c06d0106 0xb2c0e2432381ea) (w 0xe840ff8201078a 0xd661b781b48403 0xf021aec2a10589 0x9ee149829504f6)) (q (w 0x7fe13d81ff0859 0x6b213dc233066d 0x5f60bc817d01f2 0x6b608080fb02f5) (w 0x10a21b7c22d0579 0x30a1b8c10101fa 0x4dc0ff40c38252 0xdd612b834a83ff)))) (q (q (q (w 0xcae0fd81f90655 0x8fa1c8c25d04a1 0x754112439d845a 0x75615b82b5041e) (w 0x48e07181230221 0xaae1558163056d 0x8ee1ae823b0839 0x3ce0bb837f01e5)) (q (w 0xdfe130813d0521 0x5ac1d3c25d0591 0xf060a383ad817e 0xcb21d4c11b0751) (w 0x13c1ac43c9845a 0x2da027c33f0656 0x42c0c381890196 0xb6c17581b3036a))) (q (q (w 0x32e12b82b8816f 0x42e18982210475 0x95c15c82230559 0xde01b809e830f) (w 0xf1400f8173056d 0x58c04c803900fa 0x6a401b403980d2 0x1f60348074806f)) (q (w 0x5ce0d48237058d 0x27603481a70139 0x29a0c4c03300a1 0x9fc043808b07b2) (w 0x416980808117 0x26403983de8003 0x602d80008103 0x3a40198081017d))))) (q (q (q (q (w 0x5ec0538039071e 0xbd41134039810e 0x8cc0c582170366 0x76c01c8337015a) (w 0xd2a02dc34d045a 0xbac173836b084a 0x8cc0c5821d0366 0xd240458337015a)) (q (w 0xfc116832500b6 0xcfc1a2803b069a 0x37c0fd82e480b7 0x21c01c817b064a) (w 0x2dc10c81f48073 0xe419b80ad0466 0x62c109403980e2 0xfac19b80df015a))) (q (q (w 0x7640ed83490116 0x7ec17040398072 0x94c0218247064a 0xb6c17984070012) (w 0x5ec06f80290212 0x16c19f80390146 0xaca014c345069a 0x9f408183c50406)) (q (w 0xa8420e84110782 0x2cc190403984fe 0xe40278043815a 0x6b4043810b02b6) (w 0x9fc20883c107ae 0xd74115841d0542 0x5e40d683c08073 0xe620e80390146)))) (q (q (q (w 0xb0c16282670409 0xa401c8344809f 0xe618483a88053 0x16e0b182a5056d) (w 0x3ac038c2010649 0x20619f8119022e 0xa0c1a440298052 0x3e41a5815d03f2)) (q (w 0xd22045c17f0202 0x7e41118283055a 0xd2c05f825d07be 0xadc10e827a8147) (w 0x28c0ca816302b2 0x22e0bf822d0116 0xa040f581ef00ad 0xdfc00e813d030e))) (q (q (w 0xc940ca80bf02d6 0x2b40598371066e 0x15e1a6817f01e2 0x8b402b80eb0115) (w 0xd14014833f069a 0x65c0cd83ac80af 0xa60148057068a 0xa6414d806506c5)) (q (w 0x4141b883d680af 0xa141ba82a10592 0xbec166830880cb 0xc4c12a82210516) (w 0xe2045c2a10592 0x99420e830704e2 0x15c005824502fe 0x3840ed808b02b6)))))) (q (q (q (q (q (w 0xa8408381f90692 0x2e032834b02de 0x58c01cc2a5059d 0x4dc09e80bf00af) (w 0xf44059832500e2 0xe1c1f4801680cb 0xaf4051831b0172 0x91c017829f054a)) (q (w 0xd2c0fc82830692 0xd340c1822d00ca 0x204014833f0016 0x63c05f400b868e) (w 0x6e412e83728053 0x19600581690592 0x4ec09a8039017d 0xe60058169078e))) (q (q (w 0x5403a8093014d 0x88c12881c90026 0xf7c12e80d5019a 0x6e41e380fd017e) (w 0x56005840502d2 0x18c03a804d014d 0xa74110820900be 0x53c0ab813f056e)) (q (w 0x540d580bb054a 0x5a40dc83c701fa 0x5603280390016 0xa201cc18d02bd) (w 0xa601c81bb0802 0xf2c026c39904a1 0x2fc00d80d7019a 0x5a40b881b9031e)))) (q (q (q (w 0x5400580290072 0x2f4153806a8017 0xa60c78132802b 0xb7419780af0641) (w 0x1960d1813280c7 0x1c61f580fb04d1 0x1082040c21f0669 0x8b419a408b8272)) (q (w 0x1052049c3c9015e 0x1aa051c2fd03f6 0x101405f40b787ca 0x37e0d0838281ab) (w 0x7ca010c00d0041 0x70420640e183f6 0xc9c057833281d3 0x3c60d0837a81d7))) (q (q (w 0x6f207ac0f5021d 0xde421540f9824e 0x3ee03f822f084a 0xa2a081c1f903e1) (w 0x75c03a41098602 0x5441fc410b80f2 0xcec0558328821f 0x34c03040438086)) (q (w 0xcfa08cc113022a 0x62c1a141338222 0xc9408f8344826b 0x4e621080be823f) (w 0xafa09dc1e503b9 0xcec1a9835704e6 0x6140e9413d86aa 0xd1a03fc1db00fe))))) (q (q (q (q (w 0x546198813f8162 0x8e20aec1610339 0x9020afc1bf0382 0x7ec01f80a38146) (w 0x5c615283b082c3 0x98c1dc81c7079d 0xbbc183838703e2 0x9cc0fc83150636)) (q (w 0x10820c2c1db0686 0x59407c4187824e 0x3c40b2c0bf01f3 0xe6c210419b880a) (w 0x76c0b0419d817e 0x1860a3806082c3 0x10ac011803d0001 0xbbc1bb81f3044e))) (q (q (w 0x76c0fd824105fa 0x5ec03081788003 0xf606380448047 0x4ca022c0c50721) (w 0x2fa01fc03b007e 0x3fc1d0406182e2 0xe1403b41338766 0x25e04b805282e3)) (q (w 0x26a0d3c04907e9 0xfc204dc033010a 0x28a0d4c0ed0826 0x74411240a383f6) (w 0x4ac069800b0572 0xa520d5c2610522 0xb120d6c26107de 0x494185415382a6)))) (q (q (q (w 0xae413083da8367 0x6f60928026836b 0x6fe1d781cb0495 0x53e0ac814f0539) (w 0x420e0c2590529 0x46071818f0242 0x6f20e4c0130391 0xf1418941bd86e2)) (q (w 0x75e07f841c83a7 0x7220eec1f90485 0x704089824f0396 0x6e20e0c259018a) (w 0xcc20e4c1bb0836 0x10220e5c3370152 0x8840b641e58256 0x7fc15182cb059e))) (q (q (w 0x8920f7c0b9017a 0xb3c0658211070a 0x38c1da81b683e7 0x69a071c11107ce) (w 0x8c403f41a781ca 0x75e07e81d680ff 0x702047c08f0351 0x12404741a98256)) (q (w 0x6161168184811f 0x10a41d081ef0639 0xb140f6841c8383 0x97412d80c9038a) (w 0x32416241ed8542 0x48418681ba83df 0x904116808083eb 0x6a405f40818486)))))))) (q (q (q (q (q (q (q (w 0x78c13641fb851a 0x39c1b081250526 0x79c08841e384ea 0xdbc1a6402b8056) (w 0xd24081834a83cf 0xae01583fe8207 0x7fe1ae839f0581 0x63e0c781c902ed)) (q (w 0xb02100c1f70265 0xc8a080c35d0202 0x80e09380b907f6 0x36007800d0225) (w 0x60419c818b06a1 0xbe152802e801f 0xa9c087820b0539 0x13c0bb410f817e))) (q (q (w 0x13e0cb8147002a 0x54a0bbc2a1061d 0x51c0e4415382aa 0xe820bcc17902f6) (w 0xeea0bdc42903d6 0x4041ae831302ee 0xa840e981d48303 0xfcc02c81c48317)) (q (w 0x42608d810880b3 0xfb208dc0bb0281 0x17602e808f01da 0x29a076c2610369) (w 0x12e025806f0122 0x24605c80d101e9 0x6a40f282590429 0x4cc12b81be81a3)))) (q (q (q (w 0x34609580d08283 0xa2206ac0f101a9 0x85c113412b84e6 0xcfa0cbc2f105ee) (w 0x5861a4832502c2 0x6a60c981d70375 0x64c150810700d5 0x932035c2af0352)) (q (w 0x55416240c18182 0x6a61cd841e8327 0xaa030c13300c1 0x9741e1402b81ce) (w 0xa84102818103fe 0x62c005816c81cf 0xb0c07f827d004e 0x1ac05f80c903de))) (q (q (w 0x1ae0058330804f 0xcdc043819102f1 0x2c0a8806b0152 0x30c09180be80d7) (w 0x2c405780090652 0x326198808f03be 0x77c16f81f50271 0x4416a40c98192)) (q (w 0x106402140ff878e 0x5d40438111071a 0x22091c06f014e 0x3fc0ef8123011e) (w 0x51c03581490192 0x1e406d804c80d7 0x414086806700ea 0x1b4174817d017e))))) (q (q (q (q (w 0x1404683dd04fe 0xe2c043801a809b 0x44c08a8119014e 0x77c00480c700de) (w 0x6e035808f009a 0x9dc02381950085 0xf4c02d83f704fe 0x59200dc01b054a)) (q (w 0x1ac00d8039031e 0x4b421080e28037 0x5441ad8063008e 0x54200dc06b0036) (w 0x6340ce404d8016 0xd6c031802901e6 0x1ac00d804d0016 0xbfc18b81e68037))) (q (q (w 0x5fc15a823d053e 0x6e406b80930656 0x59c210808b043a 0xd7a014c2d705da) (w 0xd241a6834b0352 0x3ac19581bb022e 0x2fc17180df0342 0xcfc005815d0052)) (q (w 0x1fc1a2404d8036 0xd241a682d9066e 0x54400d833f009a 0xa405f404d8016) (w 0x5440e5815d01e2 0xcf41414029809a 0xc940bf83b703fa 0x4bc09681b90696)))) (q (q (q (w 0x3e41a4834d022e 0x702031c3c702d2 0x60c0c2834b0262 0xd241a68345064a) (w 0x18c1a380b30036 0xd3a014c04d0052 0x91c017404d827a 0x18e05c8388805f)) (q (w 0x1ae0a180e10659 0xc0a03cc28706e9 0x4405f407f83f2 0x22c1db81ba8023) (w 0x44a046c0b1068e 0x23e0628129008e 0x6940dd815d0735 0x2a41a38325066e))) (q (q (w 0x24e19880b1015e 0x3260328367033d 0x24c06480ab0649 0xe9206fc0ad068e) (w 0x24c059834702d2 0xe3a070c0df066e 0x25c02980a70066 0x144155822880a7)) (q (w 0x11c053838f0066 0x254050842680a3 0x11c029834100a2 0xc9411a801f0016) (w 0x24c06f833701c2 0xdc04e80be803f 0xde00c801d05f2 0x29c1148189071d)))))) (q (q (q (q (q (w 0x2fa028c047013a 0x1f2029c22907aa 0x284061805302a6 0x2c023805105f2) (w 0xd1a01bc01f006e 0xdc19b80ad0192 0xe6a028c1cb006f 0x6941d281bb0326)) (q (w 0xdc198801f027e 0x384192401f80a2 0x7d405f401f803e 0x100c0968047072e) (w 0xcc419280378016 0x14619b80a90156 0xcdc02880ad068d 0x3f40f4805480a3))) (q (q (w 0x56415180bf038a 0x142029c14b053a 0x14c04c40558336 0xcc02e815f041a) (w 0xbe400480410136 0xc940238083003e 0x2c02a83470166 0xa7200fc05100d2)) (q (w 0x1dc158814d07ee 0x7c00c806f00ea 0xc94023808300d2 0x2c02a83470166) (w 0xe8c088401980a2 0x20c00c82290226 0xd1c0598325008e 0x66028800b00aa)))) (q (q (q (w 0xe3409480250011 0x20c00c801d0186 0xd1c0598325008e 0x66028800b00aa) (w 0x2bc192839b0119 0xcc4058834700a2 0x5741a3401d8032 0x6419880510162)) (q (w 0x96c18c4019803a 0x7e0e683cc803b 0x9618282d10361 0x75415a826b0621) (w 0x3e401c80108067 0x78c06880be8023 0x2fc063826e8073 0x4dc0f94005800a))) (q (q (w 0x3c1c9835680a3 0x14c007834e80a7 0x8ac0c0834c801f 0x7dc0304053845a) (w 0x1760ca814480ab 0x1ea030c25d081d 0xae408980db014a 0x1a60b580b906fa)) (q (w 0x242037c0b50015 0xb2411080d703da 0xe6203ac16b02ee 0x31402280dd001a) (w 0x2c0b5806904ba 0x8cc0008324801b 0xd341a38349045a 0xc00980f702de))))) (q (q (q (q (w 0xae410e80450732 0x334093812901ae 0x1bc03a800d022e 0x6005816b0032) (w 0xe21080cd00c1 0x22c00c833d02c1 0xa5c060400d8006 0x6dc07980d7056a)) (q (w 0x59c05c800d0322 0x80a006c1870006 0x47409540138176 0xbb4192834b043a) (w 0x4c19f834d0692 0x64006838105ae 0xe52006c00302ce 0x5dc15081c303aa))) (q (q (w 0x59c16b8003001a 0x941a340038002 0x5fc0d681f70486 0x894107835d0552) (w 0x8740018019003e 0x56c15081770386 0x16400083a7019e 0xe00081770386)) (q (w 0x3600081c300b1 0x18c12881c70205 0x36400182ef001a 0xd32006c0d3019e) (w 0x3417e8013873a 0x3600c8003043a 0x8941a581cf04bd 0xd2414f82a3077a)))) (q (q (q (w 0x97402c82b50502 0x8b41ce82ff062e 0x70c10e80b9069a 0xc0008019001a) (w 0x7e10f8330801b 0xe74012c3690575 0x91c1d54045845a 0x186001834c80b3)) (q (w 0xd2c13980590691 0xc3c14f821f008a 0x9c401240458662 0x3b40fb81ab0102) (w 0xa8c14f822d008a 0x4001800d061e 0x65a000c0610032 0x8741a481db00a6))) (q (q (w 0x40c02a81f08007 0xc10e83490432 0xac05f40038002 0x41c123802f03f6) (w 0xe001800d8002 0xe001800b003d 0xc34018813b013d 0x39401a8049010a)) (q (w 0xa9c02740258016 0xd3408f834a8057 0x712018c3470692 0xd6036806702e2) (w 0x1160aa814d0539 0x6ba00bc247002d 0x4cc02880cb03a2 0x81c11583fc8093))))))) (q (q (q (q (q (w 0x43a027c04502a6 0xc4c0ea825b0386 0x2f400f804f0592 0xb3c081404f854a) (w 0xbbc103821b008a 0x4c11682fd07fa 0xd240ed804f069a 0x11601782a5003e)) (q (w 0xa84019404f8002 0x5c12a81088067 0x5e00f800d067e 0x76c028c21b07f9) (w 0x8b400b83490206 0xbf41778033069a 0x1241a581dd03f2 0x2fc00f834702da))) (q (q (w 0x5e00c8001009e 0x2dc0ed803f0145 0x68c1a483250456 0x41c032810106ca) (w 0x1fa019c2af0542 0x5040ec834b00a2 0xfe00f824700e2 0x86c081820103e1)) (q (w 0xfc1a481db07fa 0x4c11682fd05de 0x11405f8033069a 0x6400b8001003e) (w 0x5e044805c8027 0x7200fc0570025 0x4040b98235078a 0x354009401d8026)))) (q (q (q (w 0xf401280088067 0x11c11480bf0106 0x96009800b011e 0xcf4007836d0099) (w 0x53c00a831f0052 0x1c020820900e6 0x46c02380f7005a 0xa3c12480f5022e)) (q (w 0x7c0018221056a 0x16c1528163005e 0x56009800b017a 0xefc17e82ef00d5) (w 0x10c19e800f047e 0x3a41d88035053e 0xec0238279078a 0xc004802102f6))) (q (q (w 0x4cc09281b30522 0x95c01c81a7000a 0x5405f80130016 0x3ec1a540058002) (w 0xd2400c8345066e 0x2fc0738247003a 0x260028001002a 0xd241a681850695)) (q (w 0x4c005800d001e 0xc2007c009000a 0xa400780250656 0x2c00680150012) (w 0x42a002c0050026 0x16c0a7815700be 0x12c0dc8121017e 0xdc0b48033078e))))) (q (q (q (w 0x4c0058001000a 0x41508026800b 0x78407780788013 0x1c1a58255069a) (w 0xac1fb82b50036 0x16c1528163003e 0x2c002800d07a6 0xc5c09a40078026)) (q (w 0xd3417f83370696 0x6c11f83470692 0x2fc00481bd067a 0x4001800d000e) (w 0xe00980050016 0xf4c00b83f700b5 0x21c01140078026 0xc00380bf0332))) (w 0x14009800b0002 0x4c00580050022 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h27 h55 h59 h61 h79 h80 h91 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4038 u27 27) u91 91) u103 103)
  have u43 := (R (R (R Z4039 u27 27) u91 91) u107 107)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u60 := (R u63 (R u59 (R u43 Z3024 43) 59) 63)
  have u57 := (R u63 (R u59 (R u43 Z3030 43) 59) 63)
  have u51 := (R u63 (R u59 (R u43 Z3035 43) 59) 63)
  have u115 := (R (R (R Z4044 u27 27) u51 51) u91 91)
  have u121 := (R (R (R Z4047 u27 27) u57 57) u91 91)
  have u124 := (R (R (R Z4048 u27 27) u60 60) u91 91)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2056,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z639 u15 15),(R Z2804 u114 114),(R Z639 u15 15),(R Z639 u15 15)⟩,⟨(R u82 Z1120 82),Z3762,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1503⟩,⟨⟨(R Z190 u66 66),(R u124 Z2265 124),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u124 (R u121 Z2992 121) 124),(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1210,Z3896,Z1210,Z1210⟩,Z1540⟩,⟨⟨(R u79 Z328 79),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),(R (R Z3224 u125 125) u128 128),(R (R (R Z941 u17 17) u27 27) u51 51),(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨Z1234,Z4019,Z1234,Z1234⟩,(R u98 Z1736 98)⟩,⟨⟨(R u65 Z449 65),(R u124 Z2691 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1038,Z3589,Z1038,Z1038⟩,(R u124 Z1433 124),(R (R (R Z1904 u97 97) u103 103) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z650,(R (R Z2883 u55 55) u64 64),Z650,Z650⟩,⟨(R (R Z1153 u31 31) u55 55),Z3826,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1514⟩,⟨⟨(R u65 Z232 65),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u48 Z790 48),(R u124 Z3003 124),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1214,Z3903,Z1214,Z1214⟩,Z1546⟩,⟨⟨(R u79 Z340 79),(R u115 Z2624 115),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z964 u81 81) u91 91),Z3321,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z4045 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,⟨⟨Z497,(R (R Z2747 u119 119) u125 125),Z497,Z497⟩,⟨Z1057,Z3617,Z1057,Z1057⟩,(R u124 Z1439 124),(R u98 Z1942 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2157 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z669 u109 109),(R (R Z2907 u119 119) u128 128),(R Z669 u109 109),(R Z669 u109 109)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3854,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1529⟩,⟨⟨Z244,(R u45 Z2339 45),Z244,Z244⟩,⟨(R u48 Z796 48),(R u124 Z3113 124),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1218,(R (R Z3923 u27 27) u91 91),Z1218,Z1218⟩,(R (R Z1629 u31 31) u64 64)⟩,⟨⟨(R Z400 u80 80),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u82 Z1000 82),Z3339,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z4064,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u98 Z1837 98)⟩,⟨⟨Z565,Z2753,Z565,Z565⟩,⟨Z1069,Z3682,Z1069,Z1069⟩,(R (R Z1469 u31 31) u61 61),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨⟨Z172,(R u59 (R u43 Z2178 43) 59),Z172,Z172⟩,⟨(R Z718 u80 80),(R (R (R u121 Z2959 121) u123 123) u125 125),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1190,Z3875,Z1190,Z1190⟩,Z1534⟩,⟨⟨Z288,(R (R Z2376 u109 109) u112 112),Z288,Z288⟩,⟨(R u82 Z906 82),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1225,Z3945,Z1225,Z1225⟩,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨⟨(R u1 Z423 1),(R u115 Z2680 115),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z1011 82),Z3536,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z4161,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z1852⟩,⟨⟨(R Z614 u80 80),Z2794,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1107 82),Z3739,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R Z1496 u95 95) u125 125),(R u48 (R u39 Z2019 39) 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2058 u103 103) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z645 79),(R Z2805 u114 114),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u82 Z1121 82),Z3763,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z1504⟩,⟨⟨(R u1 Z205 1),(R u124 Z2269 124),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u124 (R u121 Z2994 121) 124),(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1211,Z3900,Z1211,Z1211⟩,Z1541⟩,⟨⟨(R u79 Z331 79),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z949,(R (R Z3225 u125 125) u128 128),Z949,Z949⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),Z4030,(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,(R u98 Z1739 98)⟩,⟨⟨(R u65 Z450 65),(R (R Z2721 u55 55) u61 61),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1051,Z3595,Z1051,Z1051⟩,(R u124 Z1436 124),(R u98 Z1932 98)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z2145 98),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z652,(R (R Z2884 u55 55) u64 64),Z652,Z652⟩,⟨(R (R Z1154 u31 31) u55 55),Z3827,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,Z1516⟩,⟨⟨(R u65 Z233 65),Z2329,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u48 Z792 48),(R u124 Z3004 124),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1215,Z3914,Z1215,Z1215⟩,Z1551⟩,⟨⟨(R u79 Z343 79),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z972 18),Z3325,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z4046 u27 27) u91 91),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,(R u98 Z1826 98)⟩,⟨⟨(R Z510 u66 66),(R (R Z2748 u119 119) u125 125),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1058,Z3618,Z1058,Z1058⟩,(R u124 Z1440 124),(R u98 Z1943 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2158 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z703,(R (R Z2909 u119 119) u128 128),Z703,Z703⟩,⟨(R (R Z1180 u95 95) u119 119),Z3868,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1530⟩,⟨⟨Z275,(R u48 Z2345 48),Z275,Z275⟩,⟨(R u48 Z797 48),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1222,Z3924,Z1222,Z1222⟩,(R (R Z1630 u31 31) u64 64)⟩,⟨⟨(R Z401 u80 80),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u82 Z1007 82),Z3445,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z4074,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u98 Z1838 98)⟩,⟨⟨Z595,Z2755,Z595,Z595⟩,⟨(R Z1072 u81 81),Z3686,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R (R Z1471 u31 31) u61 61),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩⟩,⟨⟨⟨Z175,(R u59 (R u43 Z2184 43) 59),Z175,Z175⟩,⟨(R Z719 u80 80),(R (R (R u121 Z2960 121) u123 123) u125 125),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1191,Z3877,Z1191,Z1191⟩,Z1535⟩,⟨⟨Z300,(R (R Z2377 u109 109) u112 112),Z300,Z300⟩,⟨(R u82 Z907 82),(R (R Z3198 u61 61) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1226,Z3946,Z1226,Z1226⟩,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨⟨(R u1 Z424 1),(R u124 (R u115 Z2681 115) 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z1012 82),Z3542,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z1394,(R u45 (R u39 Z1866 39) 45)⟩,⟨⟨(R Z616 u80 80),Z2795,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u82 Z1109 82),Z3756,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R Z1497 u95 95) u125 125),(R u48 (R u39 Z2020 39) 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2059 u103 103) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z646 79),Z2859,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1129,Z3764,Z1129,Z1129⟩,Z1510⟩,⟨⟨(R u65 Z226 65),(R (R Z2271 u107 107) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u124 (R u121 Z2995 121) 124),(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1212,(R (R Z3901 u27 27) u91 91),Z1212,Z1212⟩,Z1542⟩,⟨⟨Z332,Z2488,Z332,Z332⟩,⟨(R u115 Z950 115),(R (R Z3226 u125 125) u128 128),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1267,(R (R Z4034 u27 27) u91 91),Z1267,Z1267⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨⟨(R u65 Z452 65),(R (R Z2726 u55 55) u61 61),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1052,Z3614,Z1052,Z1052⟩,Z1437,(R u98 Z1936 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z2148 98),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z656 79),Z2897,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1167,Z3829,Z1167,Z1167⟩,Z1527⟩,⟨⟨(R u65 Z237 65),(R u48 (R u45 Z2332 45) 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u48 Z793 48),(R u124 Z3007 124),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1216,Z3917,Z1216,Z1216⟩,Z1552⟩,⟨⟨Z385,(R (R (R u115 Z2642 115) u119 119) u123 123),Z385,Z385⟩,⟨(R u82 Z997 82),Z3335,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R (R Z4049 u27 27) u91 91),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u98 Z1827 98)⟩,⟨⟨(R u79 Z539 79),(R (R Z2750 u119 119) u125 125),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1063,Z3619,Z1063,Z1063⟩,(R Z1441 u91 91),(R u98 Z1948 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2160 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z704,(R (R Z2910 u119 119) u128 128),Z704,Z704⟩,⟨(R (R Z1181 u95 95) u119 119),Z3873,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1532⟩,⟨⟨Z281,Z2374,Z281,Z281⟩,⟨(R u18 Z891 18),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1223,Z3939,Z1223,Z1223⟩,(R (R Z1631 u31 31) u64 64)⟩,⟨⟨(R Z403 u80 80),Z2647,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z1008 82),Z3489,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z4075,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u98 Z1839 98)⟩,⟨⟨(R Z612 u80 80),Z2783,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1074 u81 81),Z3733,(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z1490,(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩,⟨⟨⟨Z184,Z2223,Z184,Z184⟩,⟨(R Z720 u80 80),(R (R (R u121 Z2961 121) u123 123) u125 125),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1192,Z3881,Z1192,Z1192⟩,Z1538⟩,⟨⟨(R u39 Z307 39),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u82 Z910 82),(R (R Z3200 u61 61) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1227,Z3960,Z1227,Z1227⟩,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨⟨(R u65 Z446 65),(R u124 (R u115 Z2682 115) 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1021,Z3560,Z1021,Z1021⟩,(R (R Z1418 u27 27) u60 60),(R (R (R Z1899 u97 97) u103 103) u109 109)⟩,⟨⟨(R Z617 u80 80),Z2799,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u82 Z1113 82),Z3758,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R Z1499 u95 95) u125 125),(R u48 Z2031 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z647 79),(R (R Z2880 u55 55) u64 64),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3801,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,Z1512⟩,⟨⟨(R u65 Z231 65),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u121 Z2998 121),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1213,Z3902,Z1213,Z1213⟩,Z1545⟩,⟨⟨(R u79 Z334 79),(R u121 (R u115 Z2525 115) 121),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u115 Z962 115),(R (R Z3227 u125 125) u128 128),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u121 Z1268 121),(R (R Z4035 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z1746⟩,⟨⟨Z486,Z2733,Z486,Z486⟩,⟨Z1053,Z3615,Z1053,Z1053⟩,(R u124 Z1438 124),(R u98 Z1937 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z2154 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z658 79),(R (R Z2906 u119 119) u128 128),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3831,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1528⟩,⟨⟨(R u65 Z238 65),(R u48 (R u45 Z2333 45) 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u48 Z795 48),(R u124 Z3112 124),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1217,Z3918,Z1217,Z1217⟩,(R (R Z1628 u31 31) u64 64)⟩,⟨⟨Z386,(R (R u115 Z2643 115) u119 119),Z386,Z386⟩,⟨(R u82 Z998 82),Z3337,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z4050,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1836 98)⟩,⟨⟨(R u79 Z543 79),(R (R Z2752 u119 119) u125 125),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1064,Z3680,Z1064,Z1064⟩,Z1447,(R u98 Z1950 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u59 (R u43 Z2173 43) 59),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z706,(R u121 Z2947 121),Z706,Z706⟩,⟨Z1182,Z3874,Z1182,Z1182⟩,Z1533⟩,⟨⟨Z287,Z2375,Z287,Z287⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R (R Z3944 u27 27) u91 91),Z1224,Z1224⟩,(R (R Z1654 u95 95) u128 128)⟩,⟨⟨(R Z405 u80 80),(R u124 (R u115 Z2678 115) 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u82 Z1009 82),Z3505,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z4078,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R u98 Z1840 98)⟩,⟨⟨(R Z613 u80 80),Z2788,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u82 Z1103 82),Z3735,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R Z1495 u95 95) u125 125),Z2011⟩⟩,⟨⟨⟨Z185,(R u48 (R u43 Z2230 43) 48),Z185,Z185⟩,⟨(R Z721 u80 80),Z2965,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1202,Z3895,Z1202,Z1202⟩,Z1539⟩,⟨⟨(R u39 Z310 39),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3201 u61 61) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1231,(R (R Z4017 u27 27) u91 91),Z1231,Z1231⟩,(R u98 Z1735 98)⟩,⟨⟨(R u65 Z447 65),(R u124 Z2690 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1023,Z3582,Z1023,Z1023⟩,Z1432,(R (R (R Z1900 u97 97) u103 103) u109 109)⟩,⟨⟨(R u45 Z628 45),(R Z2802 u114 114),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u82 Z1115 82),Z3759,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1500,Z2053⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
