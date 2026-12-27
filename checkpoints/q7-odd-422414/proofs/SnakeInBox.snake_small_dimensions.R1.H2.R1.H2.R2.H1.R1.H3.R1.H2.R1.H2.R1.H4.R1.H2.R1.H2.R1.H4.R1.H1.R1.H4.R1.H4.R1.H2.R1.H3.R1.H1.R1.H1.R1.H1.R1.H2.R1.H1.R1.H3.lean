import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 128655343566906) (lf 286727) (lf 286727)) (lf 90067113590792198824411146) (lf 5436448781) (lf 139104933028083)) (node (node (lf 25840603750411) (lf 16643981408) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849681) (lf 14564352151) (lf 3277107)) (node (lf 48932092846103) (lf 66524279136309) (lf 8929260084949279064226) (lf 95667712540696)) (node (lf 35736342700049) (lf 614467) (lf 68727060930637) (lf 1597475))) (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 8633913991695749628042) (lf 43985767317518) (lf 66527500640313)) (node (node (lf 97317584773257) (lf 133056342933606) (lf 97317584773257) (lf 97317584773257)) (lf 92484965266054652776169490) (lf 16711885013) (lf 3162451)) (node (lf 1269787) (lf 136901614297241) (lf 57181517430822) (lf 138548666662936)) (node (lf 811043) (lf 1876169) (lf 8855504637150434525356) (lf 16107044899))) (node (node (node (lf 110511187435657) (lf 16107724912) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 101553901283135817486237712) (lf 8389558364)) (node (lf 14161191059) (lf 3825639475) (lf 53332555817045) (lf 3285391)) (node (lf 102265051635858) (lf 102816283967642) (lf 66528037642313) (lf 128653330300956)) (node (lf 1876141) (lf 5973286983) (lf 132506990739632) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 16912449614) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 5973385299) (lf 3162391)) (node (lf 17044108140563) (lf 31339772698647) (lf 138553297895580) (lf 13087408144)) (node (lf 17044175241230) (lf 16979959965) (lf 59380809351210) (lf 827422)) (node (lf 1035927981531652258) (lf 50033081294923) (lf 134156727894194) (lf 15369420854)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 96218878664843) (lf 15906480331) (lf 139104664576181)) (node (node (lf 43433863536647) (lf 15704342629) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607889) (lf 1728711) (lf 3195205)) (node (lf 101715631349911) (lf 66524279136297) (lf 893029) (lf 10201096216)) (node (lf 88521223381137) (lf 1663171) (lf 110016824881924623227781164) (lf 737315))) (node (node (node (lf 11208302727) (lf 737347) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 53331750412365) (lf 66527433523256)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 16711884953) (lf 3244381)) (node (lf 50031738724379) (lf 136902151184537) (lf 128108608413863) (lf 95667980976156)) (node (lf 1859747) (lf 1026937276964864194) (lf 62129722695729) (lf 16643981347))) (node (node (node (lf 1812062219) (lf 16644595832) (lf 1812062219) (lf 1812062219)) (lf 26391433527310) (lf 114912656949392) (lf 16980549853)) (node (lf 12013756563) (lf 12416622771) (lf 68725718605909) (lf 3187075)) (node (lf 414348759850500116) (lf 16980123835) (lf 136905372803303) (lf 138548935098396)) (node (lf 30239724216359) (lf 14027399367) (lf 1990771) (lf 131953073193006))) (node (node (node (lf 95118293049483) (lf 15435874394) (lf 95118293049483) (lf 95118293049483)) (lf 35737416605713) (lf 5973385237) (lf 3195173)) (node (lf 30238650327047) (lf 30239925518358) (lf 53332287299617) (lf 9664503824)) (node (lf 35736342749213) (lf 1135012671697289372) (lf 130307900334251) (lf 16107044894)) (node (lf 7046766631) (lf 58829174300683) (lf 133605831098546) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 12885639232) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 15906611405) (lf 136905641074869)) (node (node (lf 96216999387271) (lf 16241279077) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 118761350283414) (lf 3342661)) (node (lf 119307280490633) (lf 35737953443865) (lf 1941733) (lf 10201333784)) (node (lf 88521156264080) (lf 827465) (lf 139104127639757) (lf 827427))) (node (node (node (lf 13355835527) (lf 1876035) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 62128917192783) (lf 136905574121688)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 51133398278171) (lf 3342691)) (node (lf 50029859659787) (lf 1531963) (lf 127558852591782) (lf 10469531676)) (node (lf 827433) (lf 12027628456416746422278) (lf 62129655578672) (lf 100067235512366))) (node (node (node (lf 5033385995) (lf 786510) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 63228026200147) (lf 3195139)) (node (lf 86321931657363) (lf 1515701) (lf 68725987057741) (lf 9663922192)) (node (lf 10805813389) (lf 16980074669) (lf 1117024664621465828) (lf 12214255646)) (node (lf 56628540203047) (lf 14564335817) (lf 63779392733234) (lf 102266795671606))) (node (node (node (lf 112711552868493) (lf 16643981402) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446929) (lf 14295916693) (lf 3211559)) (node (lf 10268893331) (lf 100617327796375) (lf 53332220182560) (lf 131951059927056)) (node (lf 53328528793625) (lf 4362534960) (lf 129758144315562) (lf 11677319203)) (node (lf 1400875) (lf 129206375243915) (lf 66528306159669) (lf 12482797626)))) (node (node (node (node (lf 873787397950750854) (lf 126456722931776) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167022219) (lf 44535523139655) (lf 2039929)) (node (node (lf 95667109314694) (lf 16912449637) (lf 95667109314694) (lf 95667109314694)) (lf 32439284424723) (lf 66526963769417) (lf 3293515)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 57731273482279) (lf 128653061865496)) (node (lf 1335331) (lf 1679555) (lf 139104396091565) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417357) (lf 53331750395921) (lf 2072701)) (node (lf 5570224147) (lf 6863008549520194945170) (lf 50583642456090) (lf 3178861)) (node (lf 85232590957988797898440714) (lf 3959767066) (lf 62129454243913) (lf 10469769244)) (node (lf 10773348927599370633250) (lf 15503777927) (lf 132507057856689) (lf 13087653934))) (node (node (node (lf 11476787339) (lf 15704342606) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 14295916691) (lf 3293443)) (node (lf 810733705035423890) (lf 2007221) (lf 139103053717661) (lf 100065222246416)) (node (lf 17044242358287) (lf 12953428125) (lf 1925227) (lf 1597470)) (node (lf 127005875364007) (lf 14564270217) (lf 134706483716275) (lf 12214452278))) (node (node (node (lf 17043571204107) (lf 15435874400) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 16443482325) (lf 3178801)) (node (lf 12282159251) (lf 101167352037526) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 35736342732825) (lf 12953526449) (lf 68727060930667) (lf 12482723875)) (node (lf 32438747488267) (lf 5436448843) (lf 68727597867061) (lf 12483035194))))) (node (node (node (node (node (lf 286739) (lf 131953878499386) (lf 286739) (lf 286739)) (lf 90068884478223274941366282) (lf 7315628109) (lf 136905641320661)) (node (node (lf 43432789794827) (lf 16912449632) (lf 43432789794827) (lf 43432789794827)) (lf 106114751766673) (lf 1777863) (lf 3309875)) (node (lf 3246879176145877778440) (lf 35737953558569) (lf 8929278099347788546210) (lf 100065759117336)) (node (lf 53328528744465) (lf 680003) (lf 68727060930605) (lf 1597603))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 43985767284750) (lf 66528238960728)) (node (node (lf 114909770817673) (lf 136354877866086) (lf 114909770817673) (lf 114909770817673)) (lf 92487031301390908245950482) (lf 14564368537) (lf 3277139)) (node (lf 17044376608787) (lf 106115288703129) (lf 56631426072614) (lf 10469228572)) (node (lf 1368227) (lf 1745101) (lf 9298226494919463764140) (lf 16107462768))) (node (node (node (lf 109960827576454) (lf 16241279043) (lf 109960827576454) (lf 109960827576454)) (lf 26941189349391) (lf 132505178579089) (lf 8389492828)) (node (lf 10403111059) (lf 7852171315) (lf 53332555817037) (lf 3309941)) (node (lf 102265051635850) (lf 12953542837) (lf 66528037642281) (lf 131951865233436)) (node (lf 1876149) (lf 7047028807) (lf 132506990543024) (lf 15369355310))) (node (node (node (lf 7453250302387237781643) (lf 786522) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622097) (lf 7852433491) (lf 3211543)) (node (lf 17044108140551) (lf 30790016974886) (lf 138553297830044) (lf 9664315408)) (node (lf 1318945) (lf 864793395117523100) (lf 59380809154602) (lf 1875998)) (node (lf 1035923583015338118) (lf 58829174317131) (lf 134156727763122) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 13758980237) (lf 134706483601589)) (node (node (lf 43433863667727) (lf 15705350250) (lf 43433863667727) (lf 43433863667727)) (lf 864788446912544912) (lf 1728663) (lf 3227973)) (node (lf 119307817394327) (lf 66524279136281) (lf 958565) (lf 13087473688)) (node (lf 106113677893785) (lf 1728707) (lf 139104396091627) (lf 1335386))) (node (node (node (lf 13355786375) (lf 1597530) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 62127843434573) (lf 136905641238745)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945179827) (lf 136903762026649) (lf 3318163)) (node (lf 32437673615379) (lf 864792845495992472) (lf 127008828350631) (lf 100066027552796)) (node (lf 335907) (lf 1630279) (lf 62129722499121) (lf 16644333688))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 26391433494542) (lf 131955422757008) (lf 139104597410012)) (node (lf 14161240211) (lf 1482931) (lf 68725718605901) (lf 3219847)) (node (lf 414348759850500108) (lf 12550840477) (lf 132506789404873) (lf 286750)) (node (lf 56628003282983) (lf 14564270279) (lf 64329148555347) (lf 133052584837166))) (node (node (node (lf 112711552835723) (lf 15704342618) (lf 112711552835723) (lf 112711552835723)) (lf 62126769446957) (lf 14564368595) (lf 3227941)) (node (lf 10256524826167014998022) (lf 101717107957927) (lf 53332488683600) (lf 15369109520)) (node (lf 53328528793629) (lf 1135009372759752860) (lf 130307900137643) (lf 16241279006)) (node (lf 3825606697) (lf 58829979607051) (lf 2007157) (lf 136351656640566)))) (node (node (node (node (lf 1597579) (lf 12885688384) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 14832738445) (lf 9150688575524852891828)) (node (node (lf 79174434898054) (lf 16242221170) (lf 79174434898054) (lf 79174434898054)) (lf 32439284441139) (lf 1777753) (lf 3211591)) (node (lf 119309428007049) (lf 66524816023593) (lf 2007269) (lf 10201374744)) (node (lf 105563922071704) (lf 827469) (lf 139104127639725) (lf 1876003))) (node (node (node (lf 11208417415) (lf 1597541) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 53331750412305) (lf 136905574121656)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 51133398212635) (lf 3211625)) (node (lf 50031738740763) (lf 32439015923739) (lf 127008761233574) (lf 13087506460)) (node (lf 434221) (lf 12027736542807803314182) (lf 62129655382064) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 827470) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 63228026183699) (lf 3219847)) (node (lf 99516339658901) (lf 12416622741) (lf 53332555702301) (lf 9663963152)) (node (lf 14832378013) (lf 16980074653) (lf 1080992019110461640) (lf 12482723870)) (node (lf 56628003266567) (lf 15638077641) (lf 63779392602162) (lf 105565330604086))) (node (node (node (lf 112711552966797) (lf 16912449626) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 14832836821) (lf 3162411)) (node (lf 100615582834823) (lf 828762948696850582) (lf 1859683) (lf 133050571571216)) (node (lf 35736342749201) (lf 4362534944) (lf 1062978719843958954) (lf 11678277678)) (node (lf 32438747504683) (lf 112163810721930) (lf 68727329415253) (lf 13087752250)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 44535523139599) (lf 66528306077785)) (node (node (lf 44532435656719) (lf 16913309820) (lf 44532435656719) (lf 44532435656719)) (lf 63225878470707) (lf 53332287234073) (lf 3342667)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 57731273252903) (lf 131951596797976)) (node (lf 319523) (lf 1745091) (lf 132507057627309) (lf 15436374118))) (node (node (node (lf 1122313) (lf 15704342595) (lf 1122313) (lf 1122313)) (lf 1941677) (lf 62128917192777) (lf 68727329366109)) (node (lf 3422773267) (lf 8929043885775664726162) (lf 50583642390554) (lf 3244397)) (node (lf 102814874558611) (lf 32438948806682) (lf 62129454243881) (lf 10469810204)) (node (lf 1417379) (lf 1035937878814244998) (lf 132507057660081) (lf 11677581358))) (node (node (node (lf 13624270987) (lf 16107044942) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 16309182611) (lf 3326211)) (node (lf 954862087250813074) (lf 16443154581) (lf 139103053652125) (lf 102264245534736)) (node (lf 17594266632214) (lf 16980123821) (lf 59930565173291) (lf 639006)) (node (lf 127005338427527) (lf 15638012041) (lf 134706483585203) (lf 12214550582))) (node (node (node (lf 25840603766799) (lf 15704342624) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 16443416725) (lf 3211569)) (node (lf 12282159239) (lf 100617260679318) (lf 106994141370980030466244642) (lf 10200793112)) (node (lf 53328528777241) (lf 12953460897) (lf 62129722712141) (lf 12483584058)) (node (lf 58827831894059) (lf 6241755211) (lf 112434528969722038816768052) (lf 12483076154))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 14027432139) (lf 136905641320629)) (node (node (lf 25840603750407) (lf 15435874405) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607917) (lf 1777815) (lf 3350935)) (node (lf 101715094462613) (lf 35737953558553) (lf 827491) (lf 102264782405656)) (node (lf 53330676293657) (lf 811075) (lf 110016382146554406048989228) (lf 639011))) (node (node (node (lf 4765048839) (lf 639043) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 43435675926542) (lf 66528238960696)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92487031319405306755432466) (lf 16711885001) (lf 3178841)) (node (lf 32437673631771) (lf 136902151184565) (lf 128108608643271) (lf 10469269532)) (node (lf 1400995) (lf 1876173) (lf 9298240007367613317292) (lf 16241279011))) (node (node (node (lf 109961364447366) (lf 16241942642) (lf 109961364447366) (lf 109961364447366)) (lf 26941189316623) (lf 132505178546321) (lf 139104664527069)) (node (lf 12013723795) (lf 3825639445) (lf 68725987057755) (lf 3342709)) (node (lf 102264984453258) (lf 12953542829) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 125356406571170) (lf 5973352521) (lf 132506722107568) (lf 126455514972206))) (node (node (node (lf 86321394720907) (lf 827482) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446959) (lf 6241853525) (lf 3244315)) (node (lf 30238650343447) (lf 30790016974870) (lf 53332555800657) (lf 9664413712)) (node (lf 18144022470681) (lf 1135012671697354924) (lf 58830449360938) (lf 15435874334)) (node (lf 1035927981061849222) (lf 58829979639883) (lf 1099011914909499570) (lf 128655075131446)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 14832771277) (lf 139104933028053)) (node (node (lf 81605370723237347941498886) (lf 16107044965) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1080961229026328720) (lf 14161600663) (lf 3260741)) (node (lf 101715631349909) (lf 35737953542169) (lf 1876195) (lf 10201186328)) (node (lf 106113677893777) (lf 1859779) (lf 132507057873101) (lf 786467))) (node (node (node (lf 10134610055) (lf 786499) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 53331750412361) (lf 136905641238713)) (node (node (lf 7674638256168252850312) (lf 138554169589866) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213615283) (lf 1117012018828214424) (lf 3162467)) (node (lf 50029859659795) (lf 1116998273120780468) (lf 127558852821190) (lf 102265050841116)) (node (lf 368675) (lf 56630151028807) (lf 62129454063665) (lf 16912449571))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 25841342136334) (lf 131955422724240) (lf 3162371)) (node (lf 14161436819) (lf 12148170901) (lf 68725718605853) (lf 83572547584016)) (node (lf 10805813403) (lf 16980074677) (lf 136904835915977) (lf 1335326)) (node (lf 56628540153895) (lf 15638012103) (lf 63228563054643) (lf 136351119769646))) (node (node (node (lf 95118293082253) (lf 16107044954) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 14832804051) (lf 3309861)) (node (lf 10256632912558071889926) (lf 101717107957911) (lf 53332488683552) (lf 126453501706256)) (node (lf 18144022437905) (lf 1135012671294636188) (lf 129758144512202) (lf 16643981342)) (node (lf 7046832169) (lf 99740291179273090748661770) (lf 68727597867123) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 12885729344) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 15906480269) (lf 9298262528114529304756)) (node (node (lf 95667176464522) (lf 16643981413) (lf 95667176464522) (lf 95667176464522)) (lf 63225610018867) (lf 66526963769429) (lf 3342663)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 1892455) (lf 15369175064)) (node (lf 105563922071696) (lf 11953940565911115726914) (lf 130307900154029) (lf 1335397))) (node (node (node (lf 13355901063) (lf 1876163) (lf 13355901063) (lf 13355901063)) (lf 1450157) (lf 62127843434513) (lf 136905573990584)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 50033349713947) (lf 3309929)) (node (lf 50031738707987) (lf 3959832618) (lf 1908841) (lf 10469621788)) (node (lf 827437) (lf 15503794375) (lf 62129386946608) (lf 105564793733166))) (node (node (node (lf 13624254603) (lf 1876046) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3227907)) (node (lf 117108525703317) (lf 16443187381) (lf 68725987057693) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 12953493661) (lf 1117020816129425608) (lf 12885426206)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 63228495937586) (lf 12214362166))) (node (node (node (lf 918828891648401546) (lf 827488) (lf 918828891648401546) (lf 918828891648401546)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3309867)) (node (lf 10268893319) (lf 101167352135846) (lf 63229100089443) (lf 136349106503696)) (node (lf 53328528793617) (lf 4362469408) (lf 129207784521898) (lf 12214255651)) (node (lf 58827026571307) (lf 128656485138570) (lf 68727329415221) (lf 12482887738)))) (node (node (node (node (lf 2617368583) (lf 131954281152576) (lf 2617368583) (lf 2617368583)) (lf 8633859947400709554314) (lf 44535523106831) (lf 66528306077753)) (node (node (lf 88520417992841) (lf 128658296356966) (lf 88520417992841) (lf 88520417992841)) (lf 63225610002451) (lf 66526963769369) (lf 3211601)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 57181517660230) (lf 133051108442136)) (node (lf 352291) (lf 1679561) (lf 139104127393965) (lf 15704342563))) (node (node (node (lf 84122371432583) (lf 15705071722) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 53331750363153) (lf 68727262249052)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 50033282596890) (lf 3309933)) (node (lf 102814874558603) (lf 12550824107) (lf 66527500755017) (lf 15369207836)) (node (lf 1482915) (lf 1646665) (lf 132506789224625) (lf 11677679662))) (node (node (node (lf 11476885643) (lf 16241279054) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 1089987672217763986) (lf 3350935)) (node (lf 954862087519248530) (lf 1499191) (lf 138553297895628) (lf 105562780467216)) (node (lf 17594266632206) (lf 16980123805) (lf 59930564976683) (lf 737310)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 133605898215603) (lf 12214599734))) (node (node (node (lf 43432789811215) (lf 16107044960) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 9003002018649834406036) (lf 3309873)) (node (lf 819738705199775878) (lf 1515577) (lf 133606435250403) (lf 10200834072)) (node (lf 53328528777233) (lf 106115221553312) (lf 68726792478797) (lf 12885426211)) (node (lf 58827026554891) (lf 7315497035) (lf 112434676543674628493180980) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 14832738507) (lf 139104664576213)) (node (node (lf 43432789794823) (lf 15436914790) (lf 43432789794823) (lf 43432789794823)) (lf 132503030833297) (lf 14564253847) (lf 3178821)) (node (lf 88520954929289) (lf 66524816023607) (lf 860261) (lf 105563317338136)) (node (lf 53330676293649) (lf 1630403) (lf 110016824868412175078228012) (lf 1335374))) (node (node (node (lf 9597689991) (lf 1597518) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 1712209) (lf 66528238829624)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619602099) (lf 14564270233) (lf 3211609)) (node (lf 50029859676187) (lf 136901614280857) (lf 128108608643239) (lf 10940022812)) (node (lf 1466531) (lf 1876181) (lf 1974385) (lf 16241680498))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 26391433527334) (lf 131955422757064) (lf 16980549869)) (node (lf 14161207443) (lf 7852204085) (lf 53332555816989) (lf 3252619)) (node (lf 1286173) (lf 12953542813) (lf 108807751488355205353373736) (lf 136349911810076)) (node (lf 1368103) (lf 7047159881) (lf 1085497268139327664) (lf 128654538260526))) (node (node (node (lf 95117487743115) (lf 1876058) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688721) (lf 7852466261) (lf 3178789)) (node (lf 30238650327059) (lf 30790016876566) (lf 53332555800609) (lf 9664462864)) (node (lf 18144022470673) (lf 1135012671697354908) (lf 130307900334283) (lf 15704342558)) (node (lf 3288670247) (lf 50033081278475) (lf 1099011914909499570) (lf 131953610063926)))) (node (node (node (node (lf 1204363) (lf 12885540928) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 15906513101) (lf 139104933028021)) (node (node (lf 96216999387275) (lf 16108003440) (lf 96216999387275) (lf 96216999387275)) (lf 1080969475564863632) (lf 1630359) (lf 3293509)) (node (lf 101715094446217) (lf 66524816023605) (lf 1908965) (lf 10201284632)) (node (lf 106113677861009) (lf 630857) (lf 132507057873069) (lf 1335392))) (node (node (node (lf 11208351879) (lf 1597536) (lf 11208351879) (lf 11208351879)) (lf 1417387) (lf 62127843434569) (lf 136905641107641)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602810945683) (lf 51133398278219) (lf 3309923)) (node (lf 32437673615371) (lf 1116998273120764056) (lf 127558852821158) (lf 105563585773596)) (node (lf 434211) (lf 56630151012359) (lf 62129655578704) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 737358) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 1728595) (lf 3187075)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 68725987057749) (lf 85771570872336)) (node (lf 14832345243) (lf 12550774941) (lf 136905372803273) (lf 11677319198)) (node (lf 30239724199943) (lf 13490512009) (lf 63779392733266) (lf 138550143057966))) (node (node (node (lf 112710479126669) (lf 16241279066) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 16443416787) (lf 3326245)) (node (lf 100615582834835) (lf 101717107859607) (lf 53332488618016) (lf 128652524994576)) (node (lf 35736342749209) (lf 1581121) (lf 129758144512170) (lf 16912449566)) (node (lf 7046897705) (lf 99740291233316286277107722) (lf 66528306159701) (lf 105565599039546)))) (node (node (node (node (lf 1597587) (lf 15369502784) (lf 1597587) (lf 1597587)) (lf 129204361715851) (lf 8707854109071898132620) (lf 9298276040562678857908)) (node (node (lf 95667176464518) (lf 16644874360) (lf 95667176464518) (lf 95667176464518)) (lf 63225878454323) (lf 53332287332377) (lf 3162443)) (node (lf 7969714099905612644488) (lf 106115288719541) (lf 57731273482311) (lf 126454038577176)) (node (lf 105563922038928) (lf 1646787) (lf 139104396091597) (lf 1876131))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 62128917192781) (lf 136904768684216)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 50583642456138) (lf 3342697)) (node (lf 50031738707979) (lf 3959832602) (lf 66528037642343) (lf 10469720092)) (node (lf 827445) (lf 13490512007) (lf 132507057856721) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 15435874382) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 16309199059) (lf 3260675)) (node (lf 117110136316053) (lf 1482901) (lf 105181121517887267174711324) (lf 95667175669776)) (node (lf 18144022454287) (lf 16980123829) (lf 1117024664621449416) (lf 548894)) (node (lf 100617059360903) (lf 15638143177) (lf 134706483716307) (lf 13087719478))) (node (node (node (lf 1171471) (lf 1876064) (lf 1171471) (lf 1171471)) (lf 106114751783085) (lf 14564368533) (lf 3326251)) (node (lf 12282175639) (lf 101167352135830) (lf 106993846205060452603936802) (lf 138548129792016)) (node (lf 53330676293663) (lf 35737886392352) (lf 1941613) (lf 12215148598)) (node (lf 58827831877675) (lf 1679437) (lf 68727597867093) (lf 12482986042)))) (node (node (node (node (lf 4764852231) (lf 133053792796736) (lf 4764852231) (lf 4764852231)) (lf 8633913990596238000266) (lf 43985767317574) (lf 66528305946681)) (node (node (lf 114908697059465) (lf 131956831289446) (lf 114908697059465) (lf 114908697059465)) (lf 63225878437907) (lf 12691900403601361141784) (lf 3244369)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 57181517660198) (lf 136349643374616)) (node (lf 417827) (lf 1745097) (lf 9298240007368016167084) (lf 15704809578))) (node (node (node (lf 110511187370119) (lf 16107044931) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 62128917192721) (lf 8389558380)) (node (lf 12013707411) (lf 1482805) (lf 1810525) (lf 3342701)) (node (lf 85772310036618) (lf 12550824091) (lf 66527500754985) (lf 126454307012636)) (node (lf 1482925) (lf 5436416071) (lf 132506990739664) (lf 11677728814))) (node (node (node (lf 13624369291) (lf 16643981390) (lf 13624369291) (lf 13624369291)) (lf 35737416622125) (lf 1744981) (lf 3244303)) (node (lf 1237015) (lf 31339772796951) (lf 121510263619740) (lf 9664225296)) (node (lf 17594266599438) (lf 16980025501) (lf 59380809351242) (lf 786462)) (node (lf 819750800901554310) (lf 1663051) (lf 134156727894226) (lf 12214640694))) (node (node (node (lf 43433863553039) (lf 16241279072) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607919) (lf 1777875) (lf 3326257)) (node (lf 1253401) (lf 35737953558581) (lf 8634112179769926238370) (lf 10939990040)) (node (lf 53330676293661) (lf 581699) (lf 68726792478765) (lf 12886237248)) (node (lf 58827831861259) (lf 7315529805) (lf 112434676557187076642734132) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e637382670f7d 0x22ee13382710f69 0x22ec36b82650db9 0x22f6218841e9177) (w 0x22fe1bf83850a39 0x2202460c3d10751 0x1c5a461c8790a6e 0x1c6a462c537093a)) (q (w 0x231e458887d093a 0x5dc464c13302b5 0x232e438876d100e 0xea2466c4fd0a59) (w 0x5dc27848cf894e 0x234e29b862291a3 0x6e434786ab0cd9 0x230246bc39511ab))) (q (q (w 0x105c1d448d9880a 0x237606485e891b7 0x161c34586c70d75 0x85412d4587872a) (w 0x3cc0eb82f891bf 0x238e132837691c3 0x239643684c70e85 0xbda473c0ef05ed)) (q (w 0x71c17d48e981be 0x4cc0ae48eb8a46 0x922477c17711db 0x5cc37348f183f6) (w 0x18842da48f382ee 0x23de1bb84f111eb 0x23e60d382b70031 0xeea47dc2d50c2d)))) (q (q (q (w 0x9ec2e048fd8792 0x15dc2bc886d11ff 0x240e02d85709203 0x3940af490584ae) (w 0xae2484c171120f 0x5dc1b9490b8592 0x243e2c585be921b 0x18da488c1d90a5d)) (q (w 0x18042f149138952 0x208c1a38808922b 0x246619181c4922f 0x245c1ae83530fdd) (w 0x194c353849e922f 0x1d541ae876e8ca7 0x1fe41a988828d4f 0x20ac3c580189237))) (q (q (w 0x1ebc42680188f17 0x20343bf8018909b 0x1e3c41780188eff 0x1fcc3bd8018923b) (w 0xdf411a836a8ef7 0x233e25188ce923f 0x502490c1d904a5 0x620a0c143001e)) (q (w 0xa4419b41438f2e 0x1444289864a8f2f 0x1f5c3bb80189247 0x249e1048256924b) (w 0x18d2494c1d905f5 0xc1c440492b8952 0x2462496c7dd1026 0xd141a4889b0f5e))))) (q (q (q (q (w 0x24c613b81c4925f 0x1f843bb83451231 0x1a1c1ca47778fa2 0x226c3d781c49267) (w 0x6e432e866e8f5f 0xe5416288d48cbb 0x19be3008634858b 0x143446ac5130bc1)) (q (w 0x24de10a8252926b 0x178249cc2150ae1 0x13f42b7493b8c02 0x24fe0ec8258927b) (w 0x7124a0c6010c61 0x1e3c43b888306b6 0x18d416c81c48f1f 0x194c3444943846a))) (q (q (w 0x69c17a4653872a 0xb2c17a49458346 0x24c64a281d91262 0x96a4a2c1d90a61) (w 0x84c12d494783b2 0x208429b881c9293 0xe1c1c685329297 0x1dcc3dc8018929b)) (q (w 0x209c3c38018929f 0x1dac27a87668f0f 0x254e27a887a92a3 0x218a4aac2cd01b9) (w 0x177a4abc739024e 0x95a4acc50d0a26 0x68c0f1495b8426 0x17041e9855483c7)))) (q (q (q (w 0x144c319495d8b86 0xac417b495f8a1e 0xf5c2e2496181de 0x1334431496387a2) (w 0x15c24b2c7391106 0xce24b3c22f0476 0x98c1bb496983f6 0x25b6168836a92d7)) (q (w 0x19324b7c5110b45 0x1433389718d92 0x7d40fe89738372 0x17be2f7862692eb) (w 0x1db24bbc49d0c4d 0x7ec12649798bda 0xf661ec804292f7 0x124bcc9790edd))) (q (q (w 0x87a326c64f0c9a 0xc1c38f464f845a 0x68c0f0497d860a 0x1ec418387b483c3) (w 0x26060e8824c92ff 0x25da4c1c5770c85 0x143428049858616 0x17c2ba45018352)) (q (w 0x15dc31f498780ba 0x16402d85749313 0x263618383769317 0x96a4c7c58b0add) (w 0x85412b499183e2 0x26562c5864a9327 0x21224cbc3070ea9 0x17524ccc80d060e)))))) (q (q (q (q (q (w 0x11d4309499b8536 0x267e16c864a933b 0x2686117823504ad 0x158a4d1c29b066d) (w 0x152c2df49a583f6 0x26a60e882e2934f 0x1a824d5c5770b7d 0x1a5a350c6870d92)) (q (w 0x17b443046978d92 0x1f2413186f0935b 0x26c611f8265135f 0x190a4d7c8bb135d) (w 0xc2c41049b38af2 0x26de2bc85b2936b 0x20824dcc4730751 0x26ee2f585ed0c62))) (q (q (w 0xea24dec5550b7d 0xb5430a49bf88da 0xcaa4e0c6310c6e 0x154c31849c38592) (w 0x271e0f182fa938b 0x1bfe38586ff0031 0x1a1a4e4c2d106f9 0x1a1e1ca800512e2)) (q (w 0x25ca4b8c2cb0571 0x185a4e5c2930532 0xbea4e6c64905b2 0xacc1a049cf8566) (w 0x274e23a864a93a3 0x138a27fc50d09fd 0x712270c4e10746 0xd0417b82d1041e)))) (q (q (q (w 0x11e42ef44e38566 0x3e407d801893ab 0x276615985e893af 0x189a4edc2a905ed) (w 0x131425b49dd8bda 0xf841f3868693bf 0xf4c1e4853093c3 0x279627e85de93c7)) (q (w 0x168a4f3c23b0c95 0xccc2ea45a38822 0x10c421043338aca 0x27ae2bc855e93d3) (w 0x12ea4f6c5490b89 0x14d42e249ef8266 0xc541bb862904ba 0xf9409384ba93e3))) (q (q (w 0x16fc11b85a293e7 0xf942b249f58b8a 0x6410481c493ef 0x1f40ae49f983b6) (w 0x27f6092815a93f7 0x2bc05580270089 0x280626284ba93ff 0x1a6a501c08b02b9)) (q (w 0x141f6865b0d0a 0x1a6e15985e087db 0x10ee29c843b0b5d 0x71429cc58f0aad) (w 0x14e2502c60b0c06 0xaac17581c50c6a 0x28142ef85e108d6 0x10c42d745398752))))) (q (q (q (q (w 0x152c3e487bf140b 0x14cc29a81df0a72 0x1ee43e187730a5a 0xdca29cc57709fa) (w 0x131431e4a0782c6 0x17ac30387cf1413 0x177c3df83a91417 0x1ef429c8489076a)) (q (w 0x15bc1f885770f76 0x13f43dc87c30aea 0x86430582b88a73 0x13f429c85df0bd2) (w 0x1c02506c00f0ee6 0x37c07284910946 0x12741858102941f 0x1ec43a78a0f0e02))) (q (q (w 0x284614885e28207 0xa240e283570b49 0x712509c37d12ce 0x15a4305806300ce) (w 0xb9250ac5e90bc6 0x25fc50a8a178522 0x1dc03e86d71426 0x1ec41d187c30ee6)) (q (w 0x128c248810702be 0x283c01d87bb0206 0x1ee450683bb0e9e 0x284c3da403b8f62) (w 0x58c0ba81770dae 0x1f0c3b9874f0076 0x246201dc7bf0746 0xb242f1410392ce)))) (q (q (q (w 0x114081832d05aa 0x18643e187730076 0x41e50b85e28077 0x2856072849108ea) (w 0x2852508c5eb1421 0xc2c007874f01fa 0x56a50ac7b10e02 0x35450bc729024e)) (q (w 0x47c06a87289433 0x285a50dc16302d6 0x286c50c811f0312 0x55423c81069433) (w 0x1ed40bb8a1700ca 0xbf408281090206 0x1ec43e187731432 0x5d40af41078f7e))) (q (q (w 0xec08386d700fa 0x1d3c3df8491141e 0x1ef450a87b10946 0x1eec3dc8a0d0776) (w 0x41e14487b48077 0xb2450ac58f0389 0x178c2508635138a 0x1f0c3b98a178c06)) (q (w 0x286401d87cc9433 0x40c509403b941a 0x5c436b87b50e02 0x56c0b1817502ee) (w 0x1dcc3a787bf141e 0x13b250cc3a30f86 0x5c43a74a1d898e 0x48450c87b0943f))))))) (q (q (q (q (q (q (w 0x28343dc83bb0076 0x180c4f28a168077 0x1ca40328062941b 0x57426386d700ee) (w 0x4cc2b484ed13f6 0x138c23a87b30bbe 0x1d3c3e187730922 0x138e3dd87bf0f7a)) (q (w 0x138a50bc21913a1 0x56c06f84910926 0x285c3a787b30266 0x128c24844e38f7a) (w 0x5c450bc70101ee 0xec3dc83bb09c6 0x712271c7bf0e9e 0x14e42ef82110c16))) (q (q (w 0x14e63e1877309fa 0xe5450cc42d09e1 0x13b434284c30d22 0x38c07080050cb6) (w 0x124424984a30e02 0x1f043b887b701be 0x1ef43dd874f08be 0x12742764a218f7e)) (q (w 0x1d3c510815a9447 0x287c50b4a218242 0x1efc1dd84e31442 0xec29c80470f72) (w 0x13c421887c88077 0x13b426287cf0b16 0x181c31f87ce808f 0xec2b385df0bd6)))) (q (q (q (w 0x1f0c506403b8aee 0x15a41a044e38ee6 0x124229cc8f90bd2 0x14e22b3c4a301e2) (w 0x23240ad87b30242 0x283c2b3870102e2 0x1d3c1dd87bd0f7e 0x1dcc3dc803b0032)) (q (w 0x23e4119821a8a73 0x12422b3c5e90aea 0x178c23a89d70776 0x13f429c87b1056a) (w 0x1ee401d80190ace 0x1ee401d83f30ee6 0xd4c394403b8746 0x131426387cf0a73))) (q (q (w 0x283626284ec8acf 0x1b5c3da831d1425 0x5c40ba81770e02 0x1efc3a787c302c6) (w 0x11c3de4a0f8ee6 0x111c05486d69427 0x163c11b823d00fa 0xaac09981c502ba)) (q (w 0xc44e782fb0f66 0x124c248802b006e 0x1dcc4eb8a0f1426 0x1c1d187b90f86) (w 0x1ef43a787bb0076 0x40c50d49d78f7e 0x1b5c3da84a3007a 0x5c40ba81770e02))))) (q (q (q (q (w 0x1efc3a787c30ee6 0x10c450a87c88207 0x1dcc2b382ad09de 0x35c08d4a0f8f86) (w 0x178c50782b91216 0x3d4248802b1416 0x11c249849d0e02 0x1ef43df89d70206)) (q (w 0xec00485770ee6 0x1a441ca402b8f76 0x35e08c8700808f 0xae271802b0f99) (w 0xac1d187b907e5 0x1472015c03b000e 0x40e3e4803b8a6e 0xdca271c0f70e01))) (q (q (w 0x109c27749d7830a 0x283e10c88f89417 0x1ed248cc91906f9 0x6142764a1393e2) (w 0x285e1648634942b 0x18f250dc4310b65 0x1f3c2ef8a218bd6 0x289e24984ea944b)) (q (w 0x16ba514c7c3138a 0x28a4515c7cd0a6e 0x28942ec87bb0862 0x1f3c26287c50f92) (w 0xea42c8858d0aee 0x28963e187b90056 0x13145128a210bc5 0xea42c887cf0aee)))) (q (q (q (w 0x28863e187b90056 0xbd417b803303c5 0x28a6099833a944b 0x28863de8a210f7d) (w 0x177c2f482cf0389 0xea42ca8a2109fa 0x1ee43e187730056 0x163422b83a88057)) (q (w 0x17ac4e28a2a9443 0x16443e784c50c7a 0x1eec3de83a90862 0x1ee43e1845708fe) (w 0x1f243e2802b0aee 0x1a3c35586c29457 0x10dc16383950bfa 0x10ec2d786230c52))) (q (q (w 0x28ac3df45fd8a6e 0x1c0414489189457 0x5d40b887b50dae 0x1f0c3b9816302ee) (w 0x1ee45108a2a9233 0xbda515c02b0f86 0x14d45024a2d818e 0x28be244852d0f76)) (q (w 0x28c630282ab0bc1 0x28ba345c68b0729 0x1f2451584fd0aee 0x14b2515c7bf0056) (w 0x15243184a2f8aae 0x1f0c5108a2a9467 0x192a015c02b0f72 0xeac2484a218c02)))))) (q (q (q (q (q (w 0xca44a1837c9457 0x5c40bb87010f6a 0x13ac277849302c6 0x250e3e18773098a) (w 0x124c51ac16b09d9 0x136c4e284bf0e52 0x250c3e786011442 0x1d3c3dd87bd0862)) (q (w 0x1ee41d4802b0f7e 0x1b5a51bc7c90f86 0x17ac3204a39830e 0x181415585e29477) (w 0x28fe3478394947b 0x177a520c43109d5 0xb3c30b4a4389e6 0x192a522c5df0bd2))) (q (q (w 0x13ac46984bf0bd6 0x160c0f38272948f 0x16d428f817702ea 0x19f4524c4ef0b5e) (w 0x12541ca868f0d56 0x291452084f30932 0x1f043db8639098a 0x1d3c3e685370f86)) (q (w 0x8ac2c3467d8862 0x16bc2da8499092a 0x14dc3e087b7148e 0x1f24218868f8f9e) (w 0x19f42ac87c507ee 0xfdc3df87bb0f7a 0x28dc3e287c90f9a 0x1f0c3dc83a90056)))) (q (q (q (w 0x28de22185c28cfb 0x147429181e90a8d 0xb2c4b381c483d3 0x180451085e3080e) (w 0x170c11a81c4948f 0x6fc525c7c30ee6 0x13b44a18919084e 0x19f452387cf098a)) (q (w 0x1f0c01587b90752 0x1082526c74f0ee6 0x29462198a4f80fa 0xa1c2b886d707be) (w 0x1dcc2e181c5045a 0x285c2f14a538f86 0x250c2138a530c0a 0x1f3c3a78a4d0926))) (q (q (w 0x1ee41d4867d148e 0x1eec3b987c30056 0x13142774a178f7e 0x49c29c87b2948f) (w 0x1f3c0ae85398266 0x1d3c0ba807d148e 0x110c3dd87bf0dae 0xac50b89bd084e)) (q (w 0x19f43e187b90752 0x1a8635083948cfb 0x1b5a33ec67d0f79 0x5dc0ba87b50512) (w 0x294c2138942942f 0x1efc3e189c50056 0x128431a82c90e9e 0x1eec33e86030bc6))))) (q (q (q (q (w 0x1ecc1ef89ee949b 0x288425f835112ce 0xb240e2874f0056 0x180c25085e30c6a) (w 0x294e3e187730cfa 0x1ef45298a4d0f9d 0x294e46987c8949b 0x1f12081c1030f89)) (q (w 0x16042d74a5394a6 0x295e06a847c94ab 0x15bc2b6806107e5 0x25fc18a84e294b3) (w 0x192c3e744e38f6a 0x296e25f84c512ff 0x16bc34885810729 0x29241e0867f0d0a))) (q (q (w 0x1edc26281031482 0x10c43e285370f82 0x37c248467f8f92 0x5ac27746918756) (w 0x136425f87291493 0x10c433f87cf0c96 0x257252ec45f0f92 0x13ba52fc7c3142e)) (q (w 0x291c3e7864b097e 0x29744de842714be 0x29763a787cd0f86 0x291a33fc67f0e9d) (w 0x19fc4de8a5f084e 0x13cc52e86070f9e 0x1d3c3dd87bd14b2 0x117c52687cd0f7e)))) (q (q (q (w 0x1ee43e1867d0746 0xa4419a467d8056 0x293609484b88cff 0x18419e822f0435) (w 0x15b43b9893d0bd2 0x19f633e802b09fa 0x57a3b9c5490b7d 0xeac2114a5d80fa)) (q (w 0x2986182837694bf 0x298e17b803305e9 0x1402532c31f0c69 0x2fc4aa4501871a) (w 0x13fe0d484fe92ab 0x77a15ec1a70579 0x144c30941df8346 0x185628986148c27))) (q (q (w 0xaea281c1a90a05 0xe2c22e42bb834e 0x86e0d2821a88bb 0x87210fc1a5043d) (w 0xe241f9421d834a 0x7960d181e487e7 0xae21ddc3870775 0x144c47d42b9834e)) (q (w 0x185e289861691f7 0x1682110c1a50441 0xe241fa45a18a22 0x23661c488d887eb) (w 0x154a2a8c50f0aa1 0x143c2ab4a678a1e 0x169628885a48aaf 0x15522cfc5110b3d)))))))) (q (q (q (q (q (q (q (w 0x69c48545558a1e 0x26be1b789ae9217 0x193a4cec5131339 0x11e44e6464f834a) (w 0x80e0ce8202939b 0xeca2a2c5070a89 0xe041f743b386fe 0x8160ce820487df)) (q (w 0x17fa2a3c5070a8d 0x142c2fd45ff8a16 0xa960cf82a48bf7 0xa82151c19f0545) (w 0x66c0ea42a1833e 0x1626284858883ab 0x11522c2c5090b09 0x67410044558706))) (q (q (w 0xec61bf83b08403 0x13da27cc1a109f1 0x68427d44f78342 0x1dde18e877689f7) (w 0x25c247ec38711f9 0xde44984971834e 0x27e60d289f89263 0x25d21f6c38107d9)) (q (w 0xe044f04975833a 0x196632c800493c3 0x1232dc65b0009 0x195400246518ca2) (w 0x1632b80048cab 0x6e232bc6670371 0x19ac0dc46678cd2 0x6e633681b88cd3)))) (q (q (q (w 0xe52335c6890729 0x1b2435643958d1a 0x198636486608cdb 0x1942339c6c90ce5) (w 0x1b2c33346518d96 0x19ae365866a8ccf 0x19a232ac6c70ca9 0x1b1c34546698d8e)) (q (w 0x1636080048d13 0x1a621cac6c10729 0x1aac32c468b8d56 0x1a363558a3e8cb3) (w 0x196a33bc6850ced 0x68c00c465b8d0a 0x6f60de80188347 0x620d4c1a90031))) (q (q (w 0x69400c41998332 0x69e0d38018834b 0x620ddc1bb0031 0x1d3400c46858f2a) (w 0x1aae3cd80188d33 0x62356c7a70031 0x1c9c00c46c18f46 0x1b263d580188d8f)) (q (w 0x62365c79f0031 0x2c0e240198daa 0x4600881c48017 0x71200ac0150389) (w 0xe1427c41c58f06 0x13de1c284f689f3 0x13e227dc38509f5 0x141427b44f98a0a))))) (q (q (q (q (w 0x13ee28284fa89ef 0x13fa0a1c8350285 0x143428146d5871a 0x1c9e28989cc8a07) (w 0x6620d4c38d0351 0x20cc34241998f02 0x71641a81c48d0b 0x1aaa34cc7590d31)) (q (w 0x211435646ab9072 0x1b0642086c08d5b 0x1b22363c7330d8d 0x20f436546c99092) (w 0x6637080188d97 0xae2399c17513f5 0x15542e2474d83ba 0x1e064de896f046e))) (q (q (w 0x242a3c1c129066d 0x2c0d3479585da 0xf9425b479b8022 0x1e8e20885c28f3f) (w 0x14f629e853f11ad 0x8761a0822f0439 0x1a0a240c48105ed 0x165c4de47a78cb2)) (q (w 0x20ce23689d48f57 0x20d62f0846f0bd1 0x16fc2e2823712dd 0x1f1c4f587c89073) (w 0x168611d85a0908b 0x28ca4e6c4cd0c85 0x13344f949d58c06 0x290e2278a42947f)))) (q (q (q (w 0x178a534c4f30abd 0x9741bb4a6b8c2e 0x54005894e94db 0x113c2f14a6f8022) (w 0x29ce19782f694e3 0x1f453ac4350841 0x29e62a489f494ef 0x171453dc25d06e9)) (q (w 0xee44a74a7d8a92 0x2a0622989e094ff 0x18f2541c4b90976 0xc945374a858aee) (w 0x163c2e14a878f86 0x2a2e2bb856c9513 0x15d4546c2330b49 0x138c18a80d6951f))) (q (q (w 0x68a06bc7b505fa 0xa4447444e3805e 0x2a4e093815c9523 0x1af62c2868d0d79) (w 0x199e33386b30a89 0x2a562c1858111ad 0xa3254bc25d0b69 0x16ba146c37d046a)) (q (w 0x16843254a998af2 0x2a762c785c09537 0x190417e85eb0c69 0x17ac2f6897e953f) (w 0x192c16c861292ff 0x296c01585a08c27 0x1ee43e183a90c0e 0x10c43e584eb0b43)))))) (q (q (q (q (q (w 0x1a4c1d94aa18f92 0x150400f866b1547 0x10c431188bd0842 0x1edc3e084c1154b) (w 0x294c28a83f70f92 0x13ac3de83e50f9a 0x1ef455087c90862 0x28bc1f88a7e954f)) (q (w 0x19f427e845b0ada 0x294c55387c70056 0x2a843e587cd0f86 0x108253fc7bb0f7a) (w 0x26bc1f280ab00ee 0x16cc3e387b504ba 0x10542c8840f06ba 0x131c52d87290aee))) (q (q (w 0x10563e4843109d6 0x10524d7c4070ad9 0x1eec5508a7f0bd6 0x28e41ba4a7f8f7a) (w 0x17042df825d0886 0xd8410d856e9473 0x296c39485d70ace 0x89c2c44aa1898e)) (q (w 0x2a9e2b282278abe 0x165c1ae8a390f69 0x29a251cc4c70e52 0x296c2ef8aa98aee) (w 0x2aae1d4860708ae 0x28e63e187b91472 0xea427986070bbd 0x16fc2bb85970abe)))) (q (q (q (w 0x12dc275844f084e 0x1ee431185351472 0x29ba51cc3e50f86 0x18241b08a6f8f86) (w 0x1ca42cb8aad94b6 0x1ee45558aaf898e 0x5fc2764aab8f86 0x29bc1ab87b51563)) (q (w 0x136c2e18729046a 0x2ace2cb864b081a 0x292a55ac23514dd 0x1152525c4eb084e) (w 0x15dc2af46a18d42 0x28e651c87ca956f 0x2a842eb83f10ad9 0x10344ca43f194b6))) (q (q (w 0x2a8627e85d7137a 0x101c4ca86091495 0xea41f88aa10ada 0x1f1c015867d08ae) (w 0x1f343e187b91472 0xf9455543f18f96 0x28e625f89950f8e 0x292a550c7bb1566)) (q (w 0x13cc1f28ab70596 0x19f42ef85e30f8e 0x28e455083a908ae 0x1ee453f83f10bd6) (w 0x1f3c3de87bb0f86 0x7c1d943f18f96 0x10c421088bd1473 0x1ecc11283389497))))) (q (q (q (q (w 0x1f042f885670372 0x12bc2e74a7f8ee2 0xf9425984f714fe 0x1a3434986af1496) (w 0x14dc2a185410cd6 0x1edc3e085af0b66 0x29fe21884c10986 0x11ec313835d01ad)) (q (w 0x25fe52d861312fe 0x1f342e48a7f0aee 0x2a862638729097e 0x10b402580870d0d) (w 0x14b41d5841f084a 0x114c2e586230a6a 0x1f143a78539097a 0x15dc2af856309ea))) (q (q (w 0xf943b887b70f82 0x1ee42e485590a06 0x1f342e4897e9557 0x25fe2638729097e) (w 0x2aae2c58aab0f8d 0x130426187cd12fe 0x1eec3df8aa10f92 0x188c0f7854492ff)) (q (w 0x2a9c27a85cb0c4e 0x19ac34486b30d76 0x15161f2879f08a2 0x170c359ca170e9d) (w 0x10a42a287c70b16 0x13b42758427085a 0x1f243e787b70f82 0x1efc4bf87cd1482)))) (q (q (q (w 0x157a4bfc7cf0f76 0x162c3e383e509ea 0x25fc1f84aa18aee 0x1ed21f8c7bd0f7e) (w 0x11ec1ae80d706e6 0x12fc3e68a5b0c26 0x28e206bc4c70e52 0x157c210841f09ea)) (q (w 0x1f242c587c707ca 0x172406b857714fe 0x139433586930f9a 0x1edc3e084c309ce) (w 0x25fe3e684950932 0x2ade00f865b0d29 0x10845258453009e 0x1e7c2b184bb117a))) (q (q (w 0x2ada55cc43107ca 0x108452584530092 0x10c425b84bb117a 0x108c01181608093) (w 0x12d44f0874f010e 0x1abc27b85cf08a6 0x2ae402483e10d1a 0x1f042d7861b0a6e)) (q (w 0x125424c87710f6e 0x136c1d440498862 0xd743da4ab789b2 0x5dc55dc7291573) (w 0x2afe3a78abd82d6 0x2b0e2188ac189de 0xf9425d85390e9d 0x2b1e2c58ac58f8e))))))) (q (q (q (q (q (q (w 0x97414483750f69 0x109c21985c30dae 0x2b1c55f8ac989de 0x25fc3dd8ac30f92) (w 0x1d3a4bfc7bd0f76 0x1084277815782ae 0x1f1c563c3e50976 0x12da565c4310056)) (q (w 0x13f4227856d07be 0x29a42ef4acd8cfa 0xf94303845714d3 0xac2cb87c70752) (w 0x2b3e3e187b90aee 0x2b3c56084e91591 0x1eec56187c90f76 0x1f3c4bf87cb0f7a))) (q (q (w 0x22f428b85ae89d3 0x1f1c1f2855f1496 0x2ab424c85770056 0x1ca427287cb0f92) (w 0x130c3358693098e 0x126424a87b70f82 0x181c22b8a569497 0x295c55783a894af)) (q (w 0x12fc26387291496 0x1c044bf87cb09d2 0x1f0c3dc83f1093a 0x1ef43dd87cd0f7e) (w 0x124c52043f18f9e 0x1afa274c7c90f7e 0x29fc3df46bf8cba 0x25fe3dd87c90f9a)))) (q (q (q (w 0x15dc52d84750c25 0x12fc3df85c912fe 0x17f42f58aa492ff 0x1f3c3db87c1082a) (w 0xac3e383e50f92 0x10563e587cd0aee 0x1f1c19c81f11279 0x1f0455283e50966)) (q (w 0x145426084c30f6e 0x296c3d985eb14a6 0x1f2c2d084150ace 0x13a426184c112fe) (w 0x1eec3e687bf0f92 0x1ca220ac4930f9e 0x29bc3da817f06be 0x1b5c2e182870512))) (q (q (w 0x13b427584270866 0x11cc4e944e98f9e 0x11ac1f28a688b43 0x165c3e383a90c0e) (w 0x1f0c3dc85770056 0x1f0c56689bc8bfb 0x274e55f84ec92ff 0x274a525c28714dd)) (q (w 0xfc43e787bf0926 0x2aac2d0861293a7 0x294e24987cd0b92 0x1f2c3de85fd0f75) (w 0x294c3e58aad0f9e 0x130c26084c70e52 0xfc420a89d3097e 0x1f3c3de87bb0f7e))))) (q (q (q (q (w 0xcce19984bc87e3 0x108420f86931471 0x105624c84e50cd6 0x15122fec1850e01) (w 0x1516275842d0852 0x1f2c4e9c5ed0c79 0x1892529c5770056 0x295e2a185b503d6)) (q (w 0xb92534c5ed0c81 0x6e405a80bb0602 0xebc0f381d513c2 0x16d4081851f0b06) (w 0x1abc29b84fb0b5e 0x19ac34687c50ce2 0x12541f08acd0972 0x10c452089df0932))) (q (q (w 0x1f2c33e844f14a6 0x1dc426287c914d2 0x1f343e387c10f6e 0x294e2bc863c816b) (w 0xfc4552c4c514d1 0x22ec47b4aab8f9a 0x1c040c581890f6a 0x13c4263849d0e52)) (q (w 0x2ae247bc16309de 0x184c26f874f02ee 0xe743e785c9155b 0x2aac5528577073e) (w 0x12421884ef11ee 0x29fa024c7cd1482 0xe7c2e486130aee 0x12fc21888f71556)))) (q (q (q (w 0x1f3455287cf0092 0xe741cf8aac8093 0x29a43e783f10b16 0x2b2253fc7cd0b92) (w 0x29a43e74aab8b16 0x1f343e48a7f1556 0x6c5414a7f8f8e 0x1d3c093815b02ba)) (q (w 0x10cc36b81890e52 0x1dc43e0816309de 0x161635d85849507 0x2aae1da854b0a59) (w 0x2aac3e284f5154d 0x156428187c907e2 0x196a553c7b90b92 0x29a45534aad810e))) (q (q (w 0x1a2435d87cd07ca 0x2a0c53f8ac70852 0x126424a849d0e02 0x1f3402487b70f82) (w 0x1f3c2c584e88d77 0x29fe29a89aa89d3 0x13a42f686230c7a 0x1512274c4eb084e)) (q (w 0x1aec27487c714d2 0x1f243e687b70f82 0x24643a744e98092 0x1aee1ae87288a8b) (w 0x2a0e0c2817b1575 0x2a843e383e50829 0x130c3db87c10b16 0x105626287cf0982)))))) (q (q (q (q (q (w 0x1d3c3da807d11dd 0x6240c587b30dae 0x13143e780d70ace 0x139c24984c70e52) (w 0x10543e6849d0e02 0x1f2427487cd0b92 0x284c38040d78092 0x10cc36b8189031a)) (q (w 0xfc40b184f1084e 0x2a8428187c51556 0x1f3c2e487b90b16 0xe7c30944158f9a) (w 0x1f3c0b18a1387e2 0x1b5c0c48a129543 0x1f3c55084f10866 0x170c4f881069427))) (q (q (w 0x13c421384330dae 0x105450987011506 0x12fc3e687cf0b92 0x13a426284c70e52) (w 0x12606b80490f92 0x13f406bc3b50a59 0x16bc29a85370f8a 0x10562188ac70f8e)) (q (w 0x12ea274c5771596 0x1d3c34783e10a72 0x1f1c3e784fd0f8a 0x29643e48431158e) (w 0x23dc3e383f1073a 0x13a421887b9158e 0x1f3402487cb0f92 0x17e4180862487e3)))) (q (q (q (w 0x16d40f381d50372 0x40c29b83af0a3e 0x1f243b887c10f8a 0x40c27e8a588207) (w 0x1a3433886af09f6 0x15dc2c185810cd6 0x1f1c05a839d082a 0x1edc3e087b9158e)) (q (w 0x1243e584950932 0xfc43e484310f9a 0x40e1ce8a58816b 0x1d3c09686a308a9) (w 0x2b1c21484bb072a 0x1edc3e083e50f3e 0xfc627e8aaa83ab 0x277c50080bd08a9))) (q (q (w 0x1abc27d851d0832 0x10a41ca868d0d46 0x18f430d854509de 0x163c2bb87b70f82) (w 0xfc43e2858b0f9e 0x12540ea87c70056 0x16fa1cac7cb0932 0x1d3a1e4c3cd0792)) (q (w 0xea422186d702ea 0x1ee433e897f08ae 0xf4c2e043f18f86 0xfc435984158b86) (w 0x7543e387cb1592 0x2d41ca8499092a 0xbda05ac7cd0092 0x28e420f41d58632))))) (q (q (q (q (w 0x40c56643958842 0x2902081c7b909fa 0xa242e243f1816a 0x162c32187ce88ab) (w 0x165c3e744e98aee 0x117c23183a90c7a 0x14e62bb87c30f72 0x1f1428b81570849)) (q (w 0x118c29c86231556 0x13cc21684290d42 0x12ec2af84eb017a 0x1f1c1f2879f09da) (w 0x1edc3e0857709d2 0x13ac213897e82af 0x1f2c3e680b502ae 0x13a61f887c90092))) (q (q (w 0x1b5c20a82870a89 0x13a427684eb0866 0x2d41f887c902ae 0x16fa274c7cd0092) (w 0x1a8423186230a6a 0x2f4213842d0852 0xf943cf84bb09d6 0x1f040ab84e90f8e)) (q (w 0x2d402487cd0f6e 0x15b2024c3f10f92 0xd7c53740b589fa 0x131c394815786c2) (w 0x12426287cf07e3 0x13a622b85de8093 0x181c274451788ea 0x151630485e08a73)))) (q (q (q (w 0x135a2c0c2350b81 0x177a26bc6890d52 0xd540084671889e 0x1a8e144837c8d1f) (w 0x108c20f804d07dd 0x12602487bc8d53 0x14ba359c9550235 0x28923e6c533079a)) (q (w 0x101c52c48f791f6 0xaea4bfc4fd016a 0x243a15dc3410596 0xdc21e8c3d107ae) (w 0x19024f8c26f0626 0x27c454a4a138c3e 0x190c32085f90bee 0x15b410785a49473))) (q (q (w 0x10ac52a4aa18aea 0x12602487be8857 0xcd2553c2b305e9 0x10445464aaf83e2) (w 0x29f2546c56d0aea 0x10c42774a7d9416 0x2aee01b81de9573 0x14b255fc5970c95)) (q (w 0xaf255dc52f1576 0x2b0617d82f90592 0xbf4563c4930c69 0xdda564c37309da) (w 0x292c2244acb85fa 0xea2525c5c10b7e 0x12841d44acd8a9e 0x153406b4acf894a))))))))) (q (q (q (q (q (q (q (q (w 0x2b46194837c81af 0x2306239840d1181 0x2b4e1cf854f1381 0x15242e0860f1569) (w 0x29ba55ac58b132a 0x16441d44ad585a2 0x1ed40b586ba95af 0x124c21888d109e2)) (q (w 0x2af421384f08d77 0x124c2c585490b7e 0x2b661948636957b 0x8042fa82970ba1) (w 0x1dc43e086770cba 0x17d62f9863c8403 0x14ec1008047099e 0x15842d785b3044a))) (q (q (w 0x15e41f483e30876 0x1f043e488450862 0x8063e384f50f6e 0xf8e307831b0c65) (w 0x18441d18a851495 0x152451989c10bd6 0x2a2a21dc7cf0f86 0x10c44a1453b87be)) (q (w 0x2b4c21d46778f92 0x1efc3e784c50f86 0x124221dc0490f7a 0x18d417c846f0a52) (w 0x211619080f70c6e 0x1242545c31b0c69 0xb6430a4adb889e 0x1d3c21d867695bb)))) (q (q (q (w 0x1243de87bf0f9e 0xe8c4c18a588877 0x2a7c1bb46778f72 0x170c12e82890f6a) (w 0x1ee433b83a90b1a 0x1f2421384c50f86 0x250c21986d70862 0x246233bc7bd0092)) (q (w 0x2b4c33b8a171512 0x250c21384310f92 0x1f0c3a7843b0a02 0x1efc3de87cf0092) (w 0x1ed40c384ee8877 0x29bc22282850dae 0x183c213840d1496 0x28cc2e085bf097e))) (q (q (w 0x1efc2c58ab50a92 0x183c53746778092 0x1f241f88ac29233 0x1ef43df843b0cee) (w 0x10ec1f887be8cef 0x8b448c49438f7a 0x101420385c3132a 0x162c2b68a590ade)) (q (w 0x17f43da49198f72 0x246456187c88bfb 0x10ec33b89430a02 0x2a6221dc0490f7e) (w 0x1f1c3e486778862 0x13c2be86869233 0x15942af83af075a 0x15243e284f50a3a))))) (q (q (q (q (w 0x11442298a011232 0x1dc43db87c10f3e 0x1f1c1f287cb0092 0x246629a87bd098a) (w 0x15dc2bc8a4b0f91 0xe8c2f586110c7a 0x1f0c4e08631073e 0x1ef426287c70092)) (q (w 0x10ec3df87cf1232 0x7fc229865a9287 0x159c02387b30666 0x1edc3e084c30982) (w 0x1ef20ffc5650ee2 0xcce4a187bf07e2 0xccc3de843b1589 0x114454043339286))) (q (q (w 0x1b5c22184548877 0x28340c281830f6a 0x152456784a90e02 0x1f0c3dc8a410f92) (w 0x131419984930092 0xfc452044558f7a 0x124c3de85490f92 0x12422a87cf0666)) (q (w 0x1aee35d83328acf 0x12435d8abd0f91 0x115622a87cf0666 0x109c218890f0f91) (w 0x115622a874e8d77 0x115428184830a59 0x1efc19987b90ace 0x170c0c2810688ab)))) (q (q (q (w 0x12a436b858d0e02 0x1f242138433159e 0x13145068a4109d6 0x124c02487c30f72) (w 0x41e3de87bf0666 0x296c2b3ca8309d9 0x2b3c25485910e02 0x1efc24987c30f72)) (q (w 0x41c3e7862b0f7a 0x159a3b8c0490666 0x14741d783ad03fe 0x24641f284f50f9e) (w 0x1efc29a87710f8e 0x11543e284a90e02 0x1243e587bd0926 0x2a0c27847718666))) (q (q (w 0x1efc08387cf0d76 0x12424984a90e02 0x171a083c7710666 0x109c3da86d70512) (w 0x283427581850306 0x1c043df84c50402 0xccc02484930952 0x13d42af85770ee2)) (q (w 0xf9422a87c50f96 0x8063de81070f8e 0x12a438085670f7d 0x8043e783330926) (w 0xeb40ff42018092 0xcce27a83e5075e 0x148c216801d03fd 0x804199841f084a)))))) (q (q (q (q (q (w 0x41c3e383e509ea 0x1ef43df84550f8a 0xf34248401d8f96 0x109c2e141078cfa) (w 0x8063028a8a83ff 0x10cc2e182870dad 0x11fc2ef4333884e 0xd6c0bf87b488ab)) (q (w 0xb440ab8a6f0e52 0x159e072815a82af 0x12a43808a1f1419 0x1ef424987bf0092) (w 0x181415685e28d77 0x1aee35d87ce8daf 0x1f22380c17b09d9 0x124c3df8a411566))) (q (q (w 0x7435d80490c02 0x2b3c35d87bf07e2 0x1ef402487c30f72 0x18f421389aa87e3) (w 0x28cc2f584c509d6 0x12452087c90a92 0x1aee3df84c507e2 0x16bc3e385770205)) (q (w 0x15243e484310cee 0x131400e80490a6a 0xf0420f47298f7e 0x118405e86a1085a) (w 0xf943cf857d1402 0x18f42bb81030f8e 0x1edc3e086310bd6 0xfc4024801d0b92)))) (q (q (q (w 0x1ca435d87bf098a 0x19c6338879e8207 0x1ec227fc7c709fe 0xa4406f82ed05ca) (w 0xbf41f885e3020e 0xc9c2fe4107803a 0x17f64b38a6f150e 0x41c22784b707be)) (q (w 0x10c433b84ef0f8e 0x1f3c3df84c50f92 0x1241f886350a6a 0x10642fe84ee820f) (w 0xf7c2b684f30a3a 0x19f4015844f096e 0x18d4083854f09fe 0xfc4024801d0f72))) (q (q (w 0x40c3e287bf098a 0x131451d85350f9e 0x18c2015c7cf0f7e 0xfc4024802b1476) (w 0x1ef43df87cf098a 0x40e03680a48057 0x137a083c15709dd 0x41a2feca2106a6)) (q (w 0x180431a87bf0862 0x124015801d07e2 0x15243dc84fe820f 0x180431881070f92) (w 0x124015801d07e2 0x162c1998ad489ff 0xccc27f87bc8667 0x41c3e4815709de))))) (q (q (q (q (w 0xac30086350f7e 0x41e024801d07e2 0x12fc510823b15a9 0xac3008635020e) (w 0x76024801d07e2 0x35a015c2b31449 0x8cc10d404989fa 0x55e2a481e2820f)) (q (w 0x173c2ea82c30bfd 0x163c14385c28587 0x18dc1908aba8667 0x13fe335869287e3) (w 0x197233ec39f09bd 0x147a135c26b04de 0x17ea0e6c53f039a 0x26e2137c68d0d86))) (q (q (w 0xc0c0dc45fb880e 0x115c30185de8607 0xf442d083a88d27 0xabc2f145a18b16) (w 0x1ca620389be8d77 0xfc2150c6810541 0x153431846818a92 0x1ee6235845c8ee3)) (q (w 0x1efe29683d7145d 0x1f061d185970c25 0x13c431485ad06ed 0x1f0e07881168b5b) (w 0x1eea3e2c29105e9 0x183c31a401d803a 0x165e2cb8ace8f8f 0x2a1c537860f0c65)))) (q (q (q (w 0x230431847c9850a 0x39417247cf8c96 0x246623a8614921f 0xbda4a1c2d90c65) (w 0x13f42f049b9890a 0x27061eb8556937f 0x285e2fc85f71529 0x189250fc4fd145d)) (q (w 0x31c0d14a4b925a 0xd4c39540c78066 0x296626284c70fda 0x8a420084690589) (w 0x8a60a5814903d6 0x1faa162c1f10491 0x8541a04a5b862a 0x2a0e24e8a0c9503))) (q (q (w 0x962543c4fd0ae9 0x12743f54a8984fa 0x15042a18a949517 0x2ace1f287da8a83) (w 0x196a55ac31506e5 0xdca55ec12b025e 0xb1c3204ac3861e 0x98432b4ac586e6)) (q (w 0x4c432c4ad384be 0xffc2c44ad5825a 0x2b86186837295bf 0x2b8e12f82610371) (w 0x2492572c2cb0681 0x2b9e3f080150022 0x2b9a574c27f04a5 0x24412c4ae78016))))))) (q (q (q (q (q (q (w 0x2bb6140825695d7 0x96a577c27b04ad 0x7fa327c2590c9e 0x10241f94af18aee) (w 0x2b9a579c5750ade 0xd641aa8ae78fc2 0x2bc1ed89fe95eb 0x2d427e8a8e95ef)) (q (w 0xab430285e0951f 0x290e52189ea95f3 0x26f257dc2350b85 0x8e403a4afd8822) (w 0x4a44b4407582aa 0x2c0605d897495ff 0xc1449684a90e21 0x5f60be87229607))) (q (q (w 0x2572582c1c70495 0x10142244b0784f6 0x8d4165836c9613 0x2c3606281a69617) (w 0x17a42ef82cf0571 0x237622d88dc961f 0xdd2588c2130575 0x76417c4b1384e2)) (q (w 0x6940d1825a962b 0x2c6611985c0962f 0x1c3a58dc1df0a65 0x2c0c3ee4b1d830a) (w 0x15d4083856c9607 0x2c7e1da83a8820f 0x25ca590c1e31581 0x1b6a0e9c1d30396)))) (q (q (q (w 0x257c44b4b2384ce 0xdfc27f83b0964b 0x2c9e14d82e289ff 0x2b72120c2410669) (w 0x8ec2d246498c92 0xbc01885329653 0xcd40e387c49657 0x152429747c5848e)) (q (w 0x2cbe2f68976965b 0x78a598c2930669 0x13d42e84b338a52 0x2cde300869a966b) (w 0xb2c2b9833d0571 0x15ce2c8864b080e 0x3342b9838b159d 0x2ce630085e10bbe))) (q (q (w 0x70c28885fd0571 0x3342b985171672 0x15ce30085e10bbe 0xb2428783510f35) (w 0x15cc31a86311216 0x17842ef838b019a 0x10242ba45738c02 0x22c36845fd8ade)) (q (w 0x1ec3714b3980fe 0x57a59ccb390eb6 0x7441254b3b8116 0x2cfe21884f0967b) (w 0x1b725a0c4c50971 0x2d0e409875502ea 0x2d163ad81250e69 0x163c2b74b478fea))))) (q (q (q (q (w 0x2d2e11d856e9693 0xb243cd890b041e 0x1154318850f0c6a 0x17842ef838b019a) (w 0x10c4132880e969b 0x1d525a7c5af0b62 0x207a5a8c80f0116 0x1ab25a9c6f304fa)) (q (w 0x2d5644980110016 0x1e6a5abc2770015 0x2c3bd4b5984ee 0x94a5adc7fd0022) (w 0x4400581a50346 0x1d8c0084b5d838a 0x2d863b1800a96bf 0x2d7e5b08b5f0d31))) (q (q (w 0x95c129805709c5 0x2d6e00a8b5a89c7 0x2d7a5aec01516b9 0xbea5afc763002a) (w 0x543bf4b6181ee 0x2d8e40b800b0022 0x23ee2f0883511f5 0x17042e2840f12dd)) (q (w 0x2d9e1f2881096cb 0xcb25b4c22f0681 0x2c1a5b5c2c905d6 0x164c2b74b6d8b32) (w 0x216a5b8c20b16df 0x1d225b9c433087e 0x1be25bac4c5098e 0x1c3a5bbc747093a)))) (q (q (q (w 0x1cb25bcc871093a 0x17025bdc7f9098e 0xf9420f4b7d8b16 0x2e061f2842096ff) (w 0xbea5c1c3ab0849 0x13544394b8583ae 0x21725c3cb750e6e 0x85457949ad935a)) (q (w 0x29c62f58a709713 0x1d9a4b2cb8712c9 0x76c12c4b8b8af2 0x81c5af4b8d9656) (w 0x24404781a2971f 0x1d645c7825704a6 0xb40198258971f 0x183c1b08b5e9723))) (q (q (w 0x1314263876f0e46 0x2e565c88b0c9727 0x2d225cbc2f905ea 0xf5c2a94b998416) (w 0x18da5cdc6330c6a 0x185423a839f0aa6 0xe7422645539736 0x8ec5af444b8896)) (q (w 0xf9409084bc889b 0x2e7e1d18448973b 0x1d725d0c22f04a5 0x94a5d1c76f098a) (w 0x16c25d2c233046e 0xa1c5af4ba78a6e 0x2eae2ec85009753 0x17025d6c2d91329)))))) (q (q (q (q (q (w 0x1dc12b4baf8a92 0x2ece26384ee9763 0x1d7c3ae8bb582fe 0xd841ad87230eaa) (w 0x165c3254bb7884e 0x18d22cbc7630eb2 0x2d7c5dcc60f05a2 0x165e31585969777)) (q (w 0x1c8c1ab8ab10ea9 0x1d7c2cb84bf156e 0x1d8c3ac854f16be 0x18ca2cbcbbb0926) (w 0x165c5af860f05a2 0x2ac61f2875c8b2f 0x12ea2f3c5e70ed5 0x12fc2764bbb87ca))) (q (q (w 0x2efe22283a8977b 0x23325e0c1fb0ac1 0x1d7a5e1c3d70796 0x8cc5af4bc5917a) (w 0x13f405a8575178f 0xabc1178b5e9793 0x2f2c1dc86989797 0x116c34c4bcb80c2)) (q (w 0x17a45e7c3b9179b 0x2f2e27e80611796 0x177c3b785eb0c7d 0xed41d484570a72) (w 0x2f2c2b785fd0aee 0x2f2e27e87630eb2 0x115c2ef860b1791 0x23ec17b4bc989fa)))) (q (q (q (w 0x155c55d82ab17a3 0x1644522848d16be 0x85c5e483a90b1a 0x2d411987630eb2) (w 0x123627e8bcb0aea 0x2f3c5e48ad71489 0x2d427e87630eb2 0x2a2246c48d1796)) (q (w 0x9341238b3904ba 0x12361da848c95af 0x2f125e3cbc70169 0x1dcc3b4875b0756) (w 0x2f1c1ef84050812 0x1d8c3ac83a90bfa 0x13f424686050c06 0x2f3c2ef4409876a))) (q (q (w 0x24f2204c4fd0812 0xaac5af8593045e 0x13f430085730bc2 0x13f424485de978b) (w 0x1f341758636978f 0x180c1d483cb0a9a 0x2d7c10885fd178e 0x10243b187590556)) (q (w 0x15ba5e3c4fd091a 0x181415c8a0f089a 0x3c00384fd0eb2 0x2d345e3848d0812) (w 0x113624684fd178e 0x1d8c3ac85fd163d 0x2c7e27e844d106a 0x181458f821116bd))))) (q (q (q (q (w 0x1234204844d0bc2 0x152c1d4440989fa 0xe74547444d8b1a 0x1236304844d0aae) (w 0xaac2f088350c0a 0x84405a8b1b16be 0x1d640038061042e 0x102446684fd0ec6)) (q (w 0x3340ed8698951f 0x2be42ef85e10436 0x76c10d4b1f8c0a 0x178406682ad0d32) (w 0x182c2464bc78bbe 0x15ac5af8b1f178e 0x14cc3b187590466 0x2a3c20488cd09fa))) (q (q (w 0x1d441858624891b 0x2b5a2b5c76d03ba 0x152c1d484050816 0x1bea56bc7630eb2) (w 0x2b5c3df856b0236 0x1d3c58d8b2b0052 0x7c40e388cd0a6a 0xb6c2f5848d016a)) (q (w 0x182c52280c705ee 0xb543ac86090ec6 0x6fc58f8bc7059e 0x13f42048533151e) (w 0x15ac0ed8bcc8ad7 0x2f1c3058609148a 0x14cc3b181bf163e 0x15ae547840909fa)))) (q (q (q (w 0x3343a6c74d0d31 0x1d7c5c984b695af 0x178441a86170eba 0xf7c547844f15ae) (w 0x18e4107848d016a 0x13f4299856b16be 0xad458d4ad78812 0x1d36299874d0012)) (q (w 0x1d3458fc45b0bd1 0x2d7c1078a8f0416 0x2e4e20484fd0ad6 0x91a5e3cbb70b85) (w 0x2cac05486d104ce 0x2e4c1e983db0d32 0x18045e387690aae 0x17842f48ad70ede))) (q (q (w 0x82c107874f0e9a 0x15ac5af822d0462 0x71c0f88a8f091a 0x102446684fd0a66) (w 0x1bec18582e2891b 0x8fc58d80330236 0x15ae3a88533038e 0x97421a80a90da1)) (q (w 0x1543ad85b10b5e 0x1d3c0ed86991316 0xaac16482cd0ad6 0xf6c30485e10522) (w 0x155c3df8b5f07a6 0x162c2c9876d0ed2 0x14cc29a8763178a 0x15dc2ba8409119a)))))))) (q (q (q (q (q (q (q (w 0x15627e848d0ade 0x15bc02a85fd1651 0x13a202ac4fd091a 0x2d242268b5f0c16) (w 0x23343b1875900aa 0x13f4246856f0812 0x2d7c157883480ab 0x1d8c3ac8b49089a)) (q (w 0x12342b78409119a 0x287a274c05509fa 0xea22b5c39f0c06 0x164c2b58a450a9a) (w 0x33415785df16be 0x102446687630eb2 0x13f424685fd0ade 0x185a02ac4e900aa))) (q (q (w 0x1692157cb5f0b26 0x153415781bf0c12 0x1542f088350752 0x12342b785fd09d2) (w 0x1d6427e8409119a 0x17c0a240558ec6 0xd9c0df8368855f 0xda61418b5e86cf)) (q (w 0x2982204c31f05e9 0x13d4291448d830a 0x15ae09484ba89d3 0xb3c2ed80cd0579) (w 0x1d361f288ac8c17 0xbda466c2cf05e9 0x1641294a1f8c16 0xbd406282bc80b3)))) (q (q (q (w 0xeec2484a8f85f2 0xd641aa8b5e95af 0x241610b89049727 0x2d7a02cc05904b1) (w 0x1543b54bc5850a 0x5942b34bc98eca 0x1b440c3875e9797 0xa1457348f391e6)) (q (w 0x2f3e1418ae6979b 0x1f625e9c0d3023d 0x20432d4bd58116 0x5fc1ba4bd7808e) (w 0x140e1c6850297b3 0x1922063c38b018d 0x14442d1464988f2 0x23ce4798b428b47))) (q (q (w 0x1ca22fdc3890bf5 0x543cd47298716 0x2d0e0e08b6c8f37 0x2e125b6c20b15dd) (w 0xdbc5814b8581f6 0x1136288844c9607 0x1a82522c9591489 0x142c13746a18706)) (q (w 0x2e6e4af8b9a84df 0x2a52422c4a11089 0x141c2a04a958a12 0x285e2848a168a83) (w 0x14f20e9c19b03a5 0x1c04b453d8a0e 0x1841f94095812a 0x1e6a04bc56d0ade))))) (q (q (q (q (w 0x704583479b838a 0x2c460078b10960f 0x1f225edc1851569 0x197c04647c984fe) (w 0x5ac3a4408d8caa 0x1ff45ad465f9106 0x20d430b85e096b7 0x1d4c50187b297bb)) (q (w 0x2f7e27a851e8f67 0x2f8601b852903c9 0x143c11d8b5d14dd 0x1bda5f1c5c50b86) (w 0x1cd25f2c8610866 0x87a5f3c6cf0866 0x2fa612980590466 0x1dfa4b7c39d12dd))) (q (q (w 0x9625f5c013002e 0xfca5f6c077038e 0xb2c17b4bef880a 0x2fce288809697e3) (w 0x2fde2868bf5874a 0x78a5fcc31714dd 0x17025fdc2bd0012 0x25725fec50f0a22)) (q (w 0x24c12c4bff83b2 0xb417c4c0180b2 0x25be4b785549807 0x6ea602c1d91735) (w 0xaac15a8b630412 0x7140d14beb97d6 0x301417c4c078022 0x17602e84e29813)))) (q (q (q (w 0x155e29787cd0aad 0x86a3e6c0f90349 0x302e2b7856d00c2 0x2d4030822d0435) (w 0x15243194c0d927a 0x30460eb81a2981f 0x304e373843510a1 0x305631982cf05ed)) (q (w 0x16962b785fd0b49 0x4460bc015162d 0x306613b81c516ae 0x2d5c00880150d55) (w 0x543644b5784ee 0x306e44b800b0022 0x2f1a60ec3e50979 0x30c09f4bc78b32))) (q (q (w 0x30861ed8044983f 0x308e1a2834316b9 0x23ea612c0f705ed 0x17b444d4c278566) (w 0x2d52614c8971126 0x54364884d0bda 0x1b26614800b0022 0x30ae13e80931831)) (q (w 0x2c00880150351 0xa9c3cd4c2d8a1a 0x30c600a81a2985f 0x30ce45985ed115d) (w 0x2a8261ac5370c49 0x2a861c683890732 0x13ba61bc0e30cb5 0xd3c6174c39887e)))))) (q (q (q (q (q (w 0xa0c6174c3b8682 0x30fe07c82f6987b 0xacc553803305ed 0x310e31784909883) (w 0x32e1dd80cb0921 0x300a622c3e50eb5 0xa9c30a4c03805e 0x15c4d046158566)) (q (w 0x75c12d4c478682 0x312e11a80589893 0xbda626c2b1187d 0x1d7a627c3410186) (w 0x8dc2b74c5189aa 0x311425d4c538b4a 0x25be4b78b64988b 0xbda62ac1d905e9))) (q (q (w 0x123c2994c57985e 0x12e4538864098b3 0xd141a18b5e94e3 0x31764c185c298b7) (w 0x18da62fc0550ecd 0x1702630c6331232 0xcac1428c638476 0x14c416a82ef185a)) (q (w 0x123c31b8a330a5a 0x30b2632c549090a 0xc6c6164c6785a2 0x31ae195863498d3) (w 0x1c5400880150dfd 0x1b2a636c7150016 0x222c00a80110016 0x31c603e88ec98df)))) (q (q (q (w 0x31ce00a800b0349 0x31d617b82d1038a 0x1e1a63bcc2d17b9 0x215400a80110016) (w 0x215c0e887d898f3 0x31f6092873698f7 0x2f0263fc15d11da 0x152455d4c8189ea)) (q (w 0x32160fd83349907 0x2ba45374c878536 0x2d6c4c78c6f190e 0x24ec5aa81a50692) (w 0x2c0d18c2d0f36 0x186459280150022 0x2ba61ab835b038a 0x68c57482f515cd))) (q (q (w 0x443cd80150016 0xd6c0e28619164a 0x13d44344ae986ae 0x21441f288629913) (w 0x31f60998c7c9917 0xd245ad8bc117c5 0x13d42db85b90aee 0x2c35685490d56)) (q (w 0x1e6c49d8011002a 0x16646378c2d0a22 0x16de57483250b16 0x94a5f1c3e513dd) (w 0x6940d18a6f0f92 0x540e280110016 0x2ba419285110b32 0xd245ad47c98b6e))))) (q (q (q (q (w 0x8fc55d86ab1902 0x24ec35685b70f92 0x1e6c00a800b18de 0x162c2cc8c2d0022) (w 0xc7c19285110aee 0x74459345b795d2 0x2d541a48b5b0f93 0xbf40d386ab1276)) (q (w 0x714616831f15ce 0x2d52640cae9064a 0x3236485893b0f92 0xc7c57382fd0662) (w 0x323e5748325185a 0x221c64783490ff9 0x2ba41928c810016 0xd246468b5a9903))) (q (q (w 0xbf46408011110e 0xc94616831f15ce 0xde42e04c8195d2 0x16dc64080150a1e) (w 0x8fc6418ae9064a 0x2ba41928c2d063e 0x32065fe8b5c8b6f 0xc942db8a6f04fe)) (q (w 0x79402c45b795d2 0x16da574c1bb14df 0x288c38245b786b6 0x2c48e4c8d8ff2) (w 0x95a647c011002a 0x3246003802f043e 0x324e09481330e45 0x1c5a64ac1270e59)))) (q (q (q (w 0x1b9a64bc1d101ca 0x6264cc16d02e2 0x21dc6474c9b8022 0x7ec0e88246991f) (w 0x21ac3fb87db10d2 0x327e00a8b54993b 0x1ffc3a9807b1679 0x1ec1244ca18db6)) (q (w 0xab42a24ca383f6 0x2dbe1078b6e994b 0x94a653c1f1048d 0x9941ba4ca9846a) (w 0xc140b783729957 0xcdc0278202995b 0x3d40d24203866a 0x22c4284caf81e2))) (q (q (w 0x32ce045824a9963 0x32d63ee892d05c9 0xdc2658ccb102b9 0x27c0214cb7925a) (w 0x143c318409f87aa 0x22ec40e4cb98a26 0x3c15c48bb9362 0xe2c1cd8a449363)) (q (w 0xc9c63c4cbb871a 0x32fe15985e2997b 0x2e92660c1bf065d 0x10dc52a4cc383b2) (w 0x1344267804694ab 0x286624c8a18998b 0x331e0ee80f305f1 0x1972664c5c9151d))))))) (q (q (q (q (q (q (w 0x311a184c3090602 0x2f43504c478426 0x333620185869997 0x262c667c21704ad) (w 0x256e047895a99a3 0x13b2669c309008d 0x19746628cd59426 0x335e56183731432)) (q (w 0x193266accd506e5 0x19a42c24cd9825e 0x2ebc1198b648b0b 0xcdc16f815a8cd3) (w 0x337621984ee99b7 0x94a66fc07704b1 0xc9431a4ce1838e 0x10fc5234ce38c0a))) (q (q (w 0x3396074864c887f 0xcda673c3c50d0d 0x1a8425c4ce9824a 0xf6c1ea85c499d7) (w 0x45401483d899db 0xf6616882d70232 0x17fa677c02f03c9 0x282c2e145ff88c6)) (q (w 0x214074815e99e3 0x2b4c095812f0c9a 0x5dc486837519b6 0x336c17f890c99b7) (w 0x148c0fd84fa99b7 0x3ac00d8023049a 0xa64569866d0cc2 0xb8c1738b270526)))) (q (q (q (w 0xf0c2a340eb83a2 0xea22a3c51f0a46 0x19862e189630822 0x13f460685b91575) (w 0x33ce170815e981b 0x33d6126815905d1 0x339266cc12b19b1 0x7244e54ce581ce)) (q (w 0x33de0f981f9039e 0x190267cc49909d5 0xa446424cfb898a 0x17442ff85d499fb) (w 0x33fe27e85728bff 0x1962680c25d0495 0xae2681c0850102 0x162c2e14d05819a))) (q (q (w 0x198623986609a0f 0x3426262813314e1 0x3422685c25f19ad 0x15c2684c1330f2e) (w 0x2b32686c22d046e 0x2b362e185c50b36 0x2b345dfc443177d 0xbd402c8b949a1f)) (q (w 0x154a5cac1d9162a 0x2e5a688cb9b059e 0xf5c31a4b9780b2 0xf8e1f1860f14ce) (w 0x13f4689c2ab0a89 0x162635f85889a2b 0x1afe2a584450b89 0x5740af802119b1))))) (q (q (q (q (w 0xbd268bc08b049a 0x23b268cc2cb05a2 0xf944d24d1b8116 0x347602d83f2934b) (w 0xbca68fc1c7151d 0xa92179c2cb07b2 0x131443842a58f4e 0xa408d43d9916e)) (q (w 0x3486131898c8f4f 0x30ea691cad50371 0x68c17d4d25827a 0x71400a800b0022) (w 0x8bc1b64d27985e 0x199409c436d8682 0x196457141398caa 0x204c49683728cab))) (q (q (w 0x91412c801c8ccb 0x34a612e8077038e 0x2ee0cf80bb0549 0x15c2152c4fd0bf9) (w 0xbfc5714d2b8b2a 0x2b2651d8ac89a5b 0x34be42d854910ad 0x2eba698c4d50e45)) (q (w 0x13ba699c23b046a 0x83c6954d3592ca 0x34de13183749a57 0x1bc22adc55b0ba1) (w 0x2dce5b986e30862 0x4269cc54916c9 0x10cc4274d3b85b2 0x34f627684f1098a)))) (q (q (q (w 0x34fe103827904ad 0x95a5eacbd50ea1 0x296c3814d41811e 0x26d43834a5b92fa) (w 0x1e2409c497d92fa 0x350e1078b48936b 0x31ce0e2801118e5 0x183c6a2c3270c69)) (q (w 0x352665c879b1a8f 0x4fa6a5cc2d1275 0x170a6a6c0150022 0xd440084d4f8b32) (w 0xd441a68c8e9aa3 0x20467289329aa7 0x12ec549846107f2 0x13bc27683c50972))) (q (q (w 0x355609384c702b6 0x11841fc808517ad 0x12e425d8a9308a6 0x131c27784ed078a) (w 0x19443314bd7824e 0xa1c3cd4d5781da 0x1bc42c586ee9ab3 0x20ec3ce8bd69ab7)) (q (w 0x357645487411112 0x357e4c68d2902bd 0x349e17b83191a4d 0x1b9a6b0c9591125) (w 0x224c64f4d639a6e 0x30b4639856e993f 0x98c03f82489acb 0x1bd418386d89acf)))))) (q (q (q (q (q (w 0x286e1328a1a9ad3 0x446b5c1a305e9 0x137c4914d6d8016 0x21826b7c3a5074e) (w 0x1e7a6b8c84f148e 0xd3c0ca4d73898a 0x214c6aa87349aeb 0x1d6c3ec88250f0a)) (q (w 0x33ec4304d77909e 0x34ba6bdc84f1af3 0x1b8c131843f167a 0x213c43087d9101e) (w 0x1314372443f9672 0x13144084d2f8dee 0x35fe0458a929afb 0x2ae443687690e86))) (q (q (w 0x360e23d89549b03 0x1cba6c2c1631415 0x20445a88d879526 0x36142e14d898eaa) (w 0x58c6bd8d81050e 0x12a431a85eb003a 0x35fc39c4d858312 0x362e3af886310a2)) (q (w 0x740b189651b0a 0x36166ba823b0312 0x1dba6c6cb7309dd 0x35543e94d8f9592) (w 0x202c3aa88110e5e 0x36226c8c8150efa 0x364e00e8163140e 0x364a6cac3731025)))) (q (q (q (w 0x361417e8d750312 0x22cc523886c9aeb 0x2a142e14d8596e6 0x1ebc2f584ef084e) (w 0xa2e55c8d850516 0x1e6c542cc730681 0xa2e1a5828a9b0b 0x10fa6c9ccdd0da1)) (q (w 0x34da145c01d0516 0x18d41458d2f02c6 0x740b189130952 0x365e2628cdc8517) (w 0x208c4088d998dba 0x244c21f828b1b37 0xd02145c01d02c6 0xc9c3cd8c73029a))) (q (q (w 0x35d42548cb90516 0x25ac679824a829b 0x204c3ee86e704c6 0x2ce40a6828b8ebe) (w 0x5360ca801d02c6 0x32f431a85eb1af5 0x3c4065443f8952 0xdb2065c13f0012)) (q (w 0x32c16c836d8f36 0x36042a785491a76 0x12a465c89130c6a 0xc9c6a6836c8197) (w 0x12a465c843f0196 0x255c50140cb92ca 0x6240658d8a86db 0x740b18d75029a))))) (q (q (q (q (w 0x217c69086e28197 0x24320a6c7d9101e 0x10cc37a843f860e 0x365c3ed4cf389de) (w 0x1bda679ccf30db2 0x33cc45b87ed1a42 0x1db469086d099e7 0x1f6a679ccf30ea2)) (q (w 0x98c2628871131a 0x22dc4c687ec9a43 0x33cc69782631a42 0x2ce4145814d1b36) (w 0xc1c1b9414d82c6 0x1f64407885f0517 0x3486145887099e7 0x22543d48d550e8d))) (q (q (w 0x35d66908cd5108e 0x35d66ba8cd50fd5 0x35d44398a930e91 0x33543b64d758116) (w 0x36446ba8d7b8ede 0x624332896519e6 0x740b180cb029a 0x53666e86dc8197)) (q (w 0x32c6bac3530329 0x362e25984209b03 0xd026cdca931021 0x35246cecc731a9a) (w 0x12a46b78d4706a2 0xdb43af4d498312 0x213c0b18d5486db 0x1e14412875b10a2)))) (w 0x1f640c4873510a6 0x1f6c549872a9b3f 0x1b43 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,657604719695413264),(14,1425454),(21,8966153550553824026798),(29,544997684231815238),(35,15052993570294320398402),(36,1121529913650503881),(42,133606435250206),(44,96768768655499),(46,7158129430351393734795),(58,544755278406032920444406988938),(70,1582191371073917348503010435743750),(74,11678122127),(75,129758144512204),(79,114908562792582),(90,1094504467595583690),(93,282270278373146871828672757766),(99,116009685147786),(101,76169411027719140028981401),(107,136904701657289),(117,140212951839876676484306725434290480594968),(129,53199119357155448965939336),(131,8670987639222433071242),(156,1825580289944514897476308764278790),(160,12483526811),(161,125903880405126),(166,58033752440695175428702240),(171,9187564044322335940742),(190,702614870398582801),(204,80273610948643),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(220,14905419600110310195234),(221,873793445264703622),(222,873797843311214726),(226,13087703212),(230,544992186337779753),(233,2089335797133173826439968242941962),(234,824258249557745814),(239,100067236438150),(240,126456052433063),(241,126455515504774),(242,126456052375686),(244,891353100192596835057327996998),(255,132506990280785),(256,1121529912375042229),(257,10994736881930342875180),(258,10994736881380184383498),(269,837765199746654346),(270,8633918497494601515146),(271,1053944578930204810),(272,1053944579064422538),(275,901257829432717505183217172523),(276,1115162498626862568999740343115066684305809434),(288,265739869094273063),(309,123616834470152191827386402),(311,297140974714950986839901093940),(325,66524816007200),(326,8855306451275415290000),(336,14757656497436332810258),(337,11289920813158069854226),(338,1094503917571121322),(343,111612913737874),(348,837769598330101906),(349,8929066404872709161106),(350,1089973376486105234),(353,112434676557185976996888658),(354,94011465785358),(377,55617340025843423485542544),(385,1000285777286411092848921640994),(388,123617129618052973334986786),(409,1085496716772614289),(435,138551351525532),(436,869293696008462366),(438,702614323729915936),(458,12027736547206386761800),(472,1468216364308684806),(473,1468229558448218118),(477,126457260597382),(484,132506990485703),(488,1139543212648243401),(492,1135043453593067613),(497,76473745650164369412513973),(502,262466865186225991416331452422),(503,12175328519691929477130),(504,75264192600716640590872729),(505,13691871370),(506,15705137290),(516,1121502422369714342),(522,132506990485680),(533,563012082808250445),(541,2332724719933924086383570313297926),(543,544988885588303903),(549,16107839632),(550,72846525446946367144100034),(554,134156727894233),(558,133055135768722),(576,977397129965658290),(582,436884901674221593),(619,2515266406971510306941989988876316),(624,16913244316),(625,7158129430352400441490),(628,517972787932479526),(635,194620672491619),(636,194621209362531),(637,194621209395299),(639,30226244894692669781499910),(640,16242229475),(641,16242262243),(651,133605831155925),(668,139104530219221),(669,129207783759947),(670,2454431560583041301546289728946210),(672,2535600816102142132265419658395682),(674,1139544311555596466),(675,108807751488354105707266086),(680,136355549880550),(681,623997044361407791260415492276),(682,136355080093896),(683,1117024664487215270),(685,4280162598988328353835),(691,247715573772009497),(693,414381198463688733),(697,9335174031210683580598),(704,132506990739629),(706,2271899778577775211286597128749090),(707,2515288693821595292415957181939756),(708,2515296122368525333366585419956258),(715,1139547611097038878),(719,1135039063399415980),(720,76473450479740094625972418),(721,1135037413930541228),(722,9298240006267967209642),(726,36574175444400737622622240),(731,139104932995265),(755,9003029036946714148894),(759,544998782736703544),(762,563013182588420181),(765,1026942225639629000),(766,129207784546474),(767,112434676557185976996626482),(773,134704335896755),(777,9335169527061367455956),(778,9298262511619103187123),(779,1135043461982617780),(804,16443654365),(806,14351864145614343323654),(807,8633913992245169733770),(808,14499438098204019736582),(809,297135835857880420980431011864),(810,16616688747293212372292601787174699014),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,1134992876326101023),(816,72846193342493847952310448),(818,1116998272918749216),(819,2271889873848535090615370251567138),(820,623997044324487282614945054891),(821,14499591248083033849922),(822,3187043),(823,1139547611231617208),(824,73753441131984548331741263),(825,3186987),(827,4612194984016132972623),(830,121509726724252),(831,12012970026),(832,75264524642109967362801817),(834,80273610948709),(835,2028448957264014187361744988487686),(836,14647165200672710262850),(837,3318091),(838,14942313105852063088706),(839,1026926829456564363),(840,118761349242903),(841,136905506963669),(843,3187019),(844,80273610948638),(845,1099011914909311159),(848,34458075586179676921987090),(849,1085473625417711761),(851,86319984803870),(852,99740291233318485568880710),(853,1035908187906162790),(854,1089951383434608754),(857,534854176828931903333271257224),(861,1099011913835520147),(862,2271899778577775247328590166507564),(863,1085494517279621265),(864,1080944184179867760),(867,702641815480746012),(868,9298276038910189863029),(869,1053922586415644778),(874,15705358563),(875,1121529911972421813),(895,684627416971264024),(896,436899747295633433),(915,16645005533),(916,1026942225236975816),(921,436892596644823057),(934,9298212923638247186507),(952,1121530463137759433),(953,1121528814205984976),(955,869296443176206390),(957,837749804301860922),(959,864771402066083904),(960,5111781311226121239412233716990152),(961,50031738896413),(963,80273610948686),(965,80273610948698),(967,106114952691808),(970,837771247530205330),(971,12012970010),(973,125356406628524),(975,481935743771099215),(977,1085489020191482032),(979,65288783413194361027068039),(981,626472622171585122908373622984),(983,138550546104444),(985,6862972465189717540890),(988,133055471313042),(991,74962256293719262833090758),(992,9335169527061703000269),(993,7969714099905478418568),(994,6789226010295738425386),(995,1139547609419415733),(996,4243215040154167599151),(998,7158160953349493571718),(999,626472924513747514806054297794),(1049,133605831188693),(1050,133605831123122),(1052,9298244509318241714380),(1058,1121523315103948953),(1062,1134987379708313724),(1116,783705507583754289),(1117,8855301942176215605295),(1118,508960089509019718),(1119,6980165699),(1120,1026942225639678146),(1121,1117019159009239136),(1122,69518842983037269615321177),(1123,1117024659184681049),(1124,409860003831472150),(1125,9150422796067836272662),(1126,1103483076057931942),(1127,1026940025743884441),(1128,436897547735801887),(1129,544999334170386520),(1130,133606032556210),(1131,2028448957264014187371642338213922),(1132,1026940026280878283),(1133,4787213233618450788608549353701516),(1134,133605830647955),(1135,1058448728514674830),(1136,828762948495417479),(1137,508942495779250208),(1138,1080949679992873053),(1139,828762948696744083),(1140,101167352135703),(1141,6752310054181652938822),(1142,409860003831472142),(1143,3579078213603831308302),(1144,481917598943272974),(1145,12886081569),(1146,4464621021529240969264),(1147,623996742240588306150480822446),(1148,8965991420966902775942),(1149,9298276039463032791218),(1150,126457864577158),(1151,1085497268139057325),(1152,70124154677265752803598426),(1153,1062978716085379211),(1154,1062978716488294539),(1155,247715573772001294),(1156,436879402505281550),(1157,837771247731761298),(1158,53330676482079),(1159,252231819058208793),(1160,1044962122311065775),(1161,136904768422041),(1162,1139547611231568050),(1163,86319984803898),(1164,1135041812513890484),(1165,86319985066042),(1166,80273610948704),(1167,76169447916704787734986908),(1168,1040432131049119914),(1169,16980418780),(1170,819735405792378934),(1171,792729753295634571),(1172,1040432131183337622),(1173,136905573728409),(1174,1116998272918749241),(1175,869297544836096124),(1176,8523422688884007772335),(1177,14315123807345938333762),(1178,16309330098),(1179,1058448728581857446),(1180,1062978718233223343),(1181,1139547611231699122),(1182,1094504467595583658),(1183,1040432131049119886),(1184,1139547611231748312),(1185,136904768422069),(1186,1044962120432017583),(1187,1040432130981970062),(1188,842269348726947979),(1189,9150666030030670061632),(1190,15503745190),(1191,783706608773414958),(1192,1089999759597133854),(1193,1053905541636317280),(1194,116560246309013),(1195,85768349671451),(1196,16309330130),(1197,842269899086766219),(1198,9150670557827942875312),(1199,16711983288),(1200,842274297670213779),(1201,132505715417264),(1202,16912711773),(1203,15772237997),(1204,58827831894042),(1205,292764765259038737),(1206,1135009373095297180),(1207,623996742093045890855978008748),(1208,102266796662930),(1209,2028404384168011861222355525255174),(1210,2170465435547780508135207559380998),(1211,544999333096259609),(1212,1135043453391888414),(1213,481917598876090382),(1214,1116998270905163831),(1215,8966180598543021744322),(1216,463901001343385614),(1217,15905824860),(1218,544999333096251417),(1219,129207784136843),(1220,15905824884),(1221,129207784038539),(1222,544971292731113504),(1223,1139543212648317098),(1224,96218408665131),(1225,1058448728581857422),(1226,1139544862318485724),(1227,864757652734271518),(1228,1116999922856960055),(1229,517967838720778295),(1230,1117027414004408500),(1231,139104060407989),(1232,11745468558),(1233,63225878470682),(1234,3984978655114472939567),(1235,1085497268072218825),(1236,463901551636135983),(1237,132506722107501),(1238,1135040155125456974),(1239,1062978719844114637),(1240,837769598330101899),(1241,68727060914268),(1242,222849156487340519047714390022),(1243,563012083009585200),(1244,119309361143986),(1245,70125667395848190443806784),(1246,74962293209726508034818248),(1247,1099011915513651378),(1248,136355549880537),(1249,864792845495984280),(1250,75264635363109006095352008),(1251,8486326530506415587462),(1252,106115020226720),(1253,16616688732438838669006218255830958086),(1254,68726725238813),(1255,1094477526070509718),(1256,1094477526070542490),(1257,563016481593196636),(1258,9187573055923462799573),(1259,53330676482073),(1260,1094498968359362743),(1261,828762948898046099),(1262,563016481593032760),(1263,563003285842837578),(1264,2028466290842674116885172300431366),(1265,127007620407462),(1266,1099011915513651410),(1267,139104597278893),(1268,508960089509019662),(1269,563012083009732682),(1270,1121528813870252208),(1271,414381198463688735),(1272,66528037314601),(1273,3948017612972643049501),(1274,76171219020335037466517712),(1275,481939042305957930),(1276,571997214079711165617330774162),(1277,355801964828901393),(1278,265729972281516054),(1279,62871522110311706454532236),(1280,563003285842771994),(1281,355810211233259546),(1282,508966138500882511),(1283,10805059640),(1284,563013732344275035),(1285,114905475416096),(1286,563003285842886688),(1287,73450914385104509913620614),(1288,133604756594739),(1289,563016480049537081),(1290,436899747295928345),(1291,2535600817311215543840439949131810),(1292,544988886527975456),(1293,4169450602749730758703),(1294,436899197539844125),(1295,9039854957905986379926),(1296,1139547611231781084),(1297,544988887400054809),(1298,1035929081647349934),(1299,119303521927248),(1300,409860005039521823),(1301,118761349890119),(1302,950360688727310483),(1303,74962256293719262832951494),(1304,1121529913046130869),(1305,1121530463808970968),(1306,436899747295649821),(1307,1085497266327126161),(1308,2535600816101810032318700660989986),(1309,16442695772),(1310,1121529911972389045),(1311,4612167953620597465117),(1312,508960090381549647),(1313,73753440677124285508771914),(1314,9298276039463033012434),(1315,563003285842821152),(1316,436899746758778909),(1317,74960485185552973719994464),(1318,414381199000559645),(1319,360331405865246737),(1320,436892599530545169),(1321,563013732679901276),(1322,563012082808397901),(1323,544999334170198057),(1324,6899901992032109551670),(1325,1116992773347090489),(1326,355801964828868625),(1327,109406776320014),(1328,292764215570333721),(1329,101167352135815),(1330,1121530462130938039),(1331,131957033582792),(1332,68727597850716),(1333,76171477315273469722001586),(1334,97311141593120),(1335,8486322025807343607942),(1336,8965919329282165530650),(1337,74960485190089013101527190),(1338,508950193568358414),(1339,508950193568473105),(1340,623997044324487282064988283088),(1341,11878801440),(1342,75264524642039040540418080),(1343,132505110683753),(1344,1058448728716075162),(1345,4612231007314720849945),(1346,8412557569709867106458),(1347,1094503917571096746),(1348,869290946491195534),(1349,9150404769024406110233),(1350,9298240006267967611082),(1351,8929061902373466046630),(1352,101167351095319),(1353,409845160357371918),(1354,2535581007851665260734022372622370),(1355,97314363211856),(1356,563012083009781840),(1357,9335151511563212128460),(1358,1085496718383251629),(1359,1121515062860415033),(1360,1135039063264878779),(1361,1765467133854670854),(1362,563016481593106523),(1363,1094477526137757862),(1364,130307362480202),(1365,132506655146185),(1366,1012658830855501810954313785354),(1367,11476099122),(1368,58829174300702),(1369,819713961355730998),(1370,66524815818777),(1371,9335079443521531822237),(1372,508960090381475872),(1373,1044962122311057582),(1374,123615100291544634567647238),(1375,1139544862318362829),(1376,8929061901822569136274),(1377,66524815990816),(1378,563000535318700064),(1379,136905573728345),(1380,9187041551993266511904),(1381,101709188038688),(1382,616566985757421333402327842989),(1383,1121521666105114818),(1384,1121502421899804825),(1385,117269494144196338226946082),(1386,122407096840658888262115334),(1387,8486475166888049688710),(1388,1121523865061171353),(1389,118760544583763),(1390,138554908754132),(1391,13429788193594314203180),(1392,35737684934681),(1393,122105197422654854925770786),(1394,102816485294234),(1395,100067639132214),(1396,569511057688933808552142848134),(1397,792729752825897095),(1398,1085463728873414798),(1399,1085463729074946190),(1400,132502963200081),(1401,129207784259722),(1402,106115087179830),(1403,70427603630808318149271692),(1404,1121529913046163637),(1405,132506990543021),(1406,614091105752709613889171071176),(1407,481935191867514909),(1408,17780452848007418070235588965379039238),(1409,977381181140508729),(1410,91812442529806),(1411,9150670557827942441133),(1412,114912589840528),(1413,1135012671227568284),(1414,873796744135131270),(1415,8966135548799832473746),(1416,8929066404873044705419),(1417,62126769307665),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,1085495065357689003),(1421,8523413684433464967302),(1422,684600475714592801),(1423,133605830836371),(1424,599232499111764944048062873734),(1425,6862837375892594237487),(1426,15369437304),(1427,517946396499173414),(1428,138554573168844),(1429,127008760782983),(1430,1121528813870399654),(1431,4612231017210728349721),(1432,32439284441130),(1433,1049448126262599814),(1434,522480785875066930),(1435,9335174031210079281335),(1436,9664061455),(1437,355810211233259542),(1438,463901001410535438),(1439,508960090113040416),(1440,563003285842837530),(1441,9335169526511208620205),(1442,85767141941275),(1443,102265051004955),(1444,1085496717980573866),(1445,129207784284330),(1446,9187577560622870315190),(1447,7084058690442968703023),(1448,105557411618831),(1449,8929021365024385925136),(1450,1089970077414080626),(1451,69521647212432485109850214),(1452,564559297937638673671957897362),(1453,102266662387770),(1454,1026919682899566764),(1455,12081004574),(1456,100617260679321),(1457,105565197271104),(1458,9298244509318241452204),(1459,864749957629435968),(1460,102816283992218),(1461,1116998273120755879),(1462,1085496714558021774),(1463,1139539913509134509),(1464,1139539913509036205),(1465,131951059804241),(1466,1134992874514653275),(1467,9150287705671201398812),(1468,1116976276981891161),(1469,837755298839748666),(1470,1139543212648366256),(1471,481935193277063238),(1472,481935193277063182),(1473,109406709170190),(1474,100617260753031),(1475,138548934877277),(1476,1058470169796796554),(1477,1053911039865626654),(1478,1040455770549117063),(1479,56523923687580200839815198),(1480,96768768532615),(1481,12953296926),(1482,8523269561548874842287),(1483,7158165463547868733606),(1484,1085496717980590253),(1485,1121530463741853880),(1486,698116772222091343),(1487,117112015749264),(1488,96768768712870),(1489,138544975421470),(1490,130303873360038),(1491,544997684567400496),(1492,1085466478122246174),(1493,134705611301043),(1494,1139543212648267957),(1495,1121528814205984944),(1496,96768768688143),(1497,436899197002973213),(1498,436899197003243549),(1499,139102248083486),(1500,139104932790453),(1501,481935743771074586),(1502,121502545149984),(1503,8892357580805304238225),(1504,486447590205251631),(1505,1094503917571219657),(1506,1085473625149415454),(1507,1139543208688459806),(1508,129200267509790),(1509,247715023881977881),(1510,8892199938323725557814),(1511,7121262966551994310710),(1512,76171477315281164491440278),(1513,65288783476248604570755208),(1514,100059182391311),(1515,19109680920556403958976532966805856285),(1516,53330676416541),(1517,66526963572761),(1518,9298276039463032750258),(1519,517972787999858726),(1520,128106460790951),(1521,3948017612972643278879),(1522,1134986279256858705),(1523,702640713217220636),(1524,8744810635517526139046),(1525,601696894284350887331099623488),(1526,96768767614991),(1527,14027415690),(1528,101167352160406),(1529,129207986045132),(1530,15772459234),(1531,1925349),(1532,7121276478999942758446),(1533,73148498426727470214791335),(1534,16175112368),(1535,614091105974070521880817033383),(1536,792729752825888902),(1537,101167351849095),(1538,75264635363083714307678375),(1539,8412526040113690591366),(1540,75264635363083714307678358),(1541,8707921672960638042284),(1542,601711705544336743432958910638),(1543,1121530463808970936),(1544,7158160955549590634634),(1545,79172421288017),(1546,9187523484988258820246),(1547,564559297458000805906732892294),(1548,8412584591307564245134),(1549,136351522848888),(1550,481935193411280922),(1551,85772310077578),(1552,128103306305670),(1553,1026926830463353007),(1554,101167352135833),(1555,76171477315281164759933111),(1556,1135043461781430389),(1557,68915892971991566296105094),(1558,15235186860),(1559,1026923531660058796),(1560,68915929865476964399267974),(1561,9298249016208954138736),(1562,544999334170386488),(1563,1012654900665982928595003260938),(1564,508960090381090833),(1565,8412557571358597554330),(1566,68915893003520062491336849),(1567,101167352135827),(1568,1094477526137757831),(1569,9187582046078072463510),(1570,481935743770673178),(1571,842270998598623371),(1572,824254950485901447),(1573,96218878623883),(1574,102816686727315),(1575,6899911046516069187731),(1576,68725718106141),(1577,9298240006267967250602),(1578,1040432681274720431),(1579,8412557571909225906326),(1580,127008760971415),(1581,12953542686),(1582,1085481871217762396),(1583,133606165790750),(1584,9298280542513306992820),(1585,132506721845421),(1586,1121528813869793431),(1587,15235227820),(1588,1121521114201645228),(1589,75264635255001721230229656),(1590,98967590469656),(1591,128654941454442),(1592,3357663238223441420305),(1593,125356406571179),(1594,68915524028100143802925194),(1595,9298276039459945726124),(1596,12081004622),(1597,1035927975088218151),(1598,85765866643483),(1599,702593979610554382),(1600,1085466478055383212),(1601,9187564043226314096814),(1602,58827831918639),(1603,517972784979566639),(1604,1035891143395270746),(1605,7181434955),(1606,6862873409089941487648),(1607,12081004640),(1608,70729023428980979902242951),(1609,85768014356507),(1610,6862891406993494630427),(1611,69518842685763405895426071),(1612,79167052046361),(1613,68915413320599808318160912),(1614,70730646787499305403285551),(1615,133052987965554),(1616,69520097465186833368743983),(1617,3947868970543292342289),(1618,1139544311555645621),(1619,94011465785382),(1620,96218878656678),(1621,62126769430560),(1622,35737819144217),(1623,873792346222944394),(1624,432371404898557978),(1625,355810761995763743),(1626,9150449851750393724950),(1627,9150449851750393847856),(1628,16711983320),(1629,138555110088899),(1630,1121498023584800846),(1631,1099011913835569335),(1632,1116998273120706712),(1633,1067480117562171565),(1634,123315045737123898500644930),(1635,1040432681274515591),(1636,6863017558368784269427),(1637,34458075586179676921987099),(1638,2515288693821595332952751874785324),(1639,1058442681200525451),(1640,1058470169058599051),(1641,20106601885204116591857456178595725346),(1642,4612231007314788229152),(1643,170161290062386623195773580330549985427488),(1644,117570471193471488694116358),(1645,2028481140682462772281636922081311),(1646,436899746691678225),(1647,96768768655375),(1648,96768768688167),(1649,1121529912375124149),(1650,117570471175457090184601610),(1651,16617155289764583561958757454873444358),(1652,32438948716573),(1653,2312442310632799041287007601115154),(1654,132504641470601),(1655,126456052375695),(1656,8892393589803596873760),(1657,1116998272918601760),(1658,16624574905800796888358939),(1659,2028404386284037923464322595741730),(1660,544988887400448073),(1661,68727262158939),(1662,98413471817775),(1663,9335174031210683621558),(1664,97309933486094),(1665,122406174417886809864421391),(1666,950361788171845811),(1667,1139543212648169648),(1668,8965680623108684734495),(1669,1393961288191071217219777170090387327452200992),(1670,129206173704365),(1671,616566985757421325704538464401),(1672,623997044361407791260415492275),(1673,1139544311555612853),(1674,9335147005214604058805),(1675,7890052950296159836133268434190367),(1676,12282405030),(1677,3357663238224448061471),(1678,13691871375),(1679,8929061902373466046503),(1680,1116942189973659680),(1681,16617195810009183558124995084640542726),(1682,8412557571358597554315),(1683,68915671624574030218207382),(1684,3288653839),(1685,1058458625931436205),(1686,1000285777286411092848720338978),(1687,1134986277444886544),(1688,702630267856855070),(1689,136905372786861),(1690,1134992874514546720),(1691,35737282281489),(1692,76171514199766513923522732),(1693,134705476632715),(1694,563003285641101329),(1695,842269349196734606),(1696,792729753094332555),(1697,1085496717980688557),(1698,1121530462130839705),(1699,1139547609419391129),(1700,9335174000419391348881),(1701,9335174031206992199852),(1702,1026919682630975643),(1703,1139543210835968173),(1704,1139536062601134219),(1705,16980074592),(1706,16617317566368039078645098534284812317),(1707,163424406938721689829441093638),(1708,8892357563211104788625),(1709,9335119933581074186256),(1710,4908922527174107912177246628216863),(1711,36572404367791536906428438),(1712,15369650290),(1713,648571127261945888),(1714,1062978719977996460),(1715,355820107844632593),(1716,9150404794861318774800),(1717,58639691477385238230941830),(1718,564559297605610791693890977938),(1719,16980418716),(1720,1134960437780660256),(1721,4612167956919938072655),(1722,1139516271391678608),(1723,6715317457703695409184),(1724,1134970884282081358),(1725,76171476657681943696244766),(1726,864759854442192960),(1727,3357663231626371653661),(1728,58035339243536568257028240),(1729,134702188167317),(1730,1026923531458674842),(1731,58034195135515950376542222),(1732,864776894657454112),(1733,3431504269261834248206),(1734,1080943081916432416),(1735,76171513551170091115347998),(1736,58035154658959903141781536),(1737,5313099192975042543646),(1738,105559559176224),(1739,4612122917624323768337),(1740,475412501027215069835877154848),(1741,7083837972274886189070),(1742,8412557569709867106460),(1743,6715340006492654387247),(1744,6715317434061108273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c25c1cb830921 0x1e7c41d4da39526 0x1d1a6d2c3831052 0x369e0458da39b46) (w 0x22c6d3843f1b41 0x1d44145876c9b43 0x746c88da11b4f 0x35246cf836d1b23)) (q (w 0x740658d810312 0x1e9c0f140cb82c6 0xbe4254884501aa 0x185406ac32101ee) (w 0x309425481950c6a 0xdb66ba80cb0642 0x1e9e294845d0921 0x46c01e81e3108a))) (q (q (w 0xacc31a82f91b06 0x309425480f71226 0xc844b0836d0312 0x2c1417c436d8196) (w 0xacc27e8bd09a93 0x360669b86f49aeb 0x1bda6cfc1c70499 0x741ba826319aa)) (q (w 0x368469b8d2e9b43 0x2e8c66e4da1803a 0x36846c04da98da2 0xd4c00e8d63003a) (w 0x358e0ca836d02c6 0x245c4088163148d 0x204c40786dd0866 0x358e19881951ac6)))) (q (q (q (w 0x214442f8cd510c1 0xbf41b94d8192ca 0xacc6d5cc251b43 0x36be66a88729b5b) (w 0x1eb43a48bd71169 0x36bc66a884b1132 0x21fc53488829b5f 0x22c6d18dad1b5e)) (q (w 0x35ec3af4da392ca 0x35ee4b28d811b46 0xd446c0cc2f1a4d 0x3dc6d6cd6f1b47) (w 0x58c6d68d7a9b5f 0x32c07b836d003a 0x6246c48d630312 0x32e0b1801d1ac6))) (q (q (w 0x165a1b6cbe509dd 0x9943b48d63978e 0x7e44e54d8984ba 0x57c06f8d4883f3) (w 0xa4447489fc9b5b 0xce412188ec91d3 0x188a121c13306ea 0x1b9a6d8c50b0a0e)) (q (w 0x55c31b4db393f6 0xbdc17a8a630216 0x1054584410b8642 0x36d62c585711a0e) (w 0x36de0b18d370db5 0x1b926a5c79b1a95 0x23bc4274db99a36 0x34dc6dc4dbb9672))))) (q (q (q (q (w 0x740b18db71b76 0x346c4314db78196 0x36dc6dcc7f910a2 0x36de065801d02c6) (w 0x1fd43fb8d7f0e59 0x2cc2008ce69b77 0x232427784ed08d2 0x1cd426381490296)) (q (w 0x1e14429884f168a 0x2140458081104a 0x740b18dbb18fe 0x36e46db81890196) (w 0x2ce065801d02c6 0x58c3688d370039 0x2ea46b141498166 0x363c55c8d470ed2))) (q (q (w 0x12a43ae8723098e 0x1e5c612414b8eb6 0x369c1b9840185fa 0x5240c48c930296) (w 0x2cc3af87530eba 0x2042059c0cb02c6 0x1fbc3aa8b5111da 0x58c065801d0166)) (q (w 0x32e2a486368167 0x5261c683870a59 0x162c68382871ac9 0x13bc1fc84ba8297) (w 0x30bc51244698986 0x1c004813e968b 0x45423b89549753 0xd340084477823a)))) (q (q (q (w 0x358e3cd8d9c99cf 0x215461d820d18f1 0xd3c60d4d8f8696 0xd3c3d74d9d8696) (w 0x326a6dcc34b1b6f 0x361264dc00b002a 0x1e6a6ddc34d06a2 0xa423b42cf859e)) (q (w 0x3ce0798a6305f2 0x11de20a8b090b85 0x298e00380090289 0x30b40088c830d55) (w 0x2a72641c00b002a 0x3244734a9d850e 0x239e3cd8d6c8193 0xdd26b5c1a71ad5))) (q (q (w 0x13145644d6d82ee 0x21826dfc1771b7b 0x1cd46df8dc186a6 0x5dc00e87d91aaa) (w 0x213c4298785104a 0x1e1c09e8d8e9b87 0x18d40148d831b1f 0xbdc08e811912c2)) (q (w 0x370c07b832105f2 0x26d26e1c4a90166 0xb8426a8cf5009e 0x5744868ac905be) (w 0x5dc0af80e701d2 0xb7e414808b0662 0x21cc0ae81211b75 0x32e40bb87db05be)))))) (q (q (q (q (q (w 0xb7e00e808b0952 0x1d224dacd8b09dd 0x18d416c8dbb1b6e 0x2a4c090890d05fa) (w 0x12a465c817702ba 0xb7c6df801d0116 0x1c1dd42df9b86 0x78a67ac3f30922)) (q (w 0xa4159847b0f4e 0x244c31a811d0232 0xc8417c82f712c2 0x2cc25482df01ee) (w 0x1e9e1a98d9085bf 0x5dc5498d9d0e8d 0x7442f808b10e2 0x13146e042df85be))) (q (q (w 0x2e45eb84b90e6a 0x2b5432c885d02b6 0xc3c6128ae30566 0x213c0bb890d05fa) (w 0x2044298785104a 0x7c461d4d8b810a 0x362c0ae824d0242 0x71c42e8bd70e6a)) (q (w 0xbf461282f90566 0x1f6407b8d6d121a 0x1e144298855087e 0x2f5e0bb884f104a) (w 0xb7c6c5c43f0fb5 0x8144c083b29b3b 0x2b5432d86750d2a 0xece1bf812d0262)))) (q (q (q (w 0x33526dbc66301d9 0x1e9c3f64dbb898a 0x10fc0bb86191b76 0x7416f8bd71b3a) (w 0x36761a98dae8f4f 0x97c1308cd710e6 0x1e2443281771ada 0x2f5c3d3801d1052)) (q (w 0x35ea5ebc2df003a 0x36ec30c8d9d1b72 0xb7c00e87a702ee 0x336c00e42df97ae) (w 0x20a43c488650fee 0x2ccc24847a78fb6 0xbe408e860b0052 0xc844898c250c6a))) (q (q (w 0x12a43d380f71667 0x34b41b947a790e2 0x23240738d0306ea 0x214c3ec88ef02ee) (w 0x743fa88250f0a 0xbfc6728ad297af 0x1fc43fd87d10262 0x243468d815d0ef2)) (q (w 0x22c0bb8b3b06ea 0xb7c3d38bd719af 0x2cca5ebc01d0166 0x3092599c0f70952) (w 0x217a66dc3190556 0x2f5c59988071a36 0x5dc00e80b30f4e 0x10fc3ec47a785be))))) (q (q (q (q (w 0x2f5e00e8d8b19ae 0x109421183f907dd 0x336409781fb0046 0x2b4c0ae86971a2e) (w 0x243459d8375061e 0x1e24414808b02ee 0xfbe3fb884f10ca 0x1a5e0458acb1b59)) (q (w 0x93421283e50409 0x19340e386730046 0x4c409682f915a6 0x2cec3d982fd061e) (w 0x1fc43bc8177121a 0x7412f808b0ff6 0x3dc0bb87f506ea 0x1ece00e8bd707de))) (q (q (w 0x1ecc09984011219 0x1e9c5eb801d07de 0xc6451242df85be 0xc0c17343ef854e) (w 0xa4c67b81611a06 0xce419b81f30532 0xcdc54881608527 0x18fc2c181b88533)) (q (w 0x5842f5887d15aa 0xb8448986350a92 0xbf44968b0305fe 0x92c0e781c906e2) (w 0x218c416878d10ea 0x22c59e88791106 0xb7c00e88510fba 0x6e417f83728607)))) (q (q (q (w 0x2cec074815d15aa 0xd2c64742ff8116 0xbfc0b48739069e 0x21d4181825f04c2) (w 0x2144431882d0f1a 0xbfe16f87dd003a 0x5a4181c91b0e71 0x218c54983028803)) (q (w 0x18e420086390116 0x1fe400e885105fe 0x185431a42ff85be 0x7434b88508607) (w 0x146429788788d2f 0x18942e8853509e6 0xbf419088810bda 0xbec17c887f0522))) (q (q (w 0x146612581c7139e 0x35431a86151849 0x220a06ac4a90642 0xb7c428808b0a32) (w 0x55a28cc0f7003a 0x100434b47a78052 0xbfc3fc85190c72 0x3cc0ab440185be)) (q (w 0xc8448980d505f2 0x322c10240f381ee 0x8c0108425049a 0x2b8c5698ad50ce6) (w 0x2cec0ae8ac30262 0x218c416878d10ea 0x8612f88510116 0x22020abc34f1a4d))))))) (q (q (q (q (q (q (w 0xd3c39c40218042 0x3604079802102d2 0x74200826510fa 0xbfc43b80f70166) (w 0x1fe46a982df0ff2 0xbf414c402185be 0x4cc428808b06e2 0x17f2079c01d10c6)) (q (w 0xb641d48365045e 0x12427e8b4d0d26 0x2cf44d1887910fe 0x21ec07987dd196e) (w 0x22c417887711e2 0x4cc198801d10a2 0x12601082df10c6 0xce419b80e903f1))) (q (q (w 0x1e3443a829301e7 0x7e6130825f105a 0x7ec14b85850c7d 0x29a419c83370996) (w 0x24f443d42058bda 0x8bc19c895d03f6 0x21fc66d83650476 0x1f745998881040a)) (q (w 0x97c130887d03f2 0x220c024825d04ca 0x21dc3c688750166 0x840998331003a) (w 0x23c2024c2df10c6 0xd7c64741f98116 0xdd40b4873906c2 0x582102c04905be)))) (q (q (q (w 0x97c099808b01e6 0x20b43c6887504c2 0x5a41b0873881e7 0xa6418c8d1b191e) (w 0x214404580f30fba 0x81400e88630266 0x8616f80210092 0x33e2024c431136d)) (q (w 0x10ec25c40f3885a 0x360c61242058976 0xc8406a86350232 0x28da06ac0f70952) (w 0x260c2e042938b1a 0x1314452429984ba 0xa66262829885bf 0x18f45af85eb1a89))) (q (q (w 0x13cc04b85770b1e 0x15243b281d10a3e 0x12c32c42ff8a6a 0x34c40bf8ac88803) (w 0x2d7a21dc76f0e46 0x216a28cc34f0696 0x31e2339c8590af2 0x217a34bc7350696)) (q (w 0x1b1a3d9c7d9060e 0x246e008800b002a 0x1c8a21dc5190875 0x10ec6d3817f0a32) (w 0x5fc6c483748877 0x1c8c0bf8d910e46 0x1d3c3ad843b06a6 0x10ee01087530042))))) (q (q (q (q (w 0x5fc15981570e45 0x1db45348cd50ed6 0x3dc06a876f1746 0x1d4c3b18da30ec6) (w 0x10ec059802101ee 0x10ee0fd89f682af 0x4400580150d81 0x2a460bf8734946f)) (q (w 0x21943c4882911ad 0x223441f88d69593 0x2eac5cd48d78f42 0x190c21485849607) (w 0x8ec5b2458589d6 0x13144354bd78b82 0x8e40aa4cb7915a 0xd7c5af436586ca))) (q (q (w 0x15bc1178c0a99ab 0xa6c1208b2699af 0x1784066890a8483 0x34142f04cf78bbe) (w 0x33546494cf98bbe 0x2f1c3ae81fb0672 0x3ac1208bc89a07 0x3ae3b0874b060e)) (q (w 0x2d7c4ae85271a31 0x2df466b80eb0ea2 0x2f1c68187670b16 0x9946c487690eda) (w 0x1d8c19880ff04ba 0x1c8c1b08cd481d7 0x3ae0758bd90483 0x172c14884f30bcd)))) (q (q (q (w 0x1e7c6428565089e 0x179e2f581fb07ca 0x233c59982ff0ea1 0x257217fc7630eb2) (w 0xbfc4bc876b00aa 0x1b4414c85c30886 0x97413282630ed2 0x190c2bb87630662)) (q (w 0x1dbc67d85e70ece 0x1563ad875d1746 0x16143a881f30f89 0x187c18383131472) (w 0xb1c495876d01e6 0x179c02a837105fa 0x1dbc5d18cfb0bd6 0x1d843ad875d01d6))) (q (q (w 0x843a7874b0eae 0x303a02ac1570166 0x4dc32c40eb8c0a 0x2364557857082af) (w 0xa663e7860d0c6e 0x8601080550ebd 0x1cba02ac13502ad 0x278c5844157922e)) (q (w 0x320c0e38a9d1a1a 0xa6c14c82fd164e 0x1dcc5d785490a2a 0xd4464142998b16) (w 0x2d4412642c78a2a 0x2d8a17fc1d103f6 0x157c27a881f194a 0x109c2e185770b32)))))) (q (q (q (q (q (w 0x27a4210825d103a 0x2d4440883e5167a 0xbfe17f87ef101e 0x1934499846319f5) (w 0xebc0fe80bd0852 0x277c5008421077e 0x20441f28425049a 0xbfc411880f16a2)) (q (w 0x744405877d102a 0x206436a881b0f6a 0xefe4f4881c85ff 0x110e2ba898f07be) (w 0x252a231c4a91281 0x147c29a846316fa 0x206422184f30a02 0xebc1d94463901e))) (q (q (w 0x108421289ef085a 0x15c22c2c4c51402 0x13142c283df1306 0x7c411284631046) (w 0x204459e824d04ba 0x204c3be880f16a2 0x1f4c40c81d10eaa 0xd4c39745858ab2)) (q (w 0xbfa2f3c15f02d6 0x1f4c3da88130b0a 0xa1c36e42ff8042 0x161621384330b86) (w 0xa40e38d010159 0x1d3e58d85331656 0x1fbc35c8ce50bcd 0x7ec0fa81fd15be)))) (q (q (q (w 0x1d3c27985650abe 0x109c21983ab0dba 0xf944f48421084a 0x206c3e9880b0efa) (w 0x1b720fac6390f6a 0xeac21384330e9e 0x2cc0fa88108bcf 0x203c17f87551026)) (q (w 0x7d601087b516a2 0x1ed421285e70841 0x204c0598b670bcf 0x1ed45a8880f05fe) (w 0xab45b147cf8042 0x15dc0f883410b0a 0x159440e81210fde 0x108450089ef0abe))) (q (q (w 0x204c1f284c513d2 0x13cc5a8880f0eaa 0x208c3e785031022 0x843da881b03ea) (w 0x1f3e14882e883eb 0x2d3a4a0c6050c65 0x203c3da85e70a76 0x1a0429a881d0a77)) (q (w 0x204c05984a907e2 0x1ed45a881f505fe 0xa643f743f18042 0x1f4c4068817058e) (w 0xf7c11785708533 0x164c14c881d13d2 0x203c4098d4716c6 0x207c4dd8cfa8533))))) (q (q (q (q (w 0x4cc1d942c78952 0x7c412681cf040a 0xf042bb85830ae2 0x29045a7842307be) (w 0x152440e843113d2 0x208c26282c70a6a 0x1df440a84a90532 0x203c2ac87551026)) (q (w 0x13f440f87b516a2 0x1f4c0fa82ff07e2 0x73e01088110042 0x162c4118d7d0c85) (w 0x14bc29a853b103a 0x7c42bb824d038e 0x179c1ef85750ada 0x268a14cc80f0f6a))) (q (q (w 0xd345b142c78266 0x1d5416387ef06a2 0x20421d9c811103e 0x207c1d98823154a) (w 0x1f4c409829909fa 0xa6641087b516a2 0xa621d9ca0f0bf9 0xbfc01080b3039e)) (q (w 0x2d443da41cf83ea 0x1fbc2c28d8083eb 0x157c40e81fb0aee 0xf945c089e90aca) (w 0x13d45a880f71022 0xa6640787b5102e 0x2d8c17fc23b0b09 0xf9421089e9103a)))) (q (q (q (w 0x7d44078cdb1022 0x206c4098299103e 0x7d601081cf1032 0x3544b08b6f11cd) (w 0x2cc1908b3307de 0x7d40e7880d102e 0x282214cc5010042 0x208c2bb83ef8bda)) (q (w 0x1fba1f8c4430ade 0xc643cd820f1452 0x71c17d82f90522 0x20441f881f1049a) (w 0x208407b875516a2 0x205c40f85010532 0x7d43da81cf1026 0x35214cc021101e))) (q (q (w 0xc842548b330cde 0x18f2221c1cf0166 0x15c435085770bee 0x12e41ef83e10172) (w 0x208c2628a0101e6 0x9740f8816108c6 0x1fbc125824d0266 0x309417c82b3038e)) (q (w 0x1d5407b85c9102a 0x17dc31344639022 0xf8405c86a108c2 0x131450080f30972) (w 0x5ac39783611046 0x20540998d1b02c2 0x1d542e4880f0f6a 0x14ee66d8b631022)))))))) (q (q (q (q (q (q (q (w 0x271c1a78ba90681 0x14ec3f782b3041e 0x1ed423182fd16c6 0x2d4466d80f7101e) (w 0x204c14c84431042 0x7d401081cf0f6a 0xa660b5872e83eb 0x372221c1fb1451)) (q (w 0x46462b896106c2 0x12a407b8b331a8e 0x1cba231c321108a 0x118c06a453b898e) (w 0x8440b80b31666 0x1602059c1f5039e 0x12fc4f340d58b32 0x14d406a881d1482))) (q (q (w 0x118e31385eb0c52 0x110c3f7835118ad 0x20443da8755102e 0x73c07b8c250522) (w 0x16642c245e78042 0x27ca2c2c431103a 0x16145c04681898e 0x20442f3831916c6)) (q (w 0x206c0e7881316a2 0x179e010880f0f6a 0x17b431e855b0499 0x1fba2adc821103e) (w 0x71c2ad82b30886 0x3dc61282f90522 0x2b6a2adc8110eaa 0x27744ef83ab0926)))) (q (q (q (w 0x2116410881f084a 0x23ec3f782910885 0x974631494b984e 0x71c29383bf0496) (w 0x252c4f787ef139e 0xbf418c8b63108a 0x20441f284c50ab6 0x204c07b875516a2)) (q (w 0x1ed405981f5039e 0x206c2f38823101e 0x17ec2b843bf8042 0x128c25385910c26) (w 0x17b42488823119e 0x14ac2ea85d1089e 0x9340f883f109e6 0x309417c8291038e))) (q (q (w 0x208407b880d102e 0x8121f8c81f1022 0x23b40b084e70046 0x12643f784230266) (w 0x205423183510b0a 0x118e410881f0efa 0x1af42b885a90589 0x18f41ef83e10aee)) (q (w 0x211407984950c4a 0x208c26289dd0bda 0xc645b1822308c6 0x2d4440883f105fa) (w 0x205440f80f70eaa 0x73c3da88131016 0x1564059882103ea 0xb16010880f077e))))) (q (q (q (q (w 0x335a1f8c2b5034d 0x2d8c5b784638b26 0x28022adc4fd1a2a 0xcea2c2ca8707be) (w 0x4cc2c2859183e2 0x35d45e887ef0522 0x1d54408855b1046 0x204c16284fd01ee)) (q (w 0xefc05981f5039e 0x4f43bf40218042 0x31bc57f891a8167 0x8b463941cf96b6) (w 0x8b629a891283eb 0xa6c22142c58a3e 0x2b9c6378b5f077f 0x25ea2adc35716b6))) (q (q (w 0x2174454808b03a2 0x20143b587e91142 0x346c4d187508b0b 0x1a0439645a99926) (w 0x35dc2d487531002 0x16a61be81630316 0xd242c2835b0ab5 0x1cb22adc01d0042)) (q (w 0x97464e45e782d6 0x31fc3ae461386fa 0x62c0c78b390fee 0x841a4861302c6) (w 0x22722adc55b003a 0x184e40087e50f92 0x14fc1f289750ac9 0x1fd43fd88070046)))) (q (q (q (w 0x147c1bf829d052a 0x13a41718b2705ce 0x1f62011c4f503a2 0x13d401187d10876) (w 0x1d941df87e28047 0x161430980230ffe 0x74459387f68047 0x8c2c288690fb6)) (q (w 0xbf419483490047 0xa5600e80210ab6 0x13d44a8808b10b1 0x14d412e851f167a) (w 0x10ee0e889130b52 0x10ec43584f50589 0x2acc2b242c583a2 0x1f643f281fb09ea))) (q (q (w 0xb162c282c50fa2 0x1f8c44e8c871141 0x33ec435443b8ffe 0x156e45588ad0bda) (w 0xcec2b284b50ba9 0x174225ac1fb0536 0x131410285651602 0xebc1f283010c3a)) (q (w 0x1fd43bc88071012 0x13a41e1837f096a 0x13d428f81ef0a0e 0x5644bc41ef83a2) (w 0x93419d82e90ba2 0x7bc3fb81fb0536 0x7be0e8855b09ea 0x1d440e9808b0499)))))) (q (q (q (q (q (w 0x15fc1f482c1053e 0x17b42b085650ba2 0x1fac3f681fb09ea 0x1f7c3ea87d90fca) (w 0x8c2c281ef0fa2 0x35720e9c43b058a 0x21ac3a0876702d6 0x18cc2558adc83df)) (q (w 0x2f7c0f742c195b2 0x28fc3ed42c583a2 0x1f943f6872b0ea2 0x1d92162c2c50fb2) (w 0x229439f8869147e 0xb1442b889d07d3 0x1dac51f886e858b 0x217445488b50e8a))) (q (q (w 0xd1c1608535058a 0x1a043a442c1803a 0x196c0238c5b0afa 0x2f4228819d03fa) (w 0x1e7c25d85650abe 0xdfc27a83af07ca 0x5ac39a41fd96ea 0x7f421dcd770eb6)) (q (w 0x744274834703fb 0x21cc5c38a688957 0xf0c255855b90e2 0x141c1a381d109d2) (w 0x17b426a86408957 0x1fac3f6872b0b0b 0x7bc16282c10956 0x8414a81d3068e)))) (q (q (q (w 0xfa442b42c1803a 0x74c1a381ef0582 0x7be010801d052a 0xd1c3a28a3f0ed5) (w 0x217445488b510de 0x7401081d303de 0xd1463741d3852a 0x13a41e181fc83df)) (q (w 0x13d40e8851f0a0e 0x8c0f783470ab6 0x74c17e83290646 0x1ddc010801d052a) (w 0xbf419480230662 0x7f600e802103a6 0x18f421389ab113d 0xf942628b8113d2))) (q (q (w 0x14d43b288690116 0x215c45285ed0c4a 0xa540f781fd1146 0xbf419480230646) (w 0x7f6010801d03a6 0xb061a0834518e5 0xb040908bbb10dd 0xa441a3874509aa)) (q (w 0x22a445a81d105c6 0x1fa4450885d1126 0xca4191802303fa 0x7401081d305fa) (w 0xd1c39c4023852a 0x218c25a8a3f0ff2 0x21e444184f50ebe 0x214443d87dd10fe))))) (q (q (q (q (w 0xa5400e80210046 0x74e09983368047 0x1f94400829b0ece 0x15aa14ac86b03fb) (w 0xb063918753098e 0xb0434083bf0e59 0x7401083e506ba 0xa6c221875a858b)) (q (w 0x7414a82c50fea 0xd74340872a858b 0xa5416287d90ea2 0x22c1b442c58042) (w 0x49448d43699672 0xa5464387f6877f 0x57214ac01d058a 0xfa60b583c3824a))) (q (q (w 0x1d44045835d0e56 0x7401082950fa2 0x7214ac2c5109e 0x1d3c36d42c5990e) (w 0xeac21384330316 0x28fc21284210e5a 0x1fd400e83e50116 0x8416288090ea6)) (q (w 0x13144f787508957 0x1f443ec87ed07ca 0x8c28181fd0956 0x8d45ad41fd852a) (w 0xa560c5835506fa 0x7f443582c50fed 0x1d9a0fec1fd0fb6 0x1a0436842c59aba)))) (q (q (q (w 0xf94210843317ce 0x7ba162cb39058a 0xeac3a741ef8686 0x1084212842717ce) (w 0xd1c62d808b0d02 0x12ae1f2801d0042 0x58c0c5818f0589 0x8c0fe81ef0956)) (q (w 0x10ec010801d0a06 0x840fe8347003a 0xd144338d6283df 0xb1601083470686) (w 0xb1221dccdd0dc9 0x1d120f7c1fd03de 0x843b5835d0d02 0x22412641fd9152))) (q (q (w 0x15fc32e80550392 0x7f445a8b311402 0x159427c86af0d62 0x1fa428a83e5134a) (w 0x7ec3d288431122 0x21bc00e88a9100a 0x8e0f7885d0046 0x1dac02ac68110dd)) (q (w 0x22a401183470e8a 0x8e01081ef10ba 0x21fc14d84430ebd 0x7443d87f910c6) (w 0x220a044c0230fba 0x21ec3af8a3f0692 0x2241a388630e72 0x8e010802310a2))))))) (q (q (q (q (q (q (w 0x73a044c3e514ed 0x2f9a0e4c35b06ae 0xb0421081cf9526 0x7220f7cb3907ca) (w 0xfa20e4c35d1ade 0x21643b387410116 0x5ac63f41fd9002 0x1fdc3ae87370116)) (q (w 0x7241ae82c5909e 0x229c61a88aa8393 0x30d440343e9913a 0x1d0a221c7ff1006) (w 0xb04045868113d2 0x5ac6aa44ab87ca 0x1f643ad8735096b 0x12ac412878510a6))) (q (q (w 0x72255c1fd058a 0x30b20e4c0210392 0x1d6a274c35b06ae 0x7f40f787f518fe) (w 0x7be0c78b39058a 0x13e6078845b0921 0x7be0b1818b03dd 0x156e0b581750d9d)) (q (w 0x15fe1ad83571835 0x72601083490391 0x16a63ad8a930e69 0x184e30282cb0bc1) (w 0x2f346418b391679 0xa1412e801d0c26 0x3ac61646138512 0x2b4414286130daa)))) (q (q (q (w 0x2d6a075c32912be 0x1782309cbdd19fa 0x31ba357c2cb05b2 0x1b54309c6af0c26) (w 0x1d1c57f88708e7f 0x2f723a7c8071156 0x2aec357850f0f36 0x122c23f81188eef)) (q (w 0xb6416b85e30f93 0x1ddc61688458596 0x741be82350e7e 0x8401180eb0392) (w 0x33dc289879a8e7f 0x1d3a3bbcc2d11f6 0x33dc2f5874f8c4a 0x242a450c2fd003a))) (q (q (w 0x22962f1849101e2 0x113c3cf8b470971 0xb140fe8493114a 0xbf43a785eb09d6) (w 0x14d4450852512ca 0x25742e185c1084e 0x70414283590476 0x3ac39f83230eee)) (q (w 0x724011801d0042 0x1cfe54982c481d7 0x7401081ef01d5 0x31bc1b488f081d7) (w 0x741aa8b5b18f2 0x84568823504ba 0xdac302892a86d3 0x2b4411a802306d2))))) (q (q (q (q (w 0xda60e480210652 0x184e1ac8c2d0c25 0xd541be83590eed 0x1fd447888588e9f) (w 0x197e32f876e8eef 0x229a309c3550c25 0x2272450c80303f6 0x157429a851b0a62)) (q (w 0xeac45085b30b6a 0x9240e384210846 0x12aa28dc24b0eee 0x7401083690c26) (w 0x3ae0e480eb0046 0xda640488ed0edd 0x7401081ef01d5 0x143c224883881d7))) (q (q (w 0x358a0f7c3a1074a 0xca44af84ab8686 0x842aec347068a 0x184e3cd8c768b67) (w 0x7bc3cd477797fa 0x1ddc1448c2d17ba 0x841a283430b66 0x109c11d85c28b67)) (q (w 0x16cc011477789de 0x223a2d9c0eb0392 0x13544d940498092 0x184c44ec73d111e) (w 0xd1c1a2892f18de 0x22961a18ad106fa 0x31bc3d780490c25 0x22941a1825d18f2)))) (q (q (q (w 0x72407585b30aba 0x1242024c0210046 0xd14024455d8926 0x34d2024c0eb0042) (w 0x58c0c5818f16e6 0x840e485b30092 0x27241ad8c8e8093 0x16ce1ab8c8e81d7)) (q (w 0x1d7a452c0eb050a 0x1d3c39c8339024a 0x23c2497c7f915a2 0x97414486e700fe) (w 0x1fe40fd88a5125e 0x1d7c59c83c2914b 0x58c0c5818f0e72 0x304c03f851a9297))) (q (q (w 0xd5c64782830dce 0x252c42880eb04ba 0x2112075c87d0ff2 0x26da28dc0210646) (w 0xa0c64748459826 0x24bc12e851b108a 0x229443e80eb1106 0x843fc81fb1296)) (q (w 0x21ec4288023003a 0xd1464740238092 0x25944d940eb8686 0xd2444183470a37) (w 0x82452c021108b 0x8e011804901d6 0x2d7c47381250e79 0xcd414882f701de)))))) (q (q (q (q (q (w 0x2d6c0fd81c50672 0xd6c1ab835d18de 0x544734049863a 0x1acc61248e7838a) (w 0xd5c47346b381ee 0x12400e492f86b6 0x3522024c0230042 0x63c351494b81ee)) (q (w 0xbe43d3811a8d47 0xe8c4aa80f70952 0x170c2e084150892 0x42c16588e70476) (w 0x1a8c1be818b17fa 0x42e0108023063a 0x13c41d184930d65 0x331c21384490086))) (q (q (w 0x8ec4ae85c3082a 0x42c61282cb06d6 0x62c0b18bfd0092 0x8c18e86a306fa) (w 0x5f4368410b8042 0x3dc179417d8ab6 0x1a8c0f788e706f6 0xc7408582850092)) (q (w 0x1f12085c0210046 0xa5463782f383f6 0xdf412e823506aa 0x1d9a14ac31d031e) (w 0x1d4a3d3c8591966 0xbcc4b0c7f50116 0x34640e387a70496 0x8d412e829506d6)))) (q (q (q (w 0xc7400e818f06fa 0x12602480210046 0xa3618e818b0519 0x25ec14acb231005) (w 0x2ce407b82f9038e 0xa340fe8b391296 0xc7400e810b0092 0x239a024c0210046)) (q (w 0x7bc085c3450686 0x8c1a4831d0d46 0x31ba0f7c0490042 0xd1447387af113a) (w 0x72418e83470686 0x84011804903de 0x72609289fa8093 0x58c0c587390ebe))) (q (q (w 0xdf412e88f083df 0x1a8c373807f03de 0x3ac3fc41fd863a 0x21ec010801d03fa) (w 0x7be0f786e681d7 0xc741be81fd831e 0xc743e2428d90a2 0x1fe4146825d03f6)) (q (w 0x74011802110f6 0x3ac43e88a50092 0x8c024885110f6 0x1262888cd68047) (w 0x3ae2c584e919ad 0x540088abb0d55 0x14442dc8b3d0016 0x2bd4146cc2d19ae))))) (q (q (q (q (w 0x97411a801d06aa 0x1b446988cdc85e7 0xb123d3c17d0ede 0x5f459c84ef039e) (w 0xbcc4b287a7039f 0xdf400e86a31672 0x1f16010802301d6 0x2cf442e8c0d10ad)) (q (w 0x1d6c39a8ce90536 0x97400e87f50fb2 0x2ce41be82f30f8a 0x84011801d0d46) (w 0x7260b381c885e7 0x1b9c3af83550e72 0xbcc42887f9191e 0x841be82350d46))) (q (q (w 0x4944d186ac85e7 0x246c00a801119f2 0x335c28886470016 0x2f3c2748b5b16be) (w 0xd5c1ae837d046a 0x31fc39146ad8042 0x227659c817d0f8b 0x227463f8bb30eb9)) (q (w 0x2ce41ae817d16e6 0x1d4c54987f6913b 0x22744a5c72d114b 0x1ab459c835d02fa) (w 0x8400e82f30046 0xdf411a8357191e 0x144463946ad8042 0x16966168cd70b4a)))) (q (q (q (w 0x190c3f689a31169 0x7c41ef85710aee 0x227664983390976 0x1fec39684b50ea5) (w 0x22743e887790fe2 0x25943e485e3058a 0xd5416c82cb05ae 0xdf411a80230b4a)) (q (w 0x1ab41798021003a 0x22760b589fc896b 0x21fc27e86af0b49 0x21e443181331346) (w 0x1fe43af808b167a 0x1ab425a88510fba 0xdf411a825d05e6 0xbce010801d0046))) (q (q (w 0x12d61628c930671 0x12d43968a930ea5 0x36d40f882c51672 0x12d600e816306f6) (w 0x11de2c7847712cd 0x25940e787a70eb5 0x12d400e818f0316 0x8c179818b031e)) (q (w 0x33e45aa44b58042 0x335c2888647002a 0x191e1ab835b09d2 0xb1426387c516f5) (w 0x1cfc39646ad89de 0x58c35646af98fe 0x2dcc00e8b390316 0x84179818f096a))))))))) (q (q (q (q (q (q (q (q (w 0x1ab61ef8a76896b 0x12d442881ef0ff1 0x7be01082f3031e 0x1ebc6b286c91311) (w 0xc8c19483590e9e 0x1dac6288a6885e7 0x12d63b787230eda 0x1f645a389a310b9)) (q (w 0x1cfe04584208d93 0x12d439f86c90fe9 0x257421383df09fa 0xccc11789671692) (w 0xca4179896d0b1e 0x1b260c7828917fa 0xc8c23b82f306d5 0x13540e742f397fa))) (q (q (w 0xc8c5af87af1236 0xdae63f84b4839f 0x202425ac4d509dd 0x2c2405a836b0e5a) (w 0x170c20a895d084e 0x2ff459c81cf0b1e 0x1b24179818b02c6 0x7bc075801d0652)) (q (w 0x2f320e7c0210046 0x73c12e8285051a 0xc8c00e86c91672 0x8401181ef01d6) (w 0x17b405a887e839f 0x14d4210862507be 0x170c2e0895d084e 0x323c04582850b1e)))) (q (q (q (w 0x21dc428875f1102 0x8c07581cf1106 0xc8c19482fd003a 0x111a075c02103de) (w 0x2ac05284050082 0x268c28883be839f 0x2d6c5738b5f19ae 0xd6c1ae84e90c8e)) (q (w 0x9c5f780ae851b 0x259c0e7805b0132 0x63c14685a50472 0x7bc07583230046) (w 0x1ab400c41cf8042 0x5400885750d82 0x302c2888c730016 0x6663c8b5f185a))) (q (q (w 0x7bc191828d0045 0xb043ae428d8042 0x218425a87348583 0x2dcc0be82c10e7e) (w 0x1ce40e486e68583 0xb0442887f90ebe 0x16941ac896707be 0x8c0e7828d003a)) (q (w 0x840f780eb0646 0x3ae0f7802106f2 0x7266168bf51ac5 0x30b45798bf518e5) (w 0xd0c1a281c8839f 0x8401181c9868e 0x11dc47340eb81d6 0x1243cd41ef97fa))))) (q (q (q (q (w 0x7bc11a8049985a 0x59c39c41ef8596 0x1a8c0f78c2482cf 0x8401180eb063a) (w 0x3094165804883df 0x3ac18e8023046a 0x58c6c640498042 0x29dc373428d831e)) (q (w 0xa34428875f10fa 0x259c1ad83df12ca 0x63c61282cb0032 0x7bc024837d0316) (w 0x8401180eb063a 0x6601080230392 0x200c010c8e919d1 0x8439b40238e86))) (q (q (w 0x61440e40218fee 0x5c438340498e36 0x61437d40eb82ee 0x346c37d418b82ee) (w 0x726386870f0e0a 0x54008800b0f15 0x5c40b586f883df 0x1bec0bd8722851b)) (q (w 0x223c51b417b851a 0xb0604583c2851b 0xbce39a8a1d109d 0xdae386849d10bd) (w 0xdac0458a9316f1 0x22c35743bf96ee 0x641df834905e6 0xc7c49742f3847e)))) (q (q (q (w 0x2d7a179cd6f05e6 0x1d8c497831706b6 0x8fc00c817b05e6 0x7be43381ee85e7) (w 0x346c1dfc49d100d 0x7265bc836b0392 0x10cc37a849d0d99 0x11de27684ef06d6)) (q (w 0x1fba179c35d05e5 0x12d61a5881111da 0x18e440888ed122d 0xbcc3aa80eb16a2) (w 0x1cba2d2c23f0032 0x3ac2d286479b36 0x1d5411f801916a2 0xc6c3e342f385e6))) (q (q (w 0x1ab63758c9a8b4b 0x2d654382330169 0x22da357c4c510c1 0x13b2364c721093a) (w 0xefc382473f92ca 0x7cc35e8642877f 0xe041f2850b08ce 0x33ec19c83c50862)) (q (w 0x324c277856b08d2 0x2ddc364836b077e 0x1cfc4b2823f0032 0x645bc873e83e7) (w 0x13145f2473f847e 0x11da3a7c4f109da 0x1d3e3a786c9098a 0x28c415584fd1449)))))) (q (q (q (q (q (w 0x1da46988ab88f4f 0x1db23e3c76f0eb6 0x121453248e99506 0xb2c16c82f7125f) (w 0x1f1c6988cf092db 0x8d41ac80210ede 0x2dc32d40218476 0x22740238081010a)) (q (w 0x1cd424b88ed19d2 0x1c343c288250fea 0x8c55c843710a6 0x109c1e285c30f8e) (w 0x8fc00c84ed09de 0x8d411d802116ea 0x257c4b688e706b2 0x8e0f9873e8043))) (q (q (w 0x23b40f741f386aa 0x2d7c5ad8c790116 0x1cfc1ac80228e7f 0x8601081f30047) (w 0x1cf459284d51445 0xd1447387af18da 0x640108343068e 0x2cbc64f4021847e)) (q (w 0x31b46168c1b184e 0xc7c01183450f5e 0x6401082fd062e 0x5c46364021847e) (w 0x5ec1aa8b9306b2 0x8fc00c80210047 0x7ce0c6837c8043 0x231a39fcab910d9)))) (q (q (q (w 0x13b4277836b0862 0x5d40c186fa8f8f 0x1b440b886cc913b 0x19cc321489d913a) (w 0x12d46c348c790c2 0x1d54075881116a2 0x8fc00c82f30042 0x25b66be8822896b)) (q (w 0x13bc55c82ff1039 0x12d45b1896d101e 0x8fc00c875501d6 0x1e6a010c2f30042) (w 0xd540f742f3964a 0x2de469e42ff86b2 0x11dc3a78d2f10e6 0x25b61b48872896b))) (q (q (w 0x25d6404813310e5 0x25e61ac8355180d 0x6a24bdc40d09b9 0x1a3a4c4c0f901f6) (w 0x33a43a3468f86b2 0x13c0ae49a5900e 0x2d12027c081049a 0x26ae18f895f068a)) (q (w 0x30c24ddc50f0a59 0x271e00881c50016 0x18a24f1c35b0f35 0x2dec3fb4a0f8a6e) (w 0x290431d85ae9453 0x18ee218853711a6 0x28c600a81a30811 0x156c37583551935))))) (q (q (q (q (w 0x49c3fb455b82ea 0x276a51bc72d0dd7 0xdc0f149db81de 0x28945fd8a8e94ef) (w 0x2a3e2bc8ba6950f 0x22bc4538c331669 0x27f44648736953b 0xbd407d8b0c955f)) (q (w 0x246e39e891a9567 0x8256ec2191ad5 0x26cc4364adf86de 0x2c2664688069603) (w 0x29405583d50089 0x27e013809e87ab 0x2d5a45dc23f1175 0x144c69d4b23910e))) (q (q (w 0x2cbe18d8c149657 0x2fc24aecbfd12b9 0x142435e4b3185a2 0x2cce1178c748d7b) (w 0x34da5a2c5091999 0x14242c44b4782e6 0x272e0cf89ca8b13 0x343a566c1c11599)) (q (w 0x257c2a94b4f8382 0x2d564af8d108aa7 0x2d3a330cbfd0cc1 0x5ac5494b4f850e) (w 0x2dbe219842096af 0x2b725bac39f173d 0x2a7444f4aa19542 0x8cc6394a9d9162)))) (q (q (q (w 0x1fd403f8b6e95bb 0x15e443d4b6f8db6 0x2dee1c585de96ef 0x7ec45082670ddd) (w 0x220c4b28a6884cf 0x323a450c88110fe 0x445184b7d86aa 0xd0c0e282f30016)) (q (w 0x28c618f895f0c32 0xac40d34b87846a 0x2e9e0ec8556973f 0x2c8a002c0050541) (w 0x25345ca42a1951e 0x25bc4ae4a8f83b2 0x2c8e676804292df 0x5f437381670ebd))) (q (q (w 0x9fc4e48c8082cf 0xa846374bb3803a 0xdf412e827706aa 0x147c01284fe8543) (w 0x13fe0b28738804b 0x1d725e4c20b04ad 0x1d4c3b3872315fe 0x218c638885095ff)) (q (w 0x2f3e02c8988979b 0x2f46388831d06f9 0x1cb436d807b1525 0x20cc5224bf58fee) (w 0x301e2638ab897f7 0x302e6498c7d0eb9 0x31ca5facbf50ea5 0x24144004c0d840e))))))) (q (q (q (q (q (q (w 0x30c615a8c3e982b 0xf52619c08f199d 0x1d52628c2570462 0x64a631c0eb0316) (w 0x31d605680a900ca 0x54605681510151 0x31de3f781850e09 0x3532640c35119cd)) (q (w 0x84c1a0834d06a2 0x4ec0594c838566 0x2ce3aa816b0e5e 0x321e3fa88c9109d) (w 0x326e06881890229 0x1bfa14cc2990ea9 0x115c2f14c9d81ee 0x14ee29d8810994b))) (q (q (w 0x32ce0bf81770e45 0x5dc3ad42998532 0x5dc3b24cc7901e 0x5dc34c4ccd9032) (w 0xa64059813b199f 0x333e667877e8167 0x5740dc801b0801 0xce41878313044a)) (q (w 0xc4e0ad8bd9121a 0x45a200c0b90d41 0x23c5764cd5832a 0x1fbc464875499af) (w 0x67c19d877899cf 0x1eac1d44ced833a 0x187c57183768f57 0x13bc1fc86410d1a)))) (q (q (q (w 0x12542628ac313be 0x163c5834ac38932 0x28b60668a2c99fb 0x46a680c1890231) (w 0x21a21e5c3cb079e 0x31143b342df85be 0x31163ae8ba3079f 0x2ca681c17716c5)) (q (w 0x27da059c299027a 0x20cc26e4d0f89ea 0x1d8c0bb88169a23 0x3036606825a9a2b) (w 0x42303c6071949 0x2c7a493cc19124e 0x143c3c04ca5856a 0xc8435947819072))) (q (q (w 0x143c28885be8d67 0x349e1e683ba9a2f 0x28ba3dfc9bb0f7d 0x2a324ddc397070e) (w 0x2a364198a450e52 0x6060bc81810d9d 0x270e31a89c30bc1 0xe341c58017161d)) (q (w 0x34c62c580969a5b 0x1f924bec97d0fa5 0x2eec4394d3592d2 0x2eea69dc8ad10c2) (w 0x206c4078d3d8252 0x35163f788110e5e 0x170a580cb0110d5 0x2cf43e94d4997d2))))) (q (q (q (q (w 0x27326a6cb511032 0x204440d88230af2 0x724e6c81d0e5e 0x2a2603b808b1512) (w 0x1d743ad879f0ecd 0x355609984b89aa7 0x204a6aec44f0f3d 0x2a0e41087071506)) (q (w 0x1d7a6b6cb7512f5 0x35d643d8c8b13de 0x39452e4d7788ee 0x1d743ed86e50e1e) (w 0xdd44084d779aee 0x1db45ed86fa9af7 0x1b8a6bec75f0eaa 0x328e3ad88591946))) (q (q (w 0x22743888c990ebd 0x36266d38754913b 0x206a663ccc710a1 0x20426c5c87b02ee) (w 0x61c3714d9182ee 0x218a6cdc851101e 0x36443ae4d9d9aea 0x368e6c587669b23)) (q (w 0x36b61f28c930975 0x20426d7c0e51191 0x26cc3b44b1d963a 0x290440e4db582ee) (w 0x368e2768da31b6a 0x36d64368be30ed1 0x29c26dcc07d1211 0xa2c3ed4dbb8f2e)))) (q (q (q (w 0x4cc3684dbf90e2 0x7ec1f284bb1ace 0x370c47687549b87 0x206c69b86ee9b87) (w 0x359a69bcb391b86 0x359e40886e503f6 0x2fca69bcd3710d6 0xe7c26e4bf38a1a)) (q (w 0x98c6514dc3873a 0x23cc69b880f0dc6 0x37160998dba9a6f 0x536407814d1025) (w 0x36240a68dc51b7d 0x36644094dbf91e6 0x35ec4798375101e 0x137420885c304ba))) (q (q (w 0x36fc53c86d51066 0x35b425f88f31a2e 0x76453d8d489af7 0x170a6ccc8f30662) (w 0x13746dfc41114f6 0x23cc6cc86d51066 0x12fc69b801d1ada 0x31c436e4d379af6)) (q (w 0x23cc69b880f0eaa 0x213c21d88629a6f 0x10ee25f88f31a6e 0x29e469bcdc51b11) (w 0x34da6ccc4bf1a2e 0x366420684dd13aa 0x10346df4d37897e 0x366636a883309ba)))))) (q (q (q (q (q (w 0x9846854d379a6e 0x1d2c3ad876d06ea 0x342e3af87610eae 0x7646a442438486) (w 0x29e4121801d0502 0x6926dfc3311a2e 0x94c02c84910062 0x2e540ec82ed04b2)) (q (w 0x90c15a801d0502 0x11b423c89d50bc6 0x36646df840d09ba 0x2432121c43b1a6e) (w 0x72509c4ed1426 0x170c12e828103f2 0x20cc26e840d0822 0x284c4388a7d0daa))) (q (q (w 0x218c3ae886b109e 0x7e621d84bf0486 0x203c3aa8be31035 0x7e625f81f91022) (w 0x1a82121c4bf18b9 0x4d42af80f30afa 0x13cc3b68dbb1aa6 0x137422f883313aa)) (q (w 0x172425f8243081a 0x1d9c1f287610ebe 0x1d7c63180190502 0x90e0fc8cc70876) (w 0x317625f8be31b15 0x170c69bc2810031 0x20cc26e840d0822 0x1d7c1218c630daa)))) (q (q (q (w 0x7e4663843b18ba 0x90c6c888628487 0x104468841f983f2 0x184a121c97f09fa) (w 0x362400e8cfd19b6 0x10ee3b18d0b1afa 0x10a42168ac504dd 0x33ec50684ef08ce)) (q (w 0x1e6c0488b6c84df 0x11e42f182b5034e 0xa4c61984dd08da 0x2d7a149c2010502) (w 0x9ba233c5c30b1e 0x1d5c3ad843b0c32 0x37142e484bf0ebe 0x10ee0fc8243097e))) (q (q (w 0xebc11581e712e5 0x13cc28e83710a3e 0x13ac04b861b0c3e 0x15dc4de8427081a) (w 0x4dc09a85f90c86 0x12fc3b68dbb19f6 0x1d8c3a587570ec2 0x347412a4b6d8eca)) (q (w 0x103410581c70ae2 0x13cc2e18b5f0a3e 0x2d342bb83270a6a 0x17ac32186350c62) (w 0x1d7c25f829319f6 0x6412187650ec6 0x1d7c6318b6d1a6e 0x23cc0fc82431b86))))) (q (q (q (q (w 0x12fc6e2843b198e 0x95620d89ee83f3 0x36ea149ca4711da 0x2d36099843b897e) (w 0x24320fcc1f90eaa 0xa1c0f74b6d953e 0x1e8e20687a298bb 0x36445098b6d10e1)) (q (w 0x7e4431875d1022 0x18741b841f9897e 0x1af41d7822b0a3a 0x17dc32180f313c2) (w 0x36ec67d89df026a 0x1d2c3ad876d0eca 0x35543af87610eae 0x1af62798bfa8c3b))) (q (q (w 0x25ea4f0cb9309c1 0x7e24bdca7913aa 0x2eec43d49e193c2 0x2b7c5d94bfb90a2) (w 0x34462278d549a17 0xa2413f8ca30039 0x2d344f04ca384ba 0x2bf62068afc93c3)) (q (w 0x7467e81531765 0x1e8a5a6c4e115be 0x272268ec4071a1a 0x31456b4d378512) (w 0xbfc2704d7d8012 0x171c5688af69b13 0x10442068289031a 0x5d427745c78826)))) (q (q (q (w 0x35f44b84d998866 0x36226dfc5e312e3 0x25b20fcc1f913c2 0x21cc19884ef04aa) (w 0x208c0bb82558ede 0x1dbc4308883097e 0x12fc69d49e183f2 0x242e6be890a9a77)) (q (w 0x178c39086f70d46 0x11b423c817102ea 0x2d3457e84dd04aa 0x370c25f8d3b0486) (w 0x4cc430889b1106 0x27840fc88730ede 0x27ec37b4d898662 0x18d26e3c13310c2))) (q (q (w 0x11e42f18a651216 0x5d46e3490b88da 0x13742e38dc78dee 0x362469d82431216) (w 0x21cc3b7813313c2 0x13846e181f91106 0x26cc40d41f98662 0x4a46dd49e1903a)) (q (w 0x36266aa8d529a77 0x1d9a6e4c9b31b69 0x231c6e4887b1a12 0x2a626e4c1f9097e) (w 0x10c45208a530c36 0x21b4438886b10c6 0x12fc6e4884f0c37 0x13cc01d4dcb83f2)))))))) (q (q (q (q (q (q (w 0x2204684876c9b9b 0x70c2868bdc9b9f 0x374e22d82b89ba3 0x21f46eacd090ed1) (w 0xec1d7865a9baf 0x125452a84f3008e 0x18ec0798537151a 0x1d6c3ab874b0ec6)) (q (w 0x4d43af87610eca 0x10ec25f81370266 0x372c1218dc31bae 0x1aa209bcdcf03f2) (w 0x6e4434868b075a 0x15dc2c185f912fe 0x190c320838f085e 0x156425f89f11472))) (q (q (w 0x213c3c488651052 0x19021c7c87110da 0x13ec28f81e7142e 0x16d424a89330cda) (w 0x10c431d8a0501e6 0x172425f842b10c6 0x1e2443288290ab2 0x90c4348537109e)) (q (w 0x21c40fc886d1b96 0x90c6e44137826e 0x33ec2f589c483cf 0x113c6aa875f0ec6) (w 0x27121d6cdc3097e 0x370c1d689591476 0x4dc0fc84bf03ce 0xeb6062879483cf)))) (q (q (q (w 0x2712217c3211849 0x104c57b443b9972 0x14942ef44fb881a 0x5c455c466d8c62) (w 0x1aa65c587688d17 0x177c2f083251ba5 0x36ca3caca650c6a 0x6340b181330526)) (q (w 0x12fc1218b008527 0x10ea0f3c1e703f2 0x12fc0f38dc31476 0x1c3a09bc1f9026e) (w 0x5dc27741e78d16 0x1dbc4f8c431138b 0x12fc4118a179106 0x4dc43081f91166))) (q (q (w 0xd641aa87ae83f3 0x4dc0fc84e11473 0x7e66d18d9c826f 0x1d6a51dcb7710f9) (w 0x37143af4a559a12 0x1d54350861c95ef 0x4d428585f701e6 0x2bdc6dd8cfb0266)) (q (w 0x169c2b684f30b92 0x375209acdcf0ab2 0x2bdc5068ccd0c76 0x213a09acdcf026a) (w 0x13b22fbc85114aa 0x1c343ad861d82e2 0x295624984bf0c77 0x2bde427843110d9))))) (q (q (q (q (w 0x22c055827d0039 0x232464c816100ee 0x4cc14987dd01ca 0x1c6c0b887688527) (w 0x35ea5bbc4ed1482 0xa0413d8c2d19b6 0x12fc2fb81f90cc2 0x644ac88c10926)) (q (w 0x11fc5228dc3095a 0x30b20fcc13708e6 0x20425c5c35506b2 0x90c57e8135071e) (w 0x29145c585f703f2 0x17ec2708493097e 0xfdc6e1847f12b2 0x4dc23984dd0822))) (q (q (w 0x1b5431585de826b 0x7e64ac8a790b7e 0x229a1c7ca5510a1 0xf944f54a559b6a) (w 0xe3c5bb8d9c9af7 0x11cc26e841103f2 0x124c23f89591182 0x4dc09a84a9097e)) (q (w 0xe3e63184ec83f3 0x16fc315867f0bc5 0x15c40f889591182 0xbdc5d58c088cff) (w 0xdcc13282fd003a 0x5bc65683750fba 0x204c388875f10fa 0x12fc2fb867f16ee)))) (q (q (q (w 0x4d425484850926 0x17ec0fc856d0486 0x10446e1847f12b2 0x17de09b847309ba) (w 0x19fe4318d1b0ebd 0x9fc00e8b390491 0x30262e3866104ba 0x2c0e18f8b0305ed)) (q (w 0x214438882930ebd 0x2ddc31d429390c6 0x17dc6048b030526 0x90c2b6857103e2) (w 0x104c09a84a903f2 0x137446085fb0822 0x12144ac84e11b86 0x11cc24984bf08fe))) (q (q (w 0x35745224135826e 0x1dba0fcc8ad0daa 0x218445683e513de 0x26f4459429390e6) (w 0x12fc14982431482 0x220c46088610926 0x1374208889b1b86 0xa4e09a813708e6)) (q (w 0x1c843b7817104a9 0x218444182930952 0x4d625f8137026a 0x218c09bcb7909d9) (w 0xa4e50a870c84ab 0x218c3878b791429 0x5a43af44139022 0xa6614c88130e72)))))) (q (q (q (q (q (w 0x1d6c35080b913f9 0x1d9a2fbc8530e6a 0x17dc5dd841b18fe 0x13b423483c508c2) (w 0x35d46c484bb09de 0x172425f863b9926 0x368e14082589813 0x30b4654c22f1951)) (q (w 0x6466d81d9174e 0x12542008d889b67 0xef464384ed08d2 0x217c3ad8ab70266) (w 0x12fc428885310aa 0x302419881350b92 0x263415587508803 0x178c67388c91196))) (q (q (w 0x191406f825d185a 0x269c24885c50b32 0x2adc1da854b1556 0x362452a844f1a2e) (w 0x4d427784270862 0x35d42008c090662 0xa0435f48cb897e 0xa1e14386d08d7f)) (q (w 0x124406f879b1192 0x191430484150792 0x345c2ef85e9156e 0x10cc6c48a55089e) (w 0x1b5427784270862 0x12fc2008d751196 0x14b2200cc09026a 0x143428789590912)))) (q (q (q (w 0x9e41af8c2c9197 0x333c032808f014a 0x124407880f5161e 0x1afc6d98d89089e) (w 0xa640b18331076a 0x35d463180410032 0xa0420a46bf91e6 0x1f0e06887c2990f)) (q (w 0xedc13c80590375 0x474248879b16d6 0x18243e18b0f01ee 0x362422785df0bd2) (w 0x6402086bf0daa 0x35d468a8c63156e 0x58c1988135097e 0x1006200829911e6))) (q (q (w 0x56c05bc0b7066d 0x1cdc189cc7d0626 0x21c43c488651052 0x1e2a35fc75d10c6) (w 0x35240578c9100ca 0xa040c487c306c2 0x21b437280190082 0x109c218843316f2)) (q (w 0x218c19884ef09da 0x218c6c886bf156e 0x1004433884f1022 0x1052200c135097e) (w 0x14e426f44158b16 0x32464bf84fd0822 0x25fc3228d1113c9 0x355a673c135097e))))) (q (w 0xf9c0438307062a 0x27bc47683730172 0x1d7c099815b1aaa 0x1e3442888811026) (w 0xf9e43184bf105a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,1425561),(14,1425454),(16,100611824025647),(17,106113073422369),(18,2109625644654627942976574546575431),(21,8966153550553824026798),(29,544997684231815238),(35,15052993570294320398402),(36,8855301930079440609313),(39,211690075355078667),(42,73144218426272362591936541),(44,96768768655499),(46,7158129430351393734795),(58,544755278406032920444406988938),(68,4169446095851568226321),(70,1582191371073917348503010435743750),(74,11678122127),(75,129758144512204),(79,14026924169),(89,7084391982655930638369),(90,1094503917571096749),(91,32437338038291),(93,282270278373146871828672757766),(99,116009685147786),(100,828762947153240211),(101,1121528813870317752),(106,139104396050605),(107,136904701657289),(117,864774697848676383),(121,544988887400439881),(129,53199119357155448965939336),(131,8670987639222433071242),(133,1026926830463418551),(154,1135040711592788027),(155,9150269661035786616864),(156,1825580289944514897476308764278790),(160,12483526811),(161,125903880405126),(164,15571148995),(165,76473450479740094021795985),(166,864770299466874912),(168,7674638254518985408648),(171,864759302471499804),(179,10470162465),(189,85772108308513),(190,85771571437601),(192,702640711069343769),(197,83569393803297),(204,80273610948643),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(220,14905419600110310195234),(221,873793445264703622),(222,873797843311214726),(226,13087703212),(228,614074480144407793109569896479),(230,544992186337779753),(231,129204697268362),(233,50031738896415),(234,824258249557745814),(239,100067236438150),(240,126456052433063),(241,126455515504774),(242,126456052375686),(243,45943350546416314427760671),(244,891353100192596835057327996998),(247,12081004634),(249,869295894964707473),(250,125356406612139),(252,41875712506516145350334435928136441935),(254,7121168376110976196667),(255,132506990280785),(256,1121529912375042229),(257,10994736881930342875180),(258,2332724720236450689190755142156294),(269,837765199746654346),(270,8633918497494601515146),(271,1053944578930204810),(272,1053944579064422538),(275,901257829432717505183217172523),(276,1115162498626862568999740343115066684305809434),(278,136901546942569),(288,16978788380),(289,9298253517067185266882),(298,1116976276646346784),(307,594281947880267333963476230187),(309,123616834470152191827386402),(311,20771621605571397517375996985308880928),(323,1085464828585426960),(325,66524816007200),(326,131953476337776),(329,5608247098154999726145),(330,8855274904080005603375),(332,12886179873),(336,38884584308818101375574011492869021809),(337,11289920813158069854226),(338,1094503917571121322),(343,111612913737874),(348,837769598330101906),(349,8929066404872709161106),(350,1089973376486105234),(352,2914851301864795004957),(353,112434676557185976996888658),(354,837755299108175919),(355,517963988886544415),(359,134705476690092),(367,1135033556780458077),(377,828761299496566904),(383,12953296986),(385,623997043402050974995499638963),(388,123617129618052973334986786),(393,212356303560582988736186197389301147492381),(409,1085496716772614289),(434,5111711971772808855189187672096916),(435,138551351525532),(436,9297996750856133017614),(437,1116976276981882958),(438,9297807599672186601504),(455,864774697849159768),(458,12027736547206386761800),(470,102266997989527),(472,1468216364308684806),(473,601709891823448838970495361158),(477,126457260597382),(479,9150422813660022513722),(481,265729972281516046),(484,132506990485703),(485,7416487435122425118868),(487,1053892896446726170),(488,1139543212648243401),(490,53198639705774138227523718),(492,1135043453593067613),(497,76473745650164369412513973),(499,9150580461637145681952),(500,74962256307231153843945528),(502,262466865186225991416331452422),(503,4612231017211466883163),(504,8965991418767879520390),(505,13691871370),(506,15705137290),(512,614091710363161845846324543547),(516,1121502422369714342),(521,1116998270905450586),(522,1139543212648112304),(533,563012082808250445),(535,136901480038553),(541,9187577558973267247304),(543,544988885588303903),(545,74962256289192566078259256),(549,16107839632),(550,72846525446946367144100034),(554,134156727894233),(558,133055135768722),(561,9335110971466762797229),(563,8892389103801726271518),(564,436899196801646618),(571,9150269686874645430304),(576,977397129965658290),(582,436884901674221593),(597,1026926830463320220),(602,9298275989429750079520),(619,2515266406971510306941989988876316),(624,16913244316),(625,7158129430352400441490),(628,16980402369),(635,194620672491619),(636,1094493469995638931),(637,70428083376767420421308561),(639,702614320642777113),(640,16242229475),(641,16242262243),(651,133605831155925),(652,12550643742),(653,1134992876393865323),(668,139104530219221),(669,864776896872423488),(670,2454431560583041301546289728946210),(672,2535600816102142132265419658395682),(674,1139544311555596466),(675,108807751488354105707266086),(680,136355549880550),(681,76171514204273412018733236),(682,136355080093896),(683,1117024664487215270),(685,7121217910759141679135),(686,115462009700441),(691,247715573772009497),(693,414381198463688733),(697,9335174031210683580598),(703,139104865493112),(704,132506990739629),(706,563016481593106461),(707,2515288693821595292415957181939756),(708,307042983687456028022492430370),(712,94012204007450),(715,1139547611097038878),(719,1135039063399415980),(720,76473450479740094625972418),(721,1135037413930541228),(722,1139547609419407541),(724,702611574883614734),(726,36574175444400737622622240),(729,139101174333536),(731,139104932995265),(739,75264524597062424673362065),(755,6862891410292029530143),(759,544998782736703544),(762,563013182588420181),(763,3164338173889122375584453864415264),(765,1026942225639629000),(766,129207784546474),(767,112434676557185976996626482),(771,139104530112690),(773,134704335896755),(777,9298276039463166967980),(778,9298262511619103187123),(779,1135043461982617780),(781,74962256307173427872743503),(782,436899747295649817),(797,70727916345067745262919712),(803,7084252321032857444366),(804,16443654365),(806,14351864145614343323654),(807,8633913992245169733770),(808,14499438098204019736582),(809,297135835857880420980431011864),(810,16616688747293212372292601787174699014),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,138548935098401),(816,8892326058356624605360),(818,1116998272918749216),(819,2271889873848535090615370251567138),(820,623997044324487282614945054891),(821,14499591248083033849922),(822,75264635376620353927921863),(823,1139547611231617208),(824,73753441131984548331741263),(825,1080992561818869838),(827,4612194984016132972623),(830,121509726724252),(831,432388998896672800),(832,3948040130970779901981),(834,80273610948709),(835,2028448957264014187361744988487686),(836,14647165200672710262850),(837,4169401060405050335257),(838,14942313105852063088706),(839,125357278863499),(840,118761349242903),(841,136905506963669),(843,102815880560668),(844,80273610948638),(845,1099011914909311159),(848,34458075586179676921987090),(849,1085473625417654417),(851,86319984803870),(852,1080992561818869790),(853,1035908187906162790),(854,98967590404112),(855,1134960438653182030),(857,75263602219314245438480520),(861,1099011913835520147),(862,9298276039462697451619),(863,9150287671584193208352),(864,1080944184179867760),(867,702641815480746012),(868,9298275989428407902297),(869,1053922586415644778),(874,15705358563),(875,1121529911972421813),(885,837701418608730139),(895,684627416971264024),(896,436899747295633433),(915,16645005533),(916,1026942225236975816),(921,436892596644823057),(927,8854874055128015036448),(934,9298212923638247186507),(935,76171476905408512651911200),(952,1121530463137759433),(953,1121528814205984976),(955,8892123372176687202336),(957,837749804301860922),(959,864771402066083904),(960,623996742093032377856596476104),(961,50031738896413),(963,80273610948686),(965,80273610948698),(967,106114952691808),(970,75264635376617605148713146),(971,12012970010),(973,125356406628524),(975,481935743771099215),(977,132505983885488),(979,75264598447077568751771822),(981,5132063720829625326867595944067266),(983,138550546104444),(985,1116992768381034553),(988,133055471313042),(991,9150666051479267909830),(992,9335169527061703000269),(993,7969714102104837218440),(994,702593979610529806),(995,9150666008039900545056),(996,950360687183601812),(998,7158160953349493571718),(999,98409981984790),(1049,133605831188693),(1050,133605831123122),(1052,9298244509318241714380),(1058,869297540003881056),(1062,1134987379708313724),(1102,10201727009),(1104,1135043461780832352),(1106,837701418675838990),(1116,783705507583754289),(1117,1080969473349263407),(1118,508960089509019718),(1119,6980165699),(1120,1026942225639678146),(1121,1117019159009239136),(1122,69518842983037269615321177),(1123,1135039063196926030),(1124,409860003831472150),(1125,16309346533),(1126,1103483076057931942),(1127,1026940025743884441),(1128,436897547735801887),(1129,544999334170386520),(1130,133606032556210),(1131,594245071879327059109264850984),(1132,1026940026280878283),(1133,4787213233618450788608549353701516),(1134,133605830647955),(1135,1058448728514674830),(1136,828762948495417479),(1137,508942495779250208),(1138,1080949679992873053),(1139,1026921882392625324),(1140,74958012939024630001418265),(1141,6752310054181652938822),(1142,409860003831472142),(1143,3579078213603831308302),(1144,481917598943272974),(1145,12886081569),(1146,4464621021529240969264),(1147,623996742240588306150480822446),(1148,8965991420966902775942),(1149,9298276039463032791218),(1150,126457864577158),(1151,1085497268139057325),(1152,70124154677265752803598426),(1153,1062978716085379211),(1154,1062978716488294539),(1155,247715573772001294),(1156,436879402505281550),(1157,5050921699689747691992854635749562),(1158,53330676482079),(1159,252231819058208793),(1160,1044962122311065775),(1161,136904768422041),(1162,1139547611231568050),(1163,86319984803898),(1164,1135041812513890484),(1165,98967590502428),(1166,80273610948704),(1167,76169447916704787734986908),(1168,1040432131049119914),(1169,16980418780),(1170,819735405792378934),(1171,8412584591307429757067),(1172,1040432131183337622),(1173,136905573728409),(1174,1116998272918749241),(1175,1121530460587352215),(1176,8523422688884007772335),(1177,14315123807345938333762),(1178,16309330098),(1179,1058448728581857446),(1180,1062978718233223343),(1181,1139547611231699122),(1182,1094504467595583658),(1183,1040432131049119886),(1184,1121529913448792245),(1185,136904768422069),(1186,1044962120432017583),(1187,1040432130981970062),(1188,842269348726947979),(1189,837755296490455054),(1190,15503745190),(1191,783706608773414958),(1192,1089999759597133854),(1193,1053905541636317280),(1194,116560246309013),(1195,85768349671451),(1196,16309330130),(1197,842269899086766219),(1198,1117025214578606256),(1199,16711983288),(1200,102258474082319),(1201,132505715417264),(1202,16912711773),(1203,15772237997),(1204,58827831894042),(1205,292764765259038737),(1206,1135009369000509454),(1207,76171477306278366437310636),(1208,69521204567146905466224819),(1209,2028404384168011861222355525255174),(1210,1135009369000501275),(1211,544999333096259609),(1212,8412584584159396249734),(1213,5111783787710920992413179155554520),(1214,9150449851754151936057),(1215,8966180598543021744322),(1216,463901001343385614),(1217,15905824860),(1218,544999333096251417),(1219,129207784136843),(1220,124806851911818),(1221,129207784038539),(1222,544971292731113504),(1223,1139543212648317098),(1224,96218408665131),(1225,1058448728581857422),(1226,1139544862318485724),(1227,864757652734271518),(1228,1116999922856960055),(1229,517967838720778295),(1230,1117027414004408500),(1231,139104060407989),(1232,11745468558),(1233,63225878470682),(1234,9150422815860588953631),(1235,1085497268072218825),(1236,463901551636135983),(1237,9187514482737074856110),(1238,1135040155125456974),(1239,1062978719844114637),(1240,837769598330101899),(1241,68727060914268),(1242,29319808793407575671660558),(1243,563012083009585200),(1244,119309361143986),(1245,9150666051479402201283),(1246,74962293209726508034818248),(1247,1099011915513651378),(1248,136355549880537),(1249,616567893005251421378190950552),(1250,436899746759057439),(1251,125356406571175),(1252,106115020226720),(1253,2028404386284037923462673126735878),(1254,9298240005715929563200),(1255,1094477526070509718),(1256,1094477526070542490),(1257,563016481593196636),(1258,9187573055923462799573),(1259,53330676482073),(1260,1094498968359362743),(1261,828762948898070675),(1262,563016481593032760),(1263,563003285842837578),(1264,8855491103254895099968),(1265,1139536063003787443),(1266,1099011915513651410),(1267,139104597278893),(1268,508960089509019662),(1269,563012083009732682),(1270,1121528813870252208),(1271,414381198463688735),(1272,4169401060405050613791),(1273,3948017612972643049501),(1274,76171219020335037466517712),(1275,481939042305957930),(1276,571997214079711165617330774162),(1277,355801964828901393),(1278,265729972281516054),(1279,62871522110311706454532236),(1280,563003285842771994),(1281,355810211233259546),(1282,508966138500882511),(1283,10805059640),(1284,563013732344275035),(1285,114905475416096),(1286,563003285842886688),(1287,544997684231733304),(1288,133604756594739),(1289,37783396411922745173213215),(1290,436899747295928345),(1291,9297717521631989588033),(1292,544988886527975456),(1293,4169450602749730758703),(1294,436899197539844125),(1295,9039854957905986379926),(1296,1139547611231781084),(1297,544988887400054809),(1298,1035929081647349934),(1299,119303521927248),(1300,102265051127866),(1301,118761349890119),(1302,116010826260627),(1303,74962256293719262832951494),(1304,1121502422638190764),(1305,1121530463808970968),(1306,436899747295649821),(1307,837755296490446875),(1308,138551418396796),(1309,1080992561818869856),(1310,1121529911972389045),(1311,4612167953620597465117),(1312,508960090381549647),(1313,73753440677124285508771914),(1314,9298276039463033012434),(1315,563003285842821152),(1316,436899746758778909),(1317,74960485185552973719994464),(1318,414381199000559645),(1319,360331405865246737),(1320,436892599530545169),(1321,563013732679901276),(1322,8855491059272215289915),(1323,544999334170198057),(1324,6899901992032109551670),(1325,1116992773347090489),(1326,355801964828868625),(1327,109406776320014),(1328,292764215570333721),(1329,12483518599),(1330,1121530462130938039),(1331,131957033582792),(1332,68727597850716),(1333,76171477315273469722001586),(1334,97311141593120),(1335,8486322025807343607942),(1336,8965919329282165530650),(1337,74960485190089013101527190),(1338,508950193568358414),(1339,126457193283751),(1340,623997044324487282064988283088),(1341,11878801440),(1342,75264524642039040540418080),(1343,132505110683753),(1344,1058448728716075162),(1345,74960485050447182244085792),(1346,8412557569709867106458),(1347,73148498426729669506531502),(1348,7121190889709925294095),(1349,9150404769024406110233),(1350,5111781311830805532666432163913928),(1351,1040432681274704047),(1352,702614873418768417),(1353,409845160357371918),(1354,2535581007851665260734022372622370),(1355,97314363211856),(1356,563012083009781840),(1357,9335151511563212128460),(1358,623996742129952889802278699058),(1359,1121515062860415033),(1360,5111761502370369742772638516920454),(1361,1765467133854670854),(1362,563016481593106523),(1363,1094477526137757862),(1364,130307362480202),(1365,132506655146185),(1366,1012658830855501810954313785354),(1367,702593979610554390),(1368,58829174300702),(1369,7158165463547197448330),(1370,66524815818777),(1371,9335079443521531822237),(1372,508960090381475872),(1373,1044962122311057582),(1374,123615100291544634567647238),(1375,1139544862318362829),(1376,8929061901822569136274),(1377,1393961288191071246937290063668167638650208288),(1378,563000535318700064),(1379,136905573728345),(1380,27203930336646697224339496),(1381,101709188038688),(1382,75264524556531677361733805),(1383,1121521666105114818),(1384,1121502421899804825),(1385,117269494144196338226946082),(1386,122407096840658888262115334),(1387,8486475166888049688710),(1388,1121523865061171353),(1389,118760544583763),(1390,130307430187179),(1391,106115153797167),(1392,35737684934681),(1393,122105197422654854925770786),(1394,102816485294234),(1395,100067639132214),(1396,569511057688933808552142848134),(1397,792729752825897095),(1398,1085463728873414798),(1399,1085463729074946190),(1400,132502963200081),(1401,129207784259722),(1402,106115087179830),(1403,131947905630289),(1404,1121529913046163637),(1405,132506990543021),(1406,74962293182703810289180872),(1407,1053944577855447070),(1408,1080992561818730586),(1409,75264487744118768528711830),(1410,91812442529806),(1411,9150670557827942441133),(1412,9150422813659686715424),(1413,1135012671227568284),(1414,873796744135131270),(1415,8966135548799832473746),(1416,8929066404873044705419),(1417,62126769307665),(1418,1040432681274695830),(1419,7158124910807975280774),(1420,1085495065357689003),(1421,8523413684433464967302),(1422,864774697849143329),(1423,133605830836371),(1424,599232499111764944048062873734),(1425,1085464276884332678),(1426,15369437304),(1427,517946396499173414),(1428,138554573168844),(1429,16443080843),(1430,1121528813870399654),(1431,1121523862846480534),(1432,12282405014),(1433,8412539554211376054410),(1434,522480785875066930),(1435,9335174031210079281335),(1436,9664061455),(1437,355810211233259542),(1438,463901001410535438),(1439,508960090113040416),(1440,563003285842837530),(1441,9335169526511208620205),(1442,307042076882487431396084695084),(1443,35737282273297),(1444,1085496717980573866),(1445,129207784284330),(1446,5111781311226158132896531838591073),(1447,9187564032778806075537),(1448,105557411618831),(1449,8929021365024385925136),(1450,76171514204273412018733235),(1451,436899193714614286),(1452,564559297937638673671957897362),(1453,102266662387770),(1454,1026919682899566764),(1455,12081004574),(1456,100617260679321),(1457,105565197271104),(1458,9298244509318241452204),(1459,864749957629435968),(1460,102816283992218),(1461,1116998273120755879),(1462,75263601827453794561564703),(1463,6862837367097575030831),(1464,1139539913509036205),(1465,131951059804241),(1466,14295900304),(1467,8855121755856433774671),(1468,1116976276981891161),(1469,134156727894211),(1470,106114416091232),(1471,481935193277063238),(1472,481935193277063182),(1473,7969939278232948391950),(1474,100617260753031),(1475,1121502422638190769),(1476,1058470169796796554),(1477,15235293341),(1478,1040455770549117063),(1479,56523923687580200839815198),(1480,96768768532615),(1481,12953296926),(1482,8523269561548874842287),(1483,7158165463547868733606),(1484,1085496717980590253),(1485,1121530463741853880),(1486,698116772222091343),(1487,7158178974346951868550),(1488,96768768712870),(1489,138544975421470),(1490,130303873360038),(1491,9150666051479267631279),(1492,10470252679),(1493,134705611301043),(1494,1139543212648267957),(1495,1121528814205984944),(1496,96768768688143),(1497,1085473624612405294),(1498,436899197003243549),(1499,139102248083486),(1500,139104932790453),(1501,481935743771074586),(1502,121502545149984),(1503,8892357580805304238225),(1504,486447590205251631),(1505,1094503917571219657),(1506,1085473625149415454),(1507,1139543208688459806),(1508,1058442681200779406),(1509,247715023881977881),(1510,432378001968324625),(1511,8375646064964713889943),(1512,7121267467951457173528),(1513,65288783476248604570755208),(1514,100059182391311),(1515,1135039612953886896),(1516,53330676416541),(1517,66526963572761),(1518,9298276039463032750258),(1519,517972787999858726),(1520,128106460790951),(1521,3948017612972643278879),(1522,1134986279256858705),(1523,702640713217220636),(1524,8744810635517526139046),(1525,601696894284350887331099623488),(1526,96768767614991),(1527,14027415690),(1528,101167352160406),(1529,15772459212),(1530,6862891436130552897568),(1531,1925349),(1532,7121276478999942758446),(1533,1053895095537590298),(1534,16175112368),(1535,614091105974070521880817033383),(1536,792729752825888902),(1537,101167351849095),(1538,75264635363083714307678375),(1539,4169401059855294529565),(1540,73450877613196504096792608),(1541,10469466139),(1542,8412557569709665730702),(1543,1121530463808970936),(1544,7158160955549590634634),(1545,79172421288017),(1546,71333486338788292274503738),(1547,564559297458000805906732892294),(1548,8412584591307564245134),(1549,136351522848888),(1550,481935193411280922),(1551,85772310077578),(1552,128103306305670),(1553,1026926830463353007),(1554,101167352135833),(1555,76171477315281164759933111),(1556,1135043461781430389),(1557,68915892971991566296105094),(1558,15235186860),(1559,1026923531660058796),(1560,133603012305043),(1561,1058442681200550027),(1562,544999334170386488),(1563,1012654900665982928595003260938),(1564,508960090381090833),(1565,8412557571358597554330),(1566,68915893003520062491336849),(1567,101167352135827),(1568,1094477526137757831),(1569,9187582046078072463510),(1570,1135035755467620378),(1571,842270998598623371),(1572,824254950485901447),(1573,96218878623883),(1574,102816686727315),(1575,6899911046516069187731),(1576,435807790716356105807384920198),(1577,9298240006267967250602),(1578,1040432681274720431),(1579,8412557571909225906326),(1580,127008760971415),(1581,12953542686),(1582,1085466478122246234),(1583,133606165790750),(1584,9298280542513306992820),(1585,105563317608481),(1586,1121528813869793431),(1587,15235227820),(1588,1121521114201645228),(1589,75264635255001721230229656),(1590,98967590469656),(1591,128654941454442),(1592,3357663238223441420305),(1593,125356406571179),(1594,515041091275998237371667669128),(1595,7084387477404552478753),(1596,12081004622),(1597,1035927975088218151),(1598,85765866643483),(1599,702593979610554382),(1600,139103523266699),(1601,626471110534501579180253347979),(1602,58827831918639),(1603,1085497266058682513),(1604,1035891143395270746),(1605,7181434955),(1606,6862873409089941487648),(1607,12081004640),(1608,76473524266718038999974044),(1609,85768014356507),(1610,6862891406993494630427),(1611,69518842685763405895426071),(1612,79167052046361),(1613,55616380669045303061651592),(1614,6752188454795039784984),(1615,133052987965554),(1616,69520097465186833368743983),(1617,8892384591955559563323),(1618,133605830877331),(1619,94011465785382),(1620,11745468582),(1621,62126769430560),(1622,35737819144217),(1623,873792346222944394),(1624,432371404898557978),(1625,85768417058849),(1626,9150449851750393724950),(1627,1135035756072149085),(1628,16711983320),(1629,138555110088899),(1630,1121498023584800846),(1631,1099011913835569335),(1632,1116998273120706712),(1633,1067480117562171565),(1634,123315045737123898500644930),(1635,12885540897),(1636,6863017558368784269427),(1637,34458075586179676921987099),(1638,1035933474257379361),(1639,7084207325725359611937),(1640,1058470169058599051),(1641,20106601885204116591857456178595725346),(1642,534848131166699065170480726152),(1643,1085463728873414795),(1644,117570471193471488694116358),(1645,133602945179801),(1646,436899746691678225),(1647,96768768655375),(1648,96768768688167),(1649,1121529912375124149),(1650,117570471175457090184601610),(1651,601709892007988337295185371167),(1652,32438948716573),(1653,2312442310632799041287007601115154),(1654,12482535450),(1655,126456052375695),(1656,8892393589803596873760),(1657,1116998272918601760),(1658,69521204567149105630478486),(1659,9003105606937009922230),(1660,9003105606937009897652),(1661,68727262158939),(1662,9150670557278186627245),(1663,9335174031210683621558),(1664,65288783368158364753363089),(1665,7084360466801904328735),(1666,950361788171845811),(1667,1139543212648169648),(1668,8965680623108684734495),(1669,8892199938872944361569),(1670,129206173704365),(1671,4243233078744281899050),(1673,1139544311555612853),(1674,125906967076897),(1675,16175112400),(1676,12282405030),(1677,3357663238224448061471),(1678,1085496717645291693),(1679,8929061902373466046503),(1680,1116942189973659680),(1681,16617195810009183558124995084640542726),(1682,8412557571358597554315),(1683,128108541304966),(1684,3288653839),(1685,1058458625931436205),(1686,133603750527158),(1687,1134986277444886544),(1688,1139543212648317132),(1689,136905372786861),(1690,8633895914067468869658),(1691,1085473625216385169),(1692,76171514199766513923522732),(1693,8965680620359905665053),(1694,3948017612972643278877),(1695,842269349196734606),(1696,792729753094332555),(1697,1085496717980688557),(1698,8633941019889576411200),(1699,1139547609419391129),(1700,72846414644858892733243558),(1701,9335174031210213441708),(1702,8486367065094702366767),(1703,1139543210835968173),(1704,1139536062601134219),(1705,128649035137054),(1706,414381199000559647),(1708,8892357563211104788625),(1709,9335119933581074186256),(1710,950318351422021711),(1711,36572404367791536906428438),(1712,15369650290),(1713,1026923531458674844),(1714,1062978719977996460),(1715,58033752485730072190738479),(1716,9150404794861318774800),(1717,7158165463545855164550),(1718,138553297870992),(1719,16980418716),(1720,1134960437780660256),(1721,4612167956919938072655),(1722,1053895095537590331),(1723,5030616992655733074340535440203808),(1724,1134970884282081358),(1725,4612194984015730270287),(1726,8486475166888049926291),(1727,3357663231626371653661),(1728,8412557571358731739286),(1729,134702188167317),(1730,1026923531458674842),(1731,58034195135515950376542222),(1733,1053947873034772511),(1734,1080943081916432416),(1735,6899906528620642877518),(1736,105559626563617),(1737,5313099192975042543646),(1738,105559559176224),(1739,4612122917624323768337),(1740,436899746691670033),(1741,105562780581921),(1742,128649303654459),(1743,91812375379982),(1744,12415672352),(1745,1085463728604979342),(1746,128649035112515),(1747,1116992767508348958),(1748,9297807584827571175454),(1749,824256598611861536),(1750,5755866086741151178811),(1751,3357573164031870754841),(1752,8121000024),(1753,9150679567226287612057),(1755,14462490561363849658374),(1756,3579024164908865626129),(1758,9187041551993199403040),(1759,604188189901282329761186005174),(1760,102814874304590),(1761,16913244361),(1763,76167639856514552572633119),(1766,1022383643450728518),(1768,1135043461848539314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7233ec39d0cf9 0x21c440887370626 0xc4e41488650f12 0x34463ad84310ed1) (w 0x12fc2c58a0b1379 0x31fc3b44d578cfa 0x11842fb841b0862 0x11a41e284b90976)) (q (w 0x324c6ab84ed09de 0x4d464885c9097e 0x162c140895c8bef 0x35bc2fb83129aaf) (w 0xdd43aa4313826a 0x37c56d8d549b13 0x9746c48db59192 0x36ee2c584150792))) (q (q (w 0x6c05c841b07d9 0x27bc6768469009a 0x4cc46488ed1aaa 0xcc46dd84ef1a22) (w 0x13641d484bf0ab2 0xf9c18984db17e6 0x1052676c1350802 0x1b944368dbb8502)) (q (w 0x13bc00c84330862 0xea4676884f0826 0xc4c26d84d917e6 0x100409a84bf07ce) (w 0x33b6526873887cf 0x27bc11583e10b0d 0x14dc24a8a050b6a 0x208440e84311482)))) (q (q (q (w 0xf8640a880b0eaa 0xedc04881c70071 0x85c0d2851f195e 0x10404b857109e6) (w 0x177c20c8dcc876f 0xedc2bb86450b5e 0xf7c6dd887d1186 0x1f0c6aa89ef089e)) (q (w 0x21e438880190082 0x204c3af8ce702de 0x58c25f88631102 0x2fcc1d488f3198e) (w 0xa6426d84d90802 0x33e220cc13507ce 0x36cc3228cf717a6 0xfca2c3c97f09fa))) (q (q (w 0x15dc12e83b71866 0x344429b8a050b6a 0xf840bb876d0ed2 0x1f0c6dd8587199a) (w 0x364463180190082 0x2fcc1d483bd0832 0x23cc14c84db09b2 0x15641f38163198e)) (q (w 0x18e419884bf0802 0x35543af43b7826a 0xa646ca43e190c6 0x122c1d6891487cf) (w 0x8bc1298018875b 0xb441b1832b046a 0x1242200ccf70a4e 0x13ec6c644198cda))))) (q (q (q (q (w 0x11b426f8363046a 0x80419081930832 0x12fc2a483e70802 0xeb417e86010c62) (w 0x106614c83310cde 0xb243cd82350f45 0x10ec29c85e109be 0x19bc33e84190daa)) (q (w 0x1e6a20cc6011972 0x1b542f082c906c2 0x32e420c8ab70a9a 0xedc30086310cde) (w 0x1ca467a4419826a 0xb446b28967080e 0x19f4648843b0b16 0x13663008cb90cde))) (q (q (w 0x13ee4318db50ebd 0x15366da8d1109dd 0x13ec2a6873f109d 0x13ec63183e089f7) (w 0x113c1b08d4b1a8e 0x2adc2a783cd0922 0x18c41d6841909b2 0xedc300866f1972)) (q (w 0xede09a8331097e 0x1702162c3310589 0x1244292852b17d2 0x181c16582b9018a) (w 0x9fc3d184df1066 0x35d40bd863a87c3 0x646ce82c50833 0x172425f83e1003a)))) (q (q (q (w 0x35f42f442c58662 0xcc416286d5161e 0x646bb42c58cfa 0xa24651827f02ce) (w 0xb1423684df0f46 0xb1609a83b7097e 0x181c1ab8d7d0571 0x2bf41f0c4df08da)) (q (w 0xedc19882c51922 0xb1633e81351ade 0xd5c1ad827d16b9 0x13ee6b7863b02ce) (w 0x21b43ae84311491 0x149642788630e6e 0x149427d80190831 0x15360bd85f68833))) (q (q (w 0x1f743af8bcb0e21 0x161e649854d0e72 0x9741ab835b16b9 0x1d7c68885370b6a) (w 0x35bc3b687690eca 0x1e3a2d7c1351922 0x246a31dc63906ae 0x5ac336c35706b6)) (q (w 0x35bc2d7863b0bee 0x4d425f85c90832 0x1d722d7c4bf0a4a 0x213c431886d03ce) (w 0x10642d780190b0e 0x172425f8d6f058a 0x4d20f3c135076e 0xd740f342c586ba)))))) (q (q (q (q (q (w 0x20ca0f3c3b7026a 0x9fc3d184df09d2 0x7456f8d9c8b0f 0x161e09a84bf0b0e) (w 0x2bf42c584e9012d 0x4d46b785871922 0x172427d45878cfa 0x278c17b44fb897e)) (q (w 0x17de07b831d19b6 0x13ec431817b0f8d 0x13ee6b784bf0bee 0x13ec00e80211b39) (w 0x2a2227dc36f097e 0xeec3738a93006e 0x1c440b28db513f6 0x324c42887390ebe))) (q (q (w 0x35bc25f85f70a9a 0x161c27d8c910cfa 0x149409a83b703ce 0x79c1db84bf0b0e) (w 0x79e09a83b706ba 0x79c30084e90f29 0x79e09a8331076e 0x2bf21dbca91101d)) (q (w 0x203a274c67d1922 0x357444542938526 0xcda27dc85512b2 0x4a422788d31422) (w 0x1ce443e8ced10f2 0x283c43c45259102 0x161e520888e8a9b 0x324427483130a49)))) (q (q (q (w 0x124c09a84bf1812 0x11cc26f847f12b2 0x2042189c1e70532 0xc4e14c83130d7e) (w 0xf445e1854d10f9 0x204c38883151aea 0xe3a1e8c4931102 0x136c46783d10926)) (q (w 0x11fc4ac8313156e 0x104c25f813503ce 0x256418984db119e 0x79c09a84bf08fe) (w 0x1e8c13f80188627 0x11cc33e84df095a 0x13a21c7c31303ce 0x10621e8c5a109b6))) (q (q (w 0x4d42e484bf071e 0x4d4189835d0626 0x13a42d78018871f 0x19f426f84ad074a) (w 0xc4c0f38473026a 0xb1618982c5071e 0x12fc39b8a350eb9 0xc4e0f388630926)) (q (w 0x214443d8d3d0e71 0xedc2188048871f 0x1b543b984ed09d6 0x12a4249847f0bbe) (w 0xe3c26f8411081a 0x79c162860108e6 0x2452209c4bf026a 0xd5c1ad847f0f36))))) (q (q (q (q (w 0x11cc26f83a50826 0x104e0f382c5026a 0x12fc24987010e6d 0x1066254870f10c6) (w 0x1062292c4931779 0x104e0f382c50826 0x104c55b84fb10cd 0xb142528135097e)) (q (w 0x7c419c441383ce 0x1ce409485710833 0x13ec0bd84ec89f7 0x101c18984a90926) (w 0x104c23984df0822 0xc4e0f382c5097e 0xc4c26d8bf3156d 0x79c16284a50826))) (q (q (w 0xe6c26e4135826a 0x2eec41e41e78732 0x4cc0f386450ada 0x20ac41385df0eb2) (w 0x4d41c6838b0712 0x49c4fd4135897e 0xc4e4f08822858b 0x294c3cf85eb1485)) (q (w 0x1da43ad841387ca 0x27cc3b744fb8ece 0x15364308749115a 0x1fac2d0c1271795) (w 0x16be38f87470eda 0x19164538a3f0ed1 0x260235fc08b1301 0x26043e9407f80fe)))) (q (q (q (w 0x29e2380cb511032 0x11cc25684dd074a 0xf9452844ad9b86 0x1e5665c897a8e53) (w 0xa4e428836b0525 0x2cea3e1c4ef0ebd 0x4b45dd488b81ca 0x125424c84290d42)) (q (w 0x246e50684ef0f3e 0x201c4bd87a3159d 0x294436d82811236 0x1ff42e484bf0ea6) (w 0xf943fc88090ff6 0x5dc3a9497b9002 0x1fbc3fc897b12ff 0x2e0a4bdc1350fea))) (q (q (w 0x1e7c52e844f01be 0x1d7c37383e500fa 0x1d6a4f0c85110f6 0x246a508c85f1426) (w 0x365c37786f50dd2 0x2eea48dca111b26 0x9b407485f91a46 0x2974249862704d2)) (q (w 0x1f7449689e1131a 0x214443d875f0dce 0x220443a882d0f1a 0x172425f814d1236) (w 0x309c6608c66829b 0x76417d8aa701ee 0xdb444142698566 0x25ec25f8269029a))))))) (q (q (q (q (q (q (w 0x53468b8a78829b 0x1254665414d9ada 0x1db43b08d53188a 0x9b6509826e84d3) (w 0x323a1b6c1db15d5 0x306c28c8b631426 0xd3c1a584bf0f5e 0xd3c2d18baf0a33)) (q (w 0x13844bd814d0502 0x2d7468a8c8e829b 0x23cc140834b069e 0x536270897b029a) (w 0x20446c88a7d0a31 0x12fc0a687f710c6 0x2c220a6c4e1026a 0x4d40a684bf0032))) (q (q (w 0x29e446087948a33 0x4d43fe85190b47 0x87647c821c8a33 0x3a40988ac50ca9) (w 0x1e7c59d815d017a 0x1d7c3ee808b131a 0x214443d88131102 0x17e643a882d0f1a)) (q (w 0x13b232ac0190525 0x1f0c214842d04d2 0x10942278a2a84d3 0x1a823e1c3e50f3e) (w 0x22ac561891b892a 0x4b43e1879d1112 0xf1421480df02ba 0x13bc59d8da50926)))) (q (q (q (w 0x9a404585c909da 0x742fc85c90caa 0x2a0a134c4bf029a 0x9a60a682690032) (w 0x2e424c84290d41 0x13b42778b3b08c2 0x1dbc44188b70f3e 0x9a444c8861115a)) (q (w 0x53400e85c9097e 0x77407d89ce84d3 0xd2c1a78a848bf3 0x9a41598dd1029e) (w 0x12b2134c51909c2 0x11cc25484dd081a 0x9a613484ad8f2a 0x168c4388a130eb9))) (q (q (w 0x219c439881110c6 0x1c42134c4bf04d2 0x1d7c0b785198032 0x6463145a39026) (w 0x5360a682690b46 0x2bf2134c79f10f5 0x20cc6e184dd074a 0x33722d1c14d0daa)) (q (w 0x1e8c14086db030e 0x1fd43f784dd0ff2 0x1b544198135097e 0x24c58b4187829a) (w 0xa0400580150022 0x13741d287a304f6 0x1b54419818715f2 0x9ba0c3c5a3029a))))) (q (q (q (q (w 0x12fc0bb88090fe2 0x1fd43f787f90ea6 0x168c30c81350b92 0x97453d8d4c84df) (w 0x1374208840d0b86 0x740a686d51066 0x318c6474655830e 0x19544798019169e)) (q (w 0x168c1378af9030e 0x19560a686d51066 0x1a6c015862d13e9 0x13741d2840d0caa) (w 0x20cc2d1818704de 0x284a0c3c14d0daa 0x12fc3ae88631b22 0x9be438881110e6))) (q (q (w 0x57407380e90271 0x3644045804f1676 0x20a40a381d10eba 0xd3c0f7404f8f12) (w 0x61c3fb826f15f2 0x138409a814d0daa 0xb2c1ac86128273 0x11cc2f186d513aa)) (q (w 0x137423684791066 0x53613f8bfd0f46 0x1a84279857d0abd 0x1e8c26e845f1066) (w 0x3cc5b780bd0512 0x12fc3fc89df1776 0x53400e87fb0b92 0x20041f284e10272)))) (q (q (q (w 0x201c09a88090fea 0x138409c8347026a 0x13742e38b6e830f 0x200400e83e50ff2) (w 0x241c386426f8fea 0x9ba2bec75b0fb2 0x12b436a8833068e 0x138409a814d030e)) (q (w 0xd1c3fb414d8272 0x138409a8139029a 0x113c35e8d7a8273 0x200440488030f3e) (w 0x6a20a6c4bf0fea 0xd3c30941878276 0x5360a688cb0696 0x532137c48b139d))) (q (q (w 0x53609a84e10272 0x200440489b31005 0x168e1a78c2c895b 0xd2c2d146558dae) (w 0x14ca2d1c4bf095a 0x36120edc3b903b6 0x13741d2814f069e 0x12b42d1883315f2)) (q (w 0x53409c8135097e 0x4f40c3414d89c2 0x61e3548a1a829f 0x1e1a256ca3b1105) (w 0x422d1c13d0276 0x222c38846bd869e 0x1c440b787dd0ebe 0x21ca3cac8130ebe)))))) (q (q (q (q (q (w 0x4e425f814d1602 0x213c30d8872829b 0x1f0e3cf88008c37 0x9b24bdc4bf0fea) (w 0x3694134826d82ee 0x354c18988c703f2 0x291422785c9097e 0x53436a88330272)) (q (w 0x138409a897b068e 0x1b544198a45089e 0x4e425f861b029a 0x200425f8412829b) (w 0x7e640488030fea 0x13b2134c2130349 0x126209887d0092 0x291a189cb7710f5))) (q (q (w 0x25ee6c5861b8862 0x13ec43e8b6d1039 0x25ec3b344138826 0x104e209887b114e) (w 0x13ee4118a171165 0x124c25480490625 0x53446384fb0826 0x7e41a384bf0272)) (q (w 0x12609c84e1026a 0x21ac43984bf1365 0x126024813910da 0x1fe43a981771425) (w 0x202440384bf0fde 0x2d346df4139826a 0x1fe4236847908e6 0x1e8c26e8dc30486)))) (q (q (q (w 0x12409a813904fe 0x10c44e287528273 0x12fc3f787f9029b 0x4d43fa81391006) (w 0x160c33d827283f3 0x2e2c54642738cd6 0x138409c81f91b86 0x4e609a87fd0092)) (q (w 0x7e63fc8c771919 0x12fc09a88070032 0x242438243138272 0x1d4c4b080190827) (w 0x2b7c3e887f9003a 0x4e400e83130ff2 0x101c49c4139826a 0x33f43cd43138822))) (q (q (w 0x1f9c21f876889f7 0x160e458881d10fa 0xec33dc69105c9 0xee43c87dd125a) (w 0x1a463ec8cc70515 0x23cc29b8a97171d 0x10c455c8ccd02ee 0x9cc2da46918d22)) (q (w 0x7340ba842b140a 0x3cc2188ab90a6e 0x202c40c87d30eaa 0x1a444118815101e) (w 0x1db201dc23f0076 0x217c410888113e2 0x13ec1a385830076 0x13cc14882ad056e))))) (q (q (q (q (w 0x20cc2398cbf0bc6 0x2fcc22f846d08f2 0x12fc121831309ba 0xee09c804909c2) (w 0xb8c0e88c970ec9 0x2a2c50a41cd85ca 0x296c0e687dd0e06 0x1f4c4be89a8839b)) (q (w 0x178c14881cd1032 0x2bf426e846d08f2 0xec25f801d0032 0xd1c02482431b86) (w 0x21f20e6c13909c2 0xdc41b9826518c6 0x1a2c383427394b6 0x9cc40e88130eaa))) (q (q (w 0x12fc00e80190526 0x13841a381cd0076 0xe9c26e41cd8272 0x11e465f4273874a) (w 0x864599429388da 0x104413985710916 0x23dc65f84dd080e 0xacc02482430526)) (q (w 0xec13981cd0433 0x974653403b8272 0x101c20887a30ae2 0x31ec13282468273) (w 0x1afc3b441cd90b6 0x1d4a215c89f0fce 0x20243f787f904da 0x20ca136c7f50fe2)))) (q (q (q (w 0xc4c26e846d0caa 0x203c5b6875a88bf 0x241a2c1c85110c2 0x123438b465582de) (w 0x1e8c09c825d03a2 0x11e436b8c6a8273 0x22c3a8468b88da 0x1e8c12e82490272)) (q (w 0x1044203857103e2 0x101c2b881f10e02 0x1e5434584dd0822 0x15c209cc4bf0b06) (w 0x34ac20886d718e6 0x4e42fd8acf08fe 0x138422f8019003a 0x90c13682731b86))) (q (q (w 0x172409a80490076 0x11e421d4139897e 0x9cc6e184dd159e 0x1e540c58ab88493) (w 0x160e2c187010856 0x124c3ca8a410855 0x7c43808583039a 0xc4c2b88019003a)) (q (w 0x4e41248411080e 0x4d42e484bf04da 0x4e602482430076 0xec26e8acf1215) (w 0x9cc02482431b86 0x1fc00e41cd8272 0x1e8c2e3827f0db6 0x1c145338ad880ff)))))))) (q (q (q (q (q (q (q (w 0x290455c849302e2 0x15c40f8807f1006 0x1d4c0e68411080e 0x1fd43ff87d10ff2) (w 0xec2708135097e 0x4e402482431b86 0x1fe2708139068e 0x1c1f98d0d19e1)) (q (w 0x178c17684910776 0x137423684790c6a 0x8045ad858f1a3a 0x4d43fc8dc3097e) (w 0x28f4616856c8273 0x2b3c23f84111a3a 0x1d4c0bb81390bf6 0x1241218dc30076))) (q (q (w 0x4d43fc807f04e6 0x4e40a688028273 0x12fc3fa87ef0ff2 0x31a40154139826a) (w 0x101c2088d1d0ada 0x3134550414d8626 0x15c46958c691882 0x1044203814d0ada)) (q (w 0xec09c829309ba 0x4e603f80490486 0x26220a9c1531a15 0x15b42b88b03042e) (w 0x54c1248411080e 0x1fe456f801d06b2 0x90c03f8139068e 0x12427081350076)))) (q (q (q (w 0x64487870e8077 0x178c14882ad09f6 0x2bf426e846d08f2 0x90c6e187db10ce) (w 0x218c3ae8d910e7e 0x12425f8811060e 0x1f6c09a87f7109e 0x13841a3803b10e2)) (q (w 0x1fe01d81350fee 0x1fdc189804f0f79 0x1a2c22f8018809f 0x21a402784dd159e) (w 0x124270824310c6 0x4d43fb884f10ce 0xd1c03f803b0fb6 0x4d401d87f709c2))) (q (q (w 0x2ae40a6886c809f 0x12fc10c842f163a 0x213c12188630566 0x13c14984dd0626) (w 0xec02481350fee 0x137418987bd15be 0x1fdc027829310c6 0xee09a80490076)) (q (w 0x246a024c9f30ea5 0x5dc27784ed0852 0x3cc5dd80bd0ea6 0x1fec25f88070f3e) (w 0x1fbc3fa88010ff2 0x200436a8670809f 0x2f6340875280ff 0x1fe4396817f0a49))))) (q (q (q (q (w 0x19bc200863081e7 0x4e630087ef01e6 0x136c55b8acf0ee1 0x13c300807f0272) (w 0x1ff401d85c9097e 0x13e09a87f50fee 0x20043fb80bd0e59 0x1fe09a87f90fea)) (q (w 0x13e01d804f06ba 0x13a405ecab91005 0x5fc3fa87fd097e 0x4d401d87f90e5a) (w 0x181c23989708273 0x324409c84df08da 0x1fbc027803b0cfa 0x29b420a4139826a))) (q (q (w 0x1d4c0bb80bd029b 0x1fbc1838139156e 0x1fd43fe803b097e 0x1fe440387d1009e) (w 0x25845ab4139826a 0x13a41e883e082a7 0xec648867d0ffa 0x2f409a804f0272)) (q (w 0x12fc396875302d6 0xd7409a87f90fea 0x19ba09cc03b0272 0x1cb4079817f1b42) (w 0x2f2079c7ef0ff2 0x18c4193854f18ee 0xd845678c2d0cde 0x12fc07984db156e)))) (q (q (q (w 0x15cc30087f90ffa 0x19f4513843a81e7 0x200c2188601097e 0x3cc1ae87f90b6e) (w 0x1fd4027813919fe 0x33aa027c03b026a 0x2142079c49501ce 0x5fc43e4139876e)) (q (w 0x5dc3b6417f8e86 0x5dc3a841cd9102 0x2ac43b342198fba 0x101c208856c8487) (w 0x1d7a124c53909be 0x21ec43e86e70112 0x358a136c8630113 0x9ce6b7834d06a2))) (q (q (w 0x2452189c03b009e 0xd4c18943b788fe 0x269a027c03b009e 0xc4e2228aab1552) (w 0x344c00c8b4316b5 0x1b6c18986d503f2 0x2004403875314a2 0x1d4c0bb80bd0ff2)) (q (w 0x1fe440083e50fde 0x1fdc3fa807f156e 0xec09a84bf0ffa 0xb446b1407f809e) (w 0x6ea0fcc27b18aa 0x358c6a8832f1862 0x17e40fc8019069a 0xa4c15987a30f56)))))) (q (q (q (q (q (w 0x262451741f9881a 0x76464189cf091e 0xf861598a728627 0x8741f080f9027d) (w 0x36cc189834d1aa2 0x87633e8d6f0bf2 0x87436a87270d35 0x35bc33e84df03f2)) (q (w 0x13c03f82930076 0x1fe01d807f06a6 0x355c0a9c1530039 0x1b6c05e872d0ea6) (w 0x1cb4648812713f6 0x1fdc03f803b097e 0x1fe43a981770fea 0x12420fcc1350fde))) (q (q (w 0x1c1407b8c250bba 0xf2404b82fd062a 0xec2c5814d07a2 0x5dc40387fd009e) (w 0x2f409a87f90ea6 0x5dc0fc84db156e 0x1fd43f787f90ea6 0xec09a84bf0ffa)) (q (w 0x9cc01d407f80fe 0x1fe01d807f06a6 0x17dc38283bf0c39 0xec3fc87530ffa) (w 0x12fc09a804f00fe 0x1fe01d807f0692 0x1242024c0490fe9 0x18c41d683cd1aba)))) (q (q (q (w 0x136c55b8acf0cde 0x12fc40080490e5a 0x1ff401d807f0c02 0x12609a87f50fee) (w 0xd84567820116b5 0x136205ec7fd09b6 0x341c48288c11312 0x92403f804f0502)) (q (w 0x1ff40a9803b0b16 0x2f43fc872d0fee 0x1d4c01d804f00fe 0x28f41b1414d826a) (w 0x10ec2fd847f12ce 0x49c4fd86db029a 0x19f464887531966 0x12405e872d0ff2))) (q (q (w 0x1ff43fb87f50fde 0x1fc300804f026a 0x120433740498076 0xacc65f835118d2) (w 0x2d6a05ec601166e 0x2f4024835706b6 0x4d401d804f00fe 0x189c06f855c8077)) (q (w 0x24941c3899905ca 0x34009801713b2 0x177c2f585e90522 0x126424838d0716) (w 0x124027c35d09bd 0x1fcc0f385df0c02 0xe341c5839b0732 0x217a01dc1350076))))) (q (q (q (q (w 0x2e143e64049935a 0x26943b6407f85f6 0x4d66d08b14817b 0x96a0a6c2d105ed) (w 0xac417881a7005a 0xb60168c4882a7 0x2dea0f3c2570039 0xaac17941f9871a)) (q (w 0x92665087d0843b 0x2b32139c4cd0ad5 0x21c05d4285850a 0x179405f80d88177) (w 0x36b43a940d988fa 0xa4e3ad875d0ece 0xbce3fb8a930e59 0x26ac51282cb150d))) (q (q (w 0xd8e0f28c008627 0xe661298cef04ad 0xeb60ad88c91929 0x5521e4c1c70a8d) (w 0x126c02343d180ca 0xb5419543e1892e 0x10362608b448803 0xbf412e8b950039)) (q (w 0x10461ba8cab06e6 0x105618d88cd0c69 0x13ba215c2a9187d 0x1052222c4290986) (w 0x38432d445f890e 0x11ce2cc8afa88db 0x27b223cc60d1465 0x327a23ec773046e)))) (q (q (q (w 0x15c2240c37d0646 0x3c02e4487881e 0x55408880ae80bb 0x136604989a08223) (w 0xd0226dc08f1a7d 0x313a26ec2b10186 0x3ec3bf44df8562 0x13ee109807e89d3)) (q (w 0x55a292c0211025 0x2ba0abc133024e 0xfca2a3c2350472 0x2c60b4407880e) (w 0x2c64577456b8022 0x8bc639457384f6 0x31ca2c1c63505a2 0x15240a445c7864e))) (q (q (w 0x1b744c686f48bcb 0x17ee52d897c8bef 0x366c13d896b0f75 0x16645a78baf0dc6) (w 0x52423c880f18f2 0xbf4519860f0a92 0xeb43fb44798196 0x32b4388461d955e)) (q (w 0x14ea338c8130fba 0xdcc29d467d921a 0x101404b453b9b2a 0x5e41b9468b8ada) (w 0xc841b0870d0e6a 0x169463c863505fa 0x9840e5824682f3 0x2f042b283fd0b12))))))) (q (q (q (q (q (q (w 0x6041b941cb83f6 0x18344138b4f06c2 0x6062d28c7902f2 0x2e5a123c22f131d) (w 0x1fd40e587bb0792 0x216427a823506a2 0xc3432e86b7048e 0x18640c082fd0622)) (q (w 0x214c41385a70c72 0x217411188570f0a 0x203c0bc86010a02 0x60623c85a518f2) (w 0x217427a8d1f0a3d 0x14d4123885906a2 0x60438683210c6e 0x14042d28c7910ae))) (q (q (w 0x11e440781790c02 0xbf433d851c82f3 0x113c31886350a6a 0xa6c2e885d50bd6) (w 0x11e40bc87d910ae 0xd341a88c788303 0x60642e81810fea 0x32f406683510571)) (q (w 0x270c2ef85e11a8e 0x5e60bc866f0c02 0x5e442e84f50301 0x11e442b85590daa) (w 0x184203899482f3 0x21644c7858b0ada 0x8bc63c406182f2 0x21644c780610c1e)))) (q (q (q (w 0xd8409c406182f2 0xbf41688373185a 0x203c03085010cde 0x1ecc407406188f2) (w 0x5e647a83768273 0x6064278d550fe9 0x9620e5c4cd1a75 0xb2c2f142479832)) (q (w 0x149c12943c985b2 0xf405643fd8b7a 0x301c3ae40ad8122 0x1d6c3af8769080f) (w 0xb444a144798e46 0x162619289408adb 0x100631884010c6d 0x14c22d2c5790c7d))) (q (q (w 0x14dc54c45bd94be 0x183e0f686668c1b 0x199e60789190195 0x1d722b1c3e50ac5) (w 0xd2c5ae467b82be 0x99c14a4691869e 0x1a1a126c24b049a 0x27bc05c8461009a)) (q (w 0x57400d8469149a 0x13b41e2812502b6 0x7dc4b9426789de 0x57419c804b0036) (w 0x10f4499404b82b6 0x13f457941f78872 0xf1c23288d6852b 0x7b6312862703da))))) (q (q (q (q (w 0x10e61a683510519 0x223c617814d0519 0x5a46d082f6887b 0xd1440e833f0ed2) (w 0xcfe21e834f0e86 0xbdc1488b551539 0x15bc0bf837305fa 0x207419f89d10a02)) (q (w 0xd1411d822f069e 0x5fe21c81d9087a 0x4ee09d813d0d81 0xa3219fc17f05f1) (w 0x10e61688253046a 0x10f60bf8213067e 0x2d64343c34516b9 0x210444782a70562))) (q (q (w 0x1da40b983728d6f 0x223c60680910de2 0x10f415886c1054e 0xcfc17e86b7103a) (w 0x5fe0bf82fb02fe 0x16412d808f051d 0xa3221ec213067f 0x81c21c46b785a2)) (q (w 0x10e60bf82ef0d6e 0x5a40ad46b785ea 0xa3235fc769103a 0x1d0c35f8343068a) (w 0x48435b81d70276 0x4ee0bf80df0682 0x20743b4817306e9 0x23c12e8b590de2)))) (q (q (q (w 0xbc412d825302a6 0x223c420813b054e 0x1b0209dc17f09ba 0x84c5594153989a) (w 0x4ec0bf84391082 0x5fc0eb815282ff 0x4ee09d84390426 0x1fba0a9c07702bd)) (q (w 0x200a0bfc807060e 0x204a1a0c86d0266 0x16644ae40eb81d6 0x137614d833a8873) (w 0x1ade18f8b8706f9 0xe041c2855f1075 0x20c4e583368d7f 0x1b5e0ad815d01d2))) (q (q (w 0x39c36b81b30095 0x7ac1b9404b82b6 0xfe01f811a8367 0x1b5e08d809d0231) (w 0x1092378c05b17dd 0x1ec12547018116 0x220c4f488608497 0x1cfe3cb82f68e4f)) (q (w 0x316a330c8c10cc1 0x37c35b816302be 0x8d421e46b780ee 0x10f60098b950cce) (w 0x299c1cf83d70605 0xbb415382b318c2 0x9ec4af879a8607 0xacc21e830304a6)))))) (q (q (q (q (q (w 0x84c17882ed054e 0x9ec3cd43038d6e 0x1dc61538253087b 0x1a640af816f1939) (w 0x1adc03b877f01be 0x2cec3c346b78562 0x247400c86ff02e2 0xac434c80df129e)) (q (w 0x96c0fa82588f2b 0x50c17882a70f2a 0x21b20a1c6b70562 0x30f41be46458c8a) (w 0x5be0b780ea8d6f 0x1e5663187110ebe 0x1ade0b1889d0d6e 0x2a3cbc95310f1))) (q (q (w 0x101424347ab9a86 0x50e07d8142880b 0x17ac243c4850c69 0x1dac5a489510ba2) (w 0x14043b2879b041a 0x50c15382910cce 0x1eee15982ed12be 0x1eee3dd83510b2d)) (q (w 0x1bb23dec95f1901 0x1bb637786f3166a 0x1ef617687bd0285 0x1bb23e6c2130ee1) (w 0x1dc03d8239014a 0x3dc022819302be 0x742a780df0532 0x17ac2808b491356)))) (q (q (q (w 0x12146928b0b0c6a 0x8343dd80070522 0x199c4d58c610f36 0x1f3415982a70f7a) (w 0xbc40a182ed12be 0x84c178825a80f7 0x101c391420d8286 0xd4c0af875b0ebe)) (q (w 0x37c10680770606 0x1adc03d813b0286 0x117209dc2ed12be 0x4ec00e420d88de) (w 0x2ae43af413b81ee 0x101e2818c588607 0x8363dc820d0c69 0x27fc45d83750a49))) (q (q (w 0xd1411a82390326 0xe7c1d184470f36 0x6435b8c810c2a 0x4ec11f895f0c6a) (w 0xa9c176814300f6 0x1da4181875a8287 0x50e24281428607 0x1d7c181cba30605)) (q (w 0x1856655880e888f 0x2cec42d46679572 0x214426286668ddb 0x1bb459d8861109e) (w 0x6435b4447888e 0x50c1a38353088e 0x4ec11f895f01be 0x1d7a03dc2ed00f6))))) (q (q (q (q (w 0x32ac3aa413b9746 0x185442d41438ed2 0x23cc09e83d0888f 0x21da09ec1630532) (w 0x304c43e46159a2a 0x61c3b7466796e6 0x1da43ad875f0eaa 0x58c05288f2830f)) (q (w 0x1c03383d4814b 0x9fc5fe8c2280cf 0x1ade10a856e87ab 0x1cf2376c3451461) (w 0x1a6c64f83470b0a 0x226c1a281c30a1a 0x21dc44b85130692 0x2ff2085c6ed0216))) (q (q (w 0x283c447458584fe 0x2fe448888870b0a 0x21dc38a8adf093a 0x14340e0850f112e) (w 0x42c18e82fd0dda 0x1c561bc8c228ddb 0xc5c6478adf17f1 0x1eee2f686248f73)) (q (w 0x1bb438a83450f71 0xde4473410b8216 0xd5c6b7837996ba 0x306a376c35b06ba) (w 0x1db238ac35506b2 0x1ea4423889504ce 0x201c3a388b7098a 0x5ac3b647b98216)))) (q (q (q (w 0x21c438a87470f72 0x9f40be47158dda 0x5ec0b1831d06fa 0x1ef60b88b5e8f73) (w 0xc741bc8bf70541 0xd541ac87bd18da 0xa345d387af02c6 0xd541ac8bb3185a)) (q (w 0xa8600e81630f72 0xde6277843118f1 0x1ebc5d984c5051a 0x1ef6150835506b2) (w 0x2d7c09989fb18f1 0x16142c347cd8d5a 0x1f3413e8b5d18f2 0x223a2c3cc6d093a))) (q (q (w 0xc74473858506f2 0x2d6c3d784c50b0e 0xc5c1658c2486f3 0x161e16581d48b0b) (w 0x27240c682670df1 0xdac4fd86cd04fa 0x1bf437d87130266 0x1c54276849d0e12)) (q (w 0x1c5415083790b0a 0x1f36085801d0dda 0x1ef40c68dc70edd 0x1c543e684c512ca) (w 0x20220c6c01d0dda 0x1c54150818d141a 0x1ef6085801d0dda 0x6343de8585077d))))))))) (q (q (q (q (q (q (q (q (w 0x1bb438a82a106f2 0x30520c6c10b003a 0x268436d80930e52 0xdf43a9818f0476) (w 0xefc3fa831d11c2 0x1314276810b04ee 0x1bb438a82a11012 0xc76085801d031a)) (q (w 0x1dc27788ed1a21 0xde64d082770eee 0x42c1bc84c512d9 0xc744d080770dda) (w 0x1c5437682a1031a 0xd643dc418d803a 0x109c2e18b728543 0x58c0b28bd0863b))) (q (q (w 0x1d241e1876e86f3 0x170c68843bf9012 0xf0c2778585884e 0x268403b823b04ee) (w 0x1dc1df88a509aa 0xefe1ad83591342 0x1dc1df87c50e59 0x42c15083591342)) (q (w 0x1d7c1bc83c28543 0xd644d0873900ee 0xa8408587f904ee 0x21445c0887a8543) (w 0x24bc0e588a086f3 0x220c39c82f710c6 0xd5c1aa82cb05b2 0x42c64783170ff2)))) (q (q (q (w 0x2f343af43bf8542 0x13563fc86e702c6 0x16d2376c31717e1 0x21a4436853716e6) (w 0xefc11f8715031a 0x1c5613e827f04ba 0x2594532818d026d 0xd5416c848501ee)) (q (w 0x1bb41df823f06ae 0x2e6c38a413782c6 0x2ecc1be82d91262 0x8fc0e18317026e) (w 0x2c9447341378542 0x7ba376c619063e 0xa8411f86ed031a 0x1d7a09bc137077e))) (q (q (w 0x6363fc886303a6 0x22e412541d38216 0x58c4fe424b8dce 0xa0c1ac837d0e72) (w 0x42c3fc801d0496 0xbd40e3813710fa 0x74c14882f701be 0x74e3af831f0dda)) (q (w 0x28941488ce90ebd 0x74c1ac8d330e72 0xc7c09b810b0ff2 0x4dc00e8adf0dda) (w 0x4dc56f801c83a7 0xa8656f875e8497 0x1fe439c81650785 0xd64428808b0e22))))) (q (q (q (q (w 0x1cfa0b2c01d0032 0x59464743bf81be 0x4dc00e82a115be 0xd5439c41658216) (w 0x21ec4418c8b04e6 0x42c12587f910c6 0xe3c431427382ca 0x9ca150c9650ff2)) (q (w 0x592139c16506ae 0x303c189438f86ae 0x2282189c3170f4e 0x92c16c831306aa) (w 0x9cc1c7813702ca 0xaac4df8a248497 0xc5c09b82d90496 0x2272125c27302ca))) (q (q (w 0x1d0a139c1631a6e 0xc4e42d88b30c8a 0xc5e4948c47183d 0x108a1e1c2790039) (w 0x34fc36c4645886a 0x1dc045807d003a 0x1c561688c728ddb 0x299a39fc5e51081)) (q (w 0xf5e671858907ae 0x1dde39a807716ad 0x21421dfc3bf02b5 0x1e9e09b801d15be) (w 0xbe23dcc52914cd 0xc7c20487bd80f6 0x1c5461688d48f8b 0xb4415989d1045e)))) (q (q (q (w 0x50c0c5875e8e2b 0x1c5417b41438eaa 0x1ef417a418b8566 0x1ef62888adc8e2b) (w 0x1823e6c6010bbd 0x3fc0b740618b6e 0x206618c89da82df 0x34f202ec01300b9)) (q (w 0x8ec35b4833899a 0x19865fe86609083 0x1aca44dcd171379 0x7142b546b38952) (w 0x3360668d7c838b 0x2bba2b5c5070c1d 0x183e105858f1206 0xf8a2c1ccb90b05))) (q (q (w 0x9e462843e38636 0x22e626289b2914b 0x231e1a8834d1859 0x1d42466c195023d) (w 0x97466f48d5932e 0x22841558a7091eb 0x220c3fc88630252 0xd5456f89650e72)) (q (w 0x42c0b28137003a 0x123c17c4129871e 0x58c160875e9143 0x12f42e689f68583) (w 0x1bd416288708b9b 0x2f2400e42c58e8e 0x192a3a3c0770116 0x144c28888930076)))))) (q (q (q (q (q (w 0x73c5fb801091ef 0x73e0e587228023 0x1ee2375cc7d0dd5 0x6fc0e947b9879a) (w 0x8745aa49038252 0x4a418f8619144a 0x74a10ec903071e 0x1d7c674873906aa)) (q (w 0x10243e282910ff2 0x102600e8adf0252 0x30fc09482a903a5 0x87420481dd123a) (w 0x4a418f801d15be 0x72c39c41d3826e 0x72e44187f910c6 0x2c8210ecc8b149d))) (q (q (w 0x4dc1eb82d9125e 0x3c003812902ca 0x10220b2c10b03a6 0x4940b04137826e) (w 0x2cc406f875f0116 0x3c00389790e72 0xc7c30c8b2503a6 0x76400e8adf0ff2)) (q (w 0x4a43d3813702ca 0x1fe43d382c1123e 0x3c00389790e72 0xc7c30c8b2503a6) (w 0x76400e8adf0252 0x42c1c78165026e 0x321441e410b8496 0x7451282910fe6)))) (q (q (q (w 0x1b6c5a387528253 0x65c0aa8121066e 0x149400c8a250522 0x1e8c09bc01d0216) (w 0x36c0948bbf0752 0x2eac3018b490032 0x170c11c822f0382 0xad41b3823b046a)) (q (w 0x34cc51281bf150e 0x128446c41298216 0x58622a86d50ae2 0x5820b2c05700cd) (w 0x8d42e1822f0382 0x34cc0df8a870476 0x4a62a781290c6a 0x21e443f87970a3d))) (q (q (w 0x8342ae84ea82c3 0x584158807b12ca 0xd3c0158715038e 0x1eac699871514ee) (w 0x1c5401581e30a02 0x6fc2e184270252 0x289411d82350382 0x1602015c5351a66)) (q (w 0x1982015c02b0476 0x18043378a2103f2 0x6fc0158351150e 0xae11d8d33046a) (w 0x23642b886d508a9 0x18ac1178d330382 0x8ec11a85c30b82 0x178c04783f080f7))))) (q (q (q (q (w 0x7e403d846b16ea 0x8d42e0862b0b86 0x874373407b8476 0x94c0eb807a8253) (w 0x8d4015822f15de 0x74e5df809280f7 0xbc42f4421d802e 0xe2c36a824b8922)) (q (w 0x8746b583890ae2 0x75c31a860311fa 0x92c2458a1e843b 0x87430786d50c6a) (w 0x34cc0e0807b11fa 0x8bc577825303ae 0x8d411d802b0b86 0x6a406389d880f7))) (q (q (w 0xacc26f82f7188e 0x8bc12981d700f6 0x1d2015c02b046a 0x359c427407b832e) (w 0x98c47840c790d6 0x23b43b387550da2 0x8764798b39018e 0x92e07d80f90375)) (q (w 0x11e4158cc7f05e5 0x252c63f82928583 0xa64158431f92ca 0x131c25d438f8216) (w 0x1c8c3a98c9307ca 0x1d6c3ae875f0ece 0x13fc388438f871e 0xfc615883d782f6)))) (q (q (q (w 0x1db2149c9650526 0x165a204c75f1446 0x10243b48a210b32 0x131c3ad875f1572) (w 0x11563ae875f0e46 0x11ae3ae8a0d0ebd 0x1b5422b860301b1 0x2d7c1998b4f01b3)) (q (w 0x109c2198a7d0da2 0x80455c84ef0ed2 0x42c3aa846b0926 0x23a4263875b0eb2) (w 0x5ec01d84550ede 0x1bec3ae875f0e46 0x1d44182837288d7 0x119c06c828489bf))) (q (q (w 0x109c5e289ed16be 0x1d6455c84ef0ed2 0x11ac26f875519c6 0x1dbc474875b098e) (w 0x1c8c0bd803b08aa 0x124c37d875d0ebe 0x5ec22a876f141a 0xec37d875d0ebe)) (q (w 0x3641eb84ec81b3 0x11560ec8532850b 0x95c11b82cb0f35 0x69c10b898b127a) (w 0x13f422d85e103b6 0x119e0fc8bf713ca 0x2f72235cb990021 0x21045b882951362))))))) (q (q (q (q (q (q (w 0x11ac0088ba70416 0x2fbc2b8446b89fa 0x82c307827b0b86 0xd643a044df8b1e) (w 0x1dda275cd8b02d6 0x9ec1038257069e 0x262c629825689ff 0x1a2c0fa85c28abb)) (q (w 0x108a2c0c5fd0b1a 0x163c00846038116 0x14e459483a3012e 0x1db2307c3a3012e) (w 0x198637d875f17b6 0x1d743af88e90edd 0x3943ed466f8df6 0x26143f6468b8e1e))) (q (q (w 0x1dde44188b70e42 0x1c3c43889850fb5 0xc2c48747a3898a 0x1f743d3c7111102) (w 0x18f43d5c13b0f46 0xdc60647c58eee 0x23a607a84910062 0x1fb448b830705c9)) (q (w 0x34a44c648f1916e 0x1f6c33d881105d2 0x32d44788cfb10e2 0x4f61988347027a) (w 0x2594320854d10e5 0x69c24880df027a 0xa4400c88e90776 0xd1c338413d819a)))) (q (q (q (w 0x190409d89650f46 0x1eac3bb454d8eee 0x1e8e3d3875e8eef 0x13bc3e384270f01) (w 0x2c3c09e854c8f03 0x1a4c1cd83a70076 0x115c2ef847b0bd6 0x20d406685390c1e)) (q (w 0x189a066c517073e 0x2de4408813d862a 0x4f4411454d8e1e 0x153426287210d92) (w 0x4f6631878107b2 0xc401b80070c9d 0x6407b84910776 0x42c159818d027a))) (q (q (w 0x145c1d1839f019a 0x17ac41a82910d26 0x14e430784570bbe 0x155c13d8612806f) (w 0x32940ec81a700b2 0x20d429c839b074e 0xdc00c81db0d26 0x24c19686d6819b)) (q (w 0x99c3a4413d8c9e 0x212c3d688991012 0x1b26509854d90e6 0x2f46a2883908f2) (w 0x58c0c480a312ca 0x2dac08d81190086 0x314248813d0a52 0x76c0668b0f001e))))) (q (q (q (q (w 0x145c1d1839f0032 0x11ec34988350522 0x14e430784570bbe 0x2bc427740a3806e) (w 0x1ddc6318d590f8a 0x9543e3874f0522 0x20d414883a70eee 0x115c2ef85eb0d26)) (q (w 0x3360518c630a72 0x36400e808b071d 0x31641978b14827b 0x1904430474f83b2) (w 0x20223d3c13d0f03 0x21843b788731a36 0x19bc0e484ec8f57 0x14e4349874f003a))) (q (q (w 0x3340518c63006e 0x1c3c18a890c8393 0x318c29287ab098a 0x1d3c00e47c58276) (w 0x3340e483d90f8a 0xdc34985390146 0x3361f880d88147 0x3641eb86410a99)) (q (w 0xe9c3bb861306b2 0x177c2f586930522 0x20d4051810b0a72 0x190432f41c988ae) (w 0x27c03b85c30582 0x63c08b89a10476 0x1ef42e08d8c87e3 0x24c12382570a52)))) (q (q (q (w 0x6461583f102ce 0x724309835912ca 0x2400780c50922 0xe9c051810b161e) (w 0x20d434985390a2e 0x115c2ef847b0bd6 0x20d4148818d006e 0x247435e87388147)) (q (w 0x1e8c00c81db147e 0x21ec43188510fba 0xa441d3875f1106 0xadc01b860f0d26) (w 0x14e441a80a30566 0x1d2421f89168393 0x22b445b87ed0d02 0xcc467d88610ede))) (q (q (w 0x1af44b243318566 0x23e419888730c82 0x1a4c1cd83a703b6 0x183c22b85df0bd6) (w 0x14e441a80a3006e 0x5c412a43318392 0x5ea1f8c75d0e1e 0x1c1a23dcc63068e)) (q (w 0x183e390871f1426 0x183c4bb8641116d 0xd1430946418bf6 0x11ec14887770c82) (w 0xcc24846418566 0x362019c3b90a66 0xcc47c86bd0c82 0x28c0e483310032)))))) (q (q (q (q (q (w 0x1a4c2ef85eb006e 0x115c28b8539106a 0x361a019c3a70736 0xb1403b860f17b6) (w 0xd1427f8cd715de 0x259406c83f10f8e 0x2c6c4fc86130d7a 0x291447c84890a66)) (q (w 0xadc46580331976 0x1e6a01bc2b308f6 0xde01b88cb06a2 0x176c1da87bf0921) (w 0x232c01d8a9b0752 0x1f6459f87e68147 0xb1631584908393 0xe2c1c3814903f2))) (q (q (w 0xb1616285de8663 0xb1423f85db0c69 0x1e6c29683450656 0xadc15980fd1196) (w 0x259455c84468737 0xd140bd801d0626 0xed62a485291896 0x1f341da83450801)) (q (w 0xecc1cd84830912 0xcc447c83a90d7a 0x3f401b80d70f36 0xadc15988cb0066) (w 0x3f60218cd4806f 0x123c35e8d8309b6 0x5242968ad911f2 0x1e6c25480d70032)))) (q (q (q (w 0x10c46643319196 0xd1435e84db1b06 0x1b021cdc79b0032 0x1b2c3c3884d0cee) (w 0xcc429a862d0736 0x35c15b85df0f9a 0x1e6c69988410952 0xcc601b80191196)) (q (w 0x1af426d895501f9 0xe2c24588f9068a 0x35c254879b0662 0xdc00c88cb0066) (w 0x1f241a88a4481fb 0xd144aa819516d6 0xcc35e8c4b09b6 0x32ea198c79b0032))) (q (q (w 0x1e6c19888f906a2 0xde07e80371196 0x210469984db04d9 0x232c00c879b0662) (w 0xadc01b891d10a2 0x255c1eb815a81fb 0xadc48e88cb0d7a 0x1f7407e871101ca)) (q (w 0xde01b875f0566 0x2cec39c835902dd 0x1d7c38880e50b42 0x3f643188510fba) (w 0x14cc0e380e50f9d 0x2a4c1a7872a84db 0x9b43ec87db0dda 0x1be2136c2b302e2))))) (q (q (q (q (w 0x22c1a7817b1526 0x3f4136870f0e1a 0x741dc88cb0f36 0xacc01b81db0032) (w 0x3f41a780d881fb 0xdc0ed80190f36 0x307462f40379196 0x7207ec75b0eba)) (q (w 0x2e745b4426d9a7e 0x21cc33b886c8663 0x12e2198c5350662 0x484198886b196e) (w 0x2d04430433196d2 0x484198839b909e 0x14b42a4844f16d2 0xcc61a885e90912))) (q (q (w 0xece4c3820f0529 0xed64288c1d10f5 0x185c1d9833110c6 0x271c5b4812106a2) (w 0x178422784890a66 0x232c01980370bd2 0x8dc2258416806f 0x82402984e304f2)) (q (w 0x298c15781451636 0xcc61ba86dc855f 0x29441d9c375101d 0x9e447983311b12) (w 0x16c493825704ba 0x4cc3fa445787be 0x105a23dc75b109e 0x18c047844b0476)))) (q (q (q (w 0x1c0358b1b08ae 0x5ea031c533138e 0x1c40ae816302aa 0x3f41cd808b049a) (w 0x57a035c93b0a92 0x13143e140718d16 0x5c403840fd8266 0x25d404580fd0e1e)) (q (w 0x1da46888a9881fb 0x1aa126cc5f0ede 0x24ec2a4824d01fa 0x18c0dd40fd8a6a) (w 0xbdc15781db13f2 0xea424585e10c5a 0x271c2a4803301ae 0x122429988cb0a5a))) (q (q (w 0xdc2f4838b08b6 0x3f423d40638076 0x6400e80db00d6 0xabc0e3844f00c6) (w 0x122c2f0862d05ee 0x152401980d70752 0x14cc465852d138e 0x17a41c5845b0912)) (q (w 0xa92031c03b006e 0xea4031806b845e 0x232c4e3803301ae 0x17a41c584890a66) (w 0x3f664584bc80c7 0x1fe4099806b0769 0xea4031875f10c6 0xe2c01b803301ae)))))))) (q (q (q (q (q (q (w 0x14cc46589c7089e 0xcba031c5e90912 0x42c49482f70032 0x21ec09980fc80d7) (w 0x3f63af88630ff2 0x2b220edc1331839 0x281418084950af6 0x1894311843114ae)) (q (w 0x76c43887db10da 0x35542068a04849b 0x93441d886b114e 0x130c2608cd2854b) (w 0x217c0c082af8c4a 0x213c42987850fb2 0x354a1dac2a5104a 0x1d743a8876d055e))) (q (q (w 0xabe3ab874b0ec2 0x10c41ca83090d29 0x1f4440183e50c4a 0x1de43fd8801100e) (w 0xabc1da87f50fee 0x14d428a83bd0a96 0x1f242fd853a855f 0xcb414c819509de)) (q (w 0x11cc1ad8427177e 0xabc517836101ba 0x271c07e86390446 0x113c24485330a5a) (w 0x1ae245806b0716 0x2f74035846b08c5 0x17ac29989c700c6 0x17a42f0845b0912)))) (q (q (q (w 0x18e01b88cb0066 0x1ae5fa8b3918fd 0x3f6108823b1279 0x3644d28a1310c1) (w 0x2594150813d0532 0x42c00e85250032 0x21b468d88028423 0x2efc10e86da8543)) (q (w 0x99413182a10b86 0x2f6c386421d86ea 0x874157c85110be 0x22740b28364843b) (w 0x874330430982c6 0x84411a823b0612 0x3f4292847f0c6a 0xbac6b5803301b6))) (q (q (w 0x232c3cd838b03ba 0x76400c860b003a 0x116c15c810b0a66 0xdc03182910912) (w 0x182c3cd89e70076 0x18c01b88cb0076 0xbc44dd80a281fb 0x16642ce85930aae)) (q (w 0xabc292421d9196 0x42c00c801d027a 0x8d449e8921055f 0x180410e8361045e) (w 0x14cc31688a0843b 0x14a431b432d8a5e 0xb1429643958906 0xbc41758395076b))))) (q (q (q (q (w 0x1e6a196c5df065a 0xcc1968617043a 0x177c03180371196 0x1ac00e421d81fa) (w 0x2edc5df829904a6 0x11cc1ad822f046a 0x18043cd83610aae 0x87446580331a5a)) (q (w 0x3f42ef8063006e 0xcb64f18b6a80d7 0x77c23981d31341 0x296c1b941d38f36) (w 0x24c23c86470dae 0xd6c4d0829900ee 0xd845178483065a 0x77c5b880a3073a))) (q (q (w 0x180403581d30f36 0x34b42ef88cb0066 0x31405f800f0012 0xdc07e821d161e) (w 0x1dc066406b80c6 0x1cb2051c9a106b2 0x1fd43fb880113e6 0x77c051832a83a7)) (q (w 0xa641b989cc8147 0xd940c484d8865b 0xec0518ad9065a 0xa52051c2fd03be) (w 0x166c47f440d8416 0x14a41ca840d0146 0x2e82051c48303be 0x77e327809304f2)))) (q (q (q (w 0x334045896910b1 0x259457f81d318fa 0x61c3018446872b 0x58c11a8151084e) (w 0x1cc0aa8359032e 0x7404c8045072a 0x54601d81df0032 0x15240a8822f0529)) (q (w 0xed41d580a30a5e 0x291406b879b0752 0x237405f80c500d6 0x34b45878009001e) (w 0xdc03180fd043a 0x1c6a01bc0331196 0x1f9c43688031b5e 0x1c446d787f880c7))) (q (q (w 0x1d7c035c8630fba 0x18e03187688147 0x316008820b0731 0x35e6c18b1f01b9) (w 0x202207ec18909a9 0x77e262815198e2 0x21b440188ef1039 0xe561178010843b)) (q (w 0x2bca1dac0111696 0xac2206c20b0aba 0xadc2f4441780ee 0x32ac42d445788b6) (w 0x21f2231c08b198e 0x9bc4ec421d843a 0x118c655821c84df 0x6ec184846b830e)))))) (q (q (q (w 0x58c2354473870e 0x11cc53184d586ca 0x42c1da803b0a4a 0x11ce652803301b6) (w 0x16412c80310375 0x12441c38473003a 0x1e6c3178321065a 0xcc4ac85df148a)) (q (w 0x9bc0858ca5076a 0xc617c82fd05f6 0x1dc048807b071d 0x16412c81bb028a) (w 0x2ba03dc10b0076 0x2541c7806d140e 0xbe417e803900ee 0xe6085801d0a4a))) (q (q (w 0x61c23188e30439 0x2bfa04ac10b0612 0x6ec04a838f08c6 0x1ec00e85250072) (w 0xe741e980db0f36 0x10ec1908cb907b6 0xdc019803b0c62 0xbf40858ca5076a)) (w 0x122423f838b05f2 0xbec13780310c16 0x73 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,125356406571143),(8,15772057772),(10,125356406571155),(12,1425561),(14,1425454),(16,100611824025647),(17,106113073422369),(18,2109625644654627942976574546575431),(21,9187573055920308412589),(22,824254950485975175),(24,41875611087038068266630468738523381910),(25,133605831123124),(27,133606166773940),(28,41875732788927562243029755632242966678),(29,1990877),(31,65289410679054060817121415),(35,15052993570294320398402),(36,1135043461780512846),(37,145657469994582758418088424583737152626714),(39,1139532215988355265),(42,73144218426272362591936541),(44,96768768655499),(46,96768768565387),(48,1139547611097399374),(49,8855274924977035280416),(51,53199119357152700186869899),(53,6863008534121461055519),(56,6715299439453808091150),(58,544755278406032920444406988938),(63,58639654561377445085495434),(68,8855491076864669868111),(70,1582191371073917348503010435743750),(75,129758144512204),(79,14026924169),(81,837769596450373664),(82,7084342435913606955041),(86,62870636662092568835793031),(89,7084391982655930638369),(90,1094503917571096749),(91,32437338038291),(93,18943101413719356199588435142595698698),(94,1116994972639232050),(98,8671005642625423638703),(99,8633940996795402772527),(100,828762947153240211),(101,1121528813870317752),(102,1094476974502641678),(106,139104396050605),(107,74055672586945935891988629),(108,133601133002782),(117,864774695634083871),(121,11053877410920335088465727098174566953360583507991),(126,837758051914293344),(129,53199119357155448965939336),(131,8670987639222433071242),(133,1581239),(136,36558171682005433899783182154179158156),(148,5313144231170406998047),(154,8523220017002955939872),(155,38219767469498446667633500217307955340),(156,1116998272918601785),(157,16912195614),(158,601709588116155319227438530639),(160,12483526811),(161,1080969473886117918),(164,15571148995),(165,76473450479740094021795985),(166,100617462104214),(167,1022419930287661190),(168,623977999425646140084698996753),(169,78617229123606),(171,7084108220690336047131),(176,8929278100439044980774),(178,53199119357154349924098187),(179,10470162465),(183,105555331112985),(188,36574175408367542557081632),(189,85772108308513),(190,85771571437601),(191,9150449853946866901047),(192,837720113729355807),(197,1094477526070411414),(198,12483035186),(204,80273610948643),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(217,35737416572960),(220,14905419600110310195234),(221,873793445264703622),(222,873797843311214726),(226,1026919682832433294),(228,8855256863844986175520),(229,1135040709243666528),(230,136347495440417),(231,8965820250090296008734),(233,8633913981794842525727),(234,824258249557745814),(237,3948013104425213583391),(239,5111627763134717738220436209262609),(240,126456052433063),(241,126455515504774),(242,126456052375686),(243,96768432914478),(244,891353100192596835057327996998),(246,39879294332345460507829644890776936492),(247,12081004634),(249,869295894964707473),(250,125356406612139),(251,117269494288329120636485649),(252,16376553667),(254,7121168376110976196667),(255,132506990280785),(256,1121529912375042229),(257,10994736881930342875180),(258,2332724720236450689190755142156294),(262,1121529362283692178),(264,5111781311830583951036423406321714),(268,100059920646177),(269,837765199746654346),(270,8855301948771137740814),(271,1053944578930204810),(272,1053944579064422538),(275,901257829432717505183217172523),(276,1115162498626862568999740343115066684305809434),(278,136901546942569),(288,16978788380),(289,128648162664478),(291,8412584591307429953678),(292,69520097636370898410143791),(293,873798944634888330),(294,22655951715797658001791530313165765987086694187039),(298,1116976276646346784),(307,16617317568851475349470863333563555869),(308,7158178969948368552070),(309,123616834470152191827386402),(310,842268247806033966),(311,1094498966815826086),(313,1085473625216319521),(322,8965820264934105907288),(323,1085464828585426960),(325,66524816007200),(326,131953476337776),(329,9298212957727470321678),(330,1094503917570834570),(332,12886179873),(336,72542411870119762564743199),(337,11289920813158069854226),(338,185597557035723626882192443053621143447986450328813599),(343,74962366987671411342295196),(344,837755294745616398),(348,837769598330101906),(349,8929066404872709161106),(350,1089973376486105234),(352,1080966175619547150),(353,112434676557185976996888658),(354,75264598438093461053292694),(355,517963988886544415),(359,134705476690092),(367,1135033556780458077),(377,6862891388849807941646),(383,12953296986),(385,1135039054002520094),(388,2810193375402993814417221694478998006437863457),(393,1135039063197450352),(395,571984822184222738847559286939),(398,1062946278747152465),(399,9298212957727469338638),(408,864770296513822736),(409,1085496716772614289),(415,72542633514826559149883531),(416,1080966172666748955),(433,8486322025807343648902),(434,5111711971772808855189187672096916),(435,138551351525532),(436,9297996750856133017614),(437,1116976276981882958),(438,1040428282691068039),(444,1053895095470391310),(455,1053944579668279310),(458,15772057771),(460,1035927981665935530),(461,1134960437914877978),(470,6862891406991749799958),(472,1468216364308684806),(473,105558351151136),(474,15772434612),(475,1139547611231625394),(477,126457260597382),(479,6789226010294664552474),(481,97318390079534),(484,16309174453),(485,7416487435122425118868),(487,1053892896446726170),(488,66496823744058005491163275),(490,132504104689839),(491,85772107784223),(492,1135043453593067613),(496,123314123386405014953541657),(497,9335174029561080242357),(499,105563586035768),(500,74962256307231153843945528),(502,262466865186225991416331452422),(503,4612231017211466883163),(504,1116976276981907546),(505,13691871370),(506,15705137290),(510,72846377854976078946623658),(512,9187523502581048852632),(514,129206643695786),(515,1089999768187617431),(516,1116943287270490137),(518,9298240006267967234221),(520,8523269560994420498464),(521,56220658859159717710913550),(522,1121515066753458342),(523,837755302194708511),(524,11476099098),(533,101167352160403),(535,136901480038553),(540,9335169526511208628397),(542,8892357563211104788655),(543,544988885588303903),(545,74962256289192566078259256),(546,436899196936232992),(547,1080969468920061984),(549,16107839632),(550,72846525446946367144100034),(554,1040455772025577647),(555,133605830910099),(558,133055135768722),(559,9187374865650665439383),(561,8855301882246322184207),(563,1099011915513651375),(564,436899196801646618),(565,623994323982949556183110115360),(566,1012654900665982928595003195398),(571,9150269686874645430304),(572,131951864578078),(573,12482887707),(574,1121528813870252205),(576,73147133322625620112515186),(579,136905573728407),(582,436884901674221593),(597,1026926830463320220),(598,1135039063197065312),(602,9298275989429750079520),(618,2810220604971484099005214769639575122870804527),(619,2515266406971510306941989988876316),(621,842269349196734603),(622,517946396431958042),(623,132506923163821),(624,16913244316),(625,7158129430352400441490),(628,7084373966059203543104),(629,8633855407512231354399),(635,194620672491619),(636,1094493469995638931),(637,58639802157849682434678950),(640,16242229475),(641,16242262243),(652,11677728792),(653,1134992876393865323),(658,105565397712943),(670,2454431560583041301546289728946210),(672,2535600816102142132265419658395682),(674,1139544311555596466),(675,936843840987472008),(678,623978000606386389489444716575),(680,136355549880550),(681,76171514204273412018733236),(682,136355080093896),(683,1117024664487215270),(685,7121217910759141679135),(689,486447589735653418),(691,247715573772009497),(693,277330306866150144393750085666),(694,16712007861),(697,1085495065290580110),(702,819738700299894798),(703,139104865493112),(704,8892389114799929794740),(705,136905573990571),(706,1062946275592904734),(707,100617461899414),(708,1121529913448865973),(712,94012204007450),(715,1139547611097038878),(719,1135039063399415980),(720,409857804741091353),(721,842259452384034894),(722,68727262290027),(724,702611574883614734),(726,36574175444400737622622240),(727,9150404801464227528795),(729,139101174333536),(731,139104932995265),(734,8560329672979988996110),(739,9187505471138766872729),(742,284758551158975401028275748890),(754,136905372786883),(755,6862891410292029530143),(759,544998782736703544),(762,563013182588420181),(763,74960485014379899432206352),(764,1094501715594895495),(765,1116998272919207993),(766,129207784546474),(767,112434676557185976996626482),(771,139104530112690),(773,134704335896755),(774,4612231016111888195664),(778,15369502753),(779,1135043461982617780),(781,4612194978517702271008),(782,837755294745616406),(797,16980123744),(802,508950193299922958),(804,16443654365),(806,14351864145614343323654),(807,8633913992245169733770),(808,14499438098204019736582),(809,297135835857880420980431011864),(810,292764214429425678),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,138548935098401),(818,1116998272918749216),(819,16107307089),(820,623997044324487282614945054891),(821,14499591248083033849922),(822,139101174202396),(823,1135043455740018718),(824,864791194214596639),(825,1080992561818869838),(829,49480170913806),(830,7084252339178893148191),(831,432388998896672800),(832,3948040130970779901981),(834,80273610948709),(835,8412584595156056277167),(836,14647165200672710262850),(837,819738701105192983),(838,14942313105852063088706),(839,125357278863499),(840,1026923531190263965),(843,102815880560668),(844,80273610948638),(845,1099011914909311159),(848,34458075586179676921987090),(849,1085473625417654417),(851,86319984803870),(852,1080992561818869790),(853,1035908187906162790),(854,98967590404112),(855,1134960438653182030),(857,9187433412444143427720),(859,1062978719843836079),(861,1099011913835520147),(862,1026923531458551947),(863,15704358979),(864,1080944184179867760),(867,702641815480746012),(868,5111627780967406622233091075473439),(869,1053922586415644778),(874,15705358563),(875,65288783350142316842197135),(885,837755294678491163),(888,14027415695),(895,684627416971264024),(896,355825057190502431),(906,1121499123901980838),(915,1134975283402194958),(916,3948040130970779901969),(921,436892596644823057),(927,136904701403248),(931,8670762443290964123663),(934,9298212923638247186507),(952,596756014607177867081553363110),(953,1121528814205984976),(957,837749804301860922),(959,864771402066083904),(960,138546250481742),(961,50031738896413),(963,80273610948686),(965,80273610948698),(967,106114952691808),(970,12886147105),(971,1053968764360220768),(973,125356406628524),(975,481935743771099215),(979,41875611072170697540845033575274152028),(981,1135009369000632352),(983,138550546104444),(985,1116992768381034553),(988,131957033328807),(989,563016481593163832),(990,15906275499),(992,9335169527061703000269),(994,5111642645317109337885173231624239),(995,9150666008039900545056),(996,950360687183601812),(1036,100617461899411),(1049,4612167953620597694493),(1058,869297540003881056),(1062,1134987379708313724),(1093,2914833287466285522969),(1101,9150670557827942711496),(1102,10201727009),(1106,52896887902249042893193350),(1116,563012083009724507),(1117,1080969473349263407),(1118,508960089509019718),(1119,6980165699),(1120,1026942225639678146),(1121,1117019159009239136),(1122,69518842983037269615321177),(1123,16980402363),(1124,409860003831472150),(1127,1026940025743884441),(1128,436897547735801887),(1129,544999334170386520),(1130,864791192133902366),(1131,594245071879327059109264850984),(1132,1026940026280878283),(1133,4787213233618450788608549353701516),(1134,133605830647955),(1135,1058448728514674830),(1136,828762948495417479),(1137,508942495779250208),(1138,1080949679992873053),(1139,1026921882392625324),(1141,6752310054181652938822),(1142,409860003831472142),(1143,3579078213603831308302),(1145,12886081569),(1146,96218407903247),(1147,16980418674),(1149,9298276039463032791218),(1152,70124154677265752803598426),(1154,1062978716488294539),(1155,247715573772001294),(1156,436879402505281550),(1158,53330676482079),(1159,252231819058208793),(1161,136904768422041),(1166,80273610948704),(1167,76169447916704787734986908),(1168,1040432131049119914),(1169,16980418780),(1170,819735405792378934),(1171,8412584591307429757067),(1172,1040432131183337622),(1173,136905573728409),(1174,1116998272918749241),(1177,14315123807345938333762),(1178,16309330098),(1179,1058448728581857446),(1181,1139547611231699122),(1182,1094504467595583658),(1183,1040432131049119886),(1186,1044962120432017583),(1187,1040432130981970062),(1188,842269348726947979),(1190,15503745190),(1194,116560246309013),(1195,85768349671451),(1196,16309330130),(1197,842269899086766219),(1198,1117025214578606256),(1200,102258474082319),(1201,132505715417264),(1202,16912711773),(1203,15772237997),(1206,1135009369000509454),(1207,76171477306278366437310636),(1210,1135009369000501275),(1215,837722861367410721),(1216,463901001343385614),(1217,15905824860),(1219,129207784136843),(1220,124806851911818),(1222,544971292731113504),(1224,96218408665131),(1225,1058448728581857422),(1228,1116999922856960055),(1229,517967838720778295),(1230,1117027414004408500),(1231,139104060407989),(1232,11745468558),(1233,63225878470682),(1239,1062978719844114637),(1241,68727060914268),(1242,29319808793407575671660558),(1243,563012083009585200),(1244,119309361143986),(1248,136355549880537),(1251,125356406571175),(1252,106115020226720),(1254,9298240005715929563200),(1257,563016481593196636),(1258,9187573055923462799573),(1259,53330676482073),(1262,563016481593032760),(1263,563003285842837578),(1267,139104597278893),(1268,508960089509019662),(1269,563012083009732682),(1270,1121528813870252208),(1271,414381198463688735),(1275,481939042305957930),(1277,355801964828901393),(1279,62871522110311706454532236),(1280,563003285842771994),(1281,355810211233259546),(1282,508966138500882511),(1284,563013732344275035),(1285,114905475416096),(1286,563003285842886688),(1289,37783396411922745173213215),(1292,544988886527975456),(1294,436899197539844125),(1296,1139547611231781084),(1297,544988887400054809),(1298,1035929081647349934),(1300,102265051127866),(1302,116010826260627),(1305,1121530463808970968),(1307,837755296490446875),(1308,138551418396796),(1311,4612167953620597465117),(1312,508960090381549647),(1314,9298276039463033012434),(1315,563003285842821152),(1317,74960485185552973719994464),(1319,360331405865246737),(1320,436892599530545169),(1322,8855491059272215289915),(1323,544999334170198057),(1324,6899901992032109551670),(1326,355801964828868625),(1328,292764215570333721),(1329,12483518599),(1331,131957033582792),(1332,68727597850716),(1333,76171477315273469722001586),(1335,8486322025807343607942),(1336,8965919329282165530650),(1338,508950193568358414),(1341,11878801440),(1342,75264524642039040540418080),(1343,132505110683753),(1344,1058448728716075162),(1351,1040432681274704047),(1353,409845160357371918),(1354,2535581007851665260734022372622370),(1356,563012083009781840),(1359,1121515062860415033),(1361,1765467133854670854),(1362,563016481593106523),(1366,1012658830855501810954313785354),(1370,66524815818777),(1371,9335079443521531822237),(1372,508960090381475872),(1373,1044962122311057582),(1374,123615100291544634567647238),(1375,1139544862318362829),(1376,8929061901822569136274),(1378,563000535318700064),(1379,136905573728345),(1381,101709188038688),(1383,1121521666105114818),(1384,1121502421899804825),(1385,117269494144196338226946082),(1386,122407096840658888262115334),(1387,8486475166888049688710),(1389,118760544583763),(1392,35737684934681),(1393,122105197422654854925770786),(1394,102816485294234),(1395,100067639132214),(1396,569511057688933808552142848134),(1398,1085463728873414798),(1399,1085463729074946190),(1401,129207784259722),(1402,106115087179830),(1403,131947905630289),(1405,132506990543021),(1408,1080992561818730586),(1410,91812442529806),(1411,9150670557827942441133),(1413,1135012671227568284),(1414,873796744135131270),(1415,8966135548799832473746),(1416,8929066404873044705419),(1417,62126769307665),(1418,1040432681274695830),(1421,8523413684433464967302),(1423,133605830836371),(1425,1085464276884332678),(1427,517946396499173414),(1429,16443080843),(1430,1121528813870399654),(1431,1121523862846480534),(1436,9664061455),(1437,355810211233259542),(1438,463901001410535438),(1439,508960090113040416),(1442,307042076882487431396084695084),(1447,9187564032778806075537),(1449,8929021365024385925136),(1451,436899193714614286),(1453,102266662387770),(1454,1026919682899566764),(1455,12081004574),(1456,100617260679321),(1457,105565197271104),(1458,9298244509318241452204),(1459,864749957629435968),(1460,102816283992218),(1464,1139539913509036205),(1465,131951059804241),(1468,1116976276981891161),(1470,106114416091232),(1471,481935193277063238),(1472,481935193277063182),(1474,100617260753031),(1476,1058470169796796554),(1478,1040455770549117063),(1480,96768768532615),(1481,12953296926),(1483,7158165463547868733606),(1487,7158178974346951868550),(1488,96768768712870),(1489,138544975421470),(1490,130303873360038),(1492,10470252679),(1494,1139543212648267957),(1495,1121528814205984944),(1496,96768768688143),(1498,436899197003243549),(1500,139104932790453),(1501,481935743771074586),(1503,8892357580805304238225),(1507,1139543208688459806),(1511,8375646064964713889943),(1514,100059182391311),(1515,1135039612953886896),(1516,53330676416541),(1517,66526963572761),(1518,9298276039463032750258),(1519,517972787999858726),(1520,128106460790951),(1521,3948017612972643278879),(1522,1134986279256858705),(1523,702640713217220636),(1524,8744810635517526139046),(1525,601696894284350887331099623488),(1526,96768767614991),(1527,14027415690),(1533,1053895095537590298),(1534,16175112368),(1535,614091105974070521880817033383),(1537,101167351849095),(1538,75264635363083714307678375),(1539,4169401059855294529565),(1541,10469466139),(1544,7158160955549590634634),(1545,79172421288017),(1549,136351522848888),(1551,85772310077578),(1552,128103306305670),(1553,1026926830463353007),(1554,101167352135833),(1556,1135043461781430389),(1558,15235186860),(1559,1026923531660058796),(1561,1058442681200550027),(1562,544999334170386488),(1563,1012654900665982928595003260938),(1564,508960090381090833),(1565,8412557571358597554330),(1569,9187582046078072463510),(1571,842270998598623371),(1573,96218878623883),(1574,102816686727315),(1578,1040432681274720431),(1579,8412557571909225906326),(1582,1085466478122246234),(1583,133606165790750),(1585,105563317608481),(1586,1121528813869793431),(1587,15235227820),(1588,1121521114201645228),(1590,98967590469656),(1591,128654941454442),(1593,125356406571179),(1594,515041091275998237371667669128),(1596,12081004622),(1598,85765866643483),(1599,702593979610554382),(1603,1085497266058682513),(1604,1035891143395270746),(1607,12081004640),(1612,79167052046361),(1613,55616380669045303061651592),(1615,133052987965554),(1618,133605830877331),(1620,11745468582),(1621,62126769430560),(1622,35737819144217),(1623,873792346222944394),(1624,432371404898557978),(1627,1135035756072149085),(1628,16711983320),(1632,1116998273120706712),(1633,1067480117562171565),(1634,123315045737123898500644930),(1635,12885540897),(1636,6863017558368784269427),(1638,1035933474257379361),(1639,7084207325725359611937),(1640,1058470169058599051),(1644,117570471193471488694116358),(1645,133602945179801),(1647,96768768655375),(1648,96768768688167),(1649,1121529912375124149),(1650,117570471175457090184601610),(1652,32438948716573),(1657,1116998272918601760),(1660,9003105606937009897652),(1661,68727262158939),(1664,65288783368158364753363089),(1665,7084360466801904328735),(1666,950361788171845811),(1667,1139543212648169648),(1668,8965680623108684734495),(1670,129206173704365),(1671,4243233078744281899050),(1672,131947905556510),(1674,125906967076897),(1676,12282405030),(1677,3357663238224448061471),(1680,1116942189973659680),(1683,128108541304966),(1684,3288653839),(1686,133603750527158),(1687,1134986277444886544),(1688,1139543212648317132),(1689,136905372786861),(1690,8633895914067468869658),(1692,76171514199766513923522732),(1695,842269349196734606),(1696,792729753094332555),(1698,8633941019889576411200),(1699,1139547609419391129),(1700,72846414644858892733243558),(1703,1139543210835968173),(1705,128649035137054),(1706,414381199000559647),(1709,9335119933581074186256),(1711,36572404367791536906428438),(1712,15369650290),(1713,1026923531458674844),(1716,9150404794861318774800),(1717,7158165463545855164550),(1720,1134960437780660256),(1721,4612167956919938072655),(1724,1134970884282081358),(1725,4612194984015730270287),(1727,3357663231626371653661),(1728,8412557571358731739286),(1732,105556337754142),(1733,1053947873034772511),(1734,1080943081916432416),(1735,6899906528620642877518),(1736,105559626563617),(1738,105559559176224),(1740,436899746691670033),(1743,91812375379982),(1744,12415672352),(1745,1085463728604979342),(1747,1116992767508348958),(1748,9297807584827571175454),(1749,824256598611861536),(1751,3357573164031870754841),(1752,8121000024),(1755,14462490561363849658374),(1756,3579024164908865626129),(1758,9187041551993199403040),(1760,102814874304590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968179 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0e083dd11b5 0x24410f8231004e 0x94c5f483f5034e 0x154400c805904b2) (w 0x11fc2448039065e 0xcc01d80310716 0x329408583b5006e 0xc617c82fb04de)) (q (w 0xcbc4ae8be90031 0x2ce41b2831e8073 0x42c01d88f3032e 0xe1c62181f880f7) (w 0x23cc1b940958716 0x149404a8b4f030f 0x1e6c01c8ba1003a 0xdc019803117fa))) (q (q (w 0xbec137810b076a 0xdd2018c2f905fa 0xe66478b631a2a 0x15c0a240958f36) (w 0x97411a809480af 0xc608582fb0062 0x1cc0cb814500e9 0x54a034c06d00d2)) (q (w 0x2c3463a81430612 0xe5c1e9801d026e 0x8d41178a6704a6 0xdc01d80690056) (w 0x36c06f826f0216 0x30844ac879b194a 0x12142f482ed0c6e 0x3dc019848b148a)))) (q (q (q (w 0x96a015c03101f6 0x1872034c64f0412 0x3dc01580d90532 0x42c137803101be) (w 0xbc424585e88057 0x9741bb89cc8063 0x68c1048aef04ae 0xbf43d3810b03ae)) (q (w 0xbdc4e3838b0bd6 0x329449a85e90bc2 0xa644b2802b0062 0xed41c780770216) (w 0x1d6452847680e7 0x1ebc0f78d7318f1 0x8440eb807518de 0x11fc3058635031a))) (q (q (w 0x64c14c8965089e 0xa441c780770216 0xdd44e6407585d6 0x4de577825704ba) (w 0x1e1c36588330ef5 0x824363884d0f16 0x4de08581d7026e 0x2ce44138b4f08c5)) (q (w 0x4dc00e813d0a4a 0x1d44ac8a450f36 0x3641c7807700e6 0xac65283b50066) (w 0x2b5a039c10b0532 0x12a448983db0bb6 0x185c19086b3085e 0x75c01880370066))))) (q (q (q (q (w 0x31e203ac02b0032 0x82463781ef0f3e 0x46c0ca80a11a82 0xbac227847f0232) (w 0x7e42f085df0346 0x1cc00c81d700ea 0xed4019896501ba 0xac0188ca50216)) (q (w 0x9e44798d8c80e7 0xa440c6825d012a 0x82419a8b5a80eb 0x21b206ec29103e2) (w 0x4de26288690c1a 0x4dc430815110e5 0x1d46c483d9196e 0x2bbc4798b730662))) (q (q (w 0x95c12e809504f2 0x1d6a03ac291031a 0x256262879f0302 0xdcc09bc61f0c7d) (w 0x2044480843309e2 0x213c43881ef0dca 0x23bc40d413d812a 0x50e3b3886b1002)) (q (w 0x13c41b98577026d 0x20442a88433160e 0x213c43881ef0dca 0x25b40a18095027a) (w 0x1d403b808f11e6 0x113c495818d01ba 0x177c0d1829105d6 0xed401b81f90bc2)))) (q (q (q (w 0x640eb810b194a 0x349c24840758056 0x10bc25489130bb6 0x75c03a86170642) (w 0xc401b80330032 0x15c4d040758056 0x23bc3bd409586ca 0x24743c586990efe)) (q (w 0x256206ec077011e 0x268209bccb908fe 0x75c04a819701ba 0x2d3c26a40958216) (w 0x14940068a6300f6 0x271c04a801d03c6 0xed401b803b026e 0x36c039802b0216))) (q (q (w 0x1ee652803300ea 0x8d411d895d08d5 0x42c04a801d0a4a 0x2d8c5ed8c1a812b) (w 0x634631809518da 0x36c03d8bdd0522 0xcc01d807300ea 0x42c65283b5006e)) (q (w 0xd3c4e340738056 0x2ea462381e280eb 0x144c4e38075027e 0x1cc34d82b30316) (w 0xdc652802b0062 0x20a443286528057 0x1f44b681df09a2 0x11ec1cd403188ca)))))) (q (q (q (q (q (w 0x13bc6c484f10062 0x35c07e8b730662 0x113c07f803f023a 0x18640048b0f08fe) (w 0xcc0158cf90c2e 0x194a018c8f3077a 0x148428f83c10a0a 0x119416f8073917e)) (q (w 0x1d629a84ef09e2 0x1d7c428812910f5 0x268203ac07500f7 0xdc0f081e5005e) (w 0x2d3c03a40958056 0x2a6410e40758c32 0x35c07e81431b12 0x9dc245811b023a))) (q (q (w 0x3c02c8b0f04ba 0x185c316862b0a6a 0xf6c019802b19f2 0x1dc4b6803714ce) (w 0xed404a801900d2 0x87413888108253 0x13bc09d8d2f098a 0x35c1ac80fd0062)) (q (w 0x24c07a803f023a 0x1a403b896d0252 0x18ac04a83b50032 0xac67c86170c5a) (w 0xdc53383db0066 0x1c8454c87188063 0x116c162403f80c6 0x2441cc8ae9195e)))) (q (q (q (w 0xc40348279011e 0x299c1e6803f0032 0x34b404a83b5006e 0xcc0158cf90c2e) (w 0xb841b940318a6a 0x57c26287db1022 0x1a400e403f92da 0x35e03b8b3900d3)) (q (w 0xbfc1fb803f00e9 0x259406b896d098a 0xea403d84ef0276 0xdc018854f169e) (w 0x34b404a81c1076a 0xcc0158cf90c2e 0x4ec26280708063 0x2d3c06b84ef12da))) (q (q (w 0x36bc3f6403f8146 0x32dc54c88731012 0xfc03184ef0276 0xed401880ff0146) (w 0x33e430b8d2d012a 0xc629a80330056 0x124c25484f10145 0xac0198cf90c2e)) (q (w 0x15e46e8056807f 0xac403b846300d1 0x1a614c8479139a 0x35242e084270061) (w 0xa4c00c8ba504f6 0xa640348b4f01ae 0x185c6968095076a 0x1a6019802b19f2))))) (q (q (q (q (w 0x1d600c82771741 0x213c06bcdaf0e19 0x91c00e808b1a6a 0xf5c0e98c7d00ee) (w 0x1a403a80d9019a 0x2540e083b512ca 0x1d61ac80698056 0x2c7a066c0951951)) (q (w 0xc206dc0db017e 0x8d411d8401063a 0xd9446e8b0f08fe 0xec47981970146) (w 0x1a40158cf90c2e 0x33400c80db00ea 0x10c41cd40fd8066 0x58c05180630062))) (q (q (w 0x308453383d3014e 0x2c3c227847f0802 0x48453188dd00ae 0x33400c8075006e) (w 0xcc67c8617169e 0x3f4036802b1a5a 0xfc200405780d2 0x18c22384310062)) (q (w 0x15c1b281630146 0x7406d80fd169e 0x1a403a80cd0032 0xec6968cf90c2e) (w 0x64a018c02b0066 0xce0188345069e 0x15f201fc4ef0ce1 0x2dcc21880ab00ee)))) (q (q (q (w 0xfc21385c30626 0xd1458582390ce2 0xd3c4b280d907ae 0xed45b4823b0066) (w 0x2dca019c0310056 0x8ec09f85c302ca 0x115c213834f046a 0x5ba01fc0330062)) (q (w 0x1c44072815b068a 0x96a02bc75f0fba 0x1dc59c801d040e 0x1d9c09d8bba80d3) (w 0x1d62be815d0eba 0x35c2053c13b09dd 0x34fc00e80a70116 0x318c03a807700d2))) (q (q (w 0xed402b803f068a 0x48401880950056 0x1d34439403f8066 0x1d62b3871080af) (w 0x22c13640cd8fba 0x1a60ae807700d2 0x1f6406dc5670e19 0x4ec1e7406980d2)) (q (w 0xfc0b180690eba 0xac1da80330242 0xe62019c031012a 0xcc00c8207046a) (w 0xae01580370062 0x214443d84ad0ac5 0x15c393403190c6 0x17a2019c8611166))))))) (q (q (q (q (q (q (w 0x277c22789590f36 0x1ebc0f78c7907ca 0xac1da8c8f18de 0x4cc1f28a008057) (w 0x2c3c22781da807f 0x7bc5af8c7916b6 0x23dc034cc6f002a 0x10e204ac02b0b92)) (q (w 0x33e43008095046a 0x257204ac02b006e 0xec2cc82351442 0x239a07ec02b006e) (w 0x1e6c5b0810b065e 0xac47b8129938e 0x25604a80fd0b92 0x3f404a879b1275))) (q (q (w 0x2562e4802b11ee 0x1e6a07ec61d01b1 0x4de49d8a210476 0xabc23c841704ad) (w 0xd8411a822f0532 0x34445c0413d8216 0x4dc09e8128828b 0x172401588f70076)) (q (w 0x23143124129812a 0x36bc38f41378c4e 0x4dc3f5876d10e2 0x18e22180a300c6) (w 0x18c63186710ebd 0x180401b85eb0bf6 0x4a404a802b19f2 0x22044618a4a826f)))) (q (q (q (w 0x734410413d90fa 0x30d42738a5482a3 0x27ba0a9c4430c4e 0x1fbc1f288d309ce) (w 0x23540bb8d8b103a 0x33346c8815102a6 0x2c3a0a9c13d198e 0x93422786a10162)) (q (w 0x14241158403168a 0x2ae42188a050b6a 0xe0c15241658b92 0x16d4502822b02ca) (w 0x34a403941658862 0xf0450c84231146 0x28142da840302ca 0x2ae459f84650862))) (q (q (w 0x21c4222865280e7 0x18841e38165908e 0x23543b6416f8a0e 0x5fe0bf87d08317) (w 0x2cfc039846502dd 0xc1c458416f9572 0x5fc0b787e7103a 0x12a0b7c1390316)) (q (w 0x22c41a086250a7e 0x1f9c44687a1107e 0x110c3b4885b113e 0x1f8c099804a8317) (w 0x150c43488370f32 0xf1c0b28507186a 0x110c1f480730a0e 0x1ce55c8b3f08ca))))) (q (q (q (q (w 0x5963b28c350ed9 0x1cc42b8c3510bd 0x5bc1f4818b02ca 0x4dc07f813d02a6) (w 0x180401b85eb0c72 0x254015812919f2 0x23dc1ad8068806f 0xac09480370b92)) (q (w 0x1a62638266806f 0x42039c5811a61 0x17f204ac0970b26 0xac01b8095072a) (w 0x1f4c4878706806f 0xde44314095921a 0xd441a98d62812f 0x172401588f7006e))) (q (q (w 0x218c04488508057 0x4ec5278d2e806f 0xfca044c3e50976 0x8f402985710816) (w 0x1d744fb8c5e80a7 0x2b1c14241298eb6 0x36433887c7026f 0x4f614c89650656)) (q (w 0x6a426d8d8d006d 0x644d08253005e 0xcf415982b7027a 0x176446389651616) (w 0x30b41a2834f0532 0x17ec04a413d8056 0xff400c80d90ce2 0x4f45d785c30b82)))) (q (q (q (w 0xcf415982910daa 0xd3c463823b1616 0x2560158c2d068a 0x299a09ec95d0f8d) (w 0x128425288d90b86 0x19c409e86350c66 0x31400c832b01b2 0xa6404a84fd12ce)) (q (w 0xd3c585823b12ca 0x176415988c7068a 0x2560158c2d0a1a 0x2ce45b98421088d) (w 0x19c406289ff003a 0x12a417b819301b2 0xeec30b84910c5e 0x170c1ce83a30bc6))) (q (q (w 0x2fbc1f98c1f08b6 0x2ea41ef805f0352 0x8d411d89670532 0x13f40298345069e) (w 0x2545b48351041e 0x111a029c02b185a 0x6400e80d91406 0x30b404a8b690242)) (q (w 0x57406c405f8056 0x1dc29584910952 0x8d44d0845b04a6 0x81c62381a9183e) (w 0x14c36a812100be 0x30b404a8b691752 0x30b4699834f0056 0xd1401580530daa)))))) (q (q (q (q (q (w 0x34fa02fc02b185a 0x318c47980190122 0x2ce5b483450166 0x178c24884750c2d) (w 0x307c129845b0a56 0x311c1a78235027e 0x2da41a8802b040e 0x1f64072870c827b)) (q (w 0x19bc0ad815d0116 0x17c09e8019003a 0xd445b481210166 0x14c36a8c2d012a) (w 0x6403a405f8056 0x1d7c5b48121027a 0xd3c28d40758fba 0x1b5403a8d3310fa))) (q (q (w 0x21ec1a888830056 0xd141a7829880eb 0xac616805f00ea 0x216a02fc053012a) (w 0x2f6c4d9885f14fa 0x280c42c88610e1a 0x7406c85251962 0x259414c83170032)) (q (w 0x17c08585f9029e 0x2541a88b690242 0xac02986d5185a 0xac4d08c2c80a7) (w 0x29aa02fc053082e 0x1d4a03ac47f0946 0x1d743b78095839e 0x1d6a059c05300be)))) (q (q (q (w 0x2f8c36d413d9b52 0x4cc400413f8dde 0x4fe09f87330e52 0x34bc1f28be5149d) (w 0x4fe09f8cb7098a 0x36e3ec847b01b5 0xac61683590165 0x31627e80c48167)) (q (w 0x53e428867f0ff1 0x1d6c06bc0d70fb1 0x54e0fd810b13ee 0x1d4c4b0835905e5) (w 0x22c1ac8c7e82cb 0x5940a9876710b2 0x1a2c045867a82a7 0x54c427875d02cb))) (q (q (w 0x1f420a9c10b09e6 0x28c0b7c8ed0826 0x42c04581650216 0x62c1ac80d88317) (w 0x36e06d875a8317 0x2cc00c801d0316 0x42c029802b185a 0x14ac27c81a28167)) (q (w 0xe64129802f011e 0xca400c80751342 0x14c48f810b071a 0xd640b38283045e) (w 0xac61680b302c6 0x62e1eb80d8805f 0x30b40598359005e 0x51462f402f8056))))) (q (q (q (q (w 0x2ce3ad875d0ebe 0x13ac39b88b90e85 0x170405981cb02d6 0xe6412980770a4e) (w 0x62c00c89a1018a 0x197c141822f0476 0xac616835902ce 0x17c059c10b00a6)) (q (w 0x22c06b884e80bf 0x243c38240d78562 0x11206bc0d70fa2 0x2fbc1f980a9073a) (w 0x3c004823912ce 0xbf448f81910506 0x7404c815301ae 0xac616805f0032))) (q (q (w 0xae400780090522 0x2cc0858053005e 0x1d4c3c187228013 0x14c00480458eba) (w 0x30b41ac802f0522 0xac616835b0056 0xbe11d8a208013 0x1dc29385c10581)) (q (w 0x8ec4d0829904a6 0x2436a8361045e 0xac61680530032 0x17e0158c2d046a) (w 0x1f410e89b70285 0x23cc1d98b730662 0x25d404488ac8133 0x2dcc04c808990e6)))) (q (q (q (w 0x362447983b3006e 0x97413d827911e6 0x2a609e875e8133 0x2ebc059c43f10e1) (w 0x20443728b1310da 0x34243fa40d78fb6 0x35e52380d6827b 0x22606b808910c1)) (q (w 0x7fc01b40d7863a 0xde05480d700f6 0x109c2e184ad0abd 0x95a03dc87b07ca) (w 0x25c03b80d78832 0x21443fc813300f6 0x28fc3a1407b90c6 0x25e09e8431114e))) (q (q (w 0x4f6428813d10c1 0x131443d8d7b10a1 0x21c46c8828a828b 0x51443187db1022) (w 0xcc321813b043a 0x4142718364828b 0x175c24880f10212 0xec25489130c62)) (q (w 0x24029802b071a 0x35ec48041058032 0x19cc3548143043a 0x4140a284ad0066) (w 0x1dc293852b0b82 0x8ec4d0836704a6 0x1b5402f8099045e 0x14c0158c2d09e6)))))))) (q (q (q (q (q (q (q (w 0x1da2019c0190012 0x27a4609405f843a 0x312082c05f0842 0x30b400c8033046a) (w 0x1f46c440338056 0xcc42b883df020a 0x9ec0fa82370132 0x22741d98c2d0a1a)) (q (w 0x1b5411d8036820b 0x414084c0c5006f 0x2042082c89d185a 0x4fc3ed870f0caa) (w 0x2ce444e814f0152 0x4fe47681648153 0x4fc3a88b3d0ec9 0x2a209fc89d0492))) (q (q (w 0x7459c813f09fa 0x14c01583b3020a 0x2a60048033113a 0x14c01580371859) (w 0x2a412e8033113a 0x5bc0b240378012 0x15f421380a7020b 0xdc2c785c30146)) (q (w 0xac6168b391176 0xcc44e80530012 0x7201bc0a904ba 0x2a412e80370212) (w 0x14c0158c2d113a 0x30b201bc0330012 0x275a053c02b0476 0x1d5437d80a9860a)))) (q (q (q (w 0xff2084c75f0ea2 0x1b542e085c3045e 0x15c4f4413f84f2 0x23bc407405790c2) (w 0x1c42628ab90fea 0x17c084807b00ae 0x14c27980a7027e 0x9e406280330012)) (q (w 0x17e0158037185a 0x1f644078cad0e19 0x1c6445c870e80e3 0x1f6c45c87e4814f) (w 0x1fda053c0a70152 0x36bc38340a98c36 0x2a405387d31022 0x27dc45640a780e2))) (q (q (w 0x229a09fc86110e6 0x29c401886d007e 0x42403d813f00e2 0x149c0f882330ae6) (w 0x17c03b825904ae 0x14c019800909e6 0x30b413c80c50daa 0x41201bc02b006e)) (q (w 0xfe3ca80710116 0x28a02fc08b02dd 0x740848795007e 0xcc3ca8053006e) (w 0x10e403140378012 0x164c32582350bd6 0xfe01d802f0daa 0x17ec3ca83730ea9))))) (q (q (q (q (w 0x14d406a881c80c7 0x12743148373167e 0x21c46d787ea80e3 0x12a038c071100e) (w 0x1c7c4c681330366 0x1c0c37e87090e0a 0x1c6438987070e1e 0x17ec01f84fd00e2)) (q (w 0xbc031879501b6 0xcc01b802b185a 0x1ac01d80530012 0x1e5401b802f00c6) (w 0xac616803b0066 0x3f2019c00900a6 0xbdc06f879506c2 0xbc66089e70bb2))) (q (q (w 0x9743a3402f8076 0x1c3c38288ef06ea 0xde388870d0e0e 0x7413c8a510661) (w 0xf7c53d85251026 0x1b6a01fc25d1a1a 0x109c21988030666 0x1b92025c4ef1572)) (q (w 0x27ec04587470786 0xa8c101406382ba 0x196456986750d06 0x1d1c0af80e30c9a) (w 0x4bc2ac822304ba 0x18c1ba8ae10256 0x219442787f71022 0x1d1a031c7891052)))) (q (q (q (w 0x12a01fc8ed007e 0xfc3fc8809098a 0xdc031813d007f 0xbc3ca82dd0b92) (w 0x15dc2c240378daa 0xdd432184ef04ba 0x12e3b7813b0eaa 0xbc3ca80370ebe)) (q (w 0x1da453e876c806f 0x1bec62f88b917b6 0x1d7c3b7813b0eaa 0x21c2031c7950eba) (w 0x72035ca7d1a12 0x97403b8463127e 0x1ac580837511de 0x26466f815c80d7))) (q (q (w 0x204400e813303b2 0x2432035c06b0a4a 0x76404c8b9705fa 0x2d3c25089d480e3) (w 0x32ac06382a100f7 0x213c4088071003a 0x1ae03584c507b2 0x1ca4401807b0db5)) (q (w 0x1fd440088070152 0x13f41c6806b0fee 0x1dc02b88b280d7 0x76404c8259175e) (w 0x1eac45b801d1986 0x2a3a02bc4fd00d6 0x1f14509406b8132 0x743ca87ab0a4a)))))) (q (q (q (q (q (w 0x15c30c8cc100d6 0x15e03184fd0f2a 0x4d40ec8099179d 0x15c409814f003a) (w 0x1e54017803709fa 0x192c04c8ba0805f 0x330c0ec89290bb2 0x3dc00c803b09fa)) (q (w 0x1d41cf8ad6806f 0xad42f1842f0c2e 0xbc01b80f708b6 0x30b402980090066) (w 0x108c42740578056 0x6341d58b7311da 0x36ac14885dd0922 0x3744828595119e))) (q (q (w 0x75c03b80570352 0x14341c6825304ae 0x1b5410584df01ee 0xcc0178019006e) (w 0x14c0158c2d0012 0xfc407406394f6 0xfc3fa406b9022 0x1b5403580630fee)) (q (w 0x14c004802f006e 0xfe0158033185a 0x1b42031c2791865 0x36243aa876904e2) (w 0x1b5426f88f3007e 0xcc0178019006e 0xac61680530012 0x18c6088252807f)))) (q (q (q (w 0xe3415a803f04f2 0x6401b86d50416 0xcc6168009005e 0xfa035c0530056) (w 0x2e1402b81a900c6 0xdc36a801900d6 0x14c0048033005e 0x151a01fc02b185a)) (q (w 0x24c067810f021a 0x268448286f10346 0xbdc5c282fb046a 0x164c2ec85d70282) (w 0xfc4f3896706c2 0x6407b80370daa 0x14c0048033005e 0xac1c6803b185a))) (q (q (w 0xae0788c9a8013 0xbe2e185690731 0x1f6a019c1fb0ac9 0x342438240378166) (w 0x326452e86e6807f 0x204c3ca8d5e80a7 0x1684173873906aa 0x1d7c388830b01ca)) (q (w 0x18e1a587f880af 0x7b2035c34b0011 0x149c2f589eb16ca 0x17a42f183e509e6) (w 0x132c14a845b10f6 0x29c41b6808f01ba 0xa441cc825304ae 0x97419b81f1044a))))) (q (q (q (q (w 0x1fe41b881330672 0x1d7c15f81bf00d6 0x15c00c881310a2 0x218c1f380090fba) (w 0x204c49681871106 0x113c1e440579102 0xd544b289570972 0x218c3af800900ae)) (q (w 0x42c3ca8d9480af 0x1c4418a800919b6 0x15c0858cdb1026 0x199202bc8810012) (w 0xb44245829905ee 0xb2c2f1835f06ae 0x15e00480570c12 0x2416583b71771))) (q (q (w 0x57c09880ba80d7 0x3946d7815b05ca 0x1f74388879500e3 0x18d410082fd064e) (w 0x17242f1847f19c6 0x2144416875f057e 0x218c02b80090c0a 0x22da02bc0090596)) (q (w 0x11fc1e440758afe 0x24e004807b99c6 0x17240b8830b00e1 0x212c439876f057e) (w 0x26613e89c880e3 0x25946cc86f7031e 0x1c4390801906aa 0xd5c3b787ed10c2)))) (q (q (q (w 0x15c004809300ea 0x1d616c800880e3 0x3941a183550c39 0x1db43f5871f02e2) (w 0xd544b283f08127 0x18e40b8849d141a 0x1c3c1a1803e8147 0x1da201fc0930146)) (q (w 0x1bec139849d1482 0xfc3ad813b0cde 0x2403d86390126 0x1b9201fc07100ae) (w 0x13bc3998af70d46 0xd0c39b884f0dd6 0x259419180570eba 0x1ee31c800906aa))) (q (q (w 0x2e420d88530d41 0x11a425c8a0108c2 0xf1430e82b102b2 0x254049ca0d09de) (w 0x259402b85c900f6 0x241aa83430c72 0x59a038c03f00e2 0xd5403881630132)) (q (w 0xfe004803f0032 0x178c16882d70f91 0x1ee00482cb00e3 0x1534277809315ed) (w 0x1ec30489651b12 0xa6402b80090b92 0x64140825d007e 0xab403a8070812b))))))) (q (q (q (q (q (q (w 0x1d6004809500e3 0x25623f848b0235 0x25204cc3c90011 0xb44004809905ae) (w 0x1d603a80a10012 0x28e08a8485023d 0x178c23f848b0239 0x2405182db059a)) (q (w 0x2f9c5ec86dc8147 0x29e1d984ef0866 0xfc03a819500f5 0x18244b280a68153) (w 0xa6402b80090152 0x1d601f807504ba 0x3632038c0710011 0x4645c880a79646))) (q (q (w 0x2416d84ed0926 0x1d400c829900ae 0xfc0ca80a312ca 0x29e05380568153) (w 0x9e014802704b1 0x199c23c859f0111 0x9c1b18b2308ce 0x240df80a30152)) (q (w 0x1d400c829900ae 0xa601f819500e2 0x122c08b8027014d 0xb2416985e308fe) (w 0x244b2802905aa 0x65403a80190532 0x182403d4027807e 0xfc0048195004e)))) (q (q (q (w 0x1fd44fb8800804f 0xa62778af71aaa 0xa45148c7d0671 0x7c410b8abf08f2) (w 0xf412b83a9037a 0x116c04a86d70082 0x13cc227847f0916 0x178c1a682d105ae)) (q (w 0xec16585450c0e 0xa6402b80090386 0x9c03a8019007e 0x25c57b402983f2) (w 0x84c09484ef0a9a 0x149c12b8b6503e2 0xdb40de8059011e 0x259414c81bf0daa))) (q (q (w 0x2bdc049854c8077 0x15a44ae84ef0606 0x17242338399042a 0x6401f829900ae) (w 0x1c6014896500ea 0x1ee004845b0d75 0x15c00480710075 0x9c03a8019007e)) (q (w 0xee03d802903f2 0x30cc2a68a131a89 0x7c40de81e50252 0x25412b8259007a) (w 0x11fc24580bd0dae 0xa4415682cd0592 0x2401d85e10bbe 0x6401f829900ae))))) (q (q (q (q (w 0x25940fc802700ea 0x354a01dc07b0052 0x6f46198d450d92 0x113c05e8095007a) (w 0xa4415682cd0592 0xec27985e10bbe 0xfc14c80570012 0x7e401380750032)) (q (w 0x9e03d802912ca 0x2401383271255 0x1c1a013c00905b2 0x13b41b985af093a) (w 0xa6402b82550bf6 0xa64b28027007e 0x95448681570971 0x178c227867d0bf6))) (q (q (w 0xa431c86090596 0xa6402b80090bf6 0xa601380d9007e 0x178c23f8da10c69) (w 0x24302803f0532 0xb2409b403b8052 0x181401380570076 0xa403589650012)) (q (w 0x1c1c2d0872e8053 0x36401487d31022 0x22013c03f004e 0x11a407940298596) (w 0x213c42987d910be 0x13b427783c502b6 0x1ae357884e8077 0x1c6004834b004d)))) (q (q (q (w 0x1dc12e80d70039 0x20244b683751a36 0x12c262882312ea 0xd7c035803f00e2) (w 0x1d602b8009004e 0xbf4302892b0e1d 0x20441b98037195a 0x9c1af804b0fb6)) (q (w 0xde0048057007e 0x1b6c27e8281005d 0x2ae421988010682 0x35540c084b90f3e) (w 0x109c2f085e3089e 0x14f42b5402f89de 0xdd424a86250456 0x201c2228ab90c7a))) (q (q (w 0x1de43f8880902fe 0xea03dc7f50fde 0x4cc47689ef0836 0x17242f5860500f6) (w 0x13b427783c5057e 0x7402f81808077 0x178c017844f0032 0x12c01b80750076)) (q (w 0xfc013835f0052 0xa6038800900ae 0x34c04c82d10f91 0x9c01481630f2a) (w 0x532013c009007e 0x9c00482ab0916 0xdda004c0090792 0xd540b340278622)))))) (q (q (q (q (q (w 0x20644708d6a8053 0x85c19f402f8632 0x13c42168cc4806f 0x8ac32b403b89da) (w 0xdcc0f58643158a 0xf14114403f86ea 0x15e13c8b5e8097 0x17e048803d0205)) (q (w 0x79a038cc7d146d 0x204203ac0770116 0x1b9203dc70f060a 0x1472044c6ef0ac6) (w 0x161c0e24025804a 0xe242ba40939342 0x157a04ac215071a 0x27b204bc3f907fe))) (q (q (w 0x323a04ccbaf081e 0x1ffa051c2d10476 0x34c2053c80109ea 0x13c2054c58b135e) (w 0x29ba059c4330306 0xe64117821f000e 0x42c14c400784fe 0x13bc2d586428177)) (q (w 0x125452040bd86ea 0x150431f40c5899e 0x31e3118301018a 0x33e4e38c2d1659) (w 0x308a06ac42714fd 0x9442de40d786f6 0x152400340d980ee 0x6844fb879c800f)))) (q (q (q (w 0x272434340db833a 0x49c43740dd97fa 0x241c3f440f38e8a 0x643b5871d0216) (w 0x1c740b8887e81fb 0x3f600c80fd0ed6 0x3f43b5808b10b9 0x10b402340fd8f96)) (q (w 0xf8427684f10982 0x97c1ba4103888a 0x41607e881f0f96 0x1e9432e830d13ad) (w 0x41442188910206 0x1c740c2885d10de 0x9a082c0fd103e 0x1f2c082802784c2))) (q (q (w 0x3f440f871d030a 0x2e425e40fd90fe 0x44205cc12d02b6 0x6407e41058312) (w 0x1dcc127840481fb 0x21ba084c58d0132 0x5a421884ef098e 0xce4402410d90fe)) (q (w 0x4461a988b4821f 0x1545dd8745098a 0x854454885d10de 0x21fc07e81f1021e) (w 0x291c088874480ab 0x2d4c4578431021a 0x1dc03a86f315da 0x2174437815d13f6))))) (q (q (q (q (w 0x43602a887f01fa 0x1d412e837516a5 0x217443788ed13f6 0x434402805501fa) (w 0x1d141ac848080ab 0x5d438e881f16a6 0x58c0b8817702d6 0x4cc437410d81fa)) (q (w 0x15464f834b100a 0x154079887f021a 0x2012079c87f021a 0x49c09987450d22) (w 0x8d443780fd1126 0x3cc43f810d00aa 0x3ce164892880ab 0xf8202ac0550ed5))) (q (q (w 0x152433440fd88da 0x43e11a8c66821b 0x2d8a088c5b90731 0x1dc413d8c5505a2) (w 0x764129810b102e 0x94c0878c54822b 0x29d436e410f83b2 0x30bc686827907be)) (q (w 0x94c46f8077102e 0x45440e81d9101e 0x1dfa08ac10b042a 0x43c061802d130e) (w 0x85408a89291502 0x123c4a2402d8216 0x15c4686828f0b72 0x76412989290216)))) (q (q (q (w 0x16e4a3805b011e 0x1dfa061c53501b1 0x24a407c810b00b6 0x16c10b807e80b7) (w 0x2e1408581d9101a 0x10d406185b480b7 0x2e345f540c384ba 0x3660ec810b04a6)) (q (w 0x7d45b182371279 0x205c27e82ab01b2 0x57a06cc05b0216 0x23c38386dd02da) (w 0x1d5406f8b0d01ee 0xaa41648ac11806 0x76440b880d0f36 0x42c01680d900b6))) (q (q (w 0x30c40740f980ee 0x9ec13c881d0dba 0x30e085894701f2 0x7d415484e91581) (w 0x42c40b80c3042e 0x36402d802d03b2 0xb24105879a805b 0x16c0168a8f04a6)) (q (w 0x42c3da81d9102e 0x203c5b38424805b 0x11541d5802d1036 0x140c03b810b0f6a) (w 0x76422f405b805a 0x1ed4016850308aa 0x5b452e40c38216 0x3dc3aa870701b3))))))))) (q (q (q (q (q (q (q (q (w 0x155c14086dd101e 0x3c56080df0186 0x16c12c864f03ea 0xb428181d9102e) (w 0x16e19e810b0f6a 0x30e085880d09f5 0x87c0dd80ef1981 0x3643aa40ef8216)) (q (w 0xc6436e8707101e 0x3bc02c81f50502 0x37c40b880d0aae 0x24a462a80350186) (w 0xb4281845500b6 0xd608587b503b2 0xc6c0fa805900fd 0x31540ec8817101a))) (q (q (w 0xd408587b500b6 0x7640168406806b 0x1b7202dc10b0f6a 0x9e440e880f0c8a) (w 0x24a41648b63087a 0x94c03b805b162a 0x11541d58035128e 0x1ed40ec88170a06)) (q (w 0xb6004810b005a 0xdca01ac5ed0b49 0x12c42e9405b953e 0x17b414d8a691346) (w 0x130426189328187 0x3be004805481b3 0x140a07cc513059d 0x2f7402a40098012)))) (q (q (q (w 0x4562f08054821f 0x208c40d80351039 0x47e69f8d80822f 0x3ae075835907ad) (w 0x15a094c27d15a1 0x71202bc2791a06 0x22c413412f84f2 0x172415e41358eb2)) (q (w 0x4ee2e48502826f 0x140209ec5c908b9 0x17244ce413f8b92 0x50e2e487c08283) (w 0x2c420a2c5c91581 0x1724324414d8b92 0x54e2e48552829f 0x30a20abc8fb00a9))) (q (q (w 0x2c3c02a41658b92 0x2d605a805482db 0x1220b7cd2d00a9 0x162402a40498b92) (w 0x5d62e4820c82e3 0x5820bfc5c90575 0x24d402a41618b92 0x6066b486dc80ab)) (q (w 0x3720c1c3e50b99 0x32242b040dd84fe 0x2c9a0c3c563030b 0x14dc5ef418b860e) (w 0x6460b58750831b 0x1cac2498a1d0fb5 0x6463ee872b0322 0x6563a8816b0fb9))))) (q (q (q (q (w 0x1cac10c835d0fa5 0x6543954197832a 0x6761a284aa832b 0x1f4a0cacaf50329) (w 0x268a0d3c1950432 0x333c41741b3824a 0x5a60b48d7e8377 0x6ea014c02911e5)) (q (w 0x1cf2006c00d0026 0x6ee43b876302d6 0x1fe20bdc17b0ebd 0x65c0b581b38366) (w 0x72e33683490216 0x1d4c14d83490089 0x42c0cb83490396 0x1f5c56740458532))) (q (q (w 0xd740c841978fc2 0x1f6c3ee8a0d0fda 0x1c0a0e5c1a70926 0x72c3e988cf17b6) (w 0x1f843eb81970fd6 0x2f5447641978fba 0x1f443d881a70ea2 0x1fb40c883530fb6)) (q (w 0x124c50687da8397 0x72e0e587dd034e 0x7363ed81a71419 0x124c0e683530fd9) (w 0x1f620c8c7dd0322 0x7360d388ed0106 0x193408181f70119 0x38c07081cd0cb6)))) (q (q (q (w 0x13c447688c90982 0x1f543ba87df09da 0x8fc3ee8493034e 0x6443e887510396) (w 0x6463ed84a90e06 0x1fb40d381430391 0x13b425f87db141a 0x1f740d384930322)) (q (w 0x1940d14143832e 0xa046d180ad0156 0xf601e811c8323 0x33a016c5250059) (w 0x9ec0658a3305aa 0x1cbc2668a68823b 0xefa0cbc8231022 0x34146b041c985fa))) (q (q (w 0xe202ac1c300aa 0x2ff412e81c10386 0x248c25f8ab88073 0x21dc0e081c318f2) (w 0x72e30a8039111e 0x21dc26286150179 0x7045b181cb0f5e 0x219c01c888f0386)) (q (w 0x72e26288668073 0x248a0e6cab910a9 0xe941d38039009e 0xe41a381ba809f) (w 0x13c3d784c5039a 0x223c43381c30382 0x1ebc0e58a408377 0x13c0e181c1111e)))))) (q (q (q (q (q (w 0x72e42a8cb90926 0x20c43c980c713b9 0x70c0e087af0fc2 0x13c0e58165112e) (w 0xe408581bb00aa 0x2812063c88f10aa 0x1e4c1808621152a 0x1ebc06287e11062)) (q (w 0x59452b81c30382 0x42c0dd8055009e 0x223c42a84310072 0x72c44b80c70932) (w 0x221c0e3852e818b 0x5940628c35164e 0x1ff402a81cb112e 0x143c286888f0376))) (q (q (w 0x13c01c810b0fc2 0x2ff41448448809f 0x143c1d283a10b7e 0x21dc01c804f0a22) (w 0x13e2bb85b08073 0x1a3a02ac18907a1 0xd645ae40c58072 0xe41d440c78072)) (q (w 0x6ee01c88ce82cb 0x2a00ac0390029 0xe4567400b8072 0x70e01c88c08383) (w 0x1e6a0e5c039156d 0xe45ae41cd8072 0x74e01c8c3a839f 0x315a0edc03917fd)))) (q (q (q (w 0xe46c041df8072 0x52e01c814a83c3 0x239a0f1c03918e5 0xe449341e78072) (w 0x7b601c86bc83d7 0x2efa0fac0390b8d 0xe434841f78072 0x7ee01c8c2283f3)) (q (w 0x24a0ffc039138d 0xe403940938072 0x33e01c80ce80e7 0x4ba06bc03901ad) (w 0xe408f412f8072 0x67601c819c823f 0x4720e2c0390389 0xd645be40398072))) (q (q (w 0x1fe409280cc823b 0xd640758739068a 0xdbc1928329191e 0x6cc0b840cd8216) (w 0x16c464785350686 0x47412e82770e72 0x1f7425680cd06fa 0x18ec43e875f0216)) (q (w 0x220c01a80ee819b 0x21f406688810c76 0xa6c0ab403590f6 0x1ce409283370522) (w 0x1f744ae80c707fa 0x18e43fc875f0216 0x28c2e085c30f1e 0xdf406e8c8f045e))))) (q (q (q (q (w 0x33601a827f1392 0x8bc0668baf0731 0x27241be80a3191e 0xd6085803504fe) (w 0x16dc5eb80d7000d 0x1e13f80350216 0x28e003827f12dd 0x1ce409289a301dd)) (q (w 0x1f741a4835d0ff2 0x8bc1cc40cd8216 0x9fc3af80cd0146 0xa6c08740a38216) (w 0x94c67485270522 0x8bc5eb87f90e72 0x6fc1ad834506b2 0x9fc3af810b0fba))) (q (q (w 0x452003c0a3000e 0x94c2938ce90536 0xb6439c81250832 0x323c3fc82cb06aa) (w 0x1d7c3ee8bd701ae 0x28c085827f006a 0x1e00385b3000e 0x28e0ad813310c5)) (q (w 0x21ec003884510f9 0x1fe40b180a2800f 0x3940fe87108147 0x1fe408587dd0146) (w 0xd43af800710a2 0xd61708376800f 0xe0c1c285ed0b9d 0xd2442540a381de)))) (q (q (q (w 0x9fc5eb40a38146 0x3340048aba819b 0x28c42385b70a92 0x72004c55905ba) (w 0x1fc41c283810066 0x1dc21288248067 0xdfc2b281f104ae 0xcc13f83850702)) (q (w 0x2ec421240098012 0xe041bf856503e2 0x1dcc4234033870a 0x109c04d8577131a) (w 0xdfc212841f0d7e 0x2440585590702 0xcc12e82810dbe 0xdfc38087568013))) (q (q (w 0x2094004801d0702 0x9fc1aa80c68013 0x137c1a580108067 0x26c16387f08137) (w 0x20a4004883b01de 0x131c09384b88013 0xe0c00487311052 0x1c043db4009905a)) (q (w 0xe041bf88250012 0xe0c1c2899a8013 0xe041bf87008137 0x2600487568147) (w 0x1d5c063c17306ed 0x9fc140880b0dbe 0x1adc08885c504ba 0x1fc2066c13f042a))))))) (q (q (q (q (q (q (w 0x2416e80cd0136 0x16ec1cc40cd81de 0x26c3f882150d6e 0x24077813f05ba) (w 0x744291409b819a 0xdfc04d80cd8f6e 0x26e0048837070a 0x211c384822d0a39)) (q (w 0xe141bf8307060a 0x35e17e8009106e 0xdfc2918bed0849 0x9fc06ec3850702) (w 0x20dc41280d71016 0xdfc066809b0012 0x26e0048837070a 0x147420f80d50abd))) (q (q (w 0x20dc1c2838106fe 0x209404d883b0012 0x26e05188248013 0x22f441640a38eae) (w 0x20fc1c0837f104a 0xe142ea40098012 0x1b7a066c0ef0706 0x57c06e807d0502)) (q (w 0x20b4405875702ee 0x1f540858837104a 0x22f441f40d58012 0xe041bf882501aa) (w 0xa4447540d5905a 0xdfc06a80df019a 0x20dc00487d5070a 0x33404d87b6819b)))) (q (q (q (w 0x23d40af409b8eae 0x368c36f40cd86ee 0x22f42198077107e 0xe041bf841f084a) (w 0x243ea81d9105a 0x209404d80a30f6e 0x20c098815c8013 0x240708c368137)) (q (w 0x57c0968aac8147 0x40c04d80a302b6 0x1df440a87070f2a 0x35600487551026) (w 0x1dc03a8ae5025d 0x1c442b3875e81af 0x31e13880c681bb 0x1972075c4090df5))) (q (q (w 0x9e0048103004e 0xdca054c0a91759 0x9ec6a7410f8392 0x33a08acd470d5a) (w 0x49623e85490ada 0x362094c18f0251 0x13b4216809b19ca 0x5320abc00909e2)) (q (w 0x2dfa0b8cb89130e 0x2427280d90782 0x19442168aa282e7 0x57c0748421084a) (w 0x2a4039418f8012 0x2a613e881c80e7 0x6ce1f2822713ed 0x1a7c04d80790881))))) (q (q (q (q (w 0x130406c868919ca 0x2432c41c98012 0x7f6004865a83a3 0x1a32100c00909ad) (w 0x2449942038012 0x11e00480468413 0x1932106c0090cd5 0x24328420f8012)) (q (w 0x8660048ad48423 0x14f210ec0091579 0x2466242258012 0x8a60048ce4844f) (w 0xf82115c00919b1 0x24329422d8012 0x1a600480688463 0x12a046c0090119))) (q (q (w 0x2401d404b8012 0x40e00481028077 0x362002c0090009 0x2407e40d98012) (w 0x20740bb87688013 0x8de085852481fb 0xb211cc1470dd5 0xf5c0bd402d8216)) (q (w 0x1a60b5806882f7 0x234427784c30459 0x197c51c882282d7 0x5de441876f02ee) (w 0x283211ec20f0411 0x20c2204247845a 0x834107869d00f2 0x1e626084c301b2)))) (q (q (q (w 0x1fba054c2810151 0xc8408c420d92fe 0x5440d384a901ee 0x9260b18a691346) (w 0x692126c2151635 0x4cc3c5416f82de 0x1dec0f884dd0d32 0x1154083822084a3)) (q (w 0xe1c0d482510fae 0x86a083c1a50712 0x5bc22a8221016a 0xe241c381a9020e) (w 0x367c4a640b5834a 0xe1c22a801d026a 0x41e0d281f10352 0x2d20b7c563104d))) (q (q (w 0x81c0ff421b869a 0x6a41c38b1b0a66 0x86c08381a5016a 0x21244cc87ba8437) (w 0x1cfc2bc816e8443 0x1b2c07781fb0442 0x5242998535049e 0x6a40f8824d1636)) (q (w 0x249405a81a5070e 0x86c426878b020e 0x260409a801c816b 0x1aac0f88925003a) (w 0x28a083c1a5016a 0x2cec50181030262 0x6400686ff0f16 0x743428199123a)))))) (q (q (q (q (q (w 0x41c3c3810b0d32 0x209c0d24107834a 0x20bc08180ec826b 0xa7c10881fd0cc6) (w 0x4cc46484dd0676 0x343c41e82150ef6 0x694342819903e2 0x2d43558135020e)) (q (w 0x21c04180ef0f16 0x3b60d28759026a 0x42c13e81e504b1 0x69408380b5001a) (w 0x3b434c807d0dc2 0x3603b8135034a 0x7c42b284f501dd 0x4d405a86ab07ca))) (q (q (w 0x41c0d280950d96 0x23bc3ac40958f16 0x1dec006810b0efe 0x5b40d2878b012a) (w 0x69404a838b0352 0x137408587d6816b 0x1a644768133199e 0x7c404a877b016a)) (q (w 0x20bc0d2878b001a 0x2e1400b800d834a 0x2b2c3aa407f80fe 0x344204ac25d0216) (w 0x2d63ad8433050e 0x2892076c48d0ea1 0x254065863501f2 0x1d5437d80eb01da)))) (q (q (q (w 0x1b4414082890032 0x13bc24984331a22 0x9743af875b09da 0x25405a84ee812b) (w 0xdd435340958ebe 0x25426284c70e46 0x2563af875d04ba 0x13bc26386a70e45)) (q (w 0x3ae31c80b59a22 0x3b65e3835716bd 0x1d741ba875501d6 0x2d2075c0950ebe) (w 0x1d7c3ae875501da 0x2ed412040b58c72 0x2d43af875d1a22 0x369c05a40ed812a))) (q (q (w 0x1d92083cbc70b2e 0x157c0f884f51242 0x76c68c41358ac6 0x1d9c12181348293) (w 0x1d740a485770b16 0x1bea09acbc70b2e 0x7400c825f004e 0x1d745af82bf026a)) (q (w 0x1d2c3b0875f0eb6 0x41c0778bc7016a 0x9e04a80eb01da 0x161205ac2c900fd) (w 0x2e8c3ae8a471306 0x254013876f0ebe 0x2640e08a32804f 0x5c42938936812b))))) (q (q (q (q (w 0x2640e080ca81d7 0xb5404a40998bca 0x4ea04cc0990bca 0x704298852d0212) (w 0x179407780390906 0x32bc36b40398a92 0x3b60798b148197 0xddc3d987330301)) (q (w 0xde01b898881e7 0x33ca083c373101d 0xd4c39a4109868a 0x2144427806b098e) (w 0x24340258374826b 0x1cd409384ed09de 0x9c1a48353101e 0x21443c28853109e))) (q (q (w 0xe469c404b826a 0x17cc01241499a66 0x17142bb85350c7a 0xf1404b8a7b0b86) (w 0x13d452384ed084e 0x214c077814910ae 0x203c09a885910a2 0x213c025886107aa)) (q (w 0x94534885e804b 0x3bc09a804b10c2 0x18d41688010804b 0x124c67d85eb0092) (w 0x12626f8861141a 0x12e26f834d0021 0x213c07780250092 0xe4079402590a2)))) (q (q (q (w 0x95c576880f04ba 0x1f6426e81f10066 0x1cd423d80ef01da 0x1e14428885300d2) (w 0x232406f88ed00ee 0x943fa8027109e 0x13422983ec8073 0x21840358a010972)) (q (w 0xe400840498f0a 0x6c0248073027e 0x137c47688c908d2 0x213c01380ef0ab2) (w 0x9423d87f510a2 0x1cd41af8c788073 0x1e14428885300d2 0x943fa8027109e))) (q (q (w 0x1144229823c8093 0x280425c83c507d6 0x21840358a47141a 0x25e234878510a6) (w 0x6c04b83610091 0x1a447688c90e6a 0x214c427802701de 0x11ec3fa88510f0a)) (q (w 0x6e01c8859004a 0x9610582351241 0x31a401bc0371629 0x4fc0ec813b0216) (w 0x42c01b403981de 0x3bc09f81d90276 0x97418c81ce806f 0xbf42d6837706d6)))))))) (q (q (q (q (q (w 0x9401c885f006e 0x2144077813f0276 0x42c407801b10b6 0x216c4138410804b) (w 0xde085880f0036 0xe60858da1101d 0x14d414889b90c6d 0x216427a8bdf0ba2)) (q (w 0x30140a985eb16e2 0x6fc42b80ef038e 0x12438a8cc88093 0x92a024c1bf01de) (w 0x1032034c2f91896 0x71c0c6885916e2 0xe4024885f00d2 0x6c42d882701de))) (q (q (w 0xe601b8857004a 0x33442b7825d009d 0x14dc0c68859042e 0x218403580bc8093) (w 0x1e1c024885f07c6 0x71c0eb81ff0856 0x6c42d885101de 0x215c012810b101e)) (q (w 0x11ea012c039006e 0x57c0ad80771292 0xbd406f80fb161a 0x209c013802505f2) (w 0x2e7c47687f4804b 0x16403b809100fe 0x213c413825904a6 0x9c42d80c70dc6)))) (q (q (q (w 0x9417e837704ba 0xde085880f0036 0xc6c42f836b0b59 0xbbc0ff82eb03aa) (w 0xe401282fd006e 0x216c428810b101e 0xb440ff40258036 0xca408340378212)) (q (w 0x1fd4072870d006e 0x1f6417e8b2705ce 0xd446bc4037838e 0x37c56d85d28073) (w 0xe43fa88c90536 0x24ac25487b90bd6 0xdc3ec884f1226 0x9c428801b004a))) (q (q (w 0x4845b4404981de 0x36bc07287f502b6 0x213c01380490e1a 0x203a027c0250fb2) (w 0x1fe1828069868e 0x3942d082e70e6a 0x24ac16c81fe812f 0x1f6442780970e1a)) (q (w 0x9c0128037038e 0x268a027c04f01de 0x23204bc7f508f6 0x13661c84bb009a) (w 0x33cc1a38735098e 0x216c11f878502ba 0x3bc4288097009e 0x39c074884f0036))))) (q (q (q (q (w 0x23601287d9004e 0xd4c1a3828b022d 0x4840938a810e6a 0x2f4046815a817b) (w 0x1f6404b804f10be 0x9c427801b004a 0x49c026404f81de 0x1e1439a85a9098e)) (q (w 0x24ac02480f8809b 0x1c3402683470272 0xb8c07480e701ca 0x25c027829105d2) (w 0x9c07781c7006e 0x216c11f8851109e 0xde01287d90036 0x24ac2f580390d2d))) (q (q (w 0x203c1b982fd0272 0x39c0268147068e 0x2144427802701d2 0x1f6400d885b047e) (w 0xd1c1d9401b804a 0x49c12c873504ba 0x6c0af815b00ee 0x6e01b884f004e)) (q (w 0x97401cc48d00d1 0x168403b873504b2 0x9c00d870d1212 0x943ec8851109e) (w 0x1dc4c8401b806e 0x1fd423d88ed09ba 0x943ec80370036 0x6e427802701de)))) (q (q (q (w 0x36bc3ec810f0041 0x9944f6885a804b 0x11ec012403784ba 0x214442780270fea) (w 0x6c00c870d003a 0xbf45828714804b 0x74010802506ee 0x168a024c8510036)) (q (w 0x1cd424881d30772 0x2d5c23784750f7a 0x319404c8baf012a 0xdc371885b03ee) (w 0x209c12e826304ca 0x1244288021109e 0x6c00c801d004e 0x8ec5d74037804a))) (q (q (w 0x238c63c825d10b6 0x8417e831b06ee 0x12600d801d10a2 0x363a026c34b03d9) (w 0x12438a8c4d03ba 0x8d40334049804a 0x13e00d80190326 0x13c0ef8b2b090d)) (q (w 0x1c5462681dd0f0e 0x2ce403b810b004a 0x12400d801d006e 0x6c00e80211b42) (w 0x3790a2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,143617366974359995321851920390),(3,128655813894240),(4,16617317561419300461217300369379508230),(5,12081004679),(6,94018043199622),(8,15772057772),(10,12081004691),(12,1425561),(13,11744690208),(14,1425454),(16,100611824025647),(17,106113073422369),(18,12482887712),(19,262174),(20,12147884065),(21,6789108968389117878408),(22,15503646784),(23,7158160958848662446218),(24,1135039063196958762),(25,132504104591517),(26,2398324453952643661847),(27,1121523313089822752),(28,56523074781515107216523289),(29,123315045737123898165157920),(30,65288783381669163635449991),(31,117270416639048001968685088),(34,139098690838561),(35,1837523629186318408),(37,1139543212647997615),(38,12550643851),(41,5313094682225368309782),(42,66496713050082214595928203),(43,58035080966602086868066337),(44,96768768655499),(45,9187451394952520015904),(46,96768768565387),(47,435807790716356108556700885127),(48,1139547611097399374),(49,99516339191866),(53,138544975421518),(56,102265050619931),(57,139104396075234),(58,792726998207422479),(60,1248977860183259209626200691690060969461014534),(61,864774697379110967),(63,6899789391593648611353),(68,8633724804221341351952),(73,824254949345116302),(77,409870998947749899),(79,14026924169),(81,15089589791725851959306),(82,7084342435913606955041),(83,8634112156672665083962),(84,797233351043711040),(86,62870636662092568835793031),(89,436897547668365329),(90,55919571480755328324518026),(91,32437338038291),(92,409868250168680467),(93,12282200097),(97,4612231017210325721143),(98,12953297035),(100,828762947153240211),(101,4381480850740900716997534421213322),(102,52896629219937262216929302),(103,1121528813870022828),(106,864774697446400064),(107,463042471469926981962423328783),(108,14315123814493904920648),(109,128648968003619),(110,684599923609698330),(117,581902246916359316603516870771),(118,1040432131384664214),(119,114),(124,16443138220),(126,1080969471202172961),(129,123314123386406114666217497),(130,4462667441651053929332178511077516),(133,1581239),(134,76171514199766513923522731),(135,6751801097391215730714),(136,72846525437937515333279914),(138,5132066196709187298701744670900240),(142,12953296992),(143,56524034363528949110284430),(146,136905372786896),(148,1121502421832638609),(151,810745251450986638),(155,837768498751094899),(157,15705333875),(158,116562393710707),(159,15436898419),(160,1117027412326383731),(161,119309226369078),(162,6863013045421294633075),(165,9335137998013805789329),(166,6899902034917157068915),(167,16443482227),(168,136352327729185),(171,16617317566374689056132723329823137815),(176,8634112117639264075814),(178,116561924391106),(179,10470162465),(180,3357663241522982936605),(181,8275470735617547402425337439838233),(184,8670987630975827435635),(185,960673812940915499691307376719),(186,1121512318041210995),(187,16912449569),(188,36574175408367542557081632),(189,10470228001),(190,85771571437601),(191,6899902032168378056819),(193,34760565327023362839756826),(194,8486020247244350636074),(195,8486020247244350545962),(197,4464630015532946874406),(199,138851324195685375636296540695680367312906),(200,40047212594591781869676308257458757774),(202,106115086336033),(203,9298023790048097230912),(206,12953542812),(209,873790146729820294),(211,12214255649),(217,901257829432717505184223846476),(220,14905419600110310195234),(221,119310703411353),(222,873797843311214726),(225,121510599205058),(226,98967791960206),(228,83817485358049357375552202970340226836431033640083471),(229,1139532215182966941),(230,12081062060),(231,98967859093676),(232,1823976541990764550),(240,842273747176202390),(241,12081004715),(242,126456052375686),(243,101167352152236),(244,891353100192596835057327996998),(245,869293695874220171),(246,102816418078859),(247,12081004634),(249,869295894964707473),(250,1121498023584948377),(252,102816149790877),(253,106115422879919),(254,1841990940500246534),(255,12081004711),(256,307039356319764441765379637276),(257,1824012830304206920),(258,2332724720236450689190755142156294),(260,1747451636638908488),(262,864793389546553377),(263,1751918947952836614),(264,1769933346462318598),(268,14942272545964605792262),(270,15089702383366206349318),(271,1053944578930204810),(274,299613227610234533879222730786),(275,15053106169082507141192),(276,14351814606019314769930),(277,14351832620417824284678),(278,15052993577442018426905),(280,36271464338120168576712728),(283,12281446447),(284,102256661995547),(291,1010196854678518975418039795737),(292,3894601498288009577486236873138202),(308,7158178969948368552070),(309,123616834470152191827386402),(325,66524816007200),(326,131953476337776),(332,12886179873),(344,837755294745616398),(353,112434676557185976996888658),(355,517963988886544415),(383,12953296986),(409,1085496716772614289),(416,1080966172666748955),(436,9297996750856133017614),(438,1040428282691068039),(460,1035927981665935530),(470,6862891406991749799958),(472,1468216364308684806),(477,126457260597382),(485,7416487435122425118868),(497,9335174029561080242357),(503,4612231017211466883163),(520,8523269560994420498464),(522,1121515066753458342),(533,101167352160403),(535,136901480038553),(546,436899196936232992),(550,72846525446946367144100034),(554,1040455772025577647),(564,436899196801646618),(574,1121528813870252205),(602,9298275989429750079520),(622,517946396431958042),(623,132506923163821),(624,16913244316),(635,194620672491619),(652,11677728792),(682,136355080093896),(685,7121217910759141679135),(689,486447589735653418),(705,136905573990571),(707,100617461899414),(712,94012204007450),(720,409857804741091353),(724,702611574883614734),(755,6862891410292029530143),(759,544998782736703544),(762,563013182588420181),(763,74960485014379899432206352),(767,112434676557185976996626482),(781,4612194978517702271008),(782,837755294745616406),(832,3948040130970779901981),(837,819738701105192983),(849,1085473625417654417),(854,98967590404112),(864,1080944184179867760),(906,1121499123901980838),(960,138546250481742),(970,12886147105),(971,1053968764360220768),(990,15906275499),(1093,2914833287466285522969),(1101,9150670557827942711496),(1124,409860003831472150),(1131,594245071879327059109264850984),(1136,828762948495417479),(1138,1080949679992873053),(1142,409860003831472142),(1145,12886081569),(1156,436879402505281550),(1161,136904768422041),(1166,80273610948704),(1168,1040432131049119914),(1172,1040432131183337622),(1173,136905573728409),(1174,1116998272918749241),(1186,1044962120432017583),(1190,15503745190),(1194,116560246309013),(1195,85768349671451),(1197,842269899086766219),(1201,132505715417264),(1202,16912711773),(1222,544971292731113504),(1225,1058448728581857422),(1231,139104060407989),(1232,11745468558),(1233,63225878470682),(1242,29319808793407575671660558),(1248,136355549880537),(1252,106115020226720),(1257,563016481593196636),(1262,563016481593032760),(1267,139104597278893),(1270,1121528813870252208),(1277,355801964828901393),(1281,355810211233259546),(1282,508966138500882511),(1284,563013732344275035),(1285,114905475416096),(1286,563003285842886688),(1292,544988886527975456),(1297,544988887400054809),(1300,102265051127866),(1302,116010826260627),(1312,508960090381549647),(1315,563003285842821152),(1324,6899901992032109551670),(1326,355801964828868625),(1328,292764215570333721),(1332,68727597850716),(1335,8486322025807343607942),(1341,11878801440),(1351,1040432681274704047),(1353,409845160357371918),(1362,563016481593106523),(1370,66524815818777),(1372,508960090381475872),(1392,35737684934681),(1393,122105197422654854925770786),(1395,100067639132214),(1398,1085463728873414798),(1401,129207784259722),(1403,131947905630289),(1405,132506990543021),(1418,1040432681274695830),(1427,517946396499173414),(1431,1121523862846480534),(1437,355810211233259542),(1439,508960090113040416),(1468,1116976276981891161),(1481,12953296926),(1494,1139543212648267957),(1498,436899197003243549),(1500,139104932790453),(1520,128106460790951),(1533,1053895095537590298),(1539,4169401059855294529565),(1541,10469466139),(1554,101167352135833),(1561,1058442681200550027),(1562,544999334170386488),(1582,1085466478122246234),(1586,1121528813869793431),(1590,98967590469656),(1596,12081004622),(1603,1085497266058682513),(1607,12081004640),(1621,62126769430560),(1623,873792346222944394),(1627,1135035756072149085),(1635,12885540897),(1636,6863017558368784269427),(1639,7084207325725359611937),(1648,96768768688167),(1664,65288783368158364753363089),(1667,1139543212648169648),(1677,3357663238224448061471),(1680,1116942189973659680),(1683,128108541304966),(1684,3288653839),(1687,1134986277444886544),(1689,136905372786861),(1695,842269349196734606),(1699,1139547609419391129),(1709,9335119933581074186256),(1717,7158165463545855164550),(1736,105559626563617),(1740,436899746691670033),(1744,12415672352),(1745,1085463728604979342),(1752,8121000024),(1755,14462490561363849658374),(1756,3579024164908865626129),(1758,9187041551993199403040),(1760,102814874304590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968179 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13b40ad84690011 0x131c09380850102 0x1e1442987350b52 0x28c1238dc08013) (w 0x1e14429815b08d2 0x13e1a9806a8093 0x12dc03085cb0f01 0x10dc1fc885b03d2)) (q (w 0x124c24d822d0762 0x1a540b5804f09da 0x4b410c81fd0d6a 0x214c04280810092) (w 0x31e2024c6190f0a 0x5ac21385c30476 0x4c40fe885b0696 0x38c070825d04ca))) (q (q (w 0x1240af837502ba 0x3bc01b88570012 0x1e14429884f004e 0x8401280190e1a) (w 0xde428801b003a 0x8401b8ab510bd 0x64386801d10a2 0x91401c40218036)) (q (w 0x240af807f05ce 0x9401087d901ca 0x6c00e80190e1a 0x26013884f10a2) (w 0x1f7c00dc1fd0205 0x222c07180e10eea 0x7f2010c09b1676 0x57c0ad8087025a)))) (q (q (q (w 0x1dd43ef81030146 0x1b4c00d40258136 0x9f40f940378dd2 0x21c06a812d006e) (w 0x36e4484830502b6 0x8400e802501ca 0xe617e80ff0136 0xe43ed82ff00f5)) (q (w 0x9f40fd403981fe 0x187403d801d0dca 0x1a2c3ed8b3b14ba 0x4b400d404981fe) (w 0x56c043873b0e4a 0x9407289090b42 0x6e01c80490136 0x33401b827d01a9))) (q (q (w 0x21c0e3829d04b2 0x242417382e500ee 0x9400e80e51b72 0x8607f809b0042) (w 0x964066827d1021 0x7403b86e5038e 0x2cec0af8a5d05ce 0x6c010868b0fb6)) (q (w 0xdcc408401b81fe 0x126c11340218216 0xd7c439803f0076 0x7f410788650e6e) (w 0x2404387890106 0x84c06b4025804e 0x10ac0d180250472 0x7440dc822303ce))))) (q (q (q (q (w 0x4843c488651056 0xc3417e8a5d0dca 0x20c04380210622 0x42c408815b02be) (w 0x6c59d801d03ae 0x9607780270012 0x68c39b804d0fed 0x9405881230256)) (q (w 0x740ad882b03ae 0x9c004801b1676 0x121420a402581de 0x1c5417c80399992) (w 0xbf418a8871004a 0x6c08588110042 0x8607780270012 0x960858da11021))) (q (q (w 0x27742f784290401 0xc5451184f11432 0x219407f887116f2 0x124c01d8872807f) (w 0x87401f863506be 0x3e43fb80710472 0x6fc01282f7054e 0x42c408878910ca)) (q (w 0x37c07780090036 0x96013802101c6 0x10a421083fb09dd 0x1260808372807f) (w 0x7ba026c10b1022 0x1b9462e85c30476 0x13c4059886d084e 0x6c012804d167e)))) (q (q (q (w 0x9c01080ef0012 0x15dc0c2886a804b 0x170c68381d903e2 0x21cc6d1828115da) (w 0x13c401d886d084e 0x28c0248865167e 0x1b9403b8083003a 0x944fd815d1406)) (q (w 0x42c3c488110042 0x3bc01380090036 0x21c096820e8043 0x26c051815f02b6) (w 0x235c1998010804b 0x2ae4213831b006e 0x131452386351b32 0x36c2e885ff0bd6))) (q (q (w 0xc0d581af0f52 0x67c0d081ad0002 0x80c10486c3004a 0x124c04d84450206) (w 0x624d8497093a 0x57c46480870009 0x27ec13a40038136 0xddc33c81331a36)) (q (w 0x38c080820f000a 0x17442e784530006 0x6c40db8791140a 0x141c2828509036a) (w 0x26c16e80010a16 0x57420e851c8003 0x225409284b1110a 0x14146d8888d0b9e)))))) (q (q (q (q (q (w 0xe213850b0a0e 0x1e843698bad0295 0x82401280db0f5a 0x109c21680030206) (w 0x13c405984bf0982 0x450684ed167e 0x42c010844501aa 0x2401380ef0036)) (q (w 0x2cbc067400181fe 0xe2a4847d18ca 0x2a4c002c0870409 0x140ae4011824e) (w 0x2c5438a8038800b 0xc8400dc0ef03b2 0x34cc0ff40218032 0x31942a482f9165e))) (q (q (w 0x6c00e8cab0e36 0x6e0008021005a 0x6c18d8d3318d9 0x31b2012c0210002) (w 0x6c18d803786c2 0x1be200dc0210002 0x9438d801b180e 0x84000870f0012)) (q (w 0x1c6c50580028037 0x6c39084c50c36 0x400480210e1e 0x42c6de87068007) (w 0x21c1d784248037 0x6cc05c86b9041e 0x1cc38c83e509ea 0x1c3c04d86fd0e36)))) (q (q (q (w 0xdc37c40218e42 0x169c21883e3176a 0x111400d87210042 0x42c38787070e2e) (w 0x28b40ba401b827e 0x244c2548d270922 0x6407b832111c2 0x9c07780030036)) (q (w 0x29a001c0010012 0x95c61980710b22 0x2740508189023e 0x11c408c811b0086) (w 0x175409e8d6b073e 0x23841c5844f145a 0x35ac0f681368037 0xf2c05f8955059a))) (q (q (w 0x12441c383bb073e 0x309447082910036 0x6e07b801901de 0x8d40fc81971041) (w 0x42c0f0837306a2 0x4cc3f7402585fa 0xde0ae83731022 0x6401b80770125)) (q (w 0x6c17e80250216 0x64001802701de 0xdcc016401b81ee 0x6407b8b1505fa) (w 0x137c09d401b8036 0x251422a81cd1382 0x1b02012c92901da 0x171404781130192))))) (q (q (q (q (w 0x2ac0578105015a 0x34bc0c4806d04f2 0x12fc00c89e712ca 0x540ff8144805b) (w 0x161c0a0802d03c2 0x2cfc27684270866 0x129c012855509e2 0x3dc00d84930906)) (q (w 0xc00480ef0032 0x2cfc5068020802b 0x6e38b813f0e1e 0x15dc2138c871135) (w 0x13144e98a47096a 0x111438d80210c72 0x1c5c09f870f0e3e 0x17c41878c34804b))) (q (q (w 0x94218817904d6 0x1c5c00d8495008e 0x286422286fd0e26 0x31b2012c71f0e1e) (w 0x1c8437c836106be 0x42c3838a47176a 0xb600a80010e1e 0x248402c80b5065d)) (q (w 0x10cc3668281151e 0x764208871b005a 0x2401380ef004a 0x54385810b0e0e) (w 0x31b2001c0010006 0x26d421385c30476 0x1be4382871b0696 0x280c68d825d04ca)))) (q (q (q (w 0x74045837502d2 0x5438787070006 0x400480270216 0x8c427285f48007) (w 0x1c5c00d85770042 0x1c4c4f685c3027e 0x10b4213870f088a 0x29ec38f84310e36)) (q (w 0x1be41a387070516 0x1c0c09981270e0a 0x72400240158e1e 0x54002c15b02ba) (w 0x1bf43898431085a 0x563878703088a 0x1c7c1b08bb918d9 0x56c11482091432))) (q (q (w 0x26c22286fd0e26 0x131c37c849308ca 0xf0410780d88037 0x12cc20f8421003e) (w 0x1c8400d801f825a 0x5452384ef09e2 0x1c3c38986fd0136 0x26c00f40158e06)) (q (w 0x71c18382e68037 0x4bc1ae82591022 0x134c439873706be 0x1a94104849f09a2) (w 0x32bc01e401f88ca 0x53413482fd0312 0x1fdc0bf82e50e6e 0x8ac058829d0246))))))) (q (q (q (q (q (q (w 0x564372801f041e 0x1dc03e8083010e 0x400180150032 0x124c07780270012) (w 0x7f200fc82b0242 0x3a4073804700a2 0x7c0af803f0842 0x13bc278801b08ca)) (q (w 0xba200fc0270012 0x8614d83751a52 0x7d449582d90389 0x843fb89a101ae) (w 0x56437281291022 0x21c4211807700fa 0x6c00f8a190782 0xc00a80190242))) (q (q (w 0x3bc01380090002 0x259200fc4f109de 0xb6c6a381190312 0x368400c892b038a) (w 0x5469080191a7e 0x9c00480010006 0x13c424984ef01de 0x20441a3819c8043)) (q (w 0x268c3fb40218042 0x27ec07786e50042 0x1dc0ad80df0012 0x1b72010c02702ba) (w 0x137469786db0692 0x16d401a81f10152 0x71c694825904b6 0x12bc16184f70a42)))) (q (q (q (w 0x28641e083c7083e 0x8452380d902e6 0x7f410786b10d8a 0x3a407380770106) (w 0x7c0ad815d13f6 0x400180150032 0x119407780270012 0x36da00fc4f109de)) (q (w 0x29643e880b70422 0x6c0ad815d010e 0xc00f87db0136 0x13c401380090002) (w 0x24ac3d4401b89de 0x174417e861f0bd6 0x66c0d0877505c6 0x222200fc0ef033e))) (q (q (w 0x22642af87fb0096 0x291c257829b11ae 0x21942e785d1140a 0x6c40db83910fbe) (w 0x14142848393036a 0x7c00d850b0a0e 0x6427784f108ca 0x240008003002a)) (q (w 0x282200dc0ef004e 0x351c49587ed0bd6 0x50c3ed8ae7064e 0x1f9c2e1857701de) (w 0x1cac1af8ae6803f 0x1fb468387e50d02 0x1f6c00f87eb07de 0x6414085c30aee))))) (q (q (q (q (w 0x3bc0138001002a 0x1f9c21384330db2 0xc004801b0862 0x1b6414085c30476) (w 0xc00a80190fce 0x109c07780270002 0x2400d84330862 0x73c14086ac803f)) (q (w 0x96145881c8043 0x10cc00c80210519 0x46a016c4310476 0x124409e80c105a2) (w 0x32ba01ac39f01de 0xf6c01a80f514de 0x15541cb8963079a 0xd600c82810732))) (q (q (w 0x1dc3f981890321 0x3c40af88c9075a 0xc00a801901be 0x109c01380090002) (w 0x64201bc0ef0036 0xe60c481bd011e 0x23b41b483ef100d 0x6ec22c84908077)) (q (w 0x87c5f0806f089a 0x1dc03a8da30156 0xd7c01c800f0076 0xd41b685770312) (w 0x8ec01684270b8a 0x5400c82810036 0x9c00480010006 0x28a201cc03701de)))) (q (q (q (w 0x1d425d81f109ba 0xee03882b10836 0x1fcc42481c70315 0xcc01c894d101a) (w 0xa042e280350076 0x6c01684270032 0x240008015003e 0xe6013800301de)) (q (w 0xf9403a80b9031d 0x26c00b883d001a 0xd2c3a0400d81b6 0x26c549818f07ca) (w 0x13b200bc0b101b6 0x1e4104803d892a 0x7c42b188ab1112 0x5c0438075041e))) (q (q (w 0x36c00681bd0162 0xdb401c80eb12b6 0xa042e280350a2a 0x10a421684270032) (w 0xb421885770136 0x400a801b003e 0x3bc01380090006 0x1a041af86ce801b)) (q (w 0x1bd41f786f71ab6 0x15dc2198431001a 0x400a801b005a 0x3bc01380090006) (w 0x1d0c4728010801b 0x822008c7a1111a 0x5e1148157092a 0x22c400883550049)))))) (q (q (q (q (q (w 0xc00a802d001a 0x6c21684310002 0x3bc00f80270012 0x5e04d8016801b) (w 0x7f403c803d008d 0x57c0ad8087025a 0x22c444687a1002e 0x26c214842d0862)) (q (w 0xa0413f85f6802f 0x3400b85c304ba 0x400180150032 0x6c2198427004e) (w 0x36077801f0012 0x1b74697805b0ded 0x64140827f022a 0x12a400d8433084e))) (q (q (w 0x40018015001a 0x5e07780270012 0x1b84044858d02c9 0x340401d40258aee) (w 0x184401282db006e 0x12a43de83271256 0x644f6811103e2 0x9c0008003002a)) (q (w 0x170c00685c50a9e 0x3bc00f8427002e 0x96004801b0866 0x5c44568cb70c79) (w 0x351c49585eb004a 0x7c43de8187064e 0x27b42bb813f0222 0x6400b85c30b8a)))) (q (q (q (w 0x34254801b084e 0x240008003002a 0xa32006c0ef004e 0x1200bc34b069e) (w 0x16214842d0862 0x4400280170681 0x9c006888d0f42 0x2400d842d0862)) (q (w 0x21aa002c0ef003e 0x4440b881f1030e 0x2042006c577027e 0x84168828b0d46) (w 0x27b443885c30476 0x3421386e50502 0x1b9414085c30b8a 0x3657b84270866))) (q (q (w 0x57426e81f100e9 0x16406980ca8023 0x1ef411981f504b2 0x12a44f6811103ca) (w 0x204414580ad10e2 0x4460580330312 0x170c2e2800d0fee 0x20ac57b86e50502)) (q (w 0x109c219801f000a 0xc00a80190036 0x2401380ef0002 0x1b9c13e88128003) (w 0x97400c807d06ea 0x4cc00880dd11da 0x204c099810e8007 0x218c00187dd0216))))) (q (q (q (q (w 0x407780270012 0x9a001c0010ff2 0x2b84571400582ba 0x1c440af80e30432) (w 0x21d43c6823f0032 0x218c013810b1026 0x7e400e400d8002 0x40138957001a)) (q (w 0x204a002c003000a 0x4085800d86ea 0x1e5c2b24005800a 0x96443d81d907ca) (w 0x1d400e81f1042a 0x3bc00280770116 0x44318009004e 0x43401840058006))) (q (q (w 0x12fc171899f125a 0x158c2bb8bfb0306 0x1f7443181f110f6 0x441a589568023) (w 0xf942b28797191e 0x81c0e3800710f6 0x1d412c899303e2 0x1ce2003c86300ee)) (q (w 0x740038a9303f2 0x222c28c400790c6 0x143ee8007047e 0x4004802701de) (w 0xdd411b40058006 0x64388888b0fba 0x40048027003a 0x12003c00504ba)))) (q (q (q (w 0x4085881314f6 0xbf416c892a8023 0x204c4c683771102 0x1dc373827d025e) (w 0x24013815d13f6 0x1f74003800504ba 0x3200ac0010022 0x9c00a8957068e)) (q (w 0x4002825d0006 0x9f453088128007 0xc38880e500a6 0x97400380110fba) (w 0x9c0048001000a 0x1e5408e817a8003 0x7ec16387f88007 0x1600c88630ebe))) (q (q (w 0x1d7a003cce1164d 0x260778863058e 0xa6400481f90ff1 0x40018019000a) (w 0x8940a8400581de 0xa5c26484cb085e 0x92457981610522 0x4fc43c81c7066e)) (q (w 0x8bc0bb892104a6 0x344647822306c2 0x1fe448e802f0266 0x24c0fc8091011e) (w 0x2ec00c878d105e 0x218c00180f70ebe 0x1f7408588f301de 0x323a002c001000a)))))))) (q (q (q (q (q (w 0x3dc47982790b0e 0x400180190216 0x9dc4794009800a 0x268c0d3400d84f2) (w 0x3bc00080090023 0x18c3af88630266 0x323c014827d0532 0xc00c8005001a)) (q (w 0x17c00540038002 0xa644798ccf00ae 0x2e4a002c01902c6 0x9f4006817d0ab6) (w 0x2e52080fc8013 0x5da006ca6902a1 0x160c0e5815114d2 0x4c05282570082))) (q (q (w 0x194077814f097e 0x4479808f0532 0x18d400640158032 0x15c1af82d102ee) (w 0x414c88f3002a 0x53c25f80190006 0x114270400d81de 0x70c0c8800a802b)) (q (w 0x23cc006808f0926 0x12fc00a80c5198e 0xc000816301de 0x3600780130032) (w 0x95c0aa80d303c5 0x194047816300ba 0x42007c29911e6 0x154612820d0242)))) (q (q (q (w 0x34c16582d10696 0x23c4d0800f00ae 0x4077829911e6 0x3600680190006) (w 0x9f404789c903d5 0x58c00680c502ce 0x1d4a006c0190002 0x302c4d1400f8bce)) (q (w 0x27240e78359001e 0x42c0ca816303f6 0x542004c0190012 0xb444958177154a) (w 0x6402b82d906be 0x2447982991b22 0x3e00080ef0006 0x8340d380c302a1))) (q (q (w 0xd2c612892b02ee 0x364416582d906be 0x3bc00180090532 0x2bec00540118002) (w 0x8ec0bb809f098a 0x124c0e783611342 0x3c4068802b0232 0x640b18011000a)) (q (w 0xa646638d91001a 0x3bc001800911e6 0x73a002c00f0002 0x2414c801906c2) (w 0x3c00080ef0006 0x5da005c00505a2 0x246c8800b154a 0x2e000800301de))))) (q (q (w 0x73c106822f000d 0x54419081a703f2 0x1417e82d10016 0x640048299001e) (w 0x16001800101de 0xc00280230f29 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h64 h84 h94 h95 h107 h111 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1044,(R u34 Z1918 34),Z2992⟩,⟨⟨Z314,(R Z4139 u112 112),Z314,Z314⟩,Z1218,(R u107 Z2200 107),Z3559⟩,⟨Z575,Z1398,Z2538,Z3922⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2767,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1075,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3091⟩,⟨⟨Z396,Z4155,Z396,Z396⟩,Z1256,(R u107 Z2252 107),Z3697⟩,⟨Z618,Z1430,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2802,Z4009⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,Z1130,Z2034,(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),Z2330,Z3823⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1499 u95 95) u125 125),Z2664,Z3956⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4113 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,(R u34 Z2119 34),Z3422⟩,⟨Z513,Z1349,(R (R Z2378 u109 109) u112 112),Z3905⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u94 Z1546 94),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3973 u79 79)⟩,⟨(R Z965 u84 84),Z1854,(R (R Z2960 u123 123) u125 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1052,(R u98 Z1937 98),Z2998⟩,⟨⟨Z319,Z4143,Z319,Z319⟩,Z1228,(R u111 (R u107 Z2207 107) 111),Z3633⟩,⟨Z597,Z1403,(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z814,(R u98 (R u65 Z1692 65) 98),Z2779,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4083 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1088 18),Z2013,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1264,(R u107 Z2259 107),Z3745⟩,⟨Z628,Z1439,Z2630,Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),Z2872,Z4013⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4100,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2059 u103 103) u112 112),(R u94 Z3222 94)⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2335,Z3866⟩,⟨(R (R Z694 u30 30) u142 142),(R u94 Z1530 94),Z2678,Z3960⟩,⟨Z922,(R u98 Z1826 98),Z2912,Z4030⟩⟩,⟨⟨⟨Z281,(R Z4127 u109 109),Z281,Z281⟩,Z1196,(R u34 Z2132 34),Z3489⟩,⟨Z529,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2453,Z3910⟩,⟨Z780,(R u94 Z1550 94),Z2733,(R Z3977 u79 79)⟩,⟨(R u18 Z974 18),Z1868,(R (R Z2964 u123 123) u125 125),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4069 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,(R u98 Z1948 98),Z3007⟩,⟨⟨Z332,Z4147,Z332,Z332⟩,Z1235,(R (R u107 Z2220 107) u123 123),Z3641⟩,⟨Z606,Z1411,(R u98 (R u82 Z2586 82) 98),(R Z3931 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1721 34),Z2787,Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2019,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1273,Z2283,Z3774⟩,⟨Z633,Z1447,(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨(R u18 Z893 18),(R Z1768 u43 43),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4017⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4105 u103 103) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z2070,Z3319⟩,⟨Z486,(R u94 (R u82 Z1325 82) 94),Z2343,(R Z3897 u79 79)⟩,⟨(R u94 Z711 94),(R u94 Z1535 94),(R Z2695 u84 84),(R Z3964 u79 79)⟩,⟨Z935,(R u98 Z1836 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4034⟩⟩,⟨⟨⟨Z289,(R Z4131 u109 109),Z289,Z289⟩,Z1202,(R u98 Z2152 98),Z3500⟩,⟨(R u107 Z542 107),Z1381,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3914⟩,⟨Z784,(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨Z1023,Z1888,Z2969,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4073,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1069,Z1959,Z3071⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4151,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1247,Z2240,Z3668⟩,⟨Z614,Z1423,Z2598,Z3935⟩,⟨Z830,(R u98 Z1731 98),Z2794,Z4005⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u94 (R u82 Z1119 82) 94),Z2026,Z3177⟩,⟨(R u1 Z421 1),Z1282,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3810⟩,⟨Z643,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2653,(R Z3952 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1792 107),Z2898,Z4021⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4109 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2094 107),Z3325⟩,⟨(R Z506 u66 66),(R u94 (R u82 Z1332 82) 94),Z2374,Z3901⟩,⟨Z735,(R u94 Z1540 94),Z2700,(R Z3968 u79 79)⟩,⟨Z961,(R u98 Z1840 98),Z2947,(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z302,(R Z4135 u112 112),Z302,Z302⟩,Z1211,(R u98 Z2160 98),Z3545⟩,⟨(R u107 Z554 107),(R (R Z1392 u95 95) u123 123),Z2512,Z3918⟩,⟨Z789,(R u94 Z1643 94),Z2755,Z3985⟩,⟨Z1037,(R u34 Z1906 34),Z2978,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1046,(R u34 Z1922 34),Z2994⟩,⟨⟨Z315,(R Z4140 u112 112),Z315,Z315⟩,Z1222,(R u111 (R u107 Z2201 107) 111),Z3560⟩,⟨(R Z590 u140 140),Z1399,Z2539,Z3923⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2768,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4078,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z397,Z4156,Z397,Z397⟩,Z1259,(R u107 Z2253 107),Z3703⟩,⟨Z619,Z1432,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3940 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2804,Z4010⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4097,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1132,Z2053,(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2331,Z3848⟩,⟨(R (R Z668 u79 79) u109 109),(R u94 Z1527 94),Z2665,Z3957⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z4027⟩⟩,⟨⟨⟨Z244,(R (R Z4124 u109 109) u112 112),Z244,Z244⟩,Z1190,(R u34 Z2125 34),Z3424⟩,⟨Z517,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2379 u109 109) u112 112),(R Z3906 u103 103)⟩,⟨Z777,(R u94 Z1547 94),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3974 u79 79)⟩,⟨(R Z966 u84 84),Z1855,(R (R Z2961 u123 123) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,(R u98 Z1938 98),Z3001⟩,⟨⟨Z320,Z4144,Z320,Z320⟩,(R Z1229 u84 84),(R u111 (R u107 Z2209 107) 111),Z3635⟩,⟨Z598,Z1404,(R u34 (R u18 Z2561 18) 34),Z3927⟩,⟨Z815,(R u98 (R u65 Z1694 65) 98),Z2781,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4084 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2014,Z3111⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1265,Z2265,Z3756⟩,⟨Z630,(R Z1441 u84 84),Z2636,Z3944⟩,⟨(R u18 Z885 18),Z1746,Z2875,Z4014⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2061 u103 103) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u94 (R u82 Z1319 82) 94),Z2337,Z3868⟩,⟨(R (R Z695 u30 30) u142 142),(R u94 Z1532 94),Z2679,(R Z3961 u79 79)⟩,⟨Z924,(R u98 Z1827 98),Z2920,Z4031⟩⟩,⟨⟨⟨Z283,(R Z4128 u109 109),Z283,Z283⟩,Z1197,(R u98 Z2145 98),Z3491⟩,⟨(R Z534 u43 43),Z1369,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3911⟩,⟨Z781,(R u94 Z1551 94),Z2736,(R Z3978 u79 79)⟩,⟨(R u18 Z981 18),Z1872,Z2965,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4070 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,(R u98 Z1949 98),Z3015⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4148,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1236,Z2223,Z3644⟩,⟨Z611,Z1412,(R u98 (R u82 Z2587 82) 98),Z3932⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1724 34),Z2788,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2020,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,Z2285,Z3794⟩,⟨Z634,Z1464,(R (R Z2646 u119 119) u123 123),Z3948⟩,⟨(R u18 Z894 18),(R Z1770 u43 43),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4018⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4106 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3320⟩,⟨Z497,(R u82 Z1328 82),Z2344,Z3898⟩,⟨(R u94 Z713 94),(R u94 Z1536 94),(R Z2696 u84 84),(R Z3965 u79 79)⟩,⟨Z936,(R u98 Z1837 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4035⟩⟩,⟨⟨⟨Z293,(R Z4132 u109 109),Z293,Z293⟩,Z1203,(R u98 Z2154 98),Z3517⟩,⟨Z546,(R Z1388 u95 95),Z2488,Z3915⟩,⟨Z785,(R (R (R (R Z1629 u30 30) u31 31) u64 64) u160 160),(R Z2751 u125 125),Z3982⟩,⟨Z1025,(R (R Z1900 u103 103) u109 109),Z2971,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,Z1962,Z3085⟩,⟨⟨Z362,Z4152,Z362,Z362⟩,Z1248,Z2241,Z3670⟩,⟨Z615,Z1424,Z2604,Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2795,Z4006⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u94 (R u82 Z1120 82) 94),Z2028,Z3194⟩,⟨(R u1 Z423 1),Z1285,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3813⟩,⟨Z650,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2654,Z3953⟩,⟨(R u82 Z902 82),(R Z1795 u103 103),Z2901,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4110 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2106 107),Z3327⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2375,Z3902⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u94 Z1541 94),Z2707,(R (R Z3969 u79 79) u103 103)⟩,⟨Z962,(R u98 Z1841 98),Z2948,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z308,(R Z4136 u112 112),Z308,Z308⟩,Z1212,(R u98 Z2163 98),Z3546⟩,⟨(R u107 Z558 107),(R (R Z1393 u95 95) u123 123),Z2513,(R Z3919 u79 79)⟩,⟨Z790,(R u94 Z1646 94),Z2756,Z3986⟩,⟨Z1038,(R u34 Z1910 34),Z2989,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,(R u98 Z1932 98),Z2995⟩,⟨⟨Z317,Z4141,Z317,Z317⟩,Z1223,(R u111 (R u107 Z2203 107) 111),Z3613⟩,⟨Z594,Z1400,(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),Z2776,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4079 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,Z1260,(R u107 Z2257 107),Z3725⟩,⟨Z621,Z1433,Z2623,Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2805,Z4011⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4098,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1135,Z2056,Z3220⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),Z2332,Z3849⟩,⟨(R (R Z670 u79 79) u109 109),(R u94 Z1528 94),Z2670,Z3958⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),Z4028⟩⟩,⟨⟨⟨Z275,(R Z4125 u109 109),Z275,Z275⟩,Z1191,(R u34 Z2128 34),Z3445⟩,⟨Z518,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2446,(R Z3908 u109 109)⟩,⟨Z778,(R u94 Z1548 94),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z3975 u79 79)⟩,⟨(R Z967 u84 84),Z1866,(R Z2962 u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u98 Z1942 98),Z3003⟩,⟨⟨Z323,Z4145,Z323,Z323⟩,(R Z1231 u84 84),(R u107 Z2211 107),Z3637⟩,⟨Z603,Z1406,(R u98 (R u82 Z2577 82) 98),(R Z3928 u103 103)⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),Z2782,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4085 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),Z2016,Z3112⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,Z1268,(R Z2275 u112 112),Z3765⟩,⟨Z631,(R Z1442 u84 84),(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨(R u18 Z886 18),Z1752,Z2878,Z4015⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2062 u103 103) u112 112),Z3317⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2339,Z3895⟩,⟨(R u94 Z700 94),(R u94 Z1533 94),Z2681,(R Z3962 u79 79)⟩,⟨Z926,(R u98 Z1828 98),Z2932,Z4032⟩⟩,⟨⟨⟨Z287,(R Z4129 u109 109),Z287,Z287⟩,Z1199,(R u98 Z2148 98),Z3495⟩,⟨(R Z536 u43 43),Z1370,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3912⟩,⟨Z782,(R u94 Z1552 94),(R (R Z2747 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨(R u18 Z983 18),Z1875,Z2966,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,(R u98 Z1950 98),Z3016⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4149,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1239,Z2235,Z3651⟩,⟨Z612,Z1413,Z2594,Z3933⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2789,Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2021,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2294,Z3799⟩,⟨Z637,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2647,(R Z3949 u103 103)⟩,⟨(R u18 Z896 18),(R u107 Z1780 107),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4019⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4107 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),(R Z2088 u43 43),Z3321⟩,⟨Z498,(R u82 Z1329 82),Z2345,Z3899⟩,⟨Z719,(R u94 Z1538 94),(R Z2697 u84 84),(R Z3966 u79 79)⟩,⟨Z938,(R u98 Z1838 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4036⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4133 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1205,(R u98 Z2157 98),Z3524⟩,⟨(R u107 Z547 107),(R (R Z1389 u95 95) u123 123),Z2499,Z3916⟩,⟨Z786,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨Z1027,(R (R Z1904 u103 103) u109 109),Z2972,(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4075,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1072,Z1965,Z3086⟩,⟨⟨Z384,Z4153,Z384,Z384⟩,Z1251,Z2242,Z3690⟩,⟨Z616,Z1426,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2799,Z4007⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,(R u82 Z1121 82),Z2029,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z424 1),Z1286,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3816⟩,⟨Z652,(R u94 Z1478 94),Z2655,Z3954⟩,⟨(R u82 Z903 82),Z1799,Z2904,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4111 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R Z2115 u109 109),Z3328⟩,⟨(R Z510 u66 66),Z1341,(R (R Z2376 u109 109) u112 112),Z3903⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u94 Z1542 94),Z2710,(R (R Z3971 u79 79) u109 109)⟩,⟨Z963,Z1850,Z2958,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z309,(R Z4137 u112 112),Z309,Z309⟩,Z1216,Z2166,Z3550⟩,⟨(R Z559 u79 79),Z1394,Z2525,Z3920⟩,⟨Z792,(R (R Z1657 u95 95) u128 128),Z2761,Z3987⟩,⟨Z1039,(R u34 Z1911 34),Z2990,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,(R u98 Z1936 98),Z2997⟩,⟨⟨Z318,Z4142,Z318,Z318⟩,Z1224,(R u107 Z2205 107),Z3632⟩,⟨Z596,Z1401,(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨Z797,(R u98 (R u65 Z1689 65) 98),Z2778,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4080 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),Z2011,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,Z1262,(R u107 Z2258 107),Z3726⟩,⟨Z622,Z1436,Z2624,Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2859,Z4012⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2058 u103 103) u112 112),(R u94 Z3221 94)⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2333,Z3854⟩,⟨Z671,(R u94 Z1529 94),Z2673,Z3959⟩,⟨Z917,(R u34 Z1813 34),(R Z2911 u128 128),Z4029⟩⟩,⟨⟨⟨Z276,(R Z4126 u109 109),Z276,Z276⟩,Z1192,(R u34 Z2131 34),Z3488⟩,⟨Z524,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2448,(R Z3909 u112 112)⟩,⟨Z779,(R u94 Z1549 94),Z2732,(R Z3976 u79 79)⟩,⟨(R u18 Z971 18),Z1867,(R Z2963 u125 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4067 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,(R u98 Z1943 98),Z3004⟩,⟨⟨Z329,Z4146,Z329,Z329⟩,(R Z1234 u84 84),(R u111 (R u107 Z2214 107) 111),Z3639⟩,⟨Z605,Z1407,(R u98 (R u82 Z2583 82) 98),(R Z3930 u109 109)⟩,⟨Z820,(R u34 Z1719 34),Z2783,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4086 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2017,Z3113⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,Z1271,Z2281,Z3773⟩,⟨Z632,(R Z1446 u84 84),(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨(R u18 Z887 18),Z1765,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4104 u103 103) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2064,Z3318⟩,⟨Z455,(R u82 Z1323 82),Z2341,Z3896⟩,⟨(R u94 Z707 94),(R u94 Z1534 94),Z2690,(R Z3963 u79 79)⟩,⟨Z934,(R u98 Z1829 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4033⟩⟩,⟨⟨⟨Z288,(R Z4130 u109 109),Z288,Z288⟩,Z1200,(R u98 Z2151 98),Z3496⟩,⟨Z541,Z1375,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3913⟩,⟨Z783,Z1606,(R (R Z2748 u119 119) u125 125),(R Z3980 u79 79)⟩,⟨(R u18 Z985 18),Z1877,Z2968,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1065,Z1955,Z3017⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4150,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1242,Z2236,Z3661⟩,⟨Z613,Z1421,Z2597,Z3934⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1730 98),Z2793,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2025,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3800⟩,⟨Z638,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2652,(R Z3951 u109 109)⟩,⟨(R u18 Z898 18),(R u107 Z1781 107),Z2897,Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4108 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2093 107),Z3323⟩,⟨Z501,(R u94 (R u82 Z1331 82) 94),Z2354,Z3900⟩,⟨Z726,(R u94 Z1539 94),(R Z2699 u84 84),(R Z3967 u79 79)⟩,⟨Z960,(R u98 Z1839 98),Z2946,Z4037⟩⟩,⟨⟨⟨Z300,(R Z4134 u112 112),Z300,Z300⟩,Z1210,(R u98 Z2158 98),Z3525⟩,⟨(R u107 Z548 107),(R (R Z1390 u95 95) u123 123),Z2511,Z3917⟩,⟨Z787,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2753,Z3984⟩,⟨Z1032,Z1905,Z2977,(R Z4055 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1074,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3087⟩,⟨⟨Z386,Z4154,Z386,Z386⟩,Z1254,(R Z2247 u43 43),Z3691⟩,⟨Z617,Z1427,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2801,Z4008⟩⟩,⟨⟨⟨Z176,Z4095,Z176,Z176⟩,Z1129,Z2031,(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1288,Z2329,Z3817⟩,⟨(R (R Z666 u79 79) u109 109),(R u94 Z1479 94),Z2656,Z3955⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1184,Z2117,Z3385⟩,⟨Z512,Z1344,(R (R Z2377 u109 109) u112 112),Z3904⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u94 Z1545 94),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z964 u84 84),Z1852,(R (R Z2959 u123 123) u125 125),Z4042⟩⟩,⟨⟨⟨Z310,(R Z4138 u112 112),Z310,Z310⟩,Z1217,(R u111 (R u107 Z2197 107) 111),Z3551⟩,⟨Z565,Z1395,Z2537,Z3921⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),Z2762,Z3988⟩,⟨Z1043,(R u34 Z1917 34),Z2991,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
