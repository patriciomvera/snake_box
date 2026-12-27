import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2067886 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15705071722) (lf 155655) (lf 155655)) (lf 4058562945784431853606) (lf 133605092909203) (lf 4722929499901061333052)) (node (lf 96216999387275) (lf 66524816023593) (lf 53332555817045) (lf 3244369)) (node (lf 119307817394327) (lf 106115557171377) (lf 4353927054535982596134) (lf 10469228572)) (node (lf 123708011454617) (lf 50033081278475) (lf 134706483585203) (lf 16912449571))) (node (node (node (lf 4764917767) (lf 138552290541646) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 16443482325) (lf 1007727)) (node (lf 7674566190327676371080) (lf 4501284810151336230954) (lf 123709890928797) (lf 3285391)) (node (lf 102814874558611) (lf 1859779) (lf 1117020816129425608) (lf 133051376877596)) (node (lf 1368103) (lf 15906480331) (lf 9298276040563618513108) (lf 12214550582))) (node (node (node (lf 110511187435657) (lf 16643981402) (lf 110511187435657) (lf 110511187435657)) (lf 3825639475) (lf 53332287348821) (lf 3350935)) (node (lf 12013756563) (lf 68723570860061) (lf 576514084792107040) (lf 9664225296)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 13429720636300764741676) (lf 1875998)) (node (lf 3825541129) (lf 13893198023) (lf 66528440393817) (lf 12483076154))) (node (node (node (lf 24740957921293) (lf 16644874360) (lf 24740957921293) (lf 24740957921293)) (lf 101717107957927) (lf 136903762043033) (lf 3211577)) (node (lf 47830836371475) (lf 4362592311) (lf 8634112179769926238370) (lf 10939990040)) (node (lf 18143888220177) (lf 5973352521) (lf 15906513073) (lf 14362001443)) (node (lf 4094042157) (lf 15101206735) (lf 136904768684216) (lf 128655746220096)))) (node (node (node (node (lf 1138823) (lf 16644595832) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 5973385299) (lf 139104664527069)) (node (lf 113811198713999) (lf 94300641405253634983526424) (lf 51133398294557) (lf 3277145)) (node (lf 7969714099905612644488) (lf 106115490054320) (lf 127008828350631) (lf 102265050841116)) (node (lf 1008911880453030032) (lf 129206509461643) (lf 133605831098546) (lf 105564793733166))) (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 1761367) (lf 576527830432464958)) (node (lf 1204243) (lf 103916399648939) (lf 139103053717661) (lf 3252619)) (node (lf 102265051635850) (lf 1679555) (lf 61030076604459) (lf 1335326)) (node (lf 88859811120682653817520134) (lf 14832738445) (lf 1135043461982748884) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 4094107701) (lf 66526426882073) (lf 3293453)) (node (lf 1220629) (lf 68723839311917) (lf 15101305041) (lf 9664413712)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 139104127639757) (lf 16643981342)) (node (lf 32438747488267) (lf 1712209) (lf 4722911483303528562776) (lf 133053390143546))) (node (node (node (lf 112710479126669) (lf 133056342933606) (lf 112710479126669) (lf 112710479126669)) (lf 101167352135846) (lf 136904298930329) (lf 3178821)) (node (lf 100615582834835) (lf 4228341807) (lf 827491) (lf 13087473688)) (node (lf 53328528777233) (lf 14564270279) (lf 15570960560) (lf 15033172003)) (node (lf 7315234829) (lf 15101206729) (lf 8389615675) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 13825163342) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 7852466261) (lf 139104597278908)) (node (lf 927820697673220230) (lf 136902151184537) (lf 53332555767837) (lf 3309923)) (node (lf 7969822190145161560200) (lf 1597507) (lf 127008761233574) (lf 113260167282716)) (node (lf 811043) (lf 6241755211) (lf 68727597867061) (lf 15369355310))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 531473140380483606) (lf 8658034785)) (node (lf 5570453523) (lf 103366643826842) (lf 1135030266232471708) (lf 85771570872336)) (node (lf 3394471143134332141588) (lf 1876169) (lf 4501501008774590709802) (lf 12885426206)) (node (lf 127005875298439) (lf 61028331806791) (lf 8121147447) (lf 138550679928886))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 117108525703317) (lf 139101174472891) (lf 123709890896033) (lf 126453501706256)) (node (lf 35736342749213) (lf 127008023044231) (lf 7449960527) (lf 12215148598)) (node (lf 102816082649227) (lf 44535523123217) (lf 136905641238745) (lf 13087801408))) (node (node (node (lf 17043571204107) (lf 136355146301546) (lf 17043571204107) (lf 17043571204107)) (lf 1515577) (lf 51133398278219) (lf 3293509)) (node (lf 118209782145159) (lf 4228243487) (lf 1876195) (lf 123155503644696)) (node (lf 53330676293649) (lf 14027399305) (lf 67627817787475) (lf 15435874339)) (node (lf 61026184060971) (lf 1728595) (lf 8255266907) (lf 737347)))) (node (node (node (node (lf 1597587) (lf 126457662455886) (lf 1597587) (lf 1597587)) (lf 35737416622097) (lf 16443416787) (lf 1056887)) (node (lf 2951695242168969052172) (lf 1531963) (lf 105181121531399715726983244) (lf 3342697)) (node (lf 50031738724379) (lf 811075) (lf 16712016103) (lf 10469810204)) (node (lf 1859747) (lf 6241755149) (lf 139104933028083) (lf 12214362166))) (node (node (node (lf 40133852274697) (lf 1876058) (lf 40133852274697) (lf 40133852274697)) (lf 133603213598867) (lf 14430134471) (lf 3187075)) (node (lf 14161191059) (lf 35738222026805) (lf 1761487) (lf 95667175669776)) (node (lf 121506840682651) (lf 1026937276964864194) (lf 1062978719843958954) (lf 14362001438)) (node (lf 3288670247) (lf 495439394686681102) (lf 7986798679) (lf 113262180548666))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 4353710855362368127014) (lf 136904298930391) (lf 3244331)) (node (lf 30238650343447) (lf 138551351550138) (lf 106993846205060452603936802) (lf 138548129792016)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 7449731119) (lf 1335363)) (node (lf 1053937981793255562) (lf 12396576851988690042896) (lf 136905574121688) (lf 123158187999296))) (node (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 66524816023607) (lf 549489738181656602) (lf 3227975)) (node (lf 3246771085906328846344) (lf 4722659250934311747632) (lf 1892455) (lf 128653061865496)) (node (lf 106113677893777) (lf 1663051) (lf 4501537042520553046066) (lf 16241279011)) (node (lf 61026049810471) (lf 50033618214931) (lf 68727732084797) (lf 1597541))))) (node (node (node (node (node (lf 155659) (lf 16241279043) (lf 155659) (lf 155659)) (lf 4058562945784431853582) (lf 1089988771796639938) (lf 4722929499901061201980)) (node (lf 113809185431691) (lf 66524816023577) (lf 53332555817037) (lf 3293521)) (node (lf 101715631349909) (lf 106115557171361) (lf 4353927053985891008550) (lf 10469269532)) (node (lf 123708011454609) (lf 58829174300683) (lf 134156727894226) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 14362034262) (lf 4765048839) (lf 4765048839)) (lf 12953460881) (lf 14832803989) (lf 1007679)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 139103322218701) (lf 3195253)) (node (lf 102814874558603) (lf 827465) (lf 1925227) (lf 136349911810076)) (node (lf 30239724216359) (lf 14832771277) (lf 1135043461982863588) (lf 123157516910646))) (node (node (node (lf 83572548509830) (lf 16912449626) (lf 83572548509830) (lf 83572548509830)) (lf 4094074931) (lf 53332287348809) (lf 3178761)) (node (lf 14161240211) (lf 35738221977629) (lf 576514084792041504) (lf 13087408144)) (node (lf 8117414157133615939732) (lf 47834057990151) (lf 13429788191944442740780) (lf 15435874334)) (node (lf 7046897705) (lf 13893197967) (lf 66528440393785) (lf 15369453626))) (node (node (node (lf 9887797121270329483274) (lf 16912449637) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 101717107957911) (lf 136904298930389) (lf 3277117)) (node (lf 30238650327047) (lf 4362592303) (lf 8929260084949279064226) (lf 100065759117336)) (node (lf 35736342732825) (lf 7047094345) (lf 15839592656) (lf 14362632278)) (node (lf 7315267629) (lf 14027448465) (lf 8389615731) (lf 133053792796736)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 6241820755) (lf 139104664527037)) (node (lf 113811198697611) (lf 106115288719513) (lf 51133398229021) (lf 3244381)) (node (lf 7969822190145161576596) (lf 106115490054304) (lf 127558852821190) (lf 105563585773596)) (node (lf 319523) (lf 927853687049044106) (lf 2007157) (lf 113261375242286))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 32439284424723) (lf 65426915254355) (lf 8658067577)) (node (lf 5570207763) (lf 103916399583387) (lf 139103053652125) (lf 3187075)) (node (lf 102264984453258) (lf 1745091) (lf 4501501009324950700106) (lf 11677319198)) (node (lf 100617059360903) (lf 15906480269) (lf 8121147507) (lf 128655075131446))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 7852204085) (lf 66526963769429) (lf 3178789)) (node (lf 15944596496403) (lf 68723839311901) (lf 15101304993) (lf 123154966773776)) (node (lf 1318945) (lf 127008023060679) (lf 16980484301) (lf 16912449566)) (node (lf 58827831894059) (lf 53331750412365) (lf 4722911483303528562744) (lf 136351925076026))) (node (node (node (lf 112159850864778) (lf 136354877866086) (lf 112159850864778) (lf 112159850864778)) (lf 101167352135830) (lf 136903761928345) (lf 3195205)) (node (lf 100615582834823) (lf 4228341791) (lf 860261) (lf 113259898847256)) (node (lf 53330676293661) (lf 15638012103) (lf 129757943038128) (lf 15033720928)) (node (lf 1433647) (lf 14027399313) (lf 8255332459) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 123159127523406) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 7852433429) (lf 139104060407996)) (node (lf 1187857) (lf 105565532897432) (lf 68725987057741) (lf 3342691)) (node (lf 1269787) (lf 581699) (lf 1908841) (lf 117658213859356)) (node (lf 1368227) (lf 6241787981) (lf 112434528969722038816768052) (lf 136351119769646))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816619585683) (lf 531473140380385302) (lf 8658034753)) (node (lf 10134659219) (lf 103366643761306) (lf 1135030266232406172) (lf 9663922192)) (node (lf 3394471143134332141580) (lf 1745101) (lf 129758144512202) (lf 548894)) (node (lf 819750800901554310) (lf 61028197556295) (lf 7986896999) (lf 105565599039546))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 31339772796951) (lf 136903762043093) (lf 3309861)) (node (lf 116558434312338) (lf 139100906021021) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 7449960495) (lf 12482723875)) (node (lf 129205167055019) (lf 53331750412305) (lf 136905641238713) (lf 113262583201856))) (node (node (node (lf 17043571204103) (lf 138554169589866) (lf 17043571204103) (lf 17043571204103)) (lf 35737953558581) (lf 67626206978131) (lf 3342661)) (node (lf 963853893275631750) (lf 1581121) (lf 1908965) (lf 10201374744)) (node (lf 88521223381137) (lf 15638143177) (lf 64329148424243) (lf 15436374118)) (node (lf 26941189316623) (lf 50033618231379) (lf 8255266875) (lf 1597530)))) (node (node (node (node (lf 873787397950750854) (lf 128656685744206) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416605713) (lf 14832836821) (lf 1056879)) (node (lf 2951695242168969052168) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 50029859659795) (lf 1630403) (lf 15638257865) (lf 15369207836)) (node (lf 827437) (lf 7315496973) (lf 136905641320661) (lf 13087719478))) (node (node (node (lf 9740205152083657170950) (lf 15435874394) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 837769598262853778) (lf 14430134423) (lf 3227907)) (node (lf 10403111059) (lf 35738222026797) (lf 15034138830) (lf 100065222246416)) (node (lf 121506572230805) (lf 1630279) (lf 129207784521898) (lf 737310)) (node (lf 3825541159) (lf 114912858300615) (lf 7986798647) (lf 117660227125306))) (node (node (node (lf 13624369291) (lf 16241279077) (lf 13624369291) (lf 13624369291)) (lf 4353710855362368126998) (lf 123709622509721) (lf 3162419)) (node (lf 47830836387863) (lf 138551150198940) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 35736342749201) (lf 5436416071) (lf 13503516619794991923246) (lf 1597603)) (node (lf 1053944578863022218) (lf 12396644407632368042000) (lf 136905574121656) (lf 12885729344))) (node (node (lf 25840603750411) (lf 66524279136281) (lf 549489738181591066) (lf 3162443)) (node (lf 3246879176145877778452) (lf 4722659250934311747616) (lf 61029808365639) (lf 133051108442136)) (node (lf 123705863938193) (lf 50033081294923) (lf 4501537042520552914994) (lf 16241680498)) (node (lf 61026049810447) (lf 102158438002440724053245970) (lf 68727731888189) (lf 1876163))))) (node (node (node (node (node (lf 286739) (lf 16241942642) (lf 286739) (lf 286739)) (lf 4058562945784431820814) (lf 963886882651390098) (lf 4722929499900524331068)) (node (lf 96216999387271) (lf 66524279021593) (lf 68725987057755) (lf 3162451)) (node (lf 119309428072601) (lf 106115557105825) (lf 128108608643239) (lf 10940022812)) (node (lf 1008894837687255184) (lf 99740291179273090748661770) (lf 134156727894194) (lf 100067235512366))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 105564995960976) (lf 16443416725) (lf 974959)) (node (lf 7674638256168252850312) (lf 4501284810151336165402) (lf 123709890863261) (lf 3309941)) (node (lf 85772310036618) (lf 11953940565911115726914) (lf 61030211084387) (lf 138548935098396)) (node (lf 30239724199943) (lf 15906513101) (lf 1117027414004498644) (lf 12214640694))) (node (node (node (lf 109960827576454) (lf 15033213024) (lf 109960827576454) (lf 109960827576454)) (lf 3557187605) (lf 66526963769431) (lf 3227913)) (node (lf 14161436819) (lf 68723839311925) (lf 576514084523606048) (lf 113259361976336)) (node (lf 8117414157133615939724) (lf 98531217785703672605851654) (lf 16980484331) (lf 15704342558)) (node (lf 1400875) (lf 13893165199) (lf 66528440164409) (lf 126456320278586))) (node (node (node (lf 9887797121271134789642) (lf 16913309820) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 101717107859607) (lf 136903762026649) (lf 3309885)) (node (lf 47830836371463) (lf 4362592287) (lf 8929278099347788546210) (lf 102264782405656)) (node (lf 53328528777241) (lf 5973286921) (lf 15839592624) (lf 737315)) (node (lf 4094009357) (lf 15101206733) (lf 8389615723) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 96768768688270) (lf 7852433491) (lf 139104597410012)) (node (lf 113811198697607) (lf 136902151184567) (lf 68725718605853) (lf 3318163)) (node (lf 7969822186296669536392) (lf 106115489988768) (lf 127558852821158) (lf 10469531676)) (node (lf 352291) (lf 1679437) (lf 68727597867123) (lf 11677679662))) (node (node (node (lf 11208351879) (lf 128657222615126) (lf 11208351879) (lf 11208351879)) (lf 63225878470707) (lf 65426781003847) (lf 8658067553)) (node (lf 3422740499) (lf 102816351084699) (lf 1135030266232471756) (lf 3219847)) (node (lf 1286173) (lf 1679561) (lf 4501501009324950700074) (lf 12214255646)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 8121147495) (lf 133053121708086))) (node (node (node (lf 2730307288387953983499) (lf 133055940280416) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 7852236853) (lf 66526963769417) (lf 3195173)) (node (lf 46731190542357) (lf 95509714816837451367415836) (lf 15101272273) (lf 9664503824)) (node (lf 18144022470681) (lf 127008023109831) (lf 1135037413930598604) (lf 11678277678)) (node (lf 58827026554891) (lf 44535523155985) (lf 4722911483303528431672) (lf 138550948364346))) (node (node (node (lf 112160656171146) (lf 138553901154406) (lf 112160656171146) (lf 112160656171146)) (lf 101167352037526) (lf 8265118743802991411352) (lf 3227973)) (node (lf 118209782161559) (lf 4228309039) (lf 893029) (lf 117657945423896)) (node (lf 53328528744465) (lf 14564335817) (lf 1990771) (lf 1335397)) (node (lf 26941189349415) (lf 15101206673) (lf 8255332443) (lf 14362001475)))) (node (node (node (node (lf 1597579) (lf 13825253454) (lf 1597579) (lf 1597579)) (lf 35737416622125) (lf 14564368595) (lf 1139544861982818492)) (node (lf 44531361882121) (lf 136351858475160) (lf 53332555702301) (lf 3178857)) (node (lf 32437673631771) (lf 614467) (lf 13282128667113555558440) (lf 10469720092)) (node (lf 1400995) (lf 7315529805) (lf 112434676543674628493180980) (lf 102266795671606))) (node (node (node (lf 13745036271623) (lf 15033172058) (lf 13745036271623) (lf 13745036271623)) (lf 133603213631667) (lf 531472590289027094) (lf 8657838145)) (node (lf 10403094675) (lf 102816283967642) (lf 1843415) (lf 9663963152)) (node (lf 88521223397525) (lf 1876173) (lf 129758144512170) (lf 1597470)) (node (lf 1035923583015338118) (lf 495439944778072078) (lf 7986896983) (lf 12482797626))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 65424767508531) (lf 119311441764505) (lf 3326245)) (node (lf 116558702747794) (lf 139101174472861) (lf 1859683) (lf 133050571571216)) (node (lf 18144022437905) (lf 8486430125394151096454) (lf 7449927759) (lf 12483584058)) (node (lf 129205167022219) (lf 53331750395921) (lf 136905641107641) (lf 117660629778496))) (node (node (node (lf 25840603766799) (lf 136355683172466) (lf 25840603766799) (lf 25840603766799)) (lf 35737953558569) (lf 67626206978123) (lf 3162439)) (node (lf 963870385950048390) (lf 35738222010417) (lf 1941733) (lf 15369175064)) (node (lf 106113677893785) (lf 15638012041) (lf 65428660052019) (lf 15704342563)) (node (lf 61026184060967) (lf 47834460741651) (lf 8255135803) (lf 15033172035)))) (node (node (node (node (lf 2617319431) (lf 133054732320846) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 16443449557) (lf 1056831)) (node (lf 97316511015053) (lf 67624059232299) (lf 105181121531399715324264476) (lf 3309933)) (node (lf 50029859659787) (lf 1663171) (lf 136904835915977) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 139104664576213) (lf 113261912113206))) (node (node (node (lf 84122371432583) (lf 15704342618) (lf 84122371432583) (lf 84122371432583)) (lf 1089971177395601554) (lf 972895731106496662) (lf 3293443)) (node (lf 12013723795) (lf 35738222026781) (lf 1843297) (lf 102264245534736)) (node (lf 121508719730843) (lf 47834058006599) (lf 1941613) (lf 15033171998)) (node (lf 2751782921) (lf 14027448523) (lf 7986667575) (lf 12482986042))) (node (node (node (lf 13624500363) (lf 16242221170) (lf 13624500363) (lf 13624500363)) (lf 4353710855362368028694) (lf 136903762043081) (lf 3277107)) (node (lf 47832447000599) (lf 138551351550108) (lf 106994141370980030466244642) (lf 10200793112)) (node (lf 53328528793617) (lf 5973286983) (lf 15906709713) (lf 13825064995)) (node (lf 4094009387) (lf 14027448525) (lf 136905573990584) (lf 15369502784))) (node (node (lf 25840603750407) (lf 66524816023605) (lf 549489187821797402) (lf 3342667)) (node (lf 3246879176145877778440) (lf 4722659250934311682080) (lf 61029808136231) (lf 136349643374616)) (node (lf 123708011454621) (lf 58829174317131) (lf 4501537041969656250418) (lf 16643981347)) (node (lf 61026049777679) (lf 102158438020455122562727954) (lf 68727329235005) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4058562945234340462606) (lf 1089987672217763986) (lf 4722929496601989447740)) (node (lf 113809185431687) (lf 94300641436780481776877608) (lf 53332555816989) (lf 3211609)) (node (lf 6789122479188201341064) (lf 106115288670369) (lf 128108608413863) (lf 100066027552796)) (node (lf 1008911880453062800) (lf 129206509478091) (lf 134156727763122) (lf 102266258800686))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 9003002018649834406036) (lf 909375)) (node (lf 7674638256168252833928) (lf 4501284809600976371738) (lf 139103322218653) (lf 3342709)) (node (lf 102265051635858) (lf 1646787) (lf 61030211084363) (lf 286750)) (node (lf 56628540203047) (lf 15906611405) (lf 1135041812513980628) (lf 15369420854))) (node (node (node (lf 109961364447366) (lf 15369764960) (lf 109961364447366) (lf 109961364447366)) (lf 7852171315) (lf 53332287348761) (lf 3244301)) (node (lf 7748434236364146507923) (lf 35738221912093) (lf 15101305049) (lf 117657408552976)) (node (lf 8117414155484147122316) (lf 98531217821732469624815622) (lf 15906726093) (lf 16241279006)) (node (lf 32438747504683) (lf 936862535504150670) (lf 66528305946681) (lf 128655343566906))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 100617327796375) (lf 136904298930377) (lf 3350935)) (node (lf 47832447049751) (lf 4228341815) (lf 1876069) (lf 105563317338136)) (node (lf 35736342732817) (lf 14027399367) (lf 15839396016) (lf 1335386)) (node (lf 7315365933) (lf 14027432081) (lf 8389615707) (lf 138551351017536)))) (node (node (node (node (lf 1597575) (lf 117661569302606) (lf 1597575) (lf 1597575)) (lf 96768768655502) (lf 6241853525) (lf 139104597409980)) (node (lf 783705509597364358) (lf 136901614297241) (lf 68725987057749) (lf 3162467)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 127558852591782) (lf 13087506460)) (node (lf 417827) (lf 5436448843) (lf 68727597867093) (lf 123156980039726))) (node (node (node (lf 11208417415) (lf 133055269191766) (lf 11208417415) (lf 11208417415)) (lf 92484965266054652776169490) (lf 531473140380483654) (lf 8658067521)) (node (lf 5570224147) (lf 103366643826858) (lf 1008927826794610844) (lf 83572547584016)) (node (lf 3394345040695296950284) (lf 1745097) (lf 4501501009324950503466) (lf 12482723870)) (node (lf 127005338427527) (lf 1695823) (lf 8121147479) (lf 136351656640566))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 1499191) (lf 66526963769369) (lf 3227941)) (node (lf 86321931657363) (lf 106115557187741) (lf 123709890961617) (lf 15369109520)) (node (lf 18144022470673) (lf 127007486173319) (lf 7449960551) (lf 12214255651)) (node (lf 90068884532266470469812234) (lf 53331750412361) (lf 4722911483302723125304) (lf 12885450816))) (node (node (node (lf 1171471) (lf 133056611369066) (lf 1171471) (lf 1171471)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3260741)) (node (lf 118209782145171) (lf 4228309023) (lf 958565) (lf 10201284632)) (node (lf 53330676293657) (lf 15638077641) (lf 65428794531923) (lf 1876131)) (node (lf 26941189349391) (lf 8265082710607389065360) (lf 8255332411) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 15369617486) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 14832804051) (lf 1056891)) (node (lf 1771031555610981269512) (lf 136352328261784) (lf 68725987057693) (lf 3211625)) (node (lf 50029859676187) (lf 680003) (lf 13282196222757233557544) (lf 123155772080156)) (node (lf 1466531) (lf 5436448781) (lf 112434676557187076642734132) (lf 105565330604086))) (node (node (node (lf 22541666230281) (lf 827482) (lf 22541666230281) (lf 22541666230281)) (lf 133602945163411) (lf 14564384979) (lf 3162371)) (node (lf 12013707411) (lf 1548349) (lf 1843407) (lf 10939924496)) (node (lf 103914654638235) (lf 1876181) (lf 129758144315562) (lf 13825064990)) (node (lf 1035927981061849222) (lf 495439944778039310) (lf 7986896951) (lf 13087752250))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 65424767508519) (lf 123709622509769) (lf 3211559)) (node (lf 1237015) (lf 105565801365660) (lf 63229100089443) (lf 136349106503696)) (node (lf 35736342749209) (lf 8486466154191170060422) (lf 7449927727) (lf 12886237248)) (node (lf 837765199679471754) (lf 53331750363153) (lf 136904835801273) (lf 12885639232))) (node (node (node (lf 43432789811215) (lf 138554706460786) (lf 43432789811215) (lf 43432789811215)) (lf 35737953558553) (lf 549489738181656650) (lf 3211591)) (node (lf 1253401) (lf 70922862534705) (lf 2007269) (lf 126454038577176)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 4501537042520553046098) (lf 15704809578)) (node (lf 61026184060943) (lf 63228026216531) (lf 2072701) (lf 15033983072)))) (node (node (node (node (lf 1543626759) (lf 136353267253326) (lf 1543626759) (lf 1543626759)) (lf 12953460911) (lf 14564368533) (lf 1007735)) (node (lf 114909770817673) (lf 2287666513556575436826) (lf 139103322218709) (lf 3162479)) (node (lf 50031738740763) (lf 1728707) (lf 16712016073) (lf 128653330300956)) (node (lf 1867938) (lf 14832738507) (lf 139104933028053) (lf 117659958689846))) (node (node (node (lf 110511187370119) (lf 16241279066) (lf 110511187370119) (lf 110511187370119)) (lf 1089973376418857106) (lf 1777753) (lf 3326211)) (node (lf 14161207443) (lf 68723839311931) (lf 576514084792107088) (lf 105562780467216)) (node (lf 121508719763613) (lf 56630687899719) (lf 68726792478797) (lf 827422)) (node (lf 3825606697) (lf 14027448463) (lf 2039929) (lf 123157785346106))) (node (node (node (lf 15944059559947) (lf 16643981413) (lf 15944059559947) (lf 15944059559947)) (lf 4353710854812276670486) (lf 119311441666201) (lf 3178809)) (node (lf 30238650327059) (lf 4362592315) (lf 133606435250403) (lf 10200834072)) (node (lf 53330676293663) (lf 7047028807) (lf 15906709681) (lf 13825761358)) (node (lf 7315234859) (lf 14027448521) (lf 1121530463204868280) (lf 126456722931776))) (node (node (lf 43433863667727) (lf 66524279119897) (lf 1810525) (lf 3211601)) (node (lf 101715631349911) (lf 4722659250934043246624) (lf 4353927054535982596166) (lf 138548666662936)) (node (lf 106113677861009) (lf 58829979639883) (lf 134706483716275) (lf 16644333688)) (node (lf 2287612463763440320526) (lf 133605092925651) (lf 4722929499901061333084) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13fa43dc36d0671 0x1d4101487d8b5a 0x220610c82fe90ff 0x142a441c2bd05f9) (w 0x117c19c488589be 0xb8c170878488bf 0x22260af84c4910f 0x962445c5f50c51)) (q (w 0x14ca446c2e104f2 0x224618e888f8642 0x9b2449c1d30421 0xaba44ac0eb0356) (w 0x74c3974897846a 0xba43c448998e56 0x1e5c17787309137 0x17c42f987bc913b))) (q (q (w 0xb7c1708794913f 0x16b42d7882a9143 0x21ac2dc88309147 0x16f43d748a39146) (w 0x16c43cf48a58b5e 0x1ea2453c8a51062 0x21aa454c5ad0b62 0x22ae45487af0b76)) (q (w 0x1b2a456c1cb0405 0x1e1a457c15f02b6 0x6a3c3c2e305be 0x196a458c1970472) (w 0x8c4325865b8d56 0xa7410348b3833a 0x57c15f82fa916b 0x158a45cc62d116f)))) (q (q (q (w 0x14642b248bb8a8a 0x22fe1f08562917b 0x1782460c1ad0a19 0x151429948c388c2) (w 0x231e17282fc918b 0x6a464c51f0bb1 0x442465c7ef0ec6 0xb7c17e48cd84e2)) (q (w 0x2346173872e919f 0x234e3de85e70f99 0x23563d986350f7d 0x6a46bc62f10a1) (w 0x48c3b3c7f30ece 0x6a46cc7bd0242 0x6a46dc783101a 0x6a3abc7d10eae))) (q (q (w 0x6a3b5c76b0fee 0x19ca3aac7b70eaa 0x237632a83250c82 0x237e251849f0671) (w 0x82a22fc45508bd 0xb5c30748e1835a 0x49a471c4f509ee 0x6a093c1290022)) (q (w 0xa8a094c3390ede 0x13b4295476f844e 0x13dc30648e589d2 0x16bc43c48e789ea) (w 0x16c43ce48e99066 0xbac39848eb903e 0x1d4400d48ed85be 0x9e441848ef8f36))))) (q (q (q (q (w 0x1ec2478c7d50f3e 0x6b413748f38b7a 0x1e7c22287ae91eb 0x11842ee48f78f46) (w 0x1f6413c884e91f3 0x1ab432648fb8f46 0x213a330c19d0cc2 0x67a47ec8250b5e)) (q (w 0x67a3a8c7a70ea2 0x67a3b1c8290ec6 0x180a3c1c8650f06 0x19a419248ff8bc6) (w 0x6540cb82ae9203 0x13d427b860e9207 0x240e481819f120b 0x241e3dd85af0f95))) (q (q (w 0x242639c85af0e91 0x242e39685b10e91 0x1952486c5570a29 0x1cb2320c19d0c82) (w 0x16642ee465585c2 0x13c427b8584921f 0xac402c82ae9223 0x245617687889227)) (q (w 0x1e8a48bc1d30a6d 0x1f9248cc7d905c2 0x213a48dc7970b62 0xc2248ec7a30b62) (w 0x16642c2491f843e 0x248e26f85349243 0x21b2492c4df0b11 0xfdc23c49278a32)))) (q (q (q (w 0x24ae2cc85d89253 0x20aa496c5190e85 0x18ac427492f8a32 0x18c43a449318c5a) (w 0x152c2b349338e7a 0x1f6431887e4926b 0x18d4319884e926f 0x18c43d74937926e)) (q (w 0x65c13449398f46 0x20f249dc19f0326 0x24f644f87c70bea 0x24fe43085af1051) (w 0x8424a0c1ad0a1d 0x155439b4943835a 0xfdc41d49458e86 0x15443a2494790d2))) (q (q (w 0xaf439249498e6e 0x178c314494b857e 0x1f1415e871c929b 0x1c8415e87c8929f) (w 0x1e242ac87d292a3 0x1cc4171872a92a7 0xb94178878892ab 0xc84288478992aa)) (q (w 0xb9417f49558636 0xa26330828892af 0x2d4211813b01a9 0x1fac3af801a816b) (w 0x1c5c08b88348277 0x2124318886a8cc3 0x13c427b85828ebf 0x22c0e8820c92b3)))))) (q (q (q (q (q (w 0x256e17882048117 0x20ba0dac1930369 0x176a4aec5b90b66 0x9aa4afc4f309ee) (w 0x15a24b0c0e90466 0x212a4b1c36d06e6 0x20d23c7c78f0aa6 0x259638b8851091a)) (q (w 0xa924b3c2cb05f5 0x17324b4c2c10396 0x8b4151496b8892 0x25be116857892db) (w 0x25c60e28227055d 0x15324b9c2130405 0xb04302497589ea 0x25e60e2820692ef))) (q (q (w 0x192c4bdc6ab0c6d 0x172a4bec19d000e 0xadc158497f8a26 0x260e06c825c9303) (w 0x18de31c8637000d 0xbea31cc21305f9 0x261e1588985856e 0x1bf24c4c21305fd)) (q (w 0xc224c5c27704f2 0x72c3c9498d85b6 0x9ec2e647938f96 0x26461ef8338931f) (w 0x180a4c9c22d054d 0x13c427149958582 0x9e417f44e38332 0x26662a28534932f)))) (q (q (q (w 0x9624cdc421095d 0xadc308499d845a 0x1514306499f8b16 0x1f4413c88089343) (w 0x26960d382049347 0x11fc4d3c58b0c21 0x26ae2c5860e9353 0x158a4d6c2b70549)) (q (w 0xadc17e49af8a36 0x26ce21086129363 0x19a4342c6ab0d09 0x26de2c585cc936b) (w 0x184233dc6ab0cf5 0x9ec3f249b985a2 0x1486290856284f7 0x17fa4ddc4670671))) (q (q (w 0x169c2ec49bd8a7a 0x270603c8202937f 0x144c4e1c1a70a01 0x271e116857a938b) (w 0x6a4e4c27104b5 0x19a2370c6e90dc2 0x19a6192800712f6 0x3340658039006a)) (q (w 0xd60b080fb01fa 0xe6114822b12f9 0xce2065c2950615 0x13dc4df40fb87d2) (w 0x8d4137422b8bb2 0x1ba611a82b487d3 0x180a46ec8dd0339 0xadc309497b8b16))))) (q (q (q (q (w 0x272e20e860c937f 0x97a4e6c5990c19 0x13c427049cf834e 0x18b431a87e689c3) (w 0x12c419984b293a3 0x12ce21085828963 0xbea4e9c2bd119d 0x1aea4eac6230c2e)) (q (w 0x10c24ebc78500ea 0x7a446e49d98c3e 0x9f414084130736 0x4c409986030c0a) (w 0x11fc26041e985f6 0x104e11a85888737 0xa8a4edc50909c5 0x18a24eec2eb057e))) (q (q (w 0x18b431449df8b56 0xdc14280fc93c3 0xb2c08b81e8806f 0x160a07ec63302a2) (w 0x18bc4b341e989be 0x259e31982fa850b 0x15a22a6c3a70a99 0x5d418549e38a32)) (q (w 0x279e08f847a93cb 0x27a61fc83f30cd1 0x173c10985130ad1 0x118c4dd49eb85fe) (w 0x3ee1f280fa9377 0x17c41bf811708f5 0x27be2a6856293db 0x13124f8c37f0a61)))) (q (q (q (w 0x9402349f387a6 0x11ea012c0a70146 0x18a2023c5e7090a 0x199c33e49f58ab2) (w 0x19f600383850c7e 0x16124fbc5ad0c51 0x1d340cf49f9846a 0x179c2ff474d8f22)) (q (w 0x27ee111830e8f23 0xed24fec0dd0865 0x280603b89ff87a6 0x10ca501c3c90ad1) (w 0x121c2604a0581ce 0x1ba60ea86e8940f 0x1302504c3cf0989 0x12142604a0b889e))) (q (q (w 0x283e24b84c0941b 0xc92508c2cf13c9 0x17a431446738ce6 0x285616a89e49427) (w 0x14323c2c2ef0f09 0xf242614a178062 0x286e2f386289433 0x22c250ec55d0bb1)) (q (w 0x47c4ee4a1f83aa 0x288e0b584c09443 0xc2a4c7c449131d 0x237c3084a258302) (w 0x12e41ab83c6944f 0x28a62dc862886af 0x6d2515c43f0981 0x28b6134826b005e))))))) (q (q (q (q (q (q (w 0xce2517c0db0865 0x47c23c4a318a8e 0x19b633683249467 0x142c286803106a5) (w 0x28de08f82a4946b 0x18a251cc5190bb1 0xa9a51dc5e70b76 0xa3c1364a3d823e)) (q (w 0x19c63388324947f 0x159a520c5a90b05 0x5642604a4387ce 0x18a423a83b4948b) (w 0xeda523c4c308eb 0x26d41924a4980ee 0x292e073825a936b 0x13fa4f3c5f513cd))) (q (q (w 0x46423d44ff8682 0x3442134a4d8bea 0x14cc02e838a884f 0x1e143954a4f8a6a) (w 0x1e1646f860c8e57 0x11e2528c5190ac5 0x9dc17f4a53822e 0x9ac017826894ab)) (q (w 0x296614685dc94af 0x352271c32109c5 0xc6c4ed40b7816e 0x13860cc84e093b7) (w 0x6ca11fc197047d 0x13dc2d041b38326 0x101618f84048b43 0x169a2d2c4f70b49)))) (q (q (q (w 0x66427245a789ee 0xd6618d835889cb 0x8f21a9c31b06a5 0xc7c203423d832e) (w 0x75e0ca81d6880f 0x7620edc19503b5 0xc741c541d9832a 0x100e18f84028717)) (q (w 0xd520dbc193036d 0x13dc2d143558636 0x8ee0cb823a8b47 0x14522d4c4f70b51) (w 0x13bc2ca451589d6 0x222631a88888b2b 0xe121a3c313068d 0x6340e74385862a))) (q (q (w 0x145e2758516839f 0x164a2cbc4ef0b2d 0x63c118459389de 0x8be0c7822e8463) (w 0x15022a1c4ed0a85 0xc5c1fe454189da 0xfee18b83fa87fb 0xd120d4c18b0351)) (q (w 0x64426d43458626 0x13660c884d889b7 0x24320c8c19109b9 0x63c45944dd89d6) (w 0x24362f489689167 0x67a4b4c5e713c1 0xc5433e4a5b832a 0x22e617288b88cfb))))) (q (q (q (q (w 0x130252ec2ef04b5 0x17a44ee4a5f8c6a 0x27a618b89e893bb 0x22d2530c5bd1409) (w 0x18bc4a648b585d6 0x29962de862894c7 0x3f2006c00d033d 0x18f400340fd85ca)) (q (w 0x18fe31f80068c7b 0x672003c63b000d 0x19340ce463b8c96 0x1936327819c8c97) (w 0x672327c6510339 0x19ac192419d8ca6 0xc9633783248ca3 0x1a3a2adc69f0ab5))) (q (q (w 0x1aac33a46538d56 0x156e355855a8cd7 0x192a337c6ad0d45 0x1ab4328464b8d5a) (w 0x19d635486788ca3 0x1a322c6a90c89 0x1aa432640078d52 0x19b6354866c8c9b)) (q (w 0xc92327c6a10c9d 0x1a3432443258d42 0x19e634686828c93 0x19c231ec68d0c79) (w 0x199c31f46718d1a 0x64e0c9801a8c7f 0x6a0ccc1990035 0x65c00d4195832a)))) (q (q (q (w 0x199e3ac801a832f 0x6a341c76d0035 0x1dcc00d468d8e52 0x1a7e3bd801a8d1f) (w 0x6a350c7050035 0x1ddc00d46a38efe 0x6e35b801a8d53 0x67a009c013033d)) (q (w 0x1d6c0cf4017802e 0x136e18c84da833f 0x64226cc31909b1 0x13a426d41918632) (w 0x136627484d88633 0x13820c8c4e90321 0x13c427244db8642 0x666190819889c3))) (q (q (w 0x1a0a188c3110ccd 0x1fec0cf44e58ff2 0x199e39a868c833f 0x1a7a341c7fd0d1d) (w 0x1c3c350468d900a 0x1a7e40486a28d1f 0x6a350c8010d51 0x16c4446401b8d86)) (q (w 0x1aa616889028d47 0x27ca174c2e91219 0x18b450646ab82ba 0x1ade31088b48d5b) (w 0x10d207ec5e701f9 0x98c11d46c381ce 0x1ca606285848e0b 0x1d66009800d032d)))))) (q (q (q (q (q (w 0x1ca62c187290809 0x11da3adc5f10c51 0xe9c2b3476d86fe 0x1dde02c81d88ee7) (w 0x11f23bdc2bf119d 0x223608f877f86fe 0x1622259c4170965 0x297245ac5850832)) (q (w 0x15443ad490d81ce 0x29a62a8862894cf 0xbea535c9750ac5 0x17943144a6d8506) (w 0x29c6164864094df 0x27b2539c59b1471 0x6c41364a75891a 0x29e64c4856694ef))) (q (q (w 0x161a53dc5b10c51 0x1ddc1574a7d87e2 0x14644f747778562 0x146431c856894ff) (w 0x2a0e1bc83b49503 0x294a542c5ed1251 0x16dc3144a5387ee 0x2a2629e8566950f)) (q (w 0x46423c4a8b8c0a 0x13fe2a784fe951b 0x2a3e22480db0861 0x2a3a542c1171509) (w 0x64a548c5ab07ee 0x17b44ef402d805a 0x2a562c585769527 0x1a72542c48d1509)))) (q (q (q (w 0x79c54bc5410ce2 0x2a6e2f586289533 0x18a254ec27105fd 0x17b43144a9f8bde) (w 0x287650e860c9543 0x1772551c5b50c51 0x123423c4aa58b16 0x5ac52f4aa7822e)) (q (w 0x26d64da83fa9553 0x1452555c3f10ed9 0x12ac19c41c38386 0x2ab630985158952) (w 0x109e2ce83ff084d 0x15024e5c41b1395 0x146c285469b8d36 0x88c1864aaf8696))) (q (q (w 0xdac1b385629563 0x159c1b7856486cf 0x10cc00f83b886df 0x137c299401f8686) (w 0x173c12585949567 0x16741ff85828b2b 0x16562ca85c8956b 0xff255bc2810339)) (q (w 0x2be2178433015e 0x70e2e481c30b99 0x126a129c253045d 0xbf224dc66d0d16) (w 0x2ae6164860103c6 0x143255dc15f05f5 0xbea55ec51106d6 0xe7c5274abf84e2))))) (q (q (q (q (w 0x183a560c4df1566 0xebc25d4ac38afe 0xdb41b988ba958b 0x2b1e09182b286db) (w 0x171c3014ac983aa 0x3f624680fc8b8f 0x2b2e196851b14d5 0x22ec527851b09c5)) (q (w 0x8d41344a4f8a8a 0x44405980d4959b 0x267c17d40b3821e 0x267e1bf83b48223) (w 0x29e2567c5af0c51 0x28645404ad18a8a 0x2b4e11185669503 0x183256ac0310365))) (q (q (w 0x2b542854ad78a96 0x10fc2ee4ad58a1a 0x2b6e2a3853295b3 0x2b7622e84530671) (w 0x28d256fc51d0a15 0xce21b4c50b06d2 0xc3a570c46b08ca 0xe8c43d4ae38522)) (q (w 0x151c2b1487b8836 0x2b9e14885e095cb 0xabc15980c10479 0x2bae119826e95d3) (w 0x9b420c85070879 0xa3c07685e10bba 0x2bb607d88ba8833 0x297a577c50504d9)))) (q (q (q (w 0x175c5774af1887e 0x2b9607d8ae48baf 0x2a02577c16f14bd 0x3ac53b4af3857e) (w 0x2bd611a82b094ef 0x183c57bc2d3095d 0x28b257cc599139a 0xd342854afb846a)) (q (w 0x2bf61fb842e869b 0xe16480867b0709 0x165a33dc5190369 0x2bfe2bb857d048e) (w 0x2c062f0828f15a9 0x10c421780210689 0x10be1c38ada8043 0x19da47fc58d11fd))) (q (q (w 0xcbc25746778ca2 0x2c0e16882ae95b7 0x164a582c3c91175 0x143a583c6710d4a) (w 0x10445834b098a26 0x166c2c14b0b849a 0x2c2c2ff4b0d87fe 0xf744c84b0b8c0a)) (q (w 0xdb44e5833887bb 0x146458049918a8a 0x1762580c4df1397 0x89c5254b0f8a3a) (w 0x2c4e2c5857a9623 0x16521a4c34915bd 0x10c22cac6710d4a 0x228c31446a587ee)))))))) (q (q (q (q (q (q (q (w 0x2c5645882b095bf 0x2c5e2da80db0d49 0x9a257ec5b515f9 0x21ec2ec4b19844e) (w 0xfdc23b4b1b8c1a 0x18342e88562963b 0x84c1844b1f8a96 0x2c8e20e85a69643)) (q (w 0x2a943014b258bb6 0xbc05f8192954b 0x1ec41698706817f 0x297a593c485090e) (w 0x7141014b29890a 0x2cb650787069657 0x1eba597c49714bd 0x121c2614b318506))) (q (q (w 0x2cd622786ac9667 0x237259bc4df0a75 0x18e41064b398896 0xbec12586029677) (w 0x85c31d4b3d858a 0x47431e4b3f842a 0x128419c4b418236 0xe542a14b43894a)) (q (w 0x2d162438aa88a87 0x67249ac3e71269 0x1e725a3c215042e 0xa0432049f393e6) (w 0x2d2e0af8a5e9693 0x1ea25a6c21f0415 0x10542c14b4f8a32 0x2141074b51883a)))) (q (q (q (w 0x2d56110820c96a7 0x10125abc2190ef5 0x6dc1084415882a 0x118c57289ba836f) (w 0x2b96503870688c7 0x14ec29a83a10715 0x8e611c82b096b3 0x2d6e17286350c51)) (q (w 0x9605383750049 0x2d7615980c1055d 0x1a925afc3a70a41 0x46417446a58b6a) (w 0x2d861bf847a85d3 0x14b25b1c1690e01 0x2a542ec4b658396 0x2d9e0e58530952b))) (q (q (w 0x65a1cec39d07dd 0x8ec2c44b69817a 0x2db626b850296d7 0x8425b7c1ad04d9) (w 0x1442108c1950326 0xf8c3644b718366 0x59c4e94b738432 0x8641f186ca93a7)) (q (w 0x2dde0eb853a96eb 0x12ba5bcc8f105fd 0x257c4304b7b874e 0x2dfe289850096fb) (w 0x13c4279834d10a9 0x13cc27a85629703 0x2e160e582a09707 0x212258cc1a11631))))) (q (q (q (q (w 0x14642864b87834e 0x2e2e16488dc9713 0x6d2518c9631461 0x1844be4b8d8a0e) (w 0x135c2bc497d80be 0x2e462cc89f8971f 0x8ea5c9c51f0ac5 0x183c1cf85390552)) (q (w 0x1ca229cc5490c1a 0x31429c831f15ba 0x2d442cc85850b06 0x2be422d8292972b) (w 0x8ec30782d10e52 0x2d445ca84f516fa 0x160c06285390b7e 0x1d6222dc5990b0a))) (q (q (w 0x31422d85d909e6 0x16642c28583063e 0x14d41d0853a88b7 0x1e403f86b28743) (w 0x1cdc03a86c48a73 0x24543cb45398a72 0xbb43964887910e 0x1ab43eb491585e2)) (q (w 0x39c2de843096a3 0x1cc40ae86be972b 0x56439d4b978fb2 0x1cdc08a87109733) (w 0x208a5cec7b91737 0x286a5cfc7a10b7a 0x16ec4b44ba18b7a 0x1f4c03f87309747)))) (q (q (q (w 0x4c006868c974b 0x1d0400b4ba790ba 0x4c00687549753 0x343b34bab8f86) (w 0x23443964bad8026 0x6540c9820a91a3 0x2ebe0cf8013001a 0x2ec633387410025)) (q (w 0x2ea45d887410019 0x1d445d8c2ef1753 0x82c02a802c9767 0xa2c5d9402d841a) (w 0xbbc1758794976b 0x2ee600b8baa976f 0x1ca2468cbb711a1 0x2ede27884f7066e))) (q (q (w 0x652395c9150e55 0x2d740164915833e 0x2ebe00b8bae9777 0x19525ddcbbb0565) (w 0x15ea32ac89d05ca 0x10842d2489d87ee 0x1d5a5dec6130c1e 0x1f740068013002e)) (q (w 0x6ac075826e977f 0x161445a85a89783 0x2ea41728bbe9787 0x25d25dacbb5178b) (w 0xe962b28569074a 0x1eca4bac3d30985 0xd3c019489b9136 0x2f1e55e83528067)))))) (q (q (q (q (q (w 0x2f263ef83410fa9 0x16925e5c33b0a21 0x12bc30649b39366 0x2f3e2438974979b) (w 0x1c922d1c9b30b45 0x9ba4d9c485090e 0x113c36d4bd18326 0x113c3774bd38e46)) (q (w 0x1e1c44d4bd59082 0x226e07d85688f0f 0x1e5a476c8ed1755 0xb9e45087b305ce) (w 0x22863df84870e11 0x1e825d5c1ab04dd 0x282a5ebc78d05da 0x125c4214bd9892e))) (q (q (w 0x13045edc9b30e2a 0x1b642c686d497bb 0x2f862cc860e97bf 0xe061c0837b13d1) (w 0x2f8e47782ef0ccd 0x5040a183a900d5 0x2f9e0e9853a97cb 0x1ec253ec58b14f9)) (q (w 0x1afa5f4c7e705c2 0x25925f5c6bb05c2 0x123439d496597b6 0xac017820e97db) (w 0x9b41348b6996d2 0xe8c46f84ae97df 0xea5f8c4210a2a 0xfba00ec365003a)))) (q (q (q (w 0xa3c3964bf38666 0x2fd639c89090b7a 0x76e107805703b5 0x2b612080ad04a5) (w 0x2b2a129c2d10611 0x2b2e197832701f6 0x184a5fbc63505fd 0x2a325f8c60f17e2)) (q (w 0x18d452a4a8d8bea 0x2fe61f5833894ab 0x23825fdc90b0c51 0x11fc30948e1838a) (w 0x11142f0874897fb 0x18c443c4bff887e 0x1f62498c93110a2 0x9a246bc9d111ae))) (q (q (w 0x5bc52a49d1851a 0xbae1758ba894ab 0x3006423844516f9 0x300e22284490de1) (w 0x300c37e8447109d 0x209422786ec9807 0x1604062823e904b 0x300c4128830980b)) (q (w 0x2a362438a8c904b 0x8fa601c0570415 0x8fe1368269017a 0x1aa601cc03041d) (w 0x16ec49643ab8756 0x28c2496c72d1216 0x17841d285db083a 0xa44167830a874b))))) (q (q (q (q (w 0x1acc0b8873c9463 0x54c50348af915e 0x30260e28536980f 0x302e16081150545) (w 0x22b2606c5530c51 0xc842704c0f8aa6 0x2fe18f80be89c3 0x1d422a6c4f50a99)) (q (w 0x22bc5cb4c118516 0x760de801c915f 0x1dea0dec1751461 0x5c3ac4a318c5e) (w 0xf7e1ef8b928eb3 0x2eaa47fc62b11fd 0x11542134b9781e2 0x11562f98b64884f))) (q (q (w 0x26d2520c9591481 0x13bc58349b5862e 0xe1618a8384960f 0x263a597c16b165d) (w 0x18ac4ef498f8b7a 0x1066229841896cb 0x29b2229c327149d 0x18bc59e4a4f8c62)) (q (w 0x2cf6171820294db 0x29525b6c54f16d9 0x18cc53c4a5585c2 0xb7e16f8af294f3) (w 0xe2a54ac5b71529 0x2bce299853500ba 0x109a3acc19f0eb1 0x179c55344278952)))) (q (q (q (w 0x11562a984549757 0x2d925abc62f16ad 0x15444f84b658bc6 0x2a3e2d78a8e9827) (w 0x1dea229c32d08a5 0x5bc527477b8c6a 0x305610f874c949f 0xb7a5b6c5b316d9)) (q (w 0x18d454042df8c6a 0x2ee63e18bb89503 0x221426f8a1706a5 0x13cc5d7874c86a7) (w 0xf4c36c4a178ad2 0xf4c3884c179042 0x76c1054c198d62 0x306e27a8af283b7))) (q (q (w 0x307e2788c1d866a 0x308627984f50ac9 0x308e410834110d9 0x14cc0ebc05d03ad) (w 0x75c5594c258a6a 0x26dc30741d79246 0x26de28c85da9247 0x842613c3f708f9)) (q (w 0x30a60068013002e 0x5c3414c2b833e 0x1a7a616c00d0026 0x30be0068013002e) (w 0x2f1c2884c3190c2 0x20bc2c68832978f 0x30d62b085329867 0x87c61bcc21175d))))))) (q (q (q (q (q (q (w 0x30ee05d81249873 0x1d6261ec2eb1771 0xbc43a64c3f92be 0x2ec1584c419752) (w 0x310e2a28bbc8177 0x3102622c0ed04d5 0xbc45d44c419872 0x312611a8bc2988f)) (q (w 0x218442e858d10c9 0x236c2c68ba69897 0x3400980170d3e 0x2c0924c4d9896) (w 0x4c00b8198989f 0x64a628c4f1001a 0x135c2be4c53802e 0x198e327866298ab))) (q (q (w 0x9aa62bc7590569 0x316611a8acd005e 0xbc62dc75904d5 0x317e22486a498bb) (w 0x318626d83510a1d 0x1782631c5190bc1 0x319e19c8c658a3e 0x9a2634c2350b4d)) (q (w 0x31b60d58c6b8eb2 0x180a637c6ad0e75 0x130253ec47914fa 0x179c3014c71888a) (w 0x31d651585e098e7 0x31de2ed8b230bc1 0x1b8263cc51915a9 0x3437a8013002e)))) (q (q (q (w 0x110446e46e18dea 0xe640f281c106ca 0xbf417f88890986 0x70631a80990136) (w 0x5c009800d0d41 0x340ca436590b2 0x2f0a63dc19f002e 0x31fe1468c7d98a2)) (q (w 0x4ea640c4b91021 0x205c00b8013001a 0x320e17582a48277 0x3216307855f0bb5) (w 0x321e2ab855310cd 0x13fa644c1150e29 0x303a27fc5b309ae 0x32141844c8b85d6))) (q (q (w 0x323626b8454990b 0x1a0a647c2690ea1 0x16dc1168c79171e 0x64c6288c8f049e) (w 0xabc3aa85eb033e 0x2e9c0ca899906ca 0x67c00b8013001a 0x13dc2cc8c510eb2)) (q (w 0x2e3e48f8c850b16 0x8b42f782eb1709 0x2d365a6874c990b 0xadc4cc8365190a) (w 0x2e9c0ca82d11772 0x64c62887591242 0x2df400b8013001a 0x323c5c7819f0b7e))))) (q (q (q (q (w 0x1d6400b800d0326 0x67c2df8b7d0026 0x321603a895a971f 0x14ba647c5990bb5) (w 0x14be2f981cb0aa6 0x3246409837f1069 0x1e52649c5f30549 0x25b264ac2eb05da)) (q (w 0x47c644496d8bde 0x1764267860c9913 0x13dc2cf80fa899f 0x1e12267c56b099e) (w 0x133c27985d30a3e 0x133e5c78301033e 0x158a3c2c5d30c1d 0x133c3c286130992))) (q (q (w 0xc1c26944cf971e 0x167c30480fb1136 0x13d42a589bb0bb2 0x1e165c784cf033e) (w 0x289c46f830309a5 0x1e142e9851f0aba 0x13d42a5819f1376 0x285a181cb8f099e)) (q (w 0x14f41688bb908aa 0x1a0c26b855d0abe 0x5c006868d0a32 0x13d43ac89210026) (w 0x133e2a2836518a2 0x1d323c2c37f13cd 0xabc5dc8baf08aa 0x146434184d7099e)))) (q (q (q (w 0x67c0ca853d0abe 0x34346854506ca 0x1d644908013002e 0x2d32267cc5109ea) (w 0x4c00681950326 0x226e27a8017033e 0x1a0c6468b031771 0x133c44d81eb15aa)) (q (w 0xd94490868d032a 0x4c3ac8017001a 0x14f42a28c51033e 0x133e5c7828d09ea) (w 0xbb42dd81a71339 0x2e9c5818bb91137 0x65c0ca86831242 0x3144146875104e2))) (q (q (w 0x2e9a4cecb8f033e 0x285e11d89211136 0xa343a882710532 0x183a513cb8f18a2) (w 0x289c3e18b0385a2 0x267400684f710aa 0x285c5dc499d899e 0x4c27b88551606)) (q (w 0x1d442678271133a 0x26765c78c51051a 0xcdc19a82d51799 0x267400b84f70606) (w 0x226c42e4303899e 0x2c0c5dc830317c2 0x267400b84f710aa 0xa343a884cf04e2)))))) (q (q (q (q (q (w 0xa340f58c79171e 0x1d32181cb8f18a2 0xc0e18184cf9872 0x1f1a3aacc030ea9) (w 0x21a24cec5ef0bd6 0x3643764a178b76 0x16dc12d40d981ce 0x18c43144a27845a)) (q (w 0x1b943188a0a9607 0x121c3b34a0b8f7e 0x5c006868f0ed6 0x343b54b4d8026) (w 0x6a3b5c013002e 0x5c006868f02d2 0x47c38041698026 0x45c3844bcd8232))) (q (q (w 0x1b8c06d879e991b 0x267c3ce40d981b2 0x564365499f8f56 0xbac101415582aa) (w 0x3266009801a992f 0x30b23b5c8470ed5 0x5c5d34c2d90aa 0x327603a8c969937)) (q (w 0x327e3d781a710d5 0x3272650c2eb1605 0x1d1c651c5530396 0x15a2652c86f0daa) (w 0x39c12e4ca787c6 0x32ae17582a29953 0xbea656c213118d 0x9b2657c27702ae)))) (q (q (q (w 0x1fc4ad4c5d98ba 0x2eac38b4cb18ab2 0x972659c83513ca 0x32d631482a503f2) (w 0x50c0a080690959 0x32de2ab862880d3 0x271a65cc21912ad 0xb945d449c787ee)) (q (w 0x16841ee88ba9977 0x13042c58ad88b43 0x13cc2ec4cbd8c06 0x154c40d4cbf89ee) (w 0xcac5204cc18ab2 0x161a661c321063e 0x15145694cc5846a 0x331e2fa847a95a7))) (q (q (w 0x19c2664c5f51905 0x5c45184ccb891e 0x29c61628a70999b 0x333e13e82b905f5) (w 0x3346249848f0ce5 0x2822669c411160d 0x124c6654a09889a 0x335622586709997)) (q (w 0x2a5a66bc5e71045 0x171c2604cd987ae 0xbac51b4cdb85f6 0x337615f85e9146f) (w 0x177266fc2131461 0xbac17d4ce188d2 0x1a6e326869a99c7 0x14da672c2eb0c51))))) (q (q (q (q (w 0x22321c3c547070e 0x17a45ad488d87e2 0x33a612a82a299cf 0x1012675c11f1955) (w 0x26d2202c589116a 0xd8458348b586c2 0x1304114838f0812 0x11c23c86030986)) (q (w 0x18b42f482eb0546 0xadc48f4229890a 0x247e0be830a86c3 0xfac5708a730671) (w 0x302a676c9e307ce 0x25fa605c5e905d6 0xdc42b4497f8b16 0x18cc314437186ea))) (q (q (w 0x2b6656c84c099df 0x165a678c2eb1115 0x162c4d0440d881a 0x25b6175896c8b2f) (w 0xbea679c5990c21 0x16ec65b4ce999d2 0x137c63c4cf585d6 0x33e61bf852e99ef)) (q (w 0x145a67dc4850c09 0xd7e280850306be 0x159c4b183a70671 0x145e26f8bc28a07) (w 0x137c0eb855f15a9 0x8b417582a083af 0x329e1118ca699fb 0x140267fcc510a75)))) (q (q (q (w 0x6441af4d018322 0xe2681c6930d32 0x71c0e481a50346 0x12fe22684be8073) (w 0x3392606c2eb1819 0x152c19c4d058aae 0x34262cf83dc9a0f 0x203c2a28a511636)) (q (w 0x1fbc4148559125e 0x10342be4b1b9056 0x103635384d90af2 0x9cc31d86410ca6) (w 0x137c22d4d0b84ea 0x341631a8d049a1b 0x12a428a851b0b41 0x203c2a286130c1e))) (q (q (w 0x20a42a98559105a 0x2c6c41645a18fde 0x1ec31e4b1b8aa6 0x31411d463d80fa) (w 0x1036349840c818b 0x1ce2687c5450acd 0x106c2814d1181b2 0x121408f8a7c8a07)) (q (w 0x18d455d4d138bd2 0x47c3b78d129a2b 0x2fe23b7c5e905d6 0x18d450c4bf987ce) (w 0xf3c1e58cd29a2f 0x130c2608a6d0c06 0x300c5b44cd38c6a 0x2da60d68b6f04d2))))))))) (q (q (q (q (q (q (q (q (w 0x2fba55bcab705fd 0x16ac4174bef9806 0x346e07488ca9a33 0x323c67983730a29) (w 0x26145f84373921e 0x347e1f589ae9a3b 0x20ba690c2b7118d 0xfac2b449df93be)) (q (w 0xe6c3094d238a36 0x183c56085a28737 0x2ab668f8aac8b47 0xa3c28e846b0bc1) (w 0x147621f890e88d7 0x2c6a541ca830a6d 0x2a4c4174b1b8aae 0x349603c8b3c9a3f))) (q (q (w 0xbea1d2c3a50ac9 0x1ec45f4856584f2 0x154440e4be98fce 0x179c41e4d2790de) (w 0x178c41f4d298bca 0x16bc2da88749a57 0x34be2ac8a1a9a5b 0x1cec698c2791951)) (q (w 0x34ce32a87d70f42 0x1f9c3d88d310e95 0x34ce32a8d33090a 0x21e469ac4851081) (w 0x68445284c11a66 0xa40864d33841e 0x34ce0a58d329a6f 0x30be2228c01185d)))) (q (q (q (w 0x261a69cc8d71a66 0x34ee13c890d044e 0x12143eb87a10e76 0x34f632a88d70982) (w 0x1f9c3d88d3b0e95 0x34ee32a88d71a7a 0x21e469acd350981 0x236c50688d89a7b)) (q (w 0x48c09084bb011a 0xa642148d3d1a76 0x51a69dc8a511ae 0x14f430282b70756) (w 0x179c34f80cf0ace 0x22c1df808d090a 0x6721d5c4bb1082 0xbf413982750436))) (q (q (w 0x8740e043bf85f6 0xefc16482c50c82 0x34fe2618cd11996 0x2341d581210d3d) (w 0x34fc1e9881f0116 0x1df43f288790e92 0x110c47b880710be 0x34e40378d3b088a)) (q (w 0x195446b814b0852 0x1ab43d043ab830e 0x350610c89969a77 0x35046a1ca0d0fad) (w 0x195446b8d3b1a8b 0x86413c89569a8f 0x1f9c3d8874b1a93 0x235c69e88d71a8e))))) (q (q (q (q (w 0x9cc13a8b8a9a8f 0x34fc4ab88c707aa 0x1d2410c80751717 0x217c3be87e510f2) (w 0x110c22088f7100e 0xeac3a68d47088a 0x195446b814b0852 0x19544cb8b508757)) (q (w 0x1ec26a5c2131a76 0x19543f38d4d932e 0x34f41098d4b1a9f 0x18fc08d84789a97) (w 0x130c1ea867313d2 0x1cc42084850bce 0x21e43a48b8b00e2 0x201c42f877d0fca))) (q (q (w 0x1114221844111ee 0x19541d582131a96 0xeae46b814b0852 0x121441c8c6d0ecd) (w 0x22e4b0808b0982 0x144c2e485fd118d 0x130426283c90ad2 0x16bc045874d0432)) (q (w 0x2d4421484bb18de 0x6ac5f7408b9a6a 0x48c62b463f801e 0x18fc3ab8b5183a2) (w 0x2fbe3c48cbb0fba 0x18a4636c4fb0af9 0x17b457e80ad0042 0x19ac32d83f70d4a)))) (q (q (q (w 0x173c24089010b2a 0xe4c2b485131086 0x13141e483d307ae 0x218c47488790982) (w 0x10a45f7808b1016 0x22e4b088d70532 0x9a446c820918ad 0x121441c87591782)) (q (w 0x2b1a056c2990982 0x2b1e690820983a2 0x2b446d87e70e96 0x8941098961112a) (w 0x1a7a045c8d70116 0xe12056c63f16a2 0x11dc23c85530096 0x2c2c2da83f70c52))) (q (q (w 0xf241ea85670a7a 0xebc24285e70986 0x110c21484bb1082 0x111442f88070882) (w 0x3004056874d0097 0x1a7a056ccbb088a 0x84c4b08895158e 0x2b431fc7e5044a)) (q (w 0x1f9443c8749015b 0xeac4b0808b088a 0xeae46b814b030e 0x173417d85fd0981) (w 0x2b1e4b284c08bfb 0x2fac57ec2790bf9 0x1b6446b814b0d76 0x2d4622285af0d7e)))))) (q (q (q (q (q (w 0x52c5e0c6ad0d91 0x1b6436b844517d7 0x29b40ce43ab8756 0xf5410d821d0ce2) (w 0x179c2428d3f1716 0x217c40388411717 0x2d4436b4bef8efa 0x52c13885fc96a3)) (q (w 0x315e440874c9803 0x2f42600c8d71801 0x67c00b800d0026 0x26245d74bd18eb2) (w 0x300462b886504e2 0x235c0a585af088a 0x350a4c4cc3104e2 0x26243f387e5088a))) (q (q (w 0xeac5da88d70296 0x1b5c2228bc08757 0xeae0a583ab0db2 0x26262228afd1659) (w 0x111413c8b2f0e0d 0x195445288d70bfa 0xb741584afd888a 0x13141e489ea965b)) (q (w 0x30063d8827913d7 0x229446b844515fa 0x22425d4afd8caa 0x21c42f28a8a98af) (w 0xf2462b820d03a6 0x125c0a584290986 0xb2c43c81730e46 0x5cc57e872310f2)))) (q (q (q (w 0x18e40a588d70756 0x2bf439188790596 0x235c1d5865502e6 0x111450746398296) (w 0x283e3f387e50e16 0x195422289891801 0x181c2f185929313 0x19c435383950c0a)) (q (w 0x9d41398b470c82 0x130c1428afd842a 0x2cbc221844105fa 0x1c8c3d784970596) (w 0x201c42f877d10f2 0x283c31c874d1312 0x235c0a588a50caa 0x297a31cc3ab02e6))) (q (q (w 0x2cea597c44512ca 0x1a7c16581d10102 0x225459788790e46 0x20665d896111ae) (w 0x2b1a4bcc1a112f1 0xaca563c44511ae 0x29ba597c1d505ba 0x64c37488710aa6)) (q (w 0x20243a68acd18b2 0x154c5314b3b90f2 0x155c5314c0190e2 0x3ac13681b110d6) (w 0x1a7c5978c0094c7 0x235c59d887514c6 0x32ec040874d12c2 0x52c0b98ac710f2))))) (q (q (q (q (w 0x298e11a8b2c8103 0x2060b980811a5a 0x8d442085e714f9 0x2a144204b3b8226) (w 0x20459d8a8590ea 0x1c8c3a484970596 0x235c0a58ac710f2 0x52c31c8a0f02e6)) (q (w 0x2061d5817311ae 0x2ed413888d70bf9 0x235c50784450b5e 0x17f44f587e68bfb) (w 0x9c446b85af088a 0xa1439145fd976a 0x2ed42fe87e510f2 0x5cc04085fd84e2))) (q (q (w 0x2063b5814b0756 0x1c5c48c88fb0509 0x18021d5c8510fb2 0xd6c58386399512) (w 0x2e5421983c9062e 0x123c2498213098a 0xc5c21a491981ce 0x14643b849eb8626)) (q (w 0x2a5c665854f033a 0x180427681e313d6 0x110c2ee85e10b16 0x39c1398919087e) (w 0x124c24784850f42 0x2d6c17e81bf197a 0x62c12f47718b7e 0x13f41a24919831e)))) (q (q (q (w 0x240412f866b0046 0xd6c31c84ef0ae6 0x2e5421983c90762 0x84c2478493098a) (w 0x15e2011c0e713d6 0x2a5c3208525031e 0x180427681e319a2 0x10fc22185dd0b16)) (q (w 0x39c13989eb0046 0x121417e87a1037e 0x32f45ad8493091e 0x1d32011cabb0ee2) (w 0x83c3a643b183a6 0x84c03781a103e6 0x275c10c8b3c83e7 0x1aec3d581d30e9a))) (q (q (w 0x1d436444fd838a 0x74c10c874c8c03 0x1b4a31cc8570d9a 0xefc5a383b18762) (w 0x240434283fd000a 0x124c247835b1996 0x13045ca8433098a 0xbec13980e713d6)) (q (w 0x2a5a002c2fd0c72 0x181c26181e3072a 0x85410d83b083c7 0x86c48c86408437) (w 0x17742c581e319a2 0x1421f84430882 0xbec0df82730c72 0x13f407389eb05fa))))))) (q (q (q (q (q (q (w 0x18842f285e70bc6 0xad415882b70046 0x86446340059976 0x5cc61f80048047) (w 0x1646b80810296 0x320f1c43f1a75 0xf54339421b92be 0x130c1d8c4430882)) (q (w 0x179c10d88d8877f 0xf5c668421b8532 0x23621fec4c1098a 0x257c14c848f801a) (w 0x2e9c62884048927 0x124c242847907ee 0x124e09081130852 0x84c0fa820b0e99))) (q (q (w 0xe542ff44fd8342 0x110466886730986 0x11042c986078886 0x20dc32086a707fa) (w 0x13b446e46398d92 0x110c2208b070bfe 0x11c26084c3071e 0xbf41648639090a)) (q (w 0x62c0dd827309fa 0x8f412f825b0ada 0x18a42498227055a 0x48465d85bf0436) (w 0x86e073811313d6 0x87613a821d05fd 0x874320860707f9 0x124e36488370eca)))) (q (q (q (w 0x13b427ec527152d 0x17fc1c784430882 0x121402384c10986 0x162c31ccab90926) (w 0x5cc0a5821a8ee3 0x17fc1f984fc8437 0xf541eb804708f2 0x179c24284c30c52)) (q (w 0x24641648cbc9233 0x162c48cc5e7090a 0x1aec3d081e30bba 0x44c10d87a50f32) (w 0x5cc46b814b000a 0x1d32002c0811976 0x145d441e38aa6 0x1d9c41c800c800b))) (q (q (w 0xfdc58386388437 0xf5423c89eb14da 0x110422180e70986 0x13cc5d74a0f890a) (w 0x18e43a6858b0bb2 0xbfc162821303ea 0x39c65489eb05f6 0x18e608986290ea2)) (q (w 0x48431c85e70435 0x1aa10dc14b0246 0x51c0298759066a 0x86c4c389850566) (w 0x40c5d48cbb0296 0x235c0028271020a 0x11e2002c1730102 0x1d42029c4c10856))))) (q (q (q (q (w 0xb32002c0050b7a 0x19dc1a241038cc6 0x130423989d88437 0x1600287828c73) (w 0x1d340d88cb71075 0x3ac44a85e304da 0x258465d8767107e 0x2c1c48c4663846a)) (q (w 0xfdc22183d510b6 0x1304261831507e6 0x32f4162804708f2 0x19de2f384850b7e) (w 0x44c1478cbb0cc6 0x29dc3464663846a 0x261e2dc85b510d2 0xa3c4b082350cc6))) (q (q (w 0x10fc69b826c8cc7 0x198c00d8beb01d6 0xa3c4b088d70296 0x104c4c389188cc7) (w 0xc4427281990b16 0x2fc2ee801b11b2 0x9ac134810101d6 0x44c09181350cc6)) (q (w 0x5cc46b814b0532 0x2fe14789611976 0x31ca09ac28f187d 0x4c48a44e5890a) (w 0x4d415a826b01d6 0xa3c4b0895f017e 0x21b2002c0050102 0x1d340d885ed196e)))) (q (q (q (w 0x22541368877130e 0x236c42180eb18b2 0x2fe14789610246 0x2da002c0050f05) (w 0x4d62ee810d0b36 0x2d1a331c4df0741 0x22564ea82fd04e6 0x23662de85b50f59)) (q (w 0xeb248ac0c10249 0x10404f8339137a 0x177409a858b0b36 0x52c515801512be) (w 0x20ec4e7874c813f 0x20f40738b37036e 0x27c2f285e70f42 0x32f204fc009044e))) (q (q (w 0x16f438381358596 0x27c11e41b78c3e 0x14407a8965036e 0x2454004805500b6) (w 0x52c21482ad0182 0x32ec002818711ae 0x179c695409f8102 0x6de16e82ae8183)) (q (w 0x1c52156c95f002d 0xeb639082dd9252 0x6dc02c82ad0249 0x27e0028081013e) (w 0xab6328867f07b1 0x249c2f0467f871e 0x27e04f8782922b 0x1a6a48cc2850e0d)))))) (q (q (q (q (q (w 0x18a458581b90a4e 0x16f465489eb0e06 0x110c2f38047071e 0x1c6438a82c9058a) (w 0xa1417f82fb0982 0x259448c80e70986 0x178c14282dc8a4f 0x44c2df89650a4e)) (q (w 0x52c04f82710f06 0x32ec002808111ae 0x22444c8b54813f 0x155c2a7874d0e8a) (w 0x32ec3148a810e86 0x12ec39d85e70596 0x235c14c8bed0852 0x1cb42de874b0e02))) (q (q (w 0x2040a58187013e 0x1904303409f800a 0x32f42ff82c909da 0x130421f85dd0b16) (w 0x149e61f8b2c85bb 0x181e0408005013e 0x226638384970269 0x89c4dec5bd1219)) (q (w 0x9c45968919139f 0x140a582e50c0e 0x2a043a1409f813e 0x27c5d446078aae) (w 0x26cc24b8714813f 0x26ce4ba86ba9233 0x177204fc09f0f05 0x225c1d649d59626)))) (q (q (q (w 0x16465e82b70596 0x25840898965024a 0xeb646b814b051e 0xfdc356843f13a9) (w 0x89c11a87210b6a 0xadc16582b10e2a 0x52c4b28cbd051e 0xeb61d6828f11ae)) (q (w 0x20fc02c8235036d 0x179c1478961024a 0x20fa4eac3ad0bc6 0x179c2f189d514c6) (w 0x24a442143ad875a 0x24a611a88770226 0xabc075805911b5 0x24a24eac96104d6))) (q (q (w 0xaac0db492992ca 0x6de1d6828f13aa 0x21dc155c5ed1085 0x6dc11a892913ab) (w 0x294c42141b7875a 0x1d2c4b287251253 0xeb40db8a6310ee 0xaac0408005013e)) (q (w 0xeb40db8a6310ee 0x160408005013e 0x13f2040c9530c51 0x27e5858a7d03ce) (w 0x163b58005177d 0x9c4424897b136d 0x25943148a4b0aae 0x21320dbc5bd10a2))))) (q (q (q (q (w 0x29f45d582ab87ee 0x20d433081b7044e 0x6de38b885112ca 0x2eaa1d6c291187d) (w 0x254e26084fd8856 0x25ee4398cf710d9 0x276628c8a2b15cd 0x2102525c62d0f05)) (q (w 0x30bc2604a5398e2 0x1302531c9651262 0x27245314a6d91ee 0x89c2148a6d01ce) (w 0x27264b288a51262 0x2722531cc7110f1 0x29de1d681750296 0x2a2626084450dad))) (q (q (w 0x1d2c3a4891918e1 0xeb44988a771233 0x20ea53bc1750296 0x2766314855713b2) (w 0x2c00c808f06ad 0x49428c851f06f2 0xabc0898059008e 0xa4465e82b70562)) (q (w 0x10fc57384c30792 0x10fc57389270982 0x276431484c10aae 0x254c3d8408f8e9a) (w 0x23c2de8b9f0e0e 0x23e21489650976 0x52c14883611979 0x29dc04789650f06)))) (q (q (q (w 0x23e0a5817502fe 0x21dc1abcc510b11 0x45c23c83f107ee 0x18b439289651086) (w 0x2ea453b8175011e 0xfdc4928874811f 0x21e43918bab07e2 0x155c222887110d6)) (q (w 0x294c31484c10aa6 0x1d34452893112ca 0xfdc04f887486c3 0x45c5d583d5008e) (w 0x110442f87230dae 0x130c26084450886 0x294c04fc62913d6 0x10a4536814b01ce))) (q (q (w 0x259445289310296 0x24c40a5896514c6 0x29dc04789311232 0x23e0bf81750296) (w 0x270a48ccb7d0eb1 0x1a44289883b0322 0x11043388ae71602 0x13041ea83d7087e)) (q (w 0x1b2441e874d0986 0x249641f87f1106e 0x74c1578305175d 0x178c41e87a1124a) (w 0x5fc0a585e50bce 0x2df430f86210c2e 0x25943c182910b7e 0xeb60ba808f075a)))))))) (q (q (q (q (q (q (q (w 0x298c492c5e714a5 0xeb430b814b12ca 0x23e5d98175011e 0x64a1d6c28b187d) (w 0x9a40758013033e 0xa2c4af896104d6 0xeb604783ad12a7 0x8d44e1c0c113a9)) (q (w 0xeb61d6800493ab 0x13042228a850e45 0x276611a893112ca 0x29de2ac85571031) (w 0x205c51a855510a9 0x13c419884f30ff6 0x25944e189288ff7 0x8d44ec88770e4a))) (q (q (w 0x210427e809e9253 0x35c26084450e46 0x24c44b2892504d6 0x27e4b28a631252) (w 0x5d40a583ad1262 0x14047828b02fe 0x1dac0028c411752 0x23e13c8c30800b)) (q (w 0x30fc4528227121a 0xeb463887e4875b 0x235c002847f0296 0x2344f943ad987e) (w 0x1d340e88d331162 0xeb447b8d4b1a8e 0x235c0a584291986 0x61c09f81390566)))) (q (q (q (w 0x19a2046cc3f000a 0x283c261811b07aa 0x217c3be88410c52 0x11142218441100e) (w 0x1cc0388d391a96 0x11fc452865500de 0x1be0a588d7000a 0x34f4221844117dd)) (q (w 0x52c037890d04f2 0x1be452865511ae 0x1114038c6a50fad 0xefa039c7e50fc6) (w 0x217c3be8d3d14e2 0x243413c8275100e 0x1cc037874d0046 0x1423f814b01ce))) (q (q (w 0x23453688a511ae 0x235c23f814b0852 0x1be61f8005044e 0x236073827904b5) (w 0x22943f387b110f2 0xeb6222884083a3 0x30fc0e8892500dd 0x11fc46b82270caa)) (q (w 0x30fc5a8814b000a 0x1bc0b984b080df 0xac2037cba9000a 0x2d6a0e8c13f0272) (w 0x74425843bf8aa2 0x1be002806f09fb 0x1bc13889cf0ea1 0x1be5d4800509fa))))) (q (q (q (q (w 0x2b62334c42118d1 0x235c23f814b051e 0x1be002806f0cd2 0x1b5a334c4450115) (w 0x21e2056c445015a 0x30c2334c6d90cd2 0x235c23f814b18e2 0x1427e806f000a)) (q (w 0x1bc0ba84b080df 0x1ea2002c76b000a 0x2042037c5bd0b72 0x1304262848507a6) (w 0x3c0d9895489fb 0x24a621484ba924b 0x273e4c58b310dc5 0x9ee4c5827b0dcd))) (q (q (w 0x10a406c80dd0db9 0x262e660862881bb 0x107463449d98e9a 0x27ce28c89b70bc2) (w 0x8f2542c3d30d91 0xb4c090813919e6 0x2b6641c87589573 0x7640a3854900d5)) (q (w 0x184c11e8011019e 0x32fc3ac406b99e6 0x15262cc8a38828f 0x762589c5990e51) (w 0x2dec5f04b318a8a 0x41461f4b3b99e6 0x2cc43094b51828e 0xb4c0e882af1226)))) (q (q (q (w 0x2dee628892096ab 0x2ed600b80130249 0x2fae2f685f110dd 0xad25f6ccbf1769) (w 0x32fc5f68bef94b6 0x2fb2600c43f17db 0x2fb60028b5116aa 0x257c617cbb517dd)) (q (w 0x2d445aa8bed020a 0x2b243464b51800a 0xaca5f6c5ed17d6 0x261c0918c3f94b6) (w 0x261e147896112be 0x81262bca9b1079 0x2692634c88104ae 0x15fc56a4c738aae))) (q (q (w 0x24bc4db85e11646 0x12e43b14cb79056 0x24325a8cb511987 0x1e843eb8cd184f2) (w 0x34ae452873b1082 0x29e2668ccd110d5 0x9e42a28ab3077a 0x1452699c6d70da6)) (q (w 0x15141e48613135e 0x217c3be88710382 0x9e44d18273100e 0x34cc10c807512ae) (w 0x33462ab855319a2 0x1b5c36a84450d49 0xfdc4d5857a9a67 0x9e443888750a8a)))))) (q (q (q (q (q (w 0x3344699821912ae 0x241407386290aa6 0x52c3a889ab85a6 0x89c49b87890e9a) (w 0x7741014d33914a 0x243413a82730206 0x1b5c10c80750046 0x1884046885f0efa)) (q (w 0x52c69987511a6b 0x24dc3c4874d0532 0x4b445282270bee 0xf541eb821a9a67) (w 0x13140d281a707e6 0x39c12f84310866 0x1f9435f8797088a 0x52c69987db0f9e))) (q (q (w 0x24dc3c4874d075e 0x130210dc8a5044e 0x1aca3e7c5cd1352 0x1cb43edc7491a82) (w 0x5cc10d87311353 0x89c69580050296 0x1e243a68b51126e 0xde455988748437)) (q (w 0x45c23c847b07ee 0x1c8c4358545090e 0x243413c8d3390e2 0x34de31485570aa6) (w 0xf041a78a1f166d 0x68464f84df0a22 0x21d4404887104be 0x34dc2f685f1011a)))) (q (q (q (w 0x236452822701ce 0xa0413e82c70339 0x23dc5724a1f85fa 0x24dc25c808d1a73) (w 0x34ee2228a06811b 0x23469ec7e50e16 0x34ec380408d926e 0x34ac10d808d0e92)) (q (w 0x24dc3c4874d0296 0x236113800516a2 0x86e2a985451079 0x20fc10d854518ad) (w 0x21c262bcd2d0e9a 0x34fe2a98d2b8a8a 0x350e43a85ed0c52 0x826a3c5450da5))) (q (q (w 0x1a5c3358651062e 0x17240e184eb0d2a 0x12041eb86110b16 0x1304444847f0906) (w 0x11142ab85531a8e 0x70e0068bec8043 0x315c6a180210c52 0x2ef44828d2d0e9a)) (q (w 0x15143f0469585a6 0x269c2bd4d438aa6 0xfdc2f684c108fe 0x1f943f1857b888a) (w 0x1d124d3cd2d0fae 0x1d1a6a5c5530a8a 0x1a543a4873b0af6 0x52c0b982d3134e))))) (q (q (q (q (w 0x14da2bdcd2d0f12 0x281c38f43898712 0x269e22285450d2b 0x314429a4d519a56) (w 0xaa461884450d2a 0x8d42a98d51177a 0x354e55088748553 0x1c826aacaa110dd)) (q (w 0x354c2228aa1140e 0x2b6415482351a5a 0x1e24002874d0296 0x23411a82330af6) (w 0x2d4449b8005044e 0x244c598408d875e 0xf8c53c42a9855e 0x86c598c2790af7))) (q (q (w 0x1e2442087a10fae 0x34ce69987489aa7 0x2dc24d3c553134d 0x2acc20283c10016) (w 0x2b921e0c4b909be 0x11144d38a7904f2 0x18842ab85531a66 0x1ca4d3c74d07c6)) (q (w 0x1f7c3f080e70782 0x269c39887971a86 0x1d342ab85531aa6 0xcec58440738f12) (w 0x69c41d84330b9e 0x111413c8ca90342 0x21043d087d701ce 0x1c7a53cc8a50e76)))) (q (q (q (w 0x281c31485f10a8a 0x2b92584c445114a 0x2b962228b091662 0x29e469e8b099862) (w 0x52c5aa818700e6 0x2d4449b87890e9a 0x2f42598c08d000a 0x4c3b340ff81fe)) (q (w 0x3fc41c896114ae 0x7541c440ff9072 0x258452b876683ab 0x2cc404680fe8713) (w 0x860108d4a81ff 0x18a4029c61f00a5 0x1d342a98d5096e3 0x281c3ad871e9a7b))) (q (q (w 0x15146a1c4450b5e 0x154c34a4d3d9a7a 0x3a434746958e9a 0x354638d8bd101d6) (w 0x35426abc95910b9 0x1a546acc1d5140e 0x1a546ac8d428d2b 0x52c6188d3d088a)) (q (w 0x23459880ff16aa 0x145a889370f12 0x18a42f8884a800b 0x84c5ba81f51a1e) (w 0x1e8c47d8ca905fe 0x2363ec89370296 0x1daa07fc5450f1d 0x149454b4005800a))))))) (q (q (q (q (q (q (w 0x17fc2bc86290592 0x20bc61985ab05fa 0x209c3f68227046a 0x137c4fc45259066) (w 0x2a5a34ac58b1866 0x1a5430185ff0592 0x155c2a9882b105a 0x2cc641988270fda)) (q (w 0x336c15b8b2b055d 0x11341ea85251662 0x1d426084c30896 0x20cc24285e70432) (w 0x1a5634a86028a4b 0x2b42595c2cb19b5 0x2b462a9882d07c6 0x1625c80050ec5))) (q (q (w 0x2db2035c06b0561 0x326a598c1a70682 0x296c29a4b5190ba 0x1425d4b5598a2) (w 0x2dd627a875896db 0x206a64dc5451981 0x28aa6acc8110be2 0x8646924d5b88fe)) (q (w 0x207c6a086c49a4b 0x280a6afc79d1abb 0xf244444a038a26 0x64c1344d618ace) (w 0x359600680131ac7 0xa3c4af80eb18b9 0x359e2da8aa098bb 0x239a6b4c905187d)))) (q (q (q (w 0xcd419b8d6b895e 0x35be2ac813a9adb 0x1d126b8c2fb177d 0x12144ba4d7394ce) (w 0x1b6424286c89aeb 0x4d62f381349aef 0x1afa6bcc425016d 0x14f43c84d7b92ea)) (q (w 0xf241e985670d92 0x1d645f747918986 0x35fe49686289afb 0xad26c0c2b70045) (w 0x1d6452d82af026e 0x1425d8461197e 0xd5421e4137830e 0x2ed43ac8b2c9b07))) (q (q (w 0x5cc25d8461197e 0x1f4a596c005026e 0x2d1a6aec79d1aba 0x265c22582c50ce2) (w 0x1b2413c86ad1576 0x1b0435a86cd0dae 0x36161e983cf0796 0x130a6c3c5b112d1)) (q (w 0x1b626c2c9b31b0a 0x361443c87b11a82 0x246c4b449a99352 0x1e826c2c7e70fae) (w 0x362624288411a82 0x8646c48d4d10f1 0x15646c289a91aee 0x16c469749a99aba))))) (q (q (q (q (w 0x213c40987a3106a 0x235c0a589a910a2 0x34be13c82849353 0x1e743e9881f0e22) (w 0x34bc38a4d4d9042 0x16dc6694d2f9082 0x201c39182cb0c52 0x34bc6c385e70ab2)) (q (w 0x179c5954d2f8ab2 0x1e8438387af1b0b 0xf2c59c4d2f9a5e 0x130410a82170586) (w 0xbfc5f48a090986 0x21e43d8872504f2 0x34bc40588630f02 0x1cec6c287009673))) (q (q (w 0x286a5f4c74b0e92 0x2ce43f387d71236 0x235c4b28d4d0ab2 0x26a40b983ab0fcf) (w 0x1d34002814b165a 0x89445e43ab910e 0x26a62ab8c9b1032 0x16dc40c85491039)) (q (w 0x2f82596c62918e6 0x17b46ac881d0a8a 0x1b1410c89a9165a 0x14e4640879d0fa6) (w 0x26a616988870e9a 0x16dc36885490da9 0x351c5f04b2d8b76 0x17b42f88b398daa)))) (q (q (q (w 0x25d43648b2d0c52 0x221c4d9874d0ab2 0x17b42388afe9a5f 0x13a442d88370b6e) (w 0x1a2434383250cde 0xe44207835d08a2 0xed41db84c5062a 0xaca192c55907a6)) (q (w 0xaa2035c2d300d6 0x11fc309806b1572 0x61c16989a91a5e 0x140a58b6d08c2) (w 0x25fc307406b8756 0xf243698d471176 0x16c431484c30be2 0x25d436b86c904f2))) (q (q (w 0x35ec2ac82d31366 0x1d346ae88870e9a 0x20dc24d42a9910e 0xdfc4cb8d2a88a3) (w 0xe44207835d08a2 0xed41db84c5062a 0x15642fb83d30432 0x16c43ad8d4686bb)) (q (w 0x15641ae86d70d92 0x267a1aec47f0c26 0xf4c1c8c5590a8a 0x184c1ae86bb0f42) (w 0xf4c23a435d88fe 0xd743eb86bf1236 0xb4c6ae82a90ab2 0x52c0c38539025a)))))) (q (q (q (q (q (w 0x20c2154c8870e9a 0x1ac154435d9a82 0x2efa035c3ab000a 0x1ae3b5806b0c6a) (w 0x30ba154c48713d9 0x12ec2308d6d028e 0xb0c17d43b782e6 0x12542488672881f)) (q (w 0x11d62d1861288e3 0x33042ab8c9b1032 0x15145aa44918fd6 0x12443148d59092b) (w 0x207c2d881731ada 0x207c13c89850f3a 0x24dc0a5879d0fa6 0x1c54533871e8923))) (q (q (w 0xf9c4cd449b8b62 0x151468786130c1e 0xbfc109849b0b47 0x49224dc72304f2) (w 0x19be0ec82b316ba 0x172a207c40f0c75 0x103a343c4ef09d6 0x299c3ff440f8c6e)) (q (w 0x62c10346898fe2 0x1a24207497f831a 0x19bc024868712fe 0x89c52e80df01c6) (w 0x85410b85a30eee 0x9e42d882ff0426 0x1fc2ac849b1862 0x2efc5d487510e9a)))) (q (q (q (w 0x1d4206fc887126e 0xadc5df8c310aca 0x37e443893701be 0x1ac0b983b70922) (w 0x52c443874d0756 0x101c21e406b800a 0x6d420c80e38a0e 0x9b46bc810d007a)) (q (w 0x3b446182350bba 0x5cc5b68c4508c2 0x1ac1478961026e 0xeae11a8516826f) (w 0x15dc16280b1045d 0x20742c682fd0af2 0x154c40c84d90756 0xa643128cc10aae))) (q (q (w 0xeae410881f049e 0xeac31485c505fd 0xf5448086530cb6 0x13f4261844b089a) (w 0x208410c85e7090a 0x1fa440a86c51902 0x35d442043ab903e 0x18a21dbc8790dae)) (q (w 0x8d426089c30b8a 0x101e17f8271188a 0x103e44b897907d1 0xadc2078bdf0f21) (w 0x1b2436c85e719b6 0x3b420382130432 0x101e3a685590a72 0x171462289d50c51))))) (q (q (q (q (w 0x86426282ff04e2 0x15642038d7707a6 0x1d341d583b70e9a 0x1d6c36443ab8ed6) (w 0x101e076840e876f 0x2414207c0ed17a1 0x1ac0a583ab05a6 0x2db40c38137126e)) (q (w 0x2f421d5c789000a 0x3b41d584198fba 0x20821d5c06b16da 0x207c64087111b0a) (w 0x334a248c9651026 0x18a45d586030ade 0x210439182cb0bce 0x2594403884f10f2))) (q (q (w 0x311415b8abe8937 0x210a26cc235080e 0x25a227ec7151656 0x336c16587210b56) (w 0x2a4c43b45178ab2 0x270c2ac84fd0a2e 0x1c5c16588fe8a2f 0x136428b884d10a2)) (q (w 0x259449b807f0936 0x2fa439e449b8ab2 0x24dc4b284910936 0x3b46b68bd08923) (w 0x140a584910937 0x2db409b87890e9a 0x10641d5817300d6 0x160358b6d01da)))) (q (q (q (w 0x7ec35e8cdd0db1 0x8a035c0750c02 0x1b244218137857e 0x33dc3e343ab8f7a) (w 0xfc41ab44198f8a 0x10643ac811f08f2 0x1d342a985570c42 0x25ea1abca2b197e)) (q (w 0x155c1d58357090a 0x1ab220cc74d0aa6 0x1eb443b811f141e 0x18841d587c90daa) (w 0x9c42f044918c4a 0x1f1435e85191972 0x18845158a3309b3 0xaec68545178aae))) (q (q (w 0x1ec41168cb90046 0x121443187cd0f02 0x12441fb85171aee 0xeac2df87870832) (w 0x154c2ab86250c42 0x4dc3df44198e9a 0x2dc209bc8510d96 0x1f32248c11f0bea)) (q (w 0x15be3ca85179742 0x12442428a650f61 0x4dc20c856f0bea 0x1d340a588d70756) (w 0x70220cc0050f0e 0x294465c83c904e6 0x180410d883b0432 0x20dc3b287f10d92)))))))))) (q (q (q (q (w 0x1b522bbc5570f42 0x1b4c08f8d0d1326 0x1d40fd86bd0da2 0x154c2ab862113ae) (w 0x10fc35287c883f7 0x1f1c07384d91a1a 0x28e226cc7950f8a 0x152c643880115c2)) (q (w 0x11fc47389cd1342 0x1d342a9859906ae 0x22ec1e481c086af 0x864440851904e6) (w 0x200c42d886910de 0x168e36a87ad0ef2 0x7e612f81f9054d 0x189431080e7045a))) (q (q (w 0xd5c2d187510cdf 0x15dc0fd84d9023e 0x1e1c3a685570aa6 0xa7614e820283f7) (w 0x180410c86290046 0xd5e5cf87bd0d92 0x1d42de888b0d79 0x1362343c74d13ae)) (q (w 0x18a44ad889f034e 0x1e5435e85bd0432 0x86465187aa8d13 0x236403786bb1a1a) (w 0x1a242fa86290b7a 0x7ec037c3570d0e 0x7ee3b187870e9a 0x212452883df17e1)))) (q (q (w 0x8c63980ff056e 0x86403a85f50c52 0x1b2c41a87bf0b7a 0x7ec42387f70f46) (w 0x10643c3874d0296 0x29420fdc0050ec6 0x151429b8849077a 0x256c42581c5034e)) (w 0x86403a8ca3193a 0x235431a87a30d96 0x1d3420c81fb0c36 0x7ee5d480050ec6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8265006138966349717657),(3,14647012050793696149510),(6,1867911),(9,1867915),(11,1867923),(13,657604719695413264),(14,1188999232510689289),(15,35667370358692378021806087),(16,1551062848985209872279436023723866759853615749994782253088),(17,38688024574639534145527825),(18,70427603630808318149271692),(22,7158129430352400441490),(25,69823103782471361639809159),(26,136127569817955574348880391086603411529738),(27,36573252854964684002082833),(28,2028404386284037923464322595741730),(35,563003285842771994),(37,2765597326864170795625438423537692123555168273),(41,316948619179273617091112206362),(52,5111721881337825933207185560600721),(53,623978000163605967330053709839),(55,1551071830826678183168649770109965832831451624554275012639),(56,7084067686645966045206),(57,189339731677062964556927055361103486845251150991253536),(64,510089331044961640940181127230),(69,1544941101287881746687641841960746349820519745096146747409),(70,189339731866639717348068700543596717796871013465972767),(71,136343804387383),(79,188591443028299071135387013085315495281164177337745439),(86,835850504579654531093411409553105834935447880786139897428027682062367),(87,836883134074858718549053702214),(89,65289816507427531120648328),(90,14832328853),(91,116560246309013),(93,846779546229465235),(95,343046001870938506070924153402887775117374),(96,16241369211),(98,116010960470195),(101,9150454358654328242328),(108,963870386016215063),(110,819738700904062999),(111,344406965935594234134052347268414667612192),(113,4908920073965447274378494494294162),(125,1026944424327389378),(126,20771641853316865942343990653827145757),(127,9335119977565700087904),(129,2515266397298923014271456770277404),(136,626464155521374663467902369824),(147,12483526811),(148,64080595611984007657504902),(154,41375953649123011019492040078860222493),(155,41875225587533288637111339667037618207),(157,1687630),(163,16711876787),(170,1008885483583037465),(180,1026906486611910689),(200,194621209395299),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,195),(212,10847144912192706764806),(217,100067236438150),(218,126455515504774),(219,23021427535657861327818342089340805305543359324191),(222,1121502422637977753),(224,74837745155209865471916555609560045923452444752355342),(225,599231894722660118080705749083),(231,10994736881380184383498),(232,995398333932773533),(234,1062978718568767627),(235,73450914551737146571890862),(236,128654538793098),(237,1053944579198673062),(241,11677851755),(244,1099011915513651410),(249,3288653839),(252,20273120534894627207415057392918020118),(253,338958460178084907646838773818135780917313),(260,846779546028187787),(264,7158124910807975280774),(269,1139541005302448175),(270,38688024583651132050767889),(276,170161124192840888159190289624065699479578),(277,9298280542513307254996),(279,11289668611578937106450),(280,11289920813158069854226),(284,1094478076094660755),(285,102266796662930),(286,133053122240658),(287,1089973376754573478),(297,1139516821147680944),(317,1116998270905163831),(322,4611978786491785805853),(324,2434136757675242939008448914014232),(334,304566497411913967083557609486),(340,3948040130970779901981),(341,8929232990774619725907),(342,247613398288011824690650169360),(366,186340729436289310781625621877712457781582205817208864),(367,616563959642325039907743424544),(371,105565600006207),(372,4612167953619255418909),(373,516155),(385,16980582593),(392,80273610948675),(396,194621209362531),(402,181097592267756396364251606164026649931790368830005262),(418,12027736546106405347334),(419,12027736550504451858438),(420,1121523315976560841),(422,1044962122311327951),(425,73450914556265487358607560),(426,1035941177416278150),(427,2386432936566623742396799392787416950245687327),(428,1035945575865442438),(430,41210408621926217878023791480760696849),(431,891353100413989290788501389350),(432,23021416385289583067742316379916531045688714461215),(434,1917034),(435,15839338695),(436,70126220951343373106135234),(438,139103993274569),(439,15839338672),(440,13490323593),(441,626472924476817976968210743453),(448,2028466291749516073564784185065478),(450,262473514573395310948597170186),(451,129206509478058),(452,56524071293059637644968026),(453,113263389532298),(456,42041642807860335594510265485470588942),(461,76473265800575191408640032),(462,8265082710607321956496),(464,129207784546474),(466,76171514159230816259342512),(469,5111627777340887386266193478549535),(470,1116946039942357079),(472,1010189298781429888547734175761),(475,43526052404094756285038608),(479,36876591411786077027442719),(480,601710194387062236691362627758),(494,1026937277300465858),(500,1094477526070509718),(509,12470512451469814947858),(510,8275540068722560238990303116394513),(513,133055269994707),(514,1094498968627724434),(515,40379661555553583554161697589014421518),(518,67793143105915204039397529117648126002),(519,125358755471513),(521,1094498968359362743),(522,119311374639250),(531,9335146994218279608473),(535,129207784562893),(552,307037240588872625725987373084),(553,9335142501613433372873),(554,486447590205251631),(557,9335174031210683580598),(559,8412692696941886718105),(561,75264303285685782591512770),(565,1121523314298642585),(568,123314123386407213708361757),(570,626472621987140201818548093116),(583,1026907037105864762),(584,21269879237803231923121725635115089951),(585,882813223929398145479981667202321415624113003098722893856),(586,16980467940),(589,9335061425823346294937),(600,138553499295900),(601,133605831188693),(607,4722911471757045661769),(615,1581102),(620,1551071828269005664618608998252881028235314767230094540831),(621,15705358563),(622,13282155690358707970088),(624,16242262243),(625,16242229475),(626,4722929496601251242044),(638,343030548398674300241187801654701666582560),(639,4243233079294843084879),(641,8412710712440176263344),(650,9335079443521531822237),(651,5111627772504520029536718497988663),(654,1139547611231354969),(656,9150648036531136757960),(658,1544915656087556120331427357806082496870008926578594275345),(659,76171513979064290504835226),(663,486447588594638895),(668,113259361722383),(672,1639370194860736556),(673,1639378441399312428),(676,1139547611231740120),(678,138554371817693),(685,14352066847185631297582),(690,38690090632502035968614432),(695,5111627788825682762691459521429562),(699,189339822742090639568629749982881815182836354366308383),(701,584370265803965299481148588064),(713,13724918087124272185396),(714,1427416492866919709398011996156749585058431042),(715,139103993299061),(720,42041866003512472471108061682446549039),(721,104090668720815057716078958294899143212887534910685104614576218126),(722,136355885498580),(723,138554908754132),(724,138555110105300),(739,316950433490470847659435851833),(747,75264229494205337832972438),(766,41875712459461728475924879605897027616),(768,648567827518971919),(771,41374472956459687193118948445208707102),(795,14351864145614343323654),(796,316949828105088726471392100374),(797,14315123789751604543522),(798,122406174417886809864421391),(799,22655416504729840584862961769884039317855242813471),(800,15089887040847405711394),(802,3252489),(804,3318029),(805,14499591230488700059682),(806,14647165183078376472610),(807,14794739135668052885538),(808,14499591248083033849922),(809,3187043),(810,12886392895),(813,3186995),(816,1008892084880662555),(817,1094503917571121322),(819,80273610948638),(820,188591443028305877281206279536223919655840008207261728),(821,3187015),(822,14647165200672710262850),(823,2332751953405087691800903776722970),(824,14942313105852063088706),(825,15052993570294320398402),(826,3252551),(827,186346028004149584750851050861422957291476272829120529),(828,3318097),(829,1121524411998199942),(830,262466865186225991416331452422),(831,247613398288011824140894355472),(833,1035908187906162790),(834,3187027),(838,1089951383434608754),(839,702641815480746012),(842,23021271439979015987025273929416089498865432707132),(845,269902968788123804504984715298),(847,1116972981198831736),(848,1053922586415644778),(849,544971292731129894),(850,517963990832963606),(852,16980123835),(853,4722803380417313628177),(854,563003285842886688),(859,37176719721665058776014862),(865,4353823459647710224415),(880,1245208),(884,8966176068551893532811),(898,837771247530205330),(916,1099011914909532372),(917,12215238719),(934,1425454),(936,1490998),(938,56221544654215406439940154),(939,864771402066083904),(940,1867955),(943,1117019166458519654),(945,1753174),(947,80273610948698),(949,1835104),(950,4501487489728901693519),(951,601677549331045399357613891615),(952,1501953395334695275299904980927113098768557876936723136538),(953,121509995192496),(955,1053945679448522926),(957,4612122903329330561056),(959,4501487489178541875226),(961,2064508),(962,3948017612972643278879),(963,105565599940671),(964,12886327359),(967,1053965469784858720),(969,9150422825756194070571),(999,5131915133868734791454076197863456),(1005,5030394147124953038309221720129566),(1011,343045836467945144112456032907436782641184),(1021,125908444364911),(1042,1117015867252736089),(1085,1026942225639678146),(1086,4464607518978239905862),(1087,33247747651866065744683025),(1088,38688024583651682209234961),(1089,38688024583653331543785501),(1090,1094503917638443206),(1091,105565331505215),(1092,436897547735801887),(1093,4722897968104921874491),(1094,63775338472160867306135583),(1095,129758144315587),(1096,15839617219),(1097,1058448728514674830),(1098,549917575087153104515124599972275088015392),(1099,1094478076094898346),(1100,338951813388942586521697415547642041516064),(1101,4243215040154167599151),(1102,36876591452328370083913778),(1103,12483256427),(1104,8264979100320718872634),(1105,136354878636151),(1106,136351656632407),(1107,136353804632183),(1108,126456051998839),(1109,136354878374007),(1110,33249407921889691860066318),(1111,123158188392481),(1112,8965991420966902775942),(1113,282280554095039643588122443794),(1114,2312442309725920209139147519655954),(1115,316950432567881425900137807903),(1116,4612122903329330626591),(1117,139103993397456),(1118,136905037242544),(1119,129757943177423),(1120,1044962122311065775),(1121,1121523864993988761),(1122,139103993348298),(1123,4722659249833994616863),(1124,136905573990601),(1125,963850593868234838),(1126,7969714099905478328377),(1127,4722659249834732945440),(1128,12483739711),(1129,138550948356154),(1130,1008911882130563130),(1131,138553499058305),(1132,133053121749079),(1133,1134987379708313724),(1134,2028448957264014187371642338213922),(1135,9335079445721964413122),(1136,1040432131049119787),(1137,1139536612692541596),(1138,549499634860204106),(1139,16980418780),(1140,1135043459901522039),(1141,1117005969500332110),(1142,105565599711295),(1143,819735405792378934),(1144,9150548936445525671993),(1145,1135007169977966679),(1146,1040432131183337622),(1147,9150593984536427307062),(1148,1121530462063755417),(1149,9150593972441799458873),(1150,1117015867252465760),(1152,14315123807345938333762),(1153,16980082875),(1154,16980418748),(1155,1117010367815278650),(1156,136353804115998),(1157,136351656632350),(1158,4353823445353052389407),(1159,1139547611231617208),(1160,16309330098),(1161,103366643826827),(1162,9298280528216434114662),(1163,1062978718233223343),(1164,12349497464),(1165,1116998272918937664),(1166,1117015865104982112),(1167,1013416031648415901),(1168,1139547611231699122),(1169,626468993438311981215732400184),(1170,127006680727726),(1171,1135044010932404326),(1172,15034073175),(1173,1139547611231748312),(1174,128105319424030),(1175,1121524414682021974),(1176,138555109933185),(1177,136354475286558),(1178,139101979672721),(1179,136354475802753),(1180,1117015865105063990),(1181,15302328503),(1182,15704998011),(1183,136354811527287),(1184,1044962120432017583),(1185,1040432130981970062),(1186,126457662529566),(1187,1089997560506671187),(1188,128656685785118),(1189,1134992872366907451),(1190,4722929497701970985022),(1191,8486340029205837258813),(1192,8929061886975671803965),(1193,9187347846252058787993),(1194,15503745190),(1195,4722659247634971361311),(1196,16309330130),(1197,4058499894839288782862),(1198,133055269232743),(1199,16711983288),(1200,842274297670213779),(1201,14564270256),(1202,138553498763357),(1203,4464404833902378024992),(1204,4612217503663067455550),(1205,38690090871222504845148185),(1206,517946946456313882),(1207,36876591452328370553446455),(1208,103366642786347),(1209,6530642832140206948366),(1210,4722803382616336891921),(1211,38690238463185095320100893),(1214,16616688715103144019930474951534026758),(1215,495430047025618958),(1216,102816283836477),(1217,35665599327128518891135001),(1218,6973445756352803045408),(1219,5050919211114693488032109070049367),(1220,343036531019989632998983222676896830988320),(1221,70729761082542005487648815),(1222,9298028310144627376284),(1223,4722911482202070376473),(1224,9335110972568355045570),(1226,38690238463189493366611997),(1227,38690090632502035633012768),(1228,139103993348266),(1230,128655343706227),(1232,139104597401820),(1233,1116999922856960055),(1234,33249260347934903160397838),(1235,1551071081898388291031662077684799311054782755606268198944),(1237,57224422575826827991283575222330797562135868529803074127297874059274976755743),(1238,6973418733105569939482),(1239,129757875929289),(1240,6973445756352802979872),(1242,282280555275775397087943393298),(1243,136905574113464),(1244,1139544860908855483),(1245,9187505493132019597506),(1246,391843957598208031),(1247,139104060407869),(1248,33248374904215516744073233),(1249,16913416315),(1250,70424282919606135317520431),(1251,302093037177474007727421743159),(1252,343045836467885719060601924496988337078303),(1253,9187519004480590168217),(1254,1139547611231781084),(1255,1116992773347090489),(1256,1121502422369714342),(1257,4722659249284238778385),(1259,6715398548333900587023),(1260,70729761289710887150469182),(1261,133056142303399),(1262,4611978784842115702810),(1263,599227661268389424264043479102),(1264,4612235522460495913022),(1265,136904701509808),(1266,869298094524833945),(1267,414381198463688735),(1268,2028466291749516060052333485178886),(1269,64877025058838),(1270,3948017612972643049501),(1271,9298212983021070164176),(1272,36876296263881448235851818),(1273,76171514154704675972505779),(1274,4722915986900672561199),(1275,4722915988552020713534),(1276,1099011914909311159),(1277,106115221422225),(1278,4353827965996116664345),(1279,4058720588815631785998),(1280,4058720588815631900689),(1281,11812020305),(1282,4353827965996116664351),(1283,4722803382067185057821),(1284,4722911471756173189152),(1285,67706708771828323725033504),(1286,4722929486155488100384),(1287,485331702432395477913418958188257385943402520280477580392086188015633),(1288,869297544769020057),(1289,4722929497701635047483),(1290,1139516820946133145),(1291,1089997561647743031),(1292,941322697374924832),(1293,4722929497701635285054),(1294,9335174031759432679633),(1295,549917575046588285307821245609732540203037),(1296,37783433278374451018612767),(1297,4722803382616941142045),(1298,1013416031648415897),(1299,4243030392569445408790),(1300,4722915982504236867646),(1301,977351494393888800),(1302,1035929081647349934),(1303,4353827965996116467737),(1304,562985691509030944),(1305,4501419935184131153951),(1306,70126220951341723301773506),(1307,4501415414540529909791),(1308,136905574113496),(1309,38690238409139150945501239),(1310,36875595084923220812709919),(1311,1121496923670519958),(1312,9298276039463033012434),(1313,129756130836625),(1314,4722803382616940863513),(1315,21270041529268013315148006795629559822),(1316,4058644027621698166801),(1317,16912490593),(1318,414381198463688733),(1319,4464548950739855573017),(1320,136905037242576),(1321,74958123619489625907322912),(1322,436884901674221593),(1323,101167352135815),(1324,1121530462130938039),(1325,1867947),(1326,4353683833214512390166),(1327,436899747295928352),(1328,396364600662482975),(1329,623996737923572748113918222368),(1330,4722915982503162921015),(1331,4722897966455654572094),(1332,4722915986902551748670),(1333,1135035764528775372),(1334,5030592243527460656241649041981472),(1335,4722929497701635416126),(1336,123617277192009961460531234),(1337,1121529913381945557),(1338,4612167953620597465117),(1339,126457662529583),(1340,5030513005691547447011624394145839),(1341,4722915988552020377655),(1342,4929066279031579971573345310703642),(1343,76171514168239667063529680),(1344,616563958609284838938263388192),(1345,71335294092650179958792206),(1346,648571678695759951),(1347,4722915985253485494327),(1348,614061785537858125617128800272),(1349,62870636450404142815084604),(1350,436899197137412125),(1351,544983389170819097),(1352,4464630029828476887065),(1353,4722911481653858361406),(1354,616564265231199967617458257975),(1355,269902968788159846498022473772),(1356,269902968788159846498022473789),(1357,4722897970854976380990),(1358,6825871803763126566944),(1359,4722897970854976012347),(1360,4722897970854976249918),(1361,4722915985253485699134),(1362,616559428347356915480281186364),(1363,4612235507615209349149),(1364,436899747295928349),(1365,7785075497090016829519),(1366,626468995025182371654363488401),(1367,127008761372873),(1368,106115489857681),(1369,1094504467595583690),(1370,1139544311555875029),(1371,549917575046588285307821223091735074455584),(1373,38689205188786497910145055),(1374,127008761258150),(1375,6825871803763126665248),(1376,73450951463264434129584322),(1377,9335147005764091478195),(1378,15034138703),(1379,623989486729982430156243525664),(1380,1058449279075721355),(1381,9298212982471314383049),(1382,1094477526137757862),(1383,4722915988552020582462),(1384,2821335583716923808002421635435864436500717600),(1385,1139539912301224081),(1386,1044962122311057582),(1387,139104597278925),(1388,1466458),(1389,1008927826257715356),(1390,9187505488733838868674),(1391,74961887282221612415172670),(1392,9187505488733100589209),(1393,1121502421899804825),(1394,1551071081898388266529503626064730957506720851201918222368),(1395,1121523865061171353),(1396,1089974476467519658),(1397,842273746773524627),(1398,76473229105300411766177986),(1399,436899747295928345),(1400,977334451627892768),(1401,1062978719843991756),(1402,1094478076094898330),(1403,76472823227382396752470203),(1404,626472924476854022259514900667),(1405,8966153550553824026798),(1406,6428518514610190055389648448139448792808838777676273524531234),(1408,75264598447103409489559705),(1409,4501550554418611232830),(1410,139103993397329),(1411,297140974714950986839901093940),(1412,189339731677049348941589798100279827564959690213802016),(1413,1427417854162581457445396562946634865632149570),(1414,1121529913046393045),(1415,1121530463137759433),(1416,54103784251203307222523935),(1417,9335174031210079502548),(1418,73449401725068866288173190),(1419,4243161012903637934105),(1420,101167351095335),(1421,9335174015259442331695),(1422,4501523518525920698442),(1423,9335174018565091754189),(1424,106115490054193),(1425,138554908754137),(1426,9298280542513307263160),(1427,57128644878783260614418486),(1428,4612122917624928018464),(1430,76473745542030694992502800),(1431,76170997470230224758325387),(1432,34760565381070958293868591),(1433,4722803382066648186909),(1434,4612231007314720849945),(1435,1094503917571096746),(1436,76473745415929905091002384),(1437,76473745663671871638831260),(1438,4058576456583313965070),(1439,117269494144196338226946082),(1440,122407096840658888262115334),(1441,8412728729037172129949),(1442,436899197540114461),(1443,122105197422654854925770786),(1444,1012671525831125987457279295522),(1445,436899747295928351),(1446,125359359230045),(1447,1121524412534538294),(1448,1982578),(1449,792729752825897095),(1450,15839617252),(1451,4611978784841914384401),(1452,1058470171071824010),(1453,4501537039220809932831),(1454,103366643761299),(1455,74961887345323140261191880),(1456,4501487489728901668890),(1457,702614870398582801),(1458,563016481593212990),(1459,36876296263881447094837295),(1460,8523269561548874842287),(1461,8966135548799832473746),(1463,1040432681274695830),(1464,21270122658906427958772734726001393690),(1465,7711671317415843995695),(1466,1941683),(1467,8670987639222433071242),(1468,41210408780411559450621062945066844192),(1469,139104933011634),(1470,15369437304),(1471,8596714223584733315110),(1472,125908511481958),(1473,1876176),(1474,36876185380734129878220847),(1475,8486511133003174240295),(1476,136904701657254),(1477,52662423549084788706655554019613008077006387848671530501519056910),(1478,1049448126262599814),(1479,139104932602040),(1480,9335174031210079281335),(1481,136905037054153),(1482,396364601467789343),(1483,968374537145409671),(1484,53332354015257),(1485,927827290380263451),(1486,927843788289327131),(1487,117659958960218),(1489,37782990610577471851446327),(1490,927847080649941007),(1491,16241541234),(1492,30),(1493,562999986703556637),(1494,15302017114),(1495,15302262959),(1496,516151),(1497,1491007),(1498,15302099099),(1499,16309330134),(1500,1523770),(1501,7158183480145401471146),(1502,1139547061408858300),(1503,1572928),(1504,5313225296513991966736),(1505,1135043461848514738),(1506,1572927),(1507,8523413693231168536710),(1508,8486466149785069477952),(1509,127008760971335),(1510,85768014356507),(1511,38689205305889432191344657),(1512,15302320278),(1513,9150287705671201398812),(1514,1116976276981891161),(1515,100067235807295),(1516,38690238458675444352000025),(1517,138548934877277),(1518,9297861645066738270240),(1520,1139547611231781052),(1521,819735405792378943),(1522,56825417187140972093505674),(1523,1058470170803527855),(1525,133056611442779),(1526,599219805427435369604599210075),(1527,125356876382362),(1528,76473265980763713637466300),(1529,8265100726655300206736),(1530,963872035351486494),(1531,3578961118364051046432),(1532,1026937277300359313),(1533,74960116007477669003771934),(1534,139104060145757),(1535,8560117965864955469854),(1536,1121499123499106393),(1537,96768768655499),(1538,134704335896755),(1539,4722803382067185049629),(1540,129758144315435),(1541,562982392370028573),(1542,4722915986902551584815),(1543,3947882487389555646478),(1544,106115288473654),(1545,4501487493027436552234),(1546,12953460782),(1547,9298086833846011830353),(1548,7600761199081552486428),(1549,1058471821681737932),(1550,129207986045134),(1551,15772459214),(1552,1876144),(1553,9298194954321929101383),(1554,1062978719843827886),(1555,4501523517975896342554),(1556,125357346119822),(1557,15302254734),(1558,1884262),(1559,125356876382364),(1560,2031736),(1561,9298249001915302977622),(1562,1058470171273412785),(1563,1441967),(1564,1581231),(1565,85772310077578),(1566,1523775),(1567,125356943564954),(1568,1581119),(1569,1139547061408850108),(1570,968375087236792473),(1571,516143),(1572,9298276039463032807607),(1573,1135043461781430389),(1574,138555110080629),(1575,85772309971079),(1576,227),(1577,1026927378876678278),(1578,36876591447820373215297586),(1579,5132063721132114792947717885321278),(1580,1094477526137757831),(1581,125356675096726),(1582,136901479833735),(1583,4464630029828476837910),(1584,8634121186418619629703),(1585,136904701575352),(1586,136903694819512),(1587,75264044959202359117365432),(1588,174244346361183801264027651278504565284878),(1589,125356675096742),(1590,302093037140562511778227478578),(1591,563003285641101342),(1592,4722911471757045719072),(1593,3800308532600855977998),(1594,75264192388993574048071712),(1595,1135044011537268920),(1596,1121523315976356014),(1597,15302221962),(1598,138555110088882),(1599,9298253493974353764530),(1600,14429143118),(1601,549472143847800858),(1602,4058499894839288782865),(1604,85765866643483),(1605,481917598943272974),(1606,6862891406993494630427),(1607,1139547611231748280),(1608,1008919573410086987),(1609,3947882487940049616922),(1610,102266795712559),(1611,4058549434985549742094),(1612,1026900989054074896),(1613,1139541011677962287),(1614,33247636971401623487373329),(1615,9150620988537844391975),(1616,4501550554418611232827),(1617,3947868970543292342289),(1618,73148645811492583603830831),(1619,127557241938065),(1620,35666521691354353029660703),(1621,549472143847866394),(1622,6530723898583639392287),(1623,38688024583653881769353241),(1624,355810761995763743),(1625,4543737652899440944576460583747615),(1626,174244844983934069192142341494551947198486),(1627,5111783778944105637166943199608918),(1628,38688024556625135636045841),(1629,532543),(1630,5050775591933961418683076454088736),(1631,16711983320),(1632,128656685785135),(1633,1695830),(1634,1099011913835569335),(1635,414381198463688730),(1636,409860555399315482),(1637,122408351372412926619615298),(1638,4612122903329330561041),(1639,38690090632502035901489184),(1640,468782470735146176831719056323870799137332182937213477387886335560990075142799391),(1642,1002768005516987078039959044162),(1643,117656133787734),(1644,18112881625604793252998857081160564753),(1645,21270183535853053596022753182477680672),(1646,4612095881731566288927),(1647,797205857883873312),(1648,1121530462734844057),(1649,4722659249834733010976),(1650,576527830432464955),(1651,37783285790007846851010591),(1652,21270122681179676152408391236133847066),(1653,4501415414540529975327),(1654,616567590331083655055420891281),(1655,4501550554418610970686),(1656,576525630872182843),(1657,1139547611231649980),(1658,4722915978652993118255),(1659,9187573052624927637678),(1660,3984978655114472939567),(1661,38690238463185095655907388),(1662,4501523500931586908202),(1663,15772237994),(1664,876497215332080969235118743590),(1665,8275520259566828055971060785676326),(1666,36876591393771677578387503),(1667,9335119979767274209474),(1668,76473745672681269715656898),(1670,9335174031210683621558),(1671,139103993200816),(1672,963870386016665623),(1673,4929066279031579858982802790244383),(1674,3578961118364319547423),(1675,941305654608928800),(1676,1089988765688979542),(1677,64684283546847403920375894),(1678,344404972174772289065636804572657461166112),(1679,599227661268384914615827087422),(1680,6973445756351863324703),(1681,127007083331729),(1682,4058639516323945988113),(1683,1089999766509469807),(1684,15704498299),(1685,1139547061072363626),(1686,136355683164247),(1688,299617156028766894976034717727),(1689,42041865790553839017080944490437107799),(1690,12454652656231012700896446212037386968479900892785070552899612),(1691,1551071077239249631134001572903277898677119275062759120927),(1692,41210611658976958729088871419357872160),(1693,38690090776633168774823965),(1694,2821381867104018299035174502344919964403089440),(1695,9335169524304802865199),(1696,316949222461456675905573486609),(1697,38883083249556183064843780604685697056),(1698,261358127978814109859502056305641459548177),(1699,1139541007517171728),(1700,316949222461425146309128740881),(1701,1139541005302095902),(1703,623979814954364532509966204960),(1704,824244503984554012),(1705,344406965590793269360521397008713677922336),(1706,599233705897469476963825180734),(1707,15369650290),(1708,128656685883470),(1709,995414823251222560),(1711,41210246496364444656227698094895390752),(1712,8707655889657545629727),(1713,58639691477385238230941830),(1714,8412589097106617548946),(1715,4722884457306039967806),(1716,139100838912154),(1717,9335083948771232022684),(1718,139103590678684),(1719,13825335343),(1720,7084126219145658695712),(1721,70726883345413465476415518),(1723,1134986277444886544),(1724,134702188167317),(1726,15302353050),(1727,70426644183922809598623774),(1728,57126467636033914600153105),(1729,569517707998579937309006938246),(1731,37783396470472290853175351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067886,get4 s2067886 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067886 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef442182df1075 0x2a021efc74d0aae 0x1c243e284198596 0x7c446746878f9a) (w 0x47c344c621054a 0xf7c343894b0eb7 0x1ef23c8c74d0aae 0x210a28bc7950a2e)) (q (w 0x145c2488b9f1426 0xb2c0db45178f22 0x1e8c38b87bf0bd2 0x235c4b2851710a2) (w 0x6de3b187870e9a 0xf8c28bc54514a1 0x23fe3e287c70f23 0x86c41d83e314a1))) (q (q (w 0x34344a849798aae 0xaf44a7866f0e3e 0x47c2a985570d12 0x1ea43c887aa92f7) (w 0x154c47f897912f6 0x13544e248ff8aae 0x343422d85d90f8a 0x1f2421f893d0b32)) (q (w 0x16f45508a070c52 0x116e3ca87bd0e12 0x84c4c9cb731a1d 0xaf4314893d119e) (w 0x1c1a4cdcb9f0e2a 0x12442fa848714ca 0x18d447f845b1336 0x14745ca445b8e9a)))) (q (q (q (w 0x161c65483f104e2 0x213411380390b32 0x17d44b682a3054a 0x19843df85bd057a) (w 0x1fd43d18717106a 0x6dc22d88450ed2 0x116e3b187870e9a 0x121c31a86070c51)) (q (w 0x1cbc2de85f5057a 0x1cf4396873b0e02 0x52c0fd817308b6 0x143b187870e9a) (w 0x14764e9871483f7 0x31d20fdc1fb0975 0x1f1423886078a32 0x68c0d382710c82))) (q (q (w 0x1ed43a9895b12ae 0x11146a248ff8f82 0x1e543e586bd0f9a 0x1b646a088789337) (w 0x17d43148689057e 0x267e45283ab023e 0x1d243a5844518dd 0x1ec447b86ac9353)) (q (w 0x266c4d483ab133e 0x1cf21d5c763126e 0x4de49b83ab026e 0x1cbc3e58d490d79) (w 0x352436443ab8f2a 0x89c668499b9082 0x21ac43888750782 0x155c45288611a7e))))) (q (q (q (q (w 0x7d465443c18aa6 0xf0413c899f85fe 0x229434482b70cde 0x2d6a1e0c99b023e) (w 0x266c1e0866f8bea 0x23721e0c7db114a 0xa04241848107ae 0x130444482b90576)) (q (w 0x23dc10c88cf1102 0x1e8439686bb0f5e 0xf043d2874f0f32 0x23441a43c1926e) (w 0x4dc1d583c10e7a 0x1e1c3a6814b030e 0x1d8c0fd88a5126e 0x2d143d0408d800a))) (q (q (w 0x23425d41378e0e 0x1f2c69d8708811b 0x34dc11380728fb7 0x17d431486891296) (w 0x1d3453c87db023e 0x32d2039c8a50f0e 0x20d433085f5057a 0x1cc47d87bf0e2e)) (q (w 0x24dc3c3874d01ce 0x23dc09b4073914a 0x1ce3b180730f46 0x1cb439782bd0ac9) (w 0x1e1c03987010e92 0x5cc25d8073926e 0x140a581fb011a 0x181c3e2408d977e)))) (q (q (q (w 0x18a4147814b0aae 0x1ef43e685e7090a 0xef444783dc826f 0x15140fdc8bb0b3e) (w 0x1f143e38519136e 0x181e4af85570aa6 0x1194447cc510e51 0x17b43e48599121e)) (q (w 0xa3c09b86070c52 0x6ec16e41378f7a 0x8c65c895b058a 0x189424280750432) (w 0x175c39448a58c3e 0x243c647810108ca 0x1f2445287cd0b32 0x4dc2dc85b50f8a))) (q (q (w 0x1d8c0a587bd0e5e 0x1af43da8753051e 0x1d343c3808d0976 0x155c3434137800a) (w 0x45c3e685e716e2 0xb5c59d45d78e12 0x2a843e4890f08ca 0x45c02985d70c0e)) (q (w 0x1d8c0a587bd1142 0x19ca343c709051e 0x6ec14448a58882 0xbfc10282c3058e) (w 0x1a1c25d48fb85fa 0x1d3409b81730e5e 0x4de04680050f0e 0x1a1e2ab85191075)))))) (q (q (q (q (q (w 0x155c49382bf0eb6 0x10bc18d8ae09367 0x20ec41e842f910a 0x21ca4e2c5530aae) (w 0x2774217c86d085e 0x89c2bf89c5023e 0x404232826b0b4e 0x52c4d985e10bb6)) (q (w 0x155c147895f0f0e 0x7ea2bfc74d0aa6 0x1b4c6a389b70a32 0x22720fdc95f0da2) (w 0x21a22d3c6250c42 0x7fc14d85a70a32 0x162c11f88cf0342 0x17842ee890f0d0e))) (q (q (w 0x200211fc557051e 0x2c7c3098ae10a8a 0x222426083c908fe 0x8fc21f88cf056e) (w 0x15fc0fd821900ea 0x1d340a585570aa6 0x8fe147895f0f0e 0x180414dcd770921)) (q (w 0xa6c364457f80ea 0x2c0426f842e8537 0x16d44368877124e 0x328c31488730b72) (w 0x233c15f88430bea 0x1e1c3a6829b0432 0x28b2217c28f12be 0x178428c85db8eb2)))) (q (q (q (w 0x2a7a300c28f12be 0xc84394489d8b6a 0x243c2cc837308ca 0x151430949b392be) (w 0x32944eac47f138b 0x22744d9883f0922 0x227614788cf056e 0xa9c2dc81cb03f5)) (q (w 0x17d4135822716b6 0x18043648101023e 0x8fc217889d0432 0x1e1c3a6814b030e) (w 0x23414780050ec6 0x1d6c1ef423f826e 0xf7e3a689651296 0x253c217c7910e3d))) (q (q (w 0x25e408f8689057a 0x1d342ab855307be 0x210c2f48cbc8c03 0x22764b2894b0922) (w 0x28b449e82271955 0x84c5b989e31a1e 0xaf408a88cf0e9a 0x2a8c390494f8e2a)) (q (w 0x17d446782b719e6 0x278c514871c93bb 0x121c4ee821307c6 0x253c2fa849108fe) (w 0x5cc300889d129f 0x1d8c3c3814b047e 0x4dc046828f000a 0x2363b58ba90976))))) (q (q (q (q (w 0x2ee209bc4451419 0x120446e423f800a 0xf5444084c10502 0x1b6422281c107ae) (w 0x218c3c088791086 0xafc15c82bb1016 0x1b6466e86c893bb 0x231a0f8c21903e2)) (q (w 0x1ac0f889dd93ba 0x252c644868880d7 0x1ae0a5806b02e6 0xa6c2bf821913b9) (w 0xa6e2f4884283e3 0x2f6c248884109fa 0x52c03581f102e6 0x86c5aa883c80d7))) (q (q (w 0x1b4a0f8c5531072 0x1b3c2bfcd4716aa 0x34fc5aa88709297 0x23724eec55310c2) (w 0x15143ff877510ae 0x120c24083d70c26 0xa04260888908fe 0x252c44089dd088a)) (q (w 0x233c15b82b90576 0x1ffe3a685530f0e 0x1b5c6a384451ac1 0x7c43ff82130432) (w 0x23411f806b0296 0x1d342a987870ec6 0x15141cd494b800a 0x1c8c38f844513bb)))) (q (q (q (w 0xbf4506c2b7057a 0x159a509c74d0aa6 0x2996109821b16e6 0x299408f8a0d0d11) (w 0x154c4a581731426 0x23411f806b0296 0x143a687870ec6 0x283649e86289297)) (q (w 0x11fc3098a138a8a 0x21042d782b714a6 0x328c6954a9f85fa 0xadc3098acf0dae) (w 0x17d4248847f05fa 0x16bc4454a9f953e 0x2a7c10c86d70d92 0x220e4418714953f))) (q (q (w 0x12442438acf0e45 0x220e4418aa38bea 0x2dcc2d78a130acd 0x220c55182131082) (w 0x1ac4a58a9f02e6 0x1e1c3a6814b047e 0x1ae04680050ec6 0x18a411fc2bf0eb5)) (q (w 0x211c5aa475b8bea 0x2144314878f01fe 0x1efc41a85f50eb6 0x1d340a5806b11fa) (w 0x1ae04680050f0e 0xa0432084710981 0xbf417f82c3058e 0x1e3e15e868881ff))))))) (q (q (q (q (q (q (w 0x206a14ec29d16b5 0xc4c05748839a1e 0x2cfc5a386850ce2 0x13bc27585c8815f) (w 0x1ae03584ba89d7 0x154c6a58b550e89 0x17d44d486290e82 0x52c39d872f1212)) (q (w 0x143b187870e9a 0x1ac39e806b011a 0x23631a876a80d7 0xe72035cbbf00d6) (w 0x151429b8d0f06de 0x162c4b7881c8a6f 0x31e451c8b0109aa 0x33042ab879d1032))) (q (q (w 0x12e431086250ab2 0x31a431445c988c2 0x320436285f50432 0x18d425c85390f3a) (w 0x864518884291fb 0x1ec46348b5a9213 0x18d448485f50ef6 0x1d645bd477b8432)) (q (w 0x18d44ba83251297 0xc962fb8cbf0b7e 0x1eac0e283911505 0xc943d08ca3192e) (w 0x3dc10c83d30ef6 0x8a615f8228864b 0x16dc1148b2d0db1 0x1b0408f85f516b6)))) (q (q (q (w 0x23f419286bb0d92 0x12e429c84290b92 0x2e32192c4610b7e 0x9b4602843d0062) (w 0xa3c62288c30bba 0x1d34230832501da 0x12e46af40318f0e 0x112c22843258c6a)) (q (w 0x7432286468723 0x814261839900ca 0x7240e3809b0132 0x8641e98c970d56) (w 0x2d6a00ec5590c6a 0x1b5c2fa80658b62 0x156400e86bb0d92 0x7625c8539064a))) (q (q (w 0x8fc4108c9b16a9 0x156466088171902 0x26e31a84b90f0e 0x8fe0d0827104d9) (w 0x114610c82051102 0x18d425c85390d8a 0x22241cc83908b93 0x18d404c8a090986)) (q (w 0x24242fb87f107a6 0x114204cc2191082 0x8fc17f43918c6a 0xafc3b7423f840a) (w 0x33e46a343998c6a 0xdfc36944518a7a 0xf241ce83b51566 0x1b64228836f0ace))))) (q (q (q (q (w 0x1b4411f82130732 0x2d6c54985ad0daa 0xe4436486d70bea 0x74076809b0b92) (w 0x3dc31a8bb90062 0x12e429c87870296 0x61c09680050e9a 0x16dc206409b80d6)) (q (w 0x343415c884d0c82 0x68c01c88490546 0x1da442287a3034e 0x21440e3884b0fea) (w 0x3b451f41878b7e 0x68441a85f5030e 0x1e8c076823e830f 0x61c49b884f132e))) (q (q (w 0x328c64b820516ae 0x1b2c2ac811f0432 0x26c3df8813106a 0x1e1c3a6814b0a72) (w 0x26e03584b9000a 0xbf40ee824911fd 0x61e31a820305fe 0x343c3e28a3b0f99)) (q (w 0xf240c3821313c6 0x1f320c3c6350986 0xa3c10981351a1e 0x16fc0c3879511f6) (w 0xf243e0875301ee 0x2d220c3c6350986 0xbfc17e81dd0492 0x1f3468782130406)))) (q (q (q (w 0x1f2c22580fd0ce6 0xf241e583cf030e 0x27b426184c10f8e 0x1c242ac807f1142) (w 0x1ed43e087b90f7a 0x35ba07ec6350ea6 0x7bc15241878972 0x1c442fa82bd119e)) (q (w 0x12e403f8c811736 0x15d445a41a38c6a 0x130420480b1072e 0x2d6c09982a30986) (w 0x17d415e8487151a 0x20546408b9b0e22 0x71e31a84b90852 0x17a441f890f1085))) (q (q (w 0x7be31a8cf512da 0x35e433d803d0219 0x1e840768c4504da 0x177428c883b03de) (w 0x45417d82711186 0x18d42308715057a 0x8a42a4872483df 0x16ec2db871d0e42)) (q (w 0x8a62df870d0e0e 0x15d412a87a51165 0x2c410a8217048a 0x233c17d82a30262) (w 0x8a415e8487151a 0xd52114c5f50c6a 0x10f4020803d0a0e 0x17746bc8c05021a)))))) (q (q (q (q (q (w 0xa3c622826d1186 0x17d45ad822901da 0x11840c381ef023e 0x18a086c74d0972) (w 0x130c09981c90796 0x89c3248471053e 0x9f46228b470c82 0x1e8410a821704e2)) (q (w 0x4542b288cf05f6 0x1fc438a8a09057a 0x210464088370eca 0x1e3c0e340638c6a) (w 0x4ce31a84b90e22 0x61e38385b10e45 0xf240e3cd0f0f55 0x130c4f6821304aa))) (q (q (w 0x121c46782fb0546 0x18d43f38187057a 0x17d42ac8b5b023e 0x13041bd8cd483df) (w 0x19c2114ca0913ce 0x8a424182458902 0x333c5a342299412 0x1c6438187230452)) (q (w 0x311212ac6350e1a 0xa8c14fc271044e 0x95415e837b85f6 0x15640f780ed047e) (w 0x18c08f85f50266 0x18d407e81a3021a 0x143c3874d0296 0x5cc049806b0972)))) (q (q (q (w 0x8fa002c76b0136 0x2ea2035c5590c6a 0x124a002cbbf000a 0xb1413889b70b16) (w 0x210c01189570592 0x57c31a87a10aee 0x155c41d87f10c42 0xb943a686c90432)) (q (w 0xe2400a8ae08137 0x22ec52889f30a8e 0x178421f88890792 0x20ec41e809b051e) (w 0x155c41188390d0e 0x1b6204dc74d0aa6 0x9240fd89b70ee2 0xb9465482fd04e2))) (q (q (w 0x1894310815f0c6a 0x2602086c6d10d82 0x68e12f82fd044e 0x2f940678cf70479) (w 0x2a0211ecac90562 0x8f415b82d31aee 0x1b4c08681130713 0x7dc0fe86c70da2)) (q (w 0x155c0af89d700ea 0x436172874d0aa6 0xb7631a848505b9 0x13045158a0f1229) (w 0x189431085bf0c6a 0x21da1cbc15f05ca 0x2814352833b110a 0x249c43985e1087e))))) (q (q (q (q (w 0x39c1cb848510da 0x1214515439d8c4a 0xe7449788330bc2 0xd921cec15f0c6a) (w 0x11fc309840d8a8a 0x26cc2d183f708f2 0x155c310839d1636 0x1d3444082710aa6)) (q (w 0x1d440af863505ca 0x10fc54a439d856e 0x1b5426a83f70d4a 0x6c1a78cf70a16) (w 0x1464564823d0242 0x1b4436986bb01ce 0x188415b839d0d8e 0x26c3a685530aae))) (q (q (w 0xb7436c423d821a 0x1ad435d81fb04e6 0x85c13886c70d82 0x8f417e82fb0432) (w 0x155c310815f0c6a 0x26c172874d0aa6 0x25c1eb803a847b 0xb340cd81e50382)) (q (w 0x18dc16e86650c86 0x62c0d289eb1682 0x44c14c80e70346 0x87410c811b023a) (w 0xb94440824904e2 0x32da01dc15f0c6a 0x2204138803b1636 0x1894310815f0c6a)))) (q (q (q (w 0xac4172874d0aae 0x231c07b8113056e 0x1d3410c815f0c6a 0x1b441c486d28077) (w 0x8f408987510076 0x155c096815f021a 0x26c172874d0aa6 0x178421f8bc08077)) (q (w 0x1b440fd85190db2 0x10144898198812f 0xac2086c23518b2 0x155c05f886d13e6) (w 0x18d417e82b7051e 0xb943a6821902be 0x15145fe8478817f 0x15a20cdc867128e))) (q (q (w 0x10fc44483c9044a 0x2fc0cd85190bc2 0x155c31286210cee 0x18d417e82b70aa6) (w 0x1d34147821902be 0x24bc63b40bf85ca 0xadc08680bf1636 0x155c0af863505fa)) (q (w 0x86414789610136 0x1a0a05fc2e50e9a 0x340cdc8671592 0x154c2ab82b113e6) (w 0xa3c4af89610e9a 0x57c31a8d2083cb 0x1a34564886e847b 0xb342d38b1a859b)))))))) (q (q (q (q (q (q (q (w 0x340cd89b70b16 0x43415881e5044e 0x86405f8113047a 0xa3c4b0895f012e) (w 0x155c2a9809b0076 0xee0af874d000a 0xff205fc7a50511 0x40c1ea83d7114a)) (q (w 0x20dc3f881c10c82 0x57c31a82fd1046 0xdcc42d419b85ca 0x17b408187f910c6) (w 0x95c5ad819b0bce 0x92415b895f017e 0x62c0dd81dd04e2 0x814101888105fa))) (q (q (w 0x4b40af863505ca 0x66e03a82190b7e 0x79641180e70f41 0x66e14c80f70335) (w 0x18d41698a1b0db1 0x2ce436c423d8d92 0x18a42f385f10bda 0x1b2435d85bd047a)) (q (w 0xb943a6819b0d8e 0x3ac11f419b8c6a 0x20f45648767047b 0x20fc2da86290bd6) (w 0x57c31a82e5021a 0x1d410c828f12c2 0x18d446342899046 0xb7610c82cd82be)))) (q (q (q (w 0x18d4172823d17d9 0x8f6147896102be 0x8f431489870ec5 0xb7415b810d0512) (w 0x18d4172821900ea 0x326211ec28f12c2 0x25844af823d18ba 0x1d3401d819b051e)) (q (w 0x18d44cd87a08077 0x283c47b419b82be 0xb9424284c1088a 0x1894310815f0c6a) (w 0xa266a78878847b 0x1104403885f1715 0x62c22288f70886 0x18d417281ff0982))) (q (q (w 0x121403a821902be 0x8f408982b3038a 0x27743d5423d8336 0x7740ff434f91ee) (w 0x217c3be810304a2 0xd3c6a0821d1356 0xb9444082fd0492 0x1894310812d0532)) (q (w 0xa2403a819b0aa6 0x18d40af8219047a 0x8741ae879e843b 0x36040af863505ca) (w 0x184a10ec15f0c6a 0x11fc6bb82d31a8e 0x1b1c36b84450982 0x57c31a821d047b))))) (q (q (q (q (w 0x9c465c421d8aa6 0x2104222808b0493 0xdce0af874d0c6a 0x111402582490c7d) (w 0x1d3431a84850982 0xdcc3c1815f05ca 0x294c10d8bfc8097 0x14541ee89ae8437)) (q (w 0x183c3098bbd0b3a 0x24144048d2b10d6 0x841cd437385a6 0xb4c10d8373088a) (w 0x154c2ab86250096 0x860af874d0c6a 0x137c025c0170809 0x149416985a1046a))) (q (q (w 0x208c4158831105a 0x57c31a80211052 0xec10e85530aae 0x154c11e82e50e9a) (w 0xec0af86350e9a 0x18d41728a1a8043 0x94469a421b914e 0x18d4172862912b6)) (q (w 0x87603a821902be 0x87431485f1069d 0xb9414482d305fe 0x4b414c815f0c6a) (w 0x2de410d8219114e 0x57c31a82e50432 0x248c2f88d468437 0x1ab436c82d30c52)))) (q (q (q (w 0x1aec36b844504f2 0x229c0cd821b0d8e 0x86e0af863505ca 0x258404580ad0cd1) (w 0x18d4124815f0c6a 0x315c5fe408b82be 0x57c172863514a6 0x43469686290386)) (q (w 0x241417f827112c2 0x57c31a808b05a6 0xb943a682190436 0x9c44b0810c8117) (w 0x2a4c169882f05fe 0x22c41188310a4a 0x86c0af86350432 0x6a045c2e50e9a))) (q (q (w 0x35a40918121001a 0x1ab436c82d30d9e 0x1b1c36486d7088a 0x57c01d80210116) (w 0x44c29340218976 0x17844938899072e 0x18d45ed8a2b0c42 0x57c31a824902be)) (q (w 0x354085403b8aae 0xdd4022800b004e 0x17842ee859f0166 0x11fc4e2871e804f) (w 0x22e21f8a2b140e 0x2b60af86351971 0x9c40138d810115 0x154c04d803b015a)))))) (q (q (q (q (q (w 0x1d340af8635000a 0x19c422084c08077 0x6741ea83d708e2 0xb1c13a81c10c82) (w 0x22e0118cb90586 0x1d943f887150f42 0x57c31a82e5106e 0x10d20e1c0750432)) (q (w 0x19341fc8323068a 0x73c32c8675000e 0xacc5ae81250092 0x27ac10181c503ba) (w 0x62c0d381a50be2 0x9cc011895b0c52 0xb9407385bd04ea 0x86414c815f0c6a))) (q (q (w 0x23ec383400780ea 0x18d417287a50e9e 0x3604003404982be 0xec0e180ad0092) (w 0x1d3407b821900ea 0x16fc010815f0c6a 0xfdc58086d4800f 0x154c23c86d10da6)) (q (w 0x1b6201dc6210aae 0x18a42f385f10afe 0x121c503843f0076 0x1aec35885bd022e) (w 0x1d3400386c90d9e 0x840af863505ca 0x86404540079986 0x14e436287110f3a)))) (q (q (q (w 0x203c3f4875d102a 0xee0af863505ca 0x70450386410761 0x217c3be8723058e) (w 0x9d41398023100e 0x18d417280ad04f2 0x22e03a821902be 0x57c31a82e506ba)) (q (w 0x1b5c69d86b08317 0x34e40c586c7034b 0x1d3401d80070336 0x1e010815f0c6a) (w 0x1d9438a809b11f5 0x57c31a80f7106e 0x1d3403a8219049e 0x2a5a01dc5bf05ca))) (q (q (w 0x13b40f382cb0e1a 0x249c2c585ff0c06 0x11041ea85e10bba 0x1304261843f0886) (w 0x1c7a04dc63517b6 0x121c1e4871d0a2e 0x9c21f84c11112 0x18842ab85530136)) (q (w 0xa3c0af86350e9a 0x18d41728d668137 0x1c8442d88fa8317 0xadc086818b0ef2) (w 0x3dc01d809b05ba 0x18d403a8219049e 0x16fc0af82e50e9a 0x20ca01dc28f12c2))))) (q (q (q (q (w 0x130409a843f004e 0xec4118713090e 0x9e0af8635051e 0x111444483d701fd) (w 0x1fc438a88410077 0x57c31a88370eca 0x3fe172874d0432 0x1c7c09b84950e49)) (q (w 0x57c31a871b0e46 0x137c20941358aa6 0x111443a886b10e2 0x11e426083f107ee) (w 0x154c09a8117090e 0x57c31a86210aae 0x350c0ea8d50826b 0x1c8c09b87251a7a))) (q (q (w 0x1d3409a815f0c6a 0x1df447d419b85ca 0x121c260844510be 0x3dc07f81350336) (w 0x18d403a8219049e 0x3fe0af82e50e9a 0xf543388a1f1101 0x1304261844d0896)) (q (w 0x208c4188713090e 0x3fc3f688270ec2 0xb943a68219004e 0x25a013c15f0c6a) (w 0x331204bc5570aa6 0x1b642cc890f082a 0x2dc455085e70daa 0x14c1478961012e)))) (q (q (q (w 0x1b2424386c7022e 0x1b2435884871512 0xb943a680270d8e 0x2222013c15f0c6a) (w 0xd4c21f8b23160a 0x11ac28c89b70bc2 0xa3c66085571032 0x93c07b85bf11f6)) (q (w 0x18d410c88150eba 0x25e0af82e50e9a 0x86404b803b103d 0x205429c86c50e22) (w 0x9c40787e90eba 0x1d340028021000e 0x1e0af863505ca 0x1a1c41d8c5115a9))) (q (q (w 0x19e434e40218aae 0x17fc1ca854107b2 0x9e31a8cbd0592 0x17fc30183951531) (w 0x249c2c580268077 0x10fc26185e10bba 0x57c31a84c10886 0x24c0af8635153a)) (q (w 0x7dc2a985570c42 0x27a204bc2e50e9a 0x11e423d818f071e 0x3fe0d1811304be) (w 0xc8409ac31b0a15 0x68e16989028337 0x70e24281c18f06 0x17742c580270985))))))) (q (q (q (q (q (q (w 0x267a013c15f0c6a 0x18940af863505ca 0x7761388751039f 0x48423c83f7174d) (w 0xb4c4878c3f0226 0x130422180270f06 0x70c5158cbf03ba 0x1d3431085530042)) (q (w 0x86049815f0c6a 0x1d9a0e1c6911a01 0xe3419c800f002a 0x20e431e86710152) (w 0x70c3f88765106e 0x18a406085e30b36 0x110c0d3863505ca 0x1774289851f0882))) (q (q (w 0x9c465440a98bc2 0x69c5ad85e50152 0x314463c40a985ca 0x130405481c39076) (w 0x18d40af87a10e9a 0x2dd449040a99086 0x2d6c2f5883f17c2 0x13e424a883d09b6)) (q (w 0x2e7c05482d31072 0x18d40af84c1087e 0x210a054c0210386 0x89c57e82af05a6) (w 0x32a412f81c505ea 0x20dc172895b040e 0x110c26187f10eca 0x57c31a84c10882)))) (q (q (q (w 0x84c138895683cf 0x20ec28c89e30bc2 0x10fc1e481e7034e 0x1d3405484c10986) (w 0x842df815f0c6a 0x2a60f287a1173e 0x18d42fd8ccb1129 0x7940d1884283cb)) (q (w 0x1d9441b844303cb 0x7920f3c7a10fe2 0x2d6c0f38a05067e 0x1d9441b815f05ca) (w 0x2a40e187a10fe2 0x2a6010874d173e 0x70e26084731729 0x18d431485e70381))) (q (q (w 0x8617280210152 0x12145938cf30f61 0x19fc23b41c188fe 0x130c22184410856) (w 0x187c0af86350982 0x23643d287990382 0x24c05480210b7a 0x106442140218ec6)) (q (w 0x25e438a883b17b6 0x3fa054c74d0aae 0x121c50384c30886 0x18d4172871d10a6) (w 0xd920f2c0e702be 0x1d342a98c7909be 0x22ec5ed809683cf 0xf8c63c851909c2))))) (q (q (q (q (w 0x7f405481e503ce 0x57c310855703ee 0xb943a6807b00fa 0x243c2328b3a812f) (w 0x10fc0a38c008153 0x20e456c8c2e828f 0x89c600863883cb 0x18d4172862904be)) (q (w 0x21a20f3c0e702be 0xadc0548d550f22 0x1e0c17f82fd04e2 0x18a42f385f10bda) (w 0x69c0af863505ca 0x25c0f281e703e6 0x51c52f40978e9a 0x25c3d08707090e))) (q (q (w 0x45c029409782be 0x23645cf87070382 0x110c01340538b7a 0x2f6c3c18a2b0982) (w 0x1884049815f0c6a 0x1c72013c74d0aa6 0x51c50341c1885e 0x9c401381478382)) (q (w 0x1d342ab8553039e 0x51a013c15f0c6a 0x17c43c181e7034e 0x79401386290bce) (w 0x18d40af80530e9a 0x9e003802105ca 0x155c5a781dd0bc1 0x71c3d841478e9a)))) (q (q (q (w 0x2d6c10985e70be2 0x10fc1e481470092 0x1c1c24384c10986 0x14c04b80270f42) (w 0x57c31a874d01ee 0x1d8c00380210b7e 0xb9469888408043 0x217c07f84c2804f)) (q (w 0x18d417284450886 0x1304073848502be 0x1f40af8635090a 0x18d44ab404980f6) (w 0xb4c556405382be 0x21ac43888790a8a 0x9c413c89a316fa 0x7f4013804900a6))) (q (q (w 0x18842ab855303ee 0x17ec4b340498e9a 0x1514588877680f7 0x15ec03d884305a6) (w 0x111413c84c10c52 0x57c31a82e51082 0x1f62228c3080f7 0x1ec03e86390c51)) (q (w 0x57c31a82e50092 0x2bf4463404981ce 0x1ee13c815f0c6a 0x19cc2c9838f1639) (w 0xec03d8a710d4e 0x57c31a84850986 0x110c13a827304f2 0x34fc556407b8882)))))) (q (q (q (q (q (w 0x25e2ab886b05a6 0x21e4242807b0981 0x217c3be8841012e 0x9c413c89a316fa) (w 0x18d43108553039e 0x91c057409782be 0xd8c20585710726 0x222452e89570b9a)) (q (w 0x9e42e78b950982 0x20dc3b28841088a 0x2be0af80e70c6a 0x2ab41098c9f12b5) (w 0xb4c69583e31a1e 0x2184404887110f2 0x3fc22281c281ff 0x18a405785e70be2))) (q (q (w 0x39c02489eb012e 0x57c31a82e50e9a 0x25e0af8b288093 0xb4c2a289251559) (w 0x155c2a987a90f56 0x27545a540af8f4e 0x2bc31485f10f56 0x23dc04b87b105a6)) (q (w 0xb943a680490f42 0x8445380070c6a 0x2c2453c40498ec6 0x57c172874d0c6a) (w 0x262450d8878812f 0x1d3431a8a79012e 0x21e204bc15f05ca 0x1c8c6998a0700f6)))) (q (q (q (w 0x9e4403885f0efa 0x18842ab8553039e 0x1d3431a8a79012e 0x2b9203dc15f05ca) (w 0x1ec3d78989134e 0x18d4172874d14f2 0xa14419407b82be 0x57c31a82e515a2)) (q (w 0x2be2a2857a812f 0x179c2f88833105a 0x23c438980970c52 0x12403d88231062) (w 0xb943a68021114e 0x86003815f0c6a 0x12ea024c1a706bd 0x19ec09a40218042))) (q (q (w 0x9a451681990326 0x2584091875918ba 0x257c6be828f12be 0x12145b8407b851e) (w 0x3fe3ac8c2e812f 0x1ec147813592be 0x26c4086407b8042 0x51e0af863505ca)) (q (w 0x51c1098a190145 0x20f42f5883e8147 0x340cc414797d6 0x48c090840509e2) (w 0x8d463e4199846a 0x70e638886a8383 0x123a0e3cc710d3d 0x6c401941e59072))))) (q (q (q (q (w 0xce01e80eb010e 0x236a043c1c3038e 0x21c242886d0066 0x48c09081e5010f) (w 0x176a0e1c5570532 0x13d40ea41c790aa 0x35f20eac01306ca 0x75404341e59072)) (q (w 0xcdc63d408783ca 0x3a406382b50806 0x21c0088233019e 0x7042a985570386) (w 0x18a2043c1a30ec6 0x270c31a82e51a5a 0x31c4ef8830818f 0x66431a82e51386))) (q (q (w 0x70e68f88308333 0x68c0cc41d59046 0x68e22286ac8333 0x2ada063c1c1018d) (w 0x31c0ea41e5968e 0x31e31a82e50382 0x66406382d31ad1 0x57c31a874d010e)) (q (w 0xf1c4ed8c6a810f 0x16c1f18b370a76 0x21ac438808300b2 0x2584563812510c2) (w 0x260048c4e80b7 0x155c0af85fd00b5 0x1a5202dc74d0aa6 0x20cc415882d0596)))) (q (q (q (w 0x2f6c02d88310e26 0x8403d80870c6a 0x154c2ab8621000e 0x35b45da405b8e9a) (w 0x1ec043805b018f 0x28a02dc0070042 0x225a051c15f0c6a 0x6661388635130a)) (q (w 0x2f6c31a84fd1081 0x7045b881c28383 0x57c31a82e51386 0x14405141c397b6) (w 0x28e4b081250106 0x29aa0ccc0590331 0x14142d483331a2e 0x30c0da8cc509be))) (q (q (w 0x66409280e915d6 0x2f6c0e180a31892 0x24089815f05ca 0x1ec043805b018e) (w 0x2600280070042 0x258434f8ac71195 0x16c01981c680b7 0x1c03d808702be)) (q (w 0xce010874d0aae 0x2cbc4168ac710e1 0x1ec043815f0066 0x154c00480070042) (w 0x17f43b140338e9a 0x21c0af80330147 0xce003802100f6 0x43c083841f016d))))))))) (q (q (q (q (q (q (q (q (w 0xf601e80eb14ae 0x1742848a19078d 0x101437482b509b6 0x2f6c31a8235159a) (w 0xf402d808312c2 0x2b1c391403d82be 0x70c0e081170e26 0x57c172803d1386)) (q (w 0x21c0af80330146 0x14003802100f6 0x35b407f40098012 0x1ec04380090067) (w 0x1e25d8021000e 0x1732004c1c51679 0x8631a82f50bf2 0xf600680171931))) (q (q (w 0x4aa003cac5000d 0x257c02dc0170026 0x1d8c3a681dd000e 0x12144798b5a80bb) (w 0xd5c2b784910bea 0x57c31a82e50e9a 0x2e7c04b87b080f7 0x20e2041c61f0b7a)) (q (w 0xb943e188650eb6 0x16c043c15f0c6a 0x18d4172874d0106 0x44c003876302be) (w 0x31e4341405b80ba 0x3400b8c510026 0x155c312808700bb 0x1e5204bc0070e9a)))) (q (q (q (w 0x16f45cf8083023e 0x1e0c45b8bb88107 0x119421085dd04e2 0x18d417280690286) (w 0x4c3ad876680d3 0xb943c18bb9001a 0x28e043815f0c6a 0xb6405180cf00d1)) (q (w 0x1d8c041800500f6 0x1d34003863502be 0x20c314406985ca 0x16c04b806880f7) (w 0x13c463c885480b7 0x155c041c05d00d3 0x16e450640978e9a 0x18d43b1805d092a))) (q (q (w 0x11fc24840c385ca 0x30c47387c31072 0x1d8c0af863505ca 0x16e003805b012e) (w 0x1a3204bcae118cd 0x1d646b240c3845a 0x5c147895f018f 0x33e0cf828f12be)) (q (w 0x65c6b1405b80b6 0x41e0af81b681d3 0x18d4172806f0e99 0x25ec3a8406f82be) (w 0x57c31a82e50c0e 0x25ec05686ba832f 0x15dc0cb84d904e2 0x116c03785570aa6))))) (q (q (q (q (w 0x57c31a82e50e9a 0x1c02d81070ec6 0x175c3de406f8976 0x2f6c0af863505ca) (w 0x2b41ef889c815b 0x57c31a82e50e9a 0x26c28e40ad851e 0x154c30381fb0432)) (q (w 0xa3c31a874d0aae 0x86403a88fa8137 0x1d4c3e086bd0e12 0x41e0af863505ca) (w 0x2a438a818b0e41 0x2a614782b7057a 0x1b2435884870921 0x26c08380a905ba))) (q (q (w 0x18d4172874d01ee 0x26e12785bf02be 0xb943a686010c0d 0x243a054c15f0c6a) (w 0x2dc42f687c915e2 0x1ef438488a1022e 0x253c0af863505ca 0x18d4172809b0152)) (q (w 0x2b425d828f02be 0x1d8c002805b00de 0x4dc3e5405b800e 0x57c31a87cd0f7a) (w 0x9e43ad887880df 0xafc43c4027804e 0x18d40e788c704f2 0x1d6c3d0409b82be)))) (q (q (q (w 0x57c31a82e50f62 0x26e3a6809b0153 0x26c0fa8027039d 0xb943a6806f0152) (w 0xa6a013c15f0c6a 0x1bc5ad809b8bea 0x9e4538763004e 0x2d6c2a980af0f8d)) (q (w 0x39c22282790c72 0xeac3ca87bd0f96 0x1be0af863505ca 0x2df469f8aad10d5) (w 0x155c13882791346 0xb9434482b7039e 0x1d4408f815f0c6a 0x229c03783c11aa6))) (q (q (w 0xb943a680270ec6 0x265c42040a982be 0x18d41728b5b0bea 0x17d44c940ad82be) (w 0x2b41098b5b127a 0x2b433787a0815b 0x1d8c3a6806f0152 0x9e25d8027114e)) (q (w 0x29e469c808b0349 0x18d4172874d00e6 0x12ec013876302be 0x18d41728688804f) (w 0x5c051406f82be 0x1ce3a68625010e 0x18d43a687ff03e1 0x7240ff408782be)))))) (q (q (q (q (q (w 0x6740d086370c7a 0x9c4140826d0c76 0xb9415d82b917ee 0x120c156408b82be) (w 0x10cc260840b06b6 0x131427589eb0862 0xc5c04540a3888a 0x120c33e847d09d6)) (q (w 0xa9c260818d0392 0x394070826b044e 0x2fdc13880a301ae 0x24c0f8811f059a) (w 0xebc0af8635010e 0x1d342a986250c42 0x2ee4618844505ca 0x1d8c02d802700e6))) (q (q (w 0x2ab43914027800e 0x202469f886b0dae 0x1f3a043c55710c2 0xaf417a8087088a) (w 0x299408f806f056e 0x1cc5dc80270432 0x57c31a874d0c4a 0x9e003805b0ec6)) (q (w 0x1f343de81a30f95 0x21e4242849080df 0x339c42140739082 0x1cc2d7866f0b5e) (w 0x57c31a82e500de 0x18a424a893c810f 0x1f0c045c63505ca 0x21c2049c087120e)))) (q (q (q (w 0x16bc04540a38f26 0x30c42d7866f1072 0x1d8c01380870126 0xa72003c00700b6) (w 0xb944fa402785ca 0x1c25d405b8c6a 0x12e46b7874c800f 0x4ea045c007010f)) (q (w 0x2a600380938972 0xb9417f82571961 0x32c2056c15f0c6a 0xb2417f80bf0376) (w 0x18d417280f7058a 0x2d6c056874f02be 0x57c31a82e505fa 0x20ec0c88048815f))) (q (q (w 0x29c458086930d32 0x57c31a82ff04ea 0x178c30f82e50e9a 0x20f43b288370182) (w 0x1e8417e85e70bca 0x57c31a80af0bce 0x2d3a024c2e50e9a 0x230c48787ad0b66)) (q (w 0x2b43d882ff04e2 0x11840af863505ca 0x3860d38cb0815f 0x39648182d301fd) (w 0x269449341079086 0x243c24a8146826f 0x4dc3d8418b997e 0xbfc13888c30316))))) (q (q (q (q (w 0x11840af863505ca 0x124057807f16b6 0x33b2024c74d08c2 0x20fc057c9cb0642) (w 0x32fc2dd85b71076 0x10243b6869a826f 0xf2c1e786731616 0x63624284c10986)) (q (w 0x6462308cbf00b9 0x22c5ad87510b76 0x29c46814197800e 0x6660d38765106e) (w 0x2cfc28986531a01 0xbec13882731186 0x20ec0cc819d834e 0x1794060883d1602))) (q (q (w 0x11840af86350bc6 0x20dc0cb861f042e 0x2a402487a10eca 0xb943a680070116) (w 0x1c2308cbf020e 0x9644b882068183 0x41c0d38190820f 0x1d44172874d00fe)) (q (w 0x41e30f82b705ea 0x21cc580819d10d9 0x1ec43c088631386 0x187c172874d08c2) (w 0x6462f685f10bce 0x64455f84610315 0x1240cb80c1020e 0x1c045815f0c6a)))) (q (q (q (w 0x6d2024c2e50152 0xa411a842501c6 0x230c2ee810f0216 0xa3c136826b12c2) (w 0x14230804901da 0x2b45ad4049800e 0x2d6c2db818c8153 0x18d41628a710183)) (q (w 0x1df442f880702be 0x38e10b8215103e 0xbec13986410181 0x57c31a82e501c6) (w 0x207c3be885f100e 0xce2060c217042a 0x21d42a580e3884e 0x22ac2db8d23155a))) (q (q (w 0x41e3d7880910c2 0x1b5c06f82d316b6 0x84c060821910f2 0x2104045815f0152) (w 0x1d3400384b9103e 0x32c2054c0490f5e 0x34ac3098ac1193e 0x12e440f8809056e)) (q (w 0x21c42f388790e9a 0x2a42f688750be2 0xbf402480071082 0x42e172815f0c6a) (w 0xdbc06f82d317e1 0x86469586d71a1e 0x21e4438810b0426 0x1d3405485e70be2))))))) (q (q (q (q (q (q (w 0x218425c881f02be 0x1c02488411012 0x42e172823e8153 0x17fa0c5c15f0c6a) (w 0x159c339853d0822 0x13041e483cb079e 0x6362428a710986 0x2a4076886117a1)) (q (w 0x14a024c049000e 0x151468e405384f2 0x86444186c507d6 0x17c441080530426) (w 0x9e40328d590bce 0x1fac0af863505ca 0x205c5e840a9902e 0x2a43ce80ed0972))) (q (q (w 0x130a054c4b91902 0x113422586710796 0xb142fd8021168e 0x1d9441b815f0c6a) (w 0x8602985b10fe2 0x6466918d071559 0x6442a28427028d 0x1a8c0d3883b155a)) (q (w 0x37c09681030486 0x57c15b80211086 0x1d9441b88390532 0x1b245ad82150fe6) (w 0x14c10982170432 0x1d3405487a10b62 0x1c04580490b7e 0x57c31a87a10aca)))) (q (q (q (w 0x1d42010c2e50092 0x57c31a82ff04f2 0x280c2e5405385ca 0x40c1268199948e) (w 0xb943f38863025a 0xa6425c815f0c6a 0x179c2d8807f0b7e 0x351c09680de834b)) (q (w 0x162c126860f0206 0x40e15b829909de 0x662096cc43028d 0x57c31a81a50206) (w 0x16c410c807f0b7e 0xbd403285e70be2 0x14c1098215042e 0x1d3400380a90042))) (q (q (w 0x25fc045804905ca 0x22c02480a900fe 0x40e172874d000e 0x84c0af86350319) (w 0x24940c8418d842e 0x22a42d587ad084e 0x6343d880df16b6 0x84c15b85bf02be)) (q (w 0x1e643a787a50f4e 0x14c10c81030d76 0x12400380a90042 0x2bca0ccc74d0116) (w 0xdbc1f38bf10642 0x1eac2a28d0f034b 0x6642f385f10f62 0x86408187a70d76))))) (q (q (q (q (w 0x12e415b80530426 0x843a680070092 0x18d4172856480a7 0x121466d410382be) (w 0xf2c12241998c6a 0x28242e288890982 0x2d1c0af863516b6 0x1e9455d81b584fa)) (q (w 0x57c3a78799118e 0x8402981030c6a 0x1c04580490152 0x6920dbc2e50e9a) (w 0x37c2a28d0f05a6 0x179c2f887b10f56 0x84c10c86bb036e 0x14c08187a7118e))) (q (q (w 0x12e40af86350042 0x22c02480a90b7e 0x270a010c74d000e 0x21745e84053825a) (w 0xadc2038b5b0b56 0xb943a6807f01da 0x16fc15b840700a6 0x37e172874d00fe)) (q (w 0x1c41c840f0041 0x14e20380528207 0xbea096c2d30935 0x1de4401885b036a) (w 0x101c0c58b5b0b56 0x1d3431a80ed00fe 0x696172815f01be 0x4b4076886517a1)))) (q (q (q (w 0x57c0cc81a5025b 0x1d34054802101be 0x1c045804905ca 0xb9402940df8206) (w 0x40c06f85e7025a 0x16fc054807f0042 0x1c3a6808b0092 0x2b410981368043)) (q (w 0x57c3a6803116b6 0xc62308c810f7a 0x69c35b819d05f1 0x3434487883b04e2) (w 0x17bc2f4883f1086 0xc430f889f127a 0x1ef40af86350f42 0x320403f8765106e))) (q (q (w 0xc623082e50e9a 0x30140148b8d0879 0x31142ee826d021e 0x3b4014c28f1186) (w 0x21c42084610062 0x2d6c2dd805c8063 0x207c2fa879d102e 0x1ac2024c4b90f72)) (q (w 0x2bc3e44053857a 0x41a045ccbf0f8a 0x2b400e88790426 0x7bc15e82bf16b6) (w 0xadc0cb87cb0f5e 0x12425c815f01ee 0x1c01080870062 0x2a6172874d000a)))))) (q (q (q (q (q (w 0x33a2045c08b0d79 0x84c10c808b023e 0x1d3405685bb0b6e 0x22e0af863505ca) (w 0xa8c17d8241017d 0x231c08f8215042e 0x2be172874f0f2a 0x21c2045c4610115)) (q (w 0x7143c983390cc6 0x320c6918879084e 0x21d436b81ef023e 0x218440488ab0182) (w 0x84c10c808b0f96 0x2d6c05780ad0b6e 0x57c31a80f70152 0x21c01880490972))) (q (q (w 0x1d3400280070042 0x17d45dc404985ca 0x3b42308028810f 0xc404380491862) (w 0x160108007000a 0x32043d0855900c9 0x2d6c64d8aac8053 0x4cc4108d051032)) (q (w 0x1e7408f82bf0b62 0x1ee43f58817064a 0x16fc25c815f05ca 0x1e52018c2b70052) (w 0x792024c55900ca 0x1e943a787990452 0xaec15c8b5b0b62 0xb9401885590092)))) (q (q (q (w 0xc6014815f0c6a 0xb943ce82791575 0x9045a340498c6a 0x47c15182fb0452) (w 0x1d3c3cc8795118e 0x15645ad85b10f4a 0xb9401480310092 0xa625c815f0c6a)) (q (w 0x20ec018c4270321 0x69c00e87150426 0xadc35b82bd004e 0x18840af82e501ee) (w 0x1e843f988390c3e 0x17bc41f8c8100fe 0x1e842b285e91086 0x16fc0af86350f7a))) (q (q (w 0x76172874d0052 0x1f34013c7c30929 0x24f400e85f50bce 0x1aa00ec74d0052) (w 0xa60af82e500fe 0x109c01482130321 0x16b42d5883b107e 0x1c5442186c900b6)) (q (w 0xadc15e82bf0132 0x20e407685bf02be 0xa6640807f0fe6 0x9c46228237018d) (w 0x16ac41f87f31072 0xa417d8c8100b6 0x57c31a82e50f7a 0x1564076818a8053))))) (q (q (q (q (w 0x12625c87b900fe 0x64202dc05b0e99 0x6343e684270f6e 0x16b42d587c50f92) (w 0x84c10c86bd00b6 0x1f043dc80fd0092 0x57c3e187530f6a 0x1d3400e80290972)) (q (w 0x2d1a024c2b705ca 0x218c40580658452 0x1ae0af86350f02 0x1960af863500c9) (w 0x1b3442d803110a5 0xee2018c4e70ff2 0x192043c313062a 0x1ac018808712fe))) (q (q (w 0x2a4c10982550b5a 0x1fc1c8823f16b6 0xae415f80930ab2 0x18d415b8049057a) (w 0xa407685bf02be 0x1c0108005003a 0xce2018c2e50e9a 0x348c21389350f6e)) (q (w 0x16b42d587c50f92 0x84c10c86bd00b6 0x3f40cc88c70f9a 0x57c31a87c30f72) (w 0x1d3400e80290972 0xa7c655404985ca 0x47c31a82e51576 0x1d3401480310092)))) (q (q (q (w 0x1c0108005003a 0x1f34013893c8053 0x42a013c7bd0bce 0xf9c07140318c42) (w 0x343c1b786c900c6 0x151401882130432 0x1fcc41f884300fe 0x17bc2f488391902)) (q (w 0xa449e80270bea 0x142df801d01da 0x18d40af80070042 0x163b582e50e9a) (w 0xf6a003c61b0d11 0x81a00ec66d0d02 0x2122010c2a11632 0xda44e5402793ee))) (q (q (w 0x160028ba88053 0xc66968d191061 0x290a024c3cf097d 0x17c4439405b8a8e) (w 0x1a0a031cd291086 0x1dda032c0150032 0x9e440f406b8eb2 0x23c3a8408b8f3a)) (q (w 0x3400b868e811f 0x16d443440938026 0xbf204cc95d1056 0x16b43a140a985c6) (w 0x151c52840ad8e92 0x1d943f888dc815f 0x271c43b40bf906e 0x25c2ee858b0b36)))))))) (q (q (q (q (w 0x3142c2409795c2 0xc745bb40c18b06 0xa2063c321002a 0x2b0c15740298a32) (w 0x14c429581c50a7a 0x11d206fc4d509c2 0x16d462a40e38fee 0x3f62f883f7045a)) (q (w 0x272a002c005177d 0x6845e5410388c2 0xa60818028820f 0x28f2081c1530e15) (w 0x152c528410b8396 0x2b841ee80ae821f 0xa3c28c85e108ca 0x2ea4061810a815f))) (q (q (w 0x340098365002e 0x1ea2061c7511772 0x1eb2096c5b70b66 0x2764096c12d142e) (w 0x1f242f9886e8267 0x51c0994137933a 0x207c30b89f08317 0x1e4c42084d70c62)) (q (w 0x14e4102418d8c62 0x64612982130446 0x327c4388875031a 0x1431883030ebe) (w 0x6360c5874d1982 0x72c26b89f11025 0x6443df4197906a 0x213442481a7032e)))) (q (q (w 0x185c0c6884b0f46 0x1d3466080050316 0x330409b86288317 0x226c3e5418d825a) (w 0x18c43b5419190ea 0x63449c875f0322 0x62c13882910d52 0x2b9a0c5c74d000a)) (q (w 0x17ac439418d964a 0x4ce0c581330bc6 0x4cc4378a6f10ed 0x62c096874d1982) (w 0x267 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123158188638361),(3,274842336053589672308068581402),(4,6309281904905026920462),(6,1867911),(9,1867915),(11,1867923),(13,657604719695413264),(14,247617025176164643819313709072),(15,35667370358692378021806087),(16,30575955886101150665813847667498106894),(17,38688024574639534145527825),(18,70427603630808318149271692),(19,569520122640089334239401345086),(20,75264155684699498442244249),(22,7158129430352400441490),(24,136355683942519),(25,139103254831260),(26,136127569817955574348880391086603411529738),(27,36573252854964684002082833),(28,2028404386284037923464322595741730),(29,174245343525695838378603903915489141260354),(30,15302000656),(35,563003285842771994),(36,4722911471757045653577),(37,1094500068944953522),(41,5756032705081943482384),(45,129206375022737),(46,1121521663756058726),(49,16913350779),(50,126456924520550),(52,1121522213511872614),(53,1053967669748261038),(55,76171477058505060787896352),(56,7084067686645966045206),(57,343045834520620871689023027441173361066015),(61,2810185207629185456654910153324517471472058399),(62,136345952133207),(64,510089331044961640940181127230),(65,136901412896870),(67,60478441676814),(69,9150512902143969075257),(70,15033442369),(71,136351656190009),(73,15302098972),(75,188591534416776035576386540621267892790931874778669111),(76,133056343752823),(77,16912441403),(79,188591443028299071135387013085315495281164177337745439),(81,9150639005139001606187),(84,4722659249833994739744),(86,136354877857822),(87,616565172479444432945105264793),(89,65289816507427531120648328),(90,14832328853),(91,116560246309013),(93,846779546229465235),(95,27203930336646697224339496),(96,1099011914909302966),(97,4908922548937724527115379010945071),(98,116010960470195),(99,129205704016046),(101,9150454358654328242328),(103,16711606425),(108,963870386016215063),(110,819738700904062999),(111,5132029054275735256369435731910730),(112,3800385093794521276447),(113,5132063719318652533307442388762720),(114,16980410555),(116,7158165463545855164550),(125,1026944424327389378),(126,34760565381073157854027831),(127,15302353052),(129,7084252339176946802719),(131,127008760193063),(133,302089711708894155436793913375),(134,73450139594831816683872402),(135,1139547610426245325),(136,626464155521374663467902369824),(147,12483526811),(148,64080595611984007657504902),(150,133056343490679),(153,40213893525861085164271022085959057470),(154,136901748523164),(155,133056611958907),(157,1687630),(163,16242262139),(170,1008885483583037465),(180,1026906486611910689),(195,1116992773615968284),(197,42041744289247508070080489958866624574),(198,76171514204269011489194137),(201,873790146729820294),(202,873792345753075846),(205,15571148995),(207,195),(209,4612231007314721300512),(212,10847144912192706764806),(217,100067236438150),(222,1121502422637977753),(232,995398333932773533),(234,74962330004079380638908478),(235,73450914551737146571890862),(236,128654538793098),(237,1053944579198673062),(241,11677851755),(244,1099011915513651410),(252,20273120534894627207415057392918020118),(260,846779546028187787),(264,7158124910807975280774),(277,9298280542513307254996),(279,11289668611578937106450),(280,11289920813158069854226),(284,1094478076094660755),(285,102266796662930),(317,1116998270905163831),(340,3948040130970779901981),(341,8929232990774619725907),(367,616563959642325039907743424544),(371,105565600006207),(372,4612167953619255418909),(373,516155),(385,16980582593),(392,80273610948675),(396,194621209362531),(419,12027736550504451858438),(420,1121523315976560841),(422,1044962122311327951),(426,1035941177416278150),(428,1035945575865442438),(432,23021416385289583067742316379916531045688714461215),(434,1917034),(435,15839338695),(436,70126220951343373106135234),(438,139103993274569),(439,15839338672),(440,13490323593),(445,292673244745936277412493323424066473033754),(448,2028466291749516073564784185065478),(450,262473514573395310948597170186),(451,129206509478058),(453,113263389532298),(460,73446855664506345747865631),(464,129207784546474),(466,76171514159230816259342512),(470,1116946039942357079),(475,43526052404094756285038608),(479,36876591411786077027442719),(494,1026937277300465858),(500,1094477526070509718),(509,12470512451469814947858),(514,1094498968627724434),(518,16980484202),(521,1094498968359362743),(553,9335142501613433372873),(554,486447590205251631),(559,8412692696941886718105),(561,75264303285685782591512770),(565,1121523314298642585),(584,21269879237803231923121725635115089951),(586,16980467940),(600,138553499295900),(601,133605831188693),(615,1581102),(621,15705358563),(622,13282155690358707970088),(624,16242262243),(625,16242229475),(626,4722929496601251242044),(639,4243233079294843084879),(641,8412710712440176263344),(650,9335079443521531822237),(656,9150648036531136757960),(663,486447588594638895),(667,76473229069259516830630032),(668,113259361722383),(673,1639378441399312428),(676,1139547611231740120),(678,138554371817693),(685,14352066847185631297582),(714,1427416492866919709398011996156749585058431042),(715,139103993299061),(722,136355885498580),(724,138555110105300),(739,316950433490470847659435851833),(795,14351864145614343323654),(796,316949828105088726471392100374),(805,14499591230488700059682),(807,14794739135668052885538),(808,14499591248083033849922),(809,3187043),(810,12886392895),(813,3186995),(816,1008892084880662555),(819,80273610948638),(821,3187015),(822,14647165200672710262850),(824,14942313105852063088706),(833,1035908187906162790),(834,3187027),(848,1053922586415644778),(849,544971292731129894),(850,517963990832963606),(852,16980123835),(854,563003285842886688),(865,4353823459647710224415),(880,1245208),(898,837771247530205330),(916,1099011914909532372),(917,12215238719),(934,1425454),(936,1490998),(938,56221544654215406439940154),(939,864771402066083904),(940,1867955),(945,1753174),(947,80273610948698),(949,1835104),(950,4501487489728901693519),(951,601677549331045399357613891615),(953,121509995192496),(959,4501487489178541875226),(961,2064508),(962,3948017612972643278879),(964,12886327359),(1005,5030498142553058194953785724846112),(1021,125908444364911),(1042,1117015867252736089),(1085,1026942225639678146),(1086,4464607518978239905862),(1087,33247747651866065744683025),(1088,38688024583651682209234961),(1091,105565331505215),(1093,4722897968104921874491),(1094,63775338472160867306135583),(1095,134156727795924),(1096,15839617219),(1097,1058448728514674830),(1099,1094478076094898346),(1105,136354878636151),(1107,136353804632183),(1109,136354878374007),(1110,33249407921889691860066318),(1111,123158188392481),(1112,8965991420966902775942),(1113,282280554095039643588122443794),(1116,4612122903329330626591),(1117,139103993397456),(1118,136905037242544),(1119,129757943177423),(1120,1044962122311065775),(1121,1121523864993988761),(1122,139103993348298),(1124,136905573990601),(1126,7969714099905478328377),(1128,12483739711),(1129,138550948356154),(1130,1008911882130563130),(1131,138553499058305),(1132,133053121749079),(1135,9335079445721964413122),(1136,1040432131049119787),(1137,1139536612692541596),(1138,549499634860204106),(1139,16980418780),(1140,1135043459901522039),(1141,1117005969500332110),(1142,105565599711295),(1143,819735405792378934),(1146,1040432131183337622),(1147,9150593984536427307062),(1148,1121530462063755417),(1152,14315123807345938333762),(1153,16980082875),(1154,16980418748),(1155,1117010367815278650),(1157,136351656632350),(1158,4353823445353052389407),(1159,1139547611231617208),(1160,16309330098),(1161,103366643826827),(1163,1062978718233223343),(1164,12349497464),(1165,1116998272918937664),(1166,1117015865104982112),(1167,1013416031648415901),(1168,1139547611231699122),(1169,626468993438311981215732400184),(1171,1135044010932404326),(1172,15034073175),(1173,1139547611231748312),(1174,128105319424030),(1176,138555109933185),(1177,136354475286558),(1179,136354475802753),(1181,15302328503),(1182,15704998011),(1183,136354811527287),(1184,1044962120432017583),(1185,1040432130981970062),(1186,126457662529566),(1188,128656685785118),(1189,139104933011684),(1190,4722929497701970985022),(1192,8929061886975671803965),(1193,9187347846252058787993),(1194,15503745190),(1196,16309330130),(1197,4058499894839288782862),(1199,16711983288),(1200,842274297670213779),(1201,14564270256),(1202,138553498763357),(1203,4464404833902378024992),(1204,4612217503663067455550),(1205,38690090871222504845148185),(1209,6530642832140206948366),(1210,4722803382616336891921),(1211,38690238463185095320100893),(1214,16616688715103144019930474951534026758),(1217,35665599327128518891135001),(1218,6973445756352803045408),(1221,70729761082542005487648815),(1222,9298028310144627376284),(1223,4722911482202070376473),(1224,9335110972568355045570),(1226,38690238463189493366611997),(1228,139103993348266),(1232,139104597401820),(1236,9298275959189354577950),(1238,6973418733105569939482),(1242,282280555275775397087943393298),(1243,136905574113464),(1244,1139544860908855483),(1245,9187505493132019597506),(1246,391843957598208031),(1247,139104060407869),(1248,33248374904215516744073233),(1249,16913416315),(1250,139103993299132),(1251,302093037177474007727421743159),(1252,343045836467885719060601924496988337078303),(1254,1139547611231781084),(1255,1116992773347090489),(1256,1121502422369714342),(1257,4722659249284238778385),(1260,70729761289710887150469182),(1264,4612235522460495913022),(1265,136904701509808),(1266,869298094524833945),(1267,414381198463688735),(1268,2028466291749516060052333485178886),(1270,3948017612972643049501),(1271,9298212983021070164176),(1272,36876296263881448235851818),(1276,1099011914909311159),(1277,106115221422225),(1278,4353827965996116664345),(1279,4058720588815631785998),(1280,4058720588815631900689),(1283,4722803382067185057821),(1285,67706708771828323725033504),(1286,8633913966403424993342),(1288,869297544769020057),(1290,1139516820946133145),(1292,941322697374924832),(1293,4722929497701635285054),(1294,9335174031759432679633),(1296,37783433278374451018612767),(1297,4722803382616941142045),(1298,1013416031648415897),(1299,4243030392569445408790),(1300,4722915982504236867646),(1303,4353827965996116467737),(1304,562985691509030944),(1305,4501419935184131153951),(1306,70126220951341723301773506),(1307,4501415414540529909791),(1308,136905574113496),(1312,9298276039463033012434),(1314,4722803382616940863513),(1316,4058644027621698166801),(1317,16912490593),(1318,414381198463688733),(1319,4464548950739855573017),(1320,136905037242576),(1321,74958123619489625907322912),(1322,436884901674221593),(1324,1121530462130938039),(1325,1867947),(1327,436899747295928352),(1328,396364600662482975),(1329,623996737923572748113918222368),(1331,4722897966455654572094),(1332,4722915986902551748670),(1333,1135035764528775372),(1334,5030592243527460656241649041981472),(1337,1121529913381945557),(1338,4612167953620597465117),(1339,126457662529583),(1341,4722915988552020377655),(1342,4929066279031579971573345310703642),(1343,76171514168239667063529680),(1344,616563958609284838938263388192),(1346,648571678695759951),(1347,4722915985253485494327),(1349,62870636450404142815084604),(1351,544983389170819097),(1352,4464630029828476887065),(1353,4722911481653858361406),(1357,4722897970854976380990),(1362,616559428347356915480281186364),(1363,4612235507615209349149),(1364,436899747295928349),(1365,7785075497090016829519),(1367,127008761372873),(1368,106115489857681),(1370,1139544311555875029),(1374,127008761258150),(1376,73450951463264434129584322),(1380,1058449279075721355),(1381,9298212982471314383049),(1382,1094477526137757862),(1385,1139539912301224081),(1386,1044962122311057582),(1387,139104597278925),(1389,1008927826257715356),(1390,9187505488733838868674),(1391,74961887282221612415172670),(1393,1121502421899804825),(1395,1121523865061171353),(1396,1089974476467519658),(1398,76473229105300411766177986),(1399,436899747295928345),(1401,1062978719843991756),(1402,1094478076094898330),(1403,76472823227382396752470203),(1404,626472924476854022259514900667),(1405,8966153550553824026798),(1409,4501550554418611232830),(1411,297140974714950986839901093940),(1414,1121529913046393045),(1415,1121530463137759433),(1417,9335174031210079502548),(1418,73449401725068866288173190),(1419,4243161012903637934105),(1424,106115490054193),(1432,34760565381070958293868591),(1433,4722803382066648186909),(1434,4612231007314720849945),(1441,8412728729037172129949),(1443,122105197422654854925770786),(1446,125359359230045),(1447,1121524412534538294),(1448,1982578),(1449,792729752825897095),(1450,15839617252),(1451,4611978784841914384401),(1452,1058470171071824010),(1455,74961887345323140261191880),(1456,4501487489728901668890),(1457,702614870398582801),(1458,563016481593212990),(1459,36876296263881447094837295),(1460,8523269561548874842287),(1461,8966135548799832473746),(1463,1040432681274695830),(1464,21270122658906427958772734726001393690),(1470,15369437304),(1471,8596714223584733315110),(1472,125908511481958),(1473,1876176),(1474,36876185380734129878220847),(1475,8486511133003174240295),(1476,136904701657254),(1479,139104932602040),(1480,9335174031210079281335),(1481,136905037054153),(1483,968374537145409671),(1484,53332354015257),(1486,927843788289327131),(1489,37782990610577471851446327),(1490,927847080649941007),(1492,30),(1493,562999986703556637),(1494,15302017114),(1495,15302262959),(1496,516151),(1497,1491007),(1499,16309330134),(1500,1523770),(1501,7158183480145401471146),(1503,1572928),(1505,1135043461848514738),(1506,1572927),(1507,8523413693231168536710),(1508,8486466149785069477952),(1510,85768014356507),(1511,38689205305889432191344657),(1512,15302320278),(1513,9150287705671201398812),(1514,1116976276981891161),(1515,100067235807295),(1516,38690238458675444352000025),(1517,138548934877277),(1518,9297861645066738270240),(1520,1139547611231781052),(1521,819735405792378943),(1523,1058470170803527855),(1527,125356876382362),(1529,8265100726655300206736),(1530,963872035351486494),(1532,1026937277300359313),(1533,74960116007477669003771934),(1535,8560117965864955469854),(1537,96768768655499),(1539,4722803382067185049629),(1540,129758144315435),(1541,562982392370028573),(1542,4722915986902551584815),(1543,3947882487389555646478),(1544,106115288473654),(1545,4501487493027436552234),(1546,12953460782),(1547,9298086833846011830353),(1548,7600761199081552486428),(1549,1058471821681737932),(1550,129207986045134),(1551,15772459214),(1552,1876144),(1553,9298194954321929101383),(1554,1062978719843827886),(1555,4501523517975896342554),(1556,125357346119822),(1557,15302254734),(1558,1884262),(1560,2031736),(1561,9298249001915302977622),(1562,1058470171273412785),(1563,1441967),(1564,1581231),(1565,85772310077578),(1566,1523775),(1568,1581119),(1570,968375087236792473),(1571,516143),(1572,9298276039463032807607),(1573,1135043461781430389),(1574,138555110080629),(1576,227),(1577,1026927378876678278),(1580,1094477526137757831),(1581,125356675096726),(1583,4464630029828476837910),(1584,8634121186418619629703),(1585,136904701575352),(1586,136903694819512),(1590,302093037140562511778227478578),(1591,563003285641101342),(1593,3800308532600855977998),(1596,1121523315976356014),(1598,138555110088882),(1599,9298253493974353764530),(1600,14429143118),(1601,549472143847800858),(1602,4058499894839288782865),(1604,85765866643483),(1605,481917598943272974),(1606,6862891406993494630427),(1607,1139547611231748280),(1608,1008919573410086987),(1609,3947882487940049616922),(1610,102266795712559),(1613,1139541011677962287),(1614,33247636971401623487373329),(1616,4501550554418611232827),(1617,3947868970543292342289),(1618,73148645811492583603830831),(1619,127557241938065),(1620,35666521691354353029660703),(1621,549472143847866394),(1622,6530723898583639392287),(1623,38688024583653881769353241),(1625,4543737652899440944576460583747615),(1626,174244844983934069192142341494551947198486),(1628,38688024556625135636045841),(1629,532543),(1630,5050775591933961418683076454088736),(1631,16711983320),(1632,128656685785135),(1635,414381198463688730),(1636,409860555399315482),(1638,4612122903329330561041),(1643,117656133787734),(1644,18112881625604793252998857081160564753),(1647,797205857883873312),(1648,1121530462734844057),(1649,4722659249834733010976),(1650,576527830432464955),(1653,4501415414540529975327),(1655,4501550554418610970686),(1656,576525630872182843),(1659,9187573052624927637678),(1660,3984978655114472939567),(1661,38690238463185095655907388),(1662,4501523500931586908202),(1663,15772237994),(1668,76473745672681269715656898),(1672,963870386016665623),(1673,4929066279031579858982802790244383),(1674,3578961118364319547423),(1677,64684283546847403920375894),(1681,127007083331729),(1682,4058639516323945988113),(1683,1089999766509469807),(1707,15369650290),(1708,128656685883470),(1709,995414823251222560),(1715,4722884457306039967806),(1717,9335083948771232022684),(1718,139103590678684),(1719,13825335343),(1720,7084126219145658695712),(1721,70726883345413465476415518),(1723,1134986277444886544),(1727,70426644183922809598623774),(1729,569517707998579937309006938246),(1731,37783396470472290853175351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067886 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c26b8b7f0319 0x21b443b8873031b 0x4b4660862d0f62 0x21220c8c9310522) (w 0x212c3d1884d031a 0x4cc49882910322 0x3304002812d0316 0x13cc061412d8e9a)) (q (w 0x30e09b84e115aa 0x230a099c13713b1 0x1d8c3d78291169e 0x62e46c85ab0b6e) (w 0x4b427c80050266 0x6343548004831b 0x21cc2db894c831b 0x296a0c8ccc10f56))) (q (q (w 0x65e56a8ae909e6 0x33040c68a9b0321 0xb3c0cb418d8e9a 0x13e40c5818c8323) (w 0xc220c5c005025a 0x47c64182b712e6 0x1d1c41f829100fe 0x72c09985b110ea)) (q (w 0x330400281370f92 0x21bc40e87ad0e9a 0xaa441f41338316 0x4cc0c887210e8e) (w 0x140c5881d10de 0x2a1a099c12d09c2 0x212c3d1884d0bd6 0x4ce3a68cc10266)))) (q (q (q (w 0x4de439830310e1 0x30e09680c30e99 0x30c31883031081 0x24c2061c0050266) (w 0x18b440680298052 0x4b427080c30317 0x42c39e40c38266 0x21341168617106a)) (q (w 0x30c42587a30f7e 0x2102061c1330e9a 0x207c39189330552 0x18b40c581370606) (w 0x30c0c881330c62 0x62e00284e1025a 0x62c3fb86a90051 0x138409681330186))) (q (q (w 0x1d640254029800a 0x30e2d88c308097 0x30c608412d8ea2 0x262c181812c8187) (w 0x1e82096c0050e9a 0x2ccc099c8410b62 0x1ac20c5c98b030e 0x4b20c6c15302ba)) (q (w 0xc0c618412d927a 0x4b6002812d0c62 0x64643885f11081 0x4b600286a90259) (w 0x31ca0cbc7590809 0x1d343a8805d0a72 0x257c57182230426 0xba442041998522))))) (q (q (q (q (w 0x1f2c43888790e46 0x30427b8758833b 0x664060cc511786 0x6660968029000a) (w 0x1d343a88c7300b9 0x5d416d83090426 0x257c3a6817f0a72 0x140cc812d0522)) (q (w 0x17044ca8794834b 0x125c0ce84c10b62 0x62c4c58c171832 0x5d40bf81a5127a) (w 0x1d3400281990296 0x62e0968a4b025a 0xcd427983ef14d5 0x1ac11181998662))) (q (q (w 0x6a0cec2cf061a 0x4c09d849712ea 0x24c0b48017001a 0x257c3c18ae30446) (w 0x5a6002819d0522 0x30840cec75918f9 0x2f0c0cc8758834b 0x6960d2822318a2)) (q (w 0x6943c1862d02d1 0x308407f4169800a 0x6d60318628834b 0x6de3d885b110f1) (w 0x1aa0ddc1750349 0x5fc0dd83050332 0x4b4014800502d2 0x1d62014c76b0316)))) (q (q (q (w 0x16bc3b18c451ada 0x24f461886310c52 0x33041458a150606 0x4b6002874d0052) (w 0x1aca0b4c17f13f5 0x24ea0c5c18d16c6 0x63614581690332 0x4b609680050052)) (q (w 0x6663dc807f0e5d 0x1aa010c1cb0041 0xa40c682d1120a 0x303a014c12d000a) (w 0x17cc01082b71642 0x3104014876a8043 0x13d46124029800a 0x15146288c24825b))) (q (q (w 0x4c56a8682831b 0x31cc0ddc00d002e 0x314461284f50abe 0x84c395874d0ea2) (w 0xc3c3a681690a72 0x20620e0c0050052 0x8b4639881d03ae 0x208439b87111816)) (q (w 0x84c3a687b90f3a 0x26e04d88d28387 0x18a20e3c17505b5 0x16c436b41cf8e56) (w 0xf4c1608cbd0d76 0x7762618c19182e 0x1af43848bcf0f79 0x26c4b2862903ba)))))) (q (q (q (q (q (w 0x52c0e383090386 0x5fc0c6874d0a72 0xa439581c102ea 0xa40c68a4b000a) (w 0xe540ef8cd88387 0xa9426184c10822 0xb0424b86030c0a 0x2e74362818d1042)) (q (w 0x1ee43f488150e22 0x70c30d86210ab2 0x5d40a580290a46 0x1cac3a681c102fe) (w 0x7144d641c3800a 0x2e1a0e3c5370612 0x84c182820501c6 0x151441a85f5038e))) (q (q (w 0x15643df87a30606 0x84c4c640e39026 0xa941518039040a 0x38c42885e90582) (w 0x1e8c3fa8769108a 0x204c2ac87170f7e 0x1efc38b873d022a 0x5d40bf85390386)) (q (w 0x1cac3a680290382 0x30c3144039800a 0xe40c682911262 0x26c00280290e56) (w 0x6ea01cc029031a 0xe2061c4f50abe 0x18a201cc74d1ade 0xb3c07f40e38266)))) (q (q (q (w 0x5fc111830d1842 0xb3c0ba830c822b 0x307407f417f834a 0x1a141fd41a598a2) (w 0xec48080030b1a 0x11e42608409070a 0x45c1ea83d7008e 0x28440d240039666)) (q (w 0x140148039008f 0x2d6460e8a5a8377 0x70e56481c198a2 0x5fc0dd8301034a) (w 0xe601c80050052 0xaca0bfccd71065 0x1d620ddc1c50226 0x1c5a096cc51025a))) (q (q (w 0x311425d41c7829e 0xa401c828b025a 0xa2c0148047000a 0x2c0a014c0050072) (w 0x229c61880398aa6 0x24f4181876b06ca 0x20d40e58a36808f 0x4b642587bf0e7a)) (q (w 0xd942de862d1819 0x24f43a887831772 0x1cac3a680470ec6 0x4b400280290972) (w 0x11e15b893d0e9a 0x24f4618803906c9 0x229c395874d0606 0xa425c80050606))))) (q (q (q (q (w 0x2d9465240398ed6 0x2ee41b280c10aa6 0x84c1118c310f06 0x5d44f2830d0522) (w 0x26a422280728183 0x52c498806f0982 0x1d8c184830d0522 0x12e403d406f8972)) (q (w 0x1b6203dcba90316 0x4dc3e6874b1946 0x88c03d86310c5a 0x259449e806f0426) (w 0x4b625c87630182 0x302c116876f10dd 0x1f1c439871f0582 0x154c41e87450f56))) (q (q (w 0x1dac060812d0c36 0x14395874d0072 0x1d9a01cc0470052 0x4c006801719f6) (w 0x309431684f50a7a 0xadc04d8c510f06 0x7141c38096808f 0xe40c68046812f)) (q (w 0xa4428c8bfe808f 0x1d2c4d48c6f0e86 0x11e023876a8183 0x31442ab80c31849) (w 0xa4445389310c52 0x1d340ba89e5061a 0x63404d84b90e56 0x11c01480050072)))) (q (q (q (w 0xa4404b8c9c8187 0x1ec43a588430db2 0x18b449887cd10ca 0x84c111807b0c32) (w 0x26c25c876300de 0x257c02e406f92ca 0x1f6c08f81f880bb 0x29b411380e714a6)) (q (w 0x62c060805d06c2 0x26c25c876302d2 0x155c312861b12ca 0x63402380c300de) (w 0x1d340148039018e 0x1d9a02ec0050e56 0x3400b8093180e 0x309422284f50026))) (q (q (w 0x2ea41488c511862 0x1d34037861b00ba 0x31c25c87630e56 0xa40028039031a) (w 0x2e1a02ec0c3008e 0x1d4426895b19ee 0x32cc365821307ee 0x24c414881690612)) (q (w 0x14395874d1436 0x16f439e8851106a 0x75c155406f8f46 0x1ee41a83091966) (w 0x212403d82711969 0xb04037861b0aae 0x198438b80e70b7a 0x1e8c3df873d10a2))))))) (q (q (q (q (q (q (w 0x26c02380c300ba 0x14395874d031a 0xe401484b90ec6 0x1b240ae8a528073) (w 0x17645381ce808f 0x1be00286a90071 0x1d8c2de855313c1 0x18c3a883650f06)) (q (w 0x12e4395874d00de 0x20e40ce407b8052 0x1e0c31485e71386 0x25e0de88a71262) (w 0x1401c82910269 0x26a44e483608183 0x30e0c5806f0e56 0x17601484b900b9))) (q (q (w 0x26a453185e7008d 0x1740bf818b12ca 0x1cac03780970182 0x1401c81150972) (w 0x219407f40478052 0x12e404b80470c5a 0xe4002872b0052 0x312c52d404780de)) (q (w 0x89c1578bc30b9a 0x1d8c6188445121a 0x1d445d4827118a2 0x17616781bd1422) (w 0x155c02e806901fd 0x11c30d86250e9a 0x1401c84b900de 0xc36340698052)))) (q (q (q (w 0x1fb441388231062 0x30c38987391066 0x1744b2818b00d2 0x11c30d86210c4a) (w 0xa425c83af022a 0x148c0378039000a 0x24ea001c76b00f6 0x141458a151ada)) (q (w 0x244c09240398006 0x32345b840478562 0x26a439c405d8922 0x312c27240698972) (w 0xcdc41c895f0e52 0x1e0c49d8c5109ee 0x1be14589e5056e 0x1eec03dc2c11979))) (q (q (w 0x2ba04bc7131066 0x1b4436980af818e 0x1c74057871e8183 0x162c429803a815f) (w 0x2b9c2ee8519124e 0x130418a83f3087e 0x2ccc1eb847b08f2 0x154c06080af022e)) (q (w 0x12e404b805d0aae 0x257c0b4818b188e 0x210a04bc09b0516 0x25c3de871500f6) (w 0xa2c0b4818b0136 0x1ec3ac895280f7 0x12e4037828b12be 0xb041138d1280f7))))) (q (q (q (q (w 0x1eec0ea80979816 0x26c02e87131066 0x1c940d1872280bb 0x21e404b87ca815f) (w 0x13041fb844510ea 0x26c057811708f2 0x344c619803a812f 0x2ccc113844b089a)) (q (w 0x20c460582c10d5a 0x20cc3f688270f76 0x1742a980970e26 0x294c411405d8136) (w 0x1760c58c4700ba 0xa2c0b4818b013d 0x43415b8a7c812f 0xea04fc5e7046a))) (q (q (w 0x27c61981d50aa6 0xf5c23c84c10812 0x1c4c08b85e71666 0x20c441387ed1066) (w 0x258404b86c71046 0x5a40c5807b00ba 0x1bc4b28ba90516 0x1425c8003188e)) (q (w 0x24ea014c0290072 0xa43188b7d0516 0x1dac00280030516 0x56437340038e9a) (w 0x5bc36e400582be 0x33e409d402982be 0x14f42a283651772 0x111c31c40398c26)))) (q (q (q (w 0x2e3a01dc0db0c52 0x16bc618405d851a 0x31440cb406f8ec6 0x5c5d6407b802e) (w 0x311c01d80979072 0x2f4201dc06f0ec6 0x2094314863901ae 0x1bf42d786ef0dea)) (q (w 0x12f40f580030dda 0x12e4623805d0076 0x564370403b9752 0xec057cba9013f) (w 0xee25e81eb0006 0xac44898c3b04d5 0x54c36d40c18eb2 0x59438040c382b2))) (q (q (w 0xd92061c0c30dba 0x154c6288a5b1332 0x612063c4bd1ada 0x43618583090446) (w 0x24ea063c0c70075 0x248a08ac2d5120a 0xb5461883650a8a 0x12e425e8003104a)) (q (w 0x18940f5811504e2 0x174063803b0aa6 0x841b2403b977e 0x1bac227881e8043) (w 0x35b45a684c0818f 0x2b4c3574125897a 0xf4c618844f0df2 0x2f541548b330792)))))) (q (q (q (q (q (w 0xc0928bd3018e 0x17602e84bd03d6 0x1cea092c5f116c1 0x4b63a4844f140e) (w 0x1b7209ac6dd051a 0xc02e8701025a 0x4d45c784bd03d6 0x7ac001805d0e02)) (q (w 0x7ac00180c3097a 0xb54481405d897a 0x130423f80388187 0x1f2a01cc2d5012e) (w 0x113c438412d889e 0x113c61841358df2 0x30c01c81698dc2 0x12f40f58003051a))) (q (q (w 0x113c357403980ba 0x130c06383d30dae 0xe408a40c38982 0x7ac001809f00ba) (w 0xec5df8ba9097a 0xee367803c8073 0xf626084850f05 0x18942d78073120d)) (q (w 0x113c43c405d8852 0xa340b440738dfe 0x7ac001809f807a 0x4b43724115897a) (w 0x5a6640880e825b 0x2bc08ac115012d 0x5fe25e81eb0006 0x121441984b9182d)))) (q (q (q (w 0x13720c2c4c50982 0x317c2ca80370d2e 0x21e41eb80db0ca2 0x35dc37f880b10c6) (w 0x13041c98481090a 0x1a402e8629098a 0xc0c284290976 0x17604d84bd03d6)) (q (w 0x1cc25c84850185 0x7ac001805d104a 0x121460b405d897a 0x24ea034c4c50982) (w 0x17602e818592be 0x24ea0b4ca8502d1 0x52c0bc805d1072 0x5fc086817f0616))) (q (q (w 0x17625e81eb0006 0x43625e892902d1 0x434262818517a9 0x5a625e81eb0006) (w 0x5fe185817917b9 0x10fc5ea8cbf0181 0xc0b4817902fe 0xc2c02e84bd03d6)) (q (w 0x30c242807280bb 0xc034818500e7 0x17411184bd03d6 0x614412405d8612) (w 0x12f43c184850982 0x174060c4b9012e 0x17625e81eb0006 0x2ac2086c10d0989))))) (q (q (q (q (w 0x13040868bdb02f2 0x12f40f5800317aa 0x1a2086c05d051a 0x27c086406980e6) (w 0x17425e81eb0006 0x209401e809680e7 0x17414680730972 0x2bc25e81eb0006)) (q (w 0xf625e81eb0006 0x1fc2ac8c250041 0x31445dc813b09ea 0x3040f5893b1752) (w 0x8625e81eb0006 0x1b8438d8bd916f9 0x84167893b0f06 0xf425e81eb0006))) (q (q (w 0x7ac00180af022a 0x5b436e4021897a 0x564357403d82ba 0x208a01ec03d0d66) (w 0x1c4a02ec8410b5e 0x1b22039c7230b5e 0x8204fc81100f2 0x8601c8bbf188e)) (q (w 0x5040a2842301a5 0x2be3ac89208073 0x82060c5451849 0x1d6463f40d385e6) (w 0x4561d184ac821b 0x5063e285ad0f95 0x5163e681cb10e5 0x4c0cf800d18a5)))) (q (q (q (w 0x5b626d8c4882d3 0x5fe00b819313a1 0x24a0aec15d0075 0x16b442a40938e36) (w 0x6362d7882c830b 0x21c20cbca0b0f95 0x93c06e41bd8b5a 0x73e1698bb881bb)) (q (w 0x324a0eac3311595 0x17c460941d785d6 0x2ee05e80ba83bb 0x25aa0f2c5bd1951) (w 0xb8465741e78b5e 0x7c6171888083df 0x2e12024c6310091 0x17a44bb41f38be6))) (q (q (w 0x7de2f689c683eb 0x31ca0fcc5f31819 0x156469241fb85da 0x8e0ad802283fb) (w 0x42a0ffc15b1971 0x1564101410b8be2 0x85e17182f8840b 0x37a10dc62d09c9)) (q (w 0x30841d240df8a46 0x79617781e4843b 0x7ca114c2eb144d 0x16f40fb41f385d6) (w 0x42e175810a83ef 0x140a119c2e51a29 0x189c003423d9842 0x8fe1978bf2800f)))))))) (q (q (q (q (q (q (q (w 0x27fa0c6c18d10e1 0x1e635e87b900f2 0x91636385af0dad 0x1d2c37f8c23145d) (w 0x92618f8582848f 0x2464006801302fd 0xa344af85bf033e 0x9361758a0c82ff)) (q (w 0x94e0d6895516d1 0x95642485551025 0xdc402242578c52 0x91e1238832808b) (w 0x62c36581c70e79 0xc341098ca28317 0x195c00081a8838f 0x6a60c7864b1166))) (q (q (w 0x6a427484ed08a9 0x81c0f082430372 0x72c645810b03ae 0x20620d4c11f0aa6) (w 0x9943aa41b98aa2 0x492077c0f101de 0xbac0d441e18232 0xa439841a980fe)) (q (w 0xafc5274005800a 0x96621085868487 0x346a004c0090569 0x222c408426981da) (w 0x40c398426b8f72 0x9b61ff85868207 0x40c0b5815f0e01 0x9ce0af86668207)))) (q (q (q (w 0x9d63e9815f0e6d 0x1a82139c2730ead 0x1ee213ec6830a9e 0x1f4a140c7c50aaa) (w 0x6e443342859792 0x153c2aa881a8373 0x12cc25641b98372 0x1d040af87dc8513)) (q (w 0xa4610989d2851b 0x1b2214dc0b70211 0x1674136429d83e2 0x14e02986bc84db) (w 0xbea14fc459197d 0xdac1aa405380a6 0xa8e06e8d108543 0xbfa021c04306ed))) (q (q (w 0xa4c4af42a5939e 0xaae06a8108854f 0x1eaa156c54515e5 0x72c10242b98b62) (w 0x1f1c4f68708840b 0x49215dc7bd0f72 0x1ac2161c745179a 0x1cda162c15b02a2)) (q (w 0x299a163c73b1ae6 0x16b440c42c98b62 0x16b441d42cb903e 0xb661f88a32859b) (w 0x1f943738b350fb1 0x8fe11f811485bb 0x20f2170c5bb14cd 0x1cf2172c13314d2))))) (q (q (q (q (w 0x212c64882e993ce 0xb94061c0c305db 0x28c43eb42e585d6 0x206c65186c485df) (w 0x55439e43058e6e 0x280201ec03d0de2 0x219a0aac55106fe 0x3863a287ab01c2)) (q (w 0x1f8213ac2751025 0x1f5a189c84b02be 0x55c378431582be 0xc6e1768834862f) (w 0x1cea191c9e70e61 0x44c0924315862a 0x1b9c0a68730864b 0x55c36d414d8e16))) (q (q (w 0xcfe17580e28667 0x286a15cc2b910e1 0x72c0fe434585d6 0xd3e41e87d70d92) (w 0x1aca19fc62f067d 0xdfc66381fd023e 0x7f61bf83230396 0x7f43f08b570da5)) (q (w 0x13c460d41fd869e 0xcb419784ac8647 0xd3e48d8a66865f 0xd4e1d38cdf0acd) (w 0xc121aac1b714cd 0x7f43e986c50432 0x15443f041fd915e 0x154440843578fa6)))) (q (q (q (w 0xe6448e435b907a 0x246c581435d868a 0xcfa1afc7d90fca 0xbac5d4835f06ba) (w 0x1f7c5d18796867f 0x22bc1758a310fb2 0xe9c2b3821305de 0x29fc26d84b3095a)) (q (w 0x235c14c809b067e 0xbbe11f88af1706 0xa640d68cdf03b5 0xd4c256433f915e) (w 0x22bc19f84db0966 0x11fc0fe874d047e 0x1e143f041fd85de 0xcfe3e982ef8e62))) (q (q (w 0x1b220fec47f03fa 0xd4e640883512ea 0x212a1aec3991025 0xd5c1ae85510732) (w 0xd4c0fe835d9752 0x12d446b847f115e 0x28c41098a8a83fb 0x235c14c809b08fe)) (q (w 0x89c6754353857e 0x105c21085871752 0x26c1a983a3095a 0x76a1a9c2bf0532) (w 0xd8e1108361835a 0x1d121a9c4b506a5 0x171c119436b8eda 0x92c45c43718982)))))) (q (q (q (q (q (w 0x180c1e78411160e 0xe3415f84c30982 0xb7c26d84b3095a 0x1cec40883711082) (w 0xafc1a988350fe2 0xa6404d856d08fe 0x1f5a125c4b511ae 0x92e23f824b067e)) (q (w 0xb7e3a08d7f13dd 0xe8c2568a7317f5 0xa6404d82eb05be 0x21411b819485bf) (w 0x82c601808584de 0xb7c07681ad041e 0x85a11bc4b50442 0x163c2c88671168e))) (q (q (w 0x1d2453380490b86 0x18142c5853f1472 0x1411b874d0c06 0x1cfc39987270e8a) (w 0x26c175847f0e7a 0x9d40fe88d70532 0x12615f84b50496 0x85e23f87850625)) (q (w 0xe9c2b382210005 0x136c25984ad0746 0x85c39e8049000a 0x12d4125827503fa) (w 0x92c13a847f05de 0xc5441a4049896a 0x12d4125804903fb 0x1241ae835a8093)))) (q (q (q (w 0xe9c1444049896a 0x161a10bcac109be 0x12b420b84210eb2 0xc02dc22100b6) (w 0x55c42386f1046f 0xd4c4578ba902be 0x1d32125c4b50092 0x16ec3cb805b0042)) (q (w 0x11fc4ba86bf19ca 0x1f7446b82990136 0x85c3ef87d90fa6 0x16e12584b50092) (w 0x22bc00284b5046d 0x92c3ee87d900b6 0x2a9202dc4b50092 0x1dca119c23304e2))) (q (q (w 0x8cc42042378746 0x1f5c18a82bf06e2 0x11fc02d88350e76 0x12d446b82990136) (w 0x1f4c2aa87de80b7 0x20442aa883a8467 0x251412a82330732 0x12d4024821700b6)) (q (w 0x1d3410f83608093 0x452119c0d300b7 0x212a08aca7f14e6 0xa26409824b824a) (w 0x21840ce42df823e 0x16c4119875085df 0x11fc16f8ce505de 0x133a119c2990136))))) (q (q (q (q (w 0xb6452042df81a6 0x11fc11984db0966 0xa22119c2990136 0x1d32144c11f08fe) (w 0x84c111821f060a 0x22b2182c23705df 0x87c369874d00fe 0x8dc17582130446)) (q (w 0x11fc144830512ea 0x56457186ea8513 0x5660a5881305de 0x12b411b822302b9) (w 0x56412584db0966 0x136c25984ad0512 0x47c1198cbf022a 0x12425a847f1752))) (q (q (w 0x56431682ec82b3 0x2d7a0acc4b508fe 0x12d43b5415d8746 0x1d442dd8c2c8467) (w 0x26c1198ce505be 0x56410b80490532 0x31442994159896a 0x56431682328497)) (q (w 0x12b462884b282b3 0x1d3410f82370467 0x2f46c142899982 0xb7c11d43058016) (w 0x105c2108587060a 0x1d3410f8237095a 0xa2410b8a7704aa 0x9210bc32f0c36)))) (q (q (q (w 0x88c0bc856b15c6 0x961d483a70746 0xa2631485bb0f41 0x12410b8159012d) (w 0x1263c18299096a 0x1f7a0acc3050475 0xb1a10bc7e50b5a 0x25d436942c79466)) (q (w 0xc4e2788bc285bf 0x26d219fc4010475 0xd4e20483cb079e 0x31121aec0bd0e09) (w 0x4941b24361851e 0x160c19f858486e7 0x544199433f94b2 0x20d418a84c08667))) (q (q (w 0xe1600284c086ef 0x212c1bf847f05d1 0x18a21c3c81305d3 0x3144520438991d6) (w 0xe36024841b086e 0x158c26d85d10b05 0x256443d895914fe 0x131c25683a7086e)) (q (w 0xe361c680490836 0x10dc1c6895916a9 0x106c26384ad074e 0xa6412640498092) (w 0xe365e68478849b 0x1f5a0dec1bd10cd 0x13021c7c8410c66 0x2b521c8c83517aa))))))) (q (q (q (q (q (q (w 0x29321c9c4f109e6 0xe5642587171922 0x1f6438b81510e79 0x24dc12641038206) (w 0x2b43c281bc872f 0x24f417582c68737 0x28cc1b542c78532 0x204c2a8884a86d7)) (q (w 0x11ec29481d6873b 0xaf45e68299127a 0x1eaa0ebc7111036 0xbec138827916d2) (w 0x21c436982bd0442 0x75c2a889750e3e 0xd5c660874d073a 0x24dc175847f049a))) (q (q (w 0x293c1bd86ea83af 0x207c38888eb057a 0x12d449b82eb0fa6 0x61c15482b886f7) (w 0x1be41b18002874b 0x21c436982bd149e 0x12d414c82eb0e3e 0x1c2a1b1c9750f0a)) (q (w 0xe941b187e10552 0x75c176837b0586 0x24dc14c893d08fe 0xb2a0ebcbcd096a) (w 0x6e412681bd024a 0x24dc23f8bcd03ae 0xb6421e41bd896a 0x22c3ce825d01ae)))) (q (q (q (w 0x1cdc14c893d05d6 0x31c26041d78342 0x75a12ec8130006 0xd2c28d850f1282) (w 0x9aa0ebc4b504ba 0x1f4c28a81d70372 0x124175847f102e 0x6f425a89370532)) (q (w 0x97625a839683af 0x1454161c2211a45 0x1d344ba88590da6 0x12412e8cc10aa2) (w 0x24dc17681d7037a 0x18a20ebc47f096a 0x24f417581d70372 0x75e25a89370532))) (q (q (w 0x31c001851b1281 0x23ac28a834b0982 0x11fc40988170596 0x2d9c3a6425d896a) (w 0x146c557894109aa 0x242c28a837f0696 0xd8e31287410e8a 0x47c23f81250571)) (q (w 0xc0d4813486f7 0x146c26089410e9a 0x13e425a856d0696 0x10e42854135849e) (w 0x6a627884f312b2 0x11fc1b1813506f5 0x145425a82e9126e 0x12d449b825d0352))))) (q (q (q (q (w 0x6f40eb825d0736 0xa6449e804908fe 0xa09ac4b5126e 0xbb400281bd8586) (w 0xdba0ebc4b5115e 0x1d642c4425d8442 0x75c26d82c707e2 0x11fc176828d0a2a)) (q (w 0x4d408189370092 0x6f437841d7896a 0x14542d681571092 0x211c42787d90e7a) (w 0xb0e25a8103115e 0x85a0dec4b50379 0x14540de80ad02be 0x75c161828d000a))) (q (q (w 0x12409a88af0206 0x24f46504135896a 0x12d441a88410532 0x25a0dec83d0aa2) (w 0x15141b74135826a 0x9e12a802683af 0x137c1d38ab5095d 0xb640f442179582)) (q (w 0x12423f8ac10c12 0x1cf401381e98bea 0x17d425a8937109e 0x75a013c13505d6) (w 0xaf46714255995a 0xaf412a873a858f 0xe3c46f84a70e2a 0x9c41c87d7106a)))) (q (q (q (w 0x2b6a013c1350092 0x6144304255865a 0x151450c8520830b 0x85c25e825508fe) (w 0x35b449b8049097a 0x28ca16cc4bd0092 0x314457942e98bea 0xdbe25583638a8a)) (q (w 0x12409a802705b2 0x9762a2825c804f 0x1cf42fa81e904ad 0x24dc17582c3106a) (w 0x12425a8027026a 0x1412e800283d3 0x12a4191833903d2 0x12d445781030956))) (q (q (w 0x160248135004e 0x176465f851f11bd 0x136c3ac8584804f 0x142cc8cbf0a92) (w 0x32fc24a41358092 0x160248005026a 0xbac42081331605 0x207c3c28136826b)) (q (w 0x216209bc6311266 0x20e440b871b03c2 0x18c409b884083c3 0x24f41c641378636) (w 0x18c461841e98532 0x18c442542578ed6 0xa643a681cb0146 0x2044174873684bb)))))) (q (q (q (q (q (w 0x10f428481da8587 0x12cc136823b017a 0x12d410f8237095e 0x8ee154890a83b7) (w 0x247415c818711d6 0xc6c09b8135049a 0x11fc0ed874d1982 0xa6449e84b50bee)) (q (w 0x2dac1828588826b 0x95414c813509b6 0x4dc1724135896a 0xbbc10f818b0006) (w 0x105c25782370446 0xa6423f893d026a 0x12d402480050bee 0x105c0ac826c826b))) (q (q (w 0x4d410b815d095e 0x9540248d6d0532 0x5d40614135896a 0x87c186814b02f2) (w 0x4d416a84b508fe 0x6ca061c049000a 0xd2c21e850f005e 0xd9c21e402f8a36)) (q (w 0x2dac2c48609017a 0x145401784db0b06 0xdac161402f92b2 0x11fc061802f07e2) (w 0xa6449e81350092 0x1242fb847f026e 0x6f2017c4b5000a 0xd8c01788110266)))) (q (q (q (w 0xbe02481350956 0x8dc257875904d9 0x2f625a8d6d043e 0x1d3418d813701a5) (w 0x1242fb847f017a 0x2f3465540bd896a 0x18c406940c38bea 0x5d64208835026b)) (q (w 0x2f410b815d06c5 0x12d412a80491ada 0x3b41458c5a817b 0xbc05e800482f3) (w 0x11fc01082ec817b 0x30e43a684b505e6 0x11fc09b8005005e 0x12400284b50bee))) (q (q (w 0x30e43a6836f02ea 0xbc25a80050092 0x314419f4021817a 0xa6400280210b32) (w 0x115c46f40058092 0xe5408184c08043 0x8449b843f08fe 0xa64024800511c6)) (q (w 0x95410b815c805f 0x20d45118714817b 0x12bc05e802f0fae 0x11fc4718021126e) (w 0x1420d843f0532 0x2bbc375402f8092 0x299c42c41758fa6 0xc8c4c8418b902e))))) (q (q (q (q (w 0xe141b682ec8367 0x131c49b843f08fe 0xbc255845f0a2a 0x1421b89590092) (w 0x11fc263893706ee 0xe52017c005087e 0x1423f81e10042 0x129c1c341bd8092)) (q (w 0x6ca0dec049037a 0x12ac05e41db8946 0x6f40ed88471322 0x8f20dec049000a) (w 0x11bc0178003043e 0x106c25783a304aa 0x76e0de84bd000a 0x13040a58ab10079))) (q (q (w 0x12f416a843f08fe 0x142fb847f026e 0x1240ed81bd097a 0x2414255845f005e) (w 0x76c024802f05aa 0x12ac0d9402f800a 0x14024802f03b6 0x13040a9873a805f)) (q (w 0x20d4318843f08fe 0x20e401087151082 0xf60248005005e 0x20d43188b990721) (w 0x12ac22f86ef1082 0x20e4010847f007a 0x860178049000a 0x136c2c183f103d1)))) (q (q (q (w 0x1242cc847f14a2 0x106c25783a70746 0xbe002802108b2 0x10fc23f8a5f0fad) (w 0x1184377871502ca 0x8422c802f106a 0x1240108303000a 0x25645558858805f)) (q (w 0xbc28a8839102e 0x12414c847f127a 0xbe002802108ba 0xf61d3839f0495) (w 0x1164017841b095e 0x1f72017c0050042 0x1bd448282d515de 0x11740178515108e))) (q (q (w 0x10fc010845908c2 0x1623f8049000a 0xca419584b50959 0x14cc09288008043) (w 0x1cd408f80210c12 0xc743f987eb0b06 0x11fc0028321063e 0xbe48d8080800b)) (q (w 0xccc36e81630e01 0x23443144049829a 0x210c31787d68103 0x53625a84b0826f) (w 0x54e36881a70d75 0x7542688b830671 0x1efa0b1c4a1094a 0x5963dc86bd12ea))))))))) (q (q (q (q (q (q (q (q (w 0x11bc256833514fd 0x361a0d9c32f0836 0x1efc3e587950aa2 0x7420dec7b90f8e) (w 0x5543df41d18eb2 0x1ee43e3872f0d7a 0x55611f8b8303a2 0x88461081d1032d)) (q (w 0x52c23f815502e6 0x82458a415582c6 0x5340028154832f 0x74665f811482ab) (w 0x1ef40edc00d032d 0x4fc00281551072 0x5340b181d10272 0x58c001818882ab))) (q (q (w 0x4b42604189829a 0x84c15241e18f7e 0x96211ec14b03d3 0x8f411b8339082e) (w 0x204c0638174847b 0xb743ac823c818f 0x58c46b814b0726 0x78457a81730f12)) (q (w 0x1423f818902e6 0xcbc09c813f0296 0x5340b181d111ae 0x5cc14e417582aa) (w 0x2bd43d0839104f2 0x5d43de87d71082 0x11fc0e881550e9a 0x4e409f814b000a)))) (q (q (q (w 0x5560a6816311ae 0x4fc00281db0379 0x195419a8a7f0272 0x6cc080810516de) (w 0x58c20d84ad0746 0x20d2080c155029a 0x11fc08081058982 0x58c21f88d70296)) (q (w 0x1b2a080c155029a 0x71410182190d5a 0x59457a835f0566 0x29fc21f88d708fe) (w 0x14e4082874d1982 0x5cc08087890e9a 0x12b419a83a30366 0x11fc0aa843f0836))) (q (q (w 0x4fc0a58063000a 0x5340b188d70272 0x3bc04241018f06 0x2da4105820f1806) (w 0xefa042c221035a 0x8dc56e40ef8b62 0x1e5407787cb022a 0x280435e8221010a)) (q (w 0x1ecc3e180630e5e 0xdfc2a884b50f7e 0x21600287b90f8e 0x204c425891d14cd) (w 0x4564ba86b2820b 0x28044b4837f0571 0x1b5c07786ba8273 0xe2408a81390da6))))) (q (q (q (q (w 0x3be32a835f020a 0xe7409d855105bd 0x235c031847f01de 0x3b414b4115896a) (w 0x8d40d6826f159a 0x6dc2a88b0281db 0x2084439885110f2 0x18c0768655022a)) (q (w 0x29fa08ac085096a 0x8fc08a81399706 0x6bc5a94115896a 0x4840ca802c827f) (w 0xdc43b5402d8246 0x1e0c6188ba9177e 0x65c15b88d708fe 0x153445e8123805a))) (q (q (w 0x18c08a8221027e 0x2160a68085096a 0x8845d7828d0ed5 0x21625a8085115e) (w 0x8fc53f80ed01c5 0x1ef441c88d700c6 0x204441e8551000a 0x65c15b8a8081db)) (q (w 0x88409f802d0246 0x1f5c18a8cbb01da 0x12d404287bd106a 0x18c0a6800508fe) (w 0x2160ea8b42805b 0x1f343d9862f02ca 0x22076c47f0f86 0x3bc10c8235064a)))) (q (q (q (w 0x204c42587d90d96 0x14e466088d710a2 0x3bc001806881df 0x8fc09c88d70e9a) (w 0x1423f80ed096a 0x1a60168063029a 0x1ee43e382c90f29 0xc0f040ed8f96)) (q (w 0x1f34317802d08fe 0x5343e180850f66 0x21ec0e840ef800a 0x214077811594fe) (w 0x3be0a680050f86 0x1e243a68cc10711 0x4e60318bfa8247 0xe2033c06703b1))) (q (q (w 0x8e415980670006 0x4940898371056e 0x11fc03186290572 0xed41a984c08073) (w 0xe442f806788ee 0xae41bf81250236 0x48c09c807f0c52 0x414660856d0852)) (q (w 0x40403487890e9a 0xb407784b511ae 0xbc23f8063029a 0x1e2425a88d700c6) (w 0xd54439402f805a 0x12d446b802f1042 0xfa2017c02d0f12 0x65201cc1b101e2)))))) (q (q (q (q (q (w 0x225c57a80590242 0x16409e8bee80b3 0x1a611a83130072 0xbe077814d005e) (w 0x118425683a30365 0xbc077c1d10836 0xb8c071402f896a 0xadc1b8873a81c7)) (q (w 0x2104071803900b2 0x1e3441e85510f7a 0x4dc0428835022a 0x20e440888430fae) (w 0x534002847f005e 0x1cba017c02d00c6 0xe63d987bf02be 0x221c25a88d70209))) (q (q (w 0x1d144858a6681c7 0xd3c3f040f182be 0x235c44380e301e2 0xb401784b504ea) (w 0x12d4017803900d2 0x3bc0fe8005029a 0x572016c02f096a 0x12d419784ad066a)) (q (w 0xbe01684db0966 0x5c00980910421 0xcd411b8221001a 0x136c25984b5095a) (w 0x46c0334039805a 0x1cbc0cc815f024a 0xdfc31784b50f7e 0x1f043e687b30e9a)))) (q (q (q (w 0x11fc21487b90f8e 0x6e403180050ada 0x1baa033c039005a 0x204c3e9879d14aa) (w 0x235c0dc81b480d3 0x44c3ac800881c7 0x38c496807f024a 0x84c0dc806901c2)) (q (w 0x1f7c0fd87968013 0x27bc1098009174a 0xcd423f80030ace 0x12d425683a70746) (w 0xb426d84b300ce 0x2601c87890e9a 0x27e457d85d313dd 0x12b419a83a30012))) (q (q (w 0xbc01c8067096a 0x25c01684db0966 0x136c539819c8013 0x8dc25684b30836) (w 0xb610f84b51842 0x34c3ca8c951b0d 0xb43a684b50f7e 0x1ee43e385510012)) (q (w 0x1f2c00287cd0c56 0x6a40ce402f800a 0x11e40dd82028073 0x88c620874d0a72) (w 0xe8c1d385670426 0x29041f884b5095a 0xe40dc84db0966 0x18c23f802f059e))))) (q (q (q (q (w 0xbe0a68009005a 0x1e2033c4b501dd 0x12d43df84ad004a 0x1f1c3a6855106fe) (w 0xcd403540258f72 0x9416784b5095a 0xbc03384db0966 0x240a68005005a)) (q (w 0x12d411b84ac804b 0x27c0fd402d843e 0xe9c2b382130446 0x1e8425a84ad0746) (w 0x12cc016878d02da 0x1ef401c84db1076 0xbe0048005004a 0xa2201cc08501dd))) (q (q (w 0x1e3431680d317ae 0x12cc25a802d106a 0xbc01c84db1076 0x2044421883d0aa2) (w 0x53400480251072 0x10ec1f4400980c6 0xd440d78510804b 0x4840ca82ae805b)) (q (w 0xbe10481971162 0x8ca01cc2cf123d 0x2600484b5007a 0x3b201ec0051771) (w 0x1f12033c8d505ce 0x356a034c7c705c2 0x1ae3df870902d6 0x166446a87b31472)))) (q (q (q (w 0x145456e8b0e80f3 0x166403480790956 0x2417388d500ce 0x1e543dc87bd0f86) (w 0x202033c005096a 0x1ee43e38551127a 0x1f2c31887950b62 0xc0c00284b50f7e)) (q (w 0x2f2033c00900ce 0x1a600280090f86 0x105c136841b02b1 0x95410b8069095e) (w 0xdbc03384b50012 0x2f82034c0670012 0x243c1388545130a 0x1efc384806b02d6))) (q (q (w 0x2322035c8d50f66 0x12ac03cc51515ba 0x16643e182e700d6 0x12d403380690606) (w 0x62a033c009000a 0x20e443087dd0c66 0x1c2c4f687e080d3 0x21842d8806880d7)) (q (w 0xadc52d8bba80d3 0x1e2c17f82fb0426 0x22c4758b031982 0x204c6ac87d3103e) (w 0x19c0818069126e 0x299c1b24069896a 0xae411d81868103 0x12d449b8081123a))))))) (q (q (q (q (q (q (w 0x299a034c09700d2 0xaa43964081926e 0x1eac3d087a30e0e 0x195425a80690f3a) (w 0x1c040b386b280d3 0x6940334085858a 0x146c630406980d2 0xb4c01781af005a)) (q (w 0x348c1db86d2805b 0xbfc66082130432 0xdfc06f408b939e 0x22c30f81330572) (w 0xc0638cc1155e 0x24dc169802d0e9a 0x2414006802e805b 0x1a4004802f85a6))) (q (q (w 0x69c4c1408b80ce 0x1d1443386f9013f 0x2064558080817b 0x20ec39d809f0ddd) (w 0x27e45580bd0102 0x27c3d080810f55 0x1d3400189cf018e 0x129c23f802d0116)) (q (w 0x19c16989050a2a 0x1cf2016c00900d2 0xc045c029062e 0x19c253802d005e) (w 0x245a016c00900d2 0x7a40eb402f8a8a 0xe2c01780030116 0x24dc255802d1592)))) (q (q (q (w 0xb4c4828515094e 0xb6004806900ce 0x17c406f8aaf0101 0xb4c1ab87e106fe) (w 0xb43eb81c30fa6 0xb4c25389050a2a 0x1954004806700d2 0x1be42f886ee805b)) (q (w 0x19c354802c805f 0x12d4019402d8012 0x1a600480670067 0x12ac169890500f1) (w 0x19c016859900d2 0xcc004402d8012 0xc14b4033807a 0xb4c02c8b9718b2))) (q (q (w 0xf411a8033094e 0x2912019c02d0012 0x18c40bc86e5025a 0x1efc39787c30f96) (w 0x140168033096a 0x1aa4019405988fe 0x2e42019c0590012 0xb4019803d18a2)) (q (w 0x18c416440098012 0xb42998800805b 0x202425a87f717c6 0x160c47786090b32) (w 0x1fac3db80210826 0x5400c831d0fe6 0x24190800f063e 0x15444384005800a))))) (q (q (q (q (w 0xc841244009903e 0x16642a583390043 0x91a016c8e7139a 0xa8c39640338c5e) (w 0x1164447403d81b2 0x19e30c89fc80b3 0x116425b8c5106d1 0x17440cd80590ba2)) (q (w 0x19c477406980b2 0x4ec0c9834113a2 0x1b8400b80130eb2 0x2efc3b1800d185a) (w 0x10fc25b86190066 0x29aa019c46908b2 0x1a40198329099a 0x174427b8467005a))) (q (q (w 0x296c29d402d80b2 0xb42318321063a 0xb602c84f70ba2 0xb465f84b500f5) (w 0xce65f807a805b 0xb425a833700f5 0x131c019402d96a2 0x1660168b51096a)) (q (w 0x1ca427889bb0065 0x1664010849f0946 0xcc22c80268067 0x1cb2010c5990042) (w 0x13242b3402784b6 0x19e10f8bae8067 0x2a9a034c4b50ec5 0x1e0c5d4809307ee)))) (q (q (q (w 0x5f430b8763012e 0x1e602c84b50606 0x28e2040c3e5021d 0x4440f3408b8b3e) (w 0x27e14186230c2e 0x184a05ec28b1449 0x31e25b8af30946 0x34e12f81070869)) (q (w 0x26f2046c08d177d 0xdfc61340d9845a 0x5dc0bd804281bf 0x2af4269851f06b2) (w 0x26ec0c980fb0672 0x5c00680130b3e 0x152c0cf8c511862 0x2efc31984b7096a))) (q (q (w 0x129c308861311ce 0x157c5d74043811a 0xdfc29785d90e9a 0x67c09d83651376) (w 0x25c618853d096e 0x268456b860d1772 0x2345df863311ce 0x1d442e9893a81c3)) (q (w 0x67c07d81f70ac6 0xb42cf8097039e 0x182c2c584a711ce 0xb4c3b180e11862) (w 0x2efc31984b50086 0x30c2016c08d094e 0x185c3bf40438c66 0x12dc09d40e187ee)))))) (q (q (q (q (q (w 0x3b607f82d681c7 0x32fc07640ef91ce 0xb402180ef098e 0x1a82076c08d177e) (w 0x1fac063806509fe 0x3c00a80190fde 0x158c46f84e30a26 0x184c2648b9314a2)) (q (w 0x24142b684b7096a 0xd9408b80e080cb 0x1945d485450126 0x38c04b804300b2) (w 0x2efc04680ed00d2 0x2efc3178783005a 0x10e30d8a48805b 0xed2032c5190335))) (q (q (w 0xd0c19e84310702 0x1dc30d86190086 0x23603b83b48087 0x3ea063c8911001) (w 0x28d2070ca5109ee 0x11f2076c5190336 0x22c07040ef823e 0xd2409440e19472)) (q (w 0x5c009800d0a96 0x4ec1ee8a5118a2 0x22c28c819b09ee 0x9cc17f408b9472) (w 0x9c4109802d0f12 0x23b417f40f1977e 0x88400d8171055e 0x2efc25b876b01e2)))) (q (q (q (w 0x4c006875914b6 0x84c3058271002e 0x15a42b185e10bb2 0x1daa078cb83005a) (w 0x7b425b82ff04e6 0x1d343c485010a5a 0x16cc26b8271175e 0x167c5a885dd0bd6)) (q (w 0x30b419c827d1242 0x343ac8365177e 0x157c62880170026 0xb429e854b0a8a) (w 0x3c428f85131706 0x40e25b876a8203 0x17ac01687890c51 0x1d644908b510b66))) (q (q (w 0x56c5d4410598a2 0x14042bc825105fe 0x162c07487510caa 0x2efc289802d0bba) (w 0x2d4426b85b30bd6 0x3435087591242 0x5c52d8c511332 0x40a074cb830026)) (q (w 0x32ec17f410382e2 0x6c07482710206 0x9f435081050442 0x296c5df8c2d1332) (w 0x314400b8013001a 0x84c0788b83005a 0x6e04581010ace 0x54007827d0c51))))) (q (q (q (q (w 0x17b43fe85b90032 0x3a42a2889081d3 0x2c4c65d87f3100a 0xcac3e884b90fde) (w 0x22c016801b0642 0x2c4c0a38a288037 0xcac19084b90fde 0x31e063854f0a46)) (q (w 0x24ac40285b31535 0x15142ae880104fa 0x1f443fe8cbb018e 0xb400780150032) (w 0xb4261876a801f 0xf8c1f088af0792 0xb431440158036 0x287427b8d088033))) (q (q (w 0x22c00a847f001e 0xbfa007c13b0036 0x1824394401582a2 0x12d425b8ac1093e) (w 0x311c00c401b89be 0x12344f683648033 0x25c5d481a50126 0x259a01cc4b70072)) (q (w 0x5f4065408b84f2 0x1e7406f87aa818f 0x302206fc7ad0f42 0xb040fa8c830a7a) (w 0xdfc2a883b481d3 0xc640e689f081e3 0x186c30b86530c6e 0x334205812e8203)))) (q (q (q (w 0x102404a80f88207 0x1b204ac0cd0206 0x17b404b404f809e 0x9a207ccb51019b) (w 0x26ec63240eb81d6 0x41e2da8b50820b 0x18a2087c0f90c51 0x1c43ea4111820e)) (q (w 0x43e016810e80e3 0x14d200cc1070031 0x4d43a6411583a6 0x24ea08dc76b1862) (w 0x48627a8baf0602 0x48e49d8307175d 0x46e61c817f0235 0x28c12e86310f7d))) (q (q (w 0x27e427b804a8147 0x2d3c647821c8097 0x2da2094c06516d2 0x1d3409487af1012) (w 0x2fe2094c213042a 0x1b344db89e30b36 0x217c5b4874d0046 0x139c3fc80238f4a)) (q (w 0xbd461681291166 0x8c432d865f050e 0x41c2da85b90b5e 0x9c410986190b7a) (w 0x216a094c241037e 0x22cc27387f90046 0x9040df82710426 0x11b2011c2f505ee)))))))) (q (q (q (q (q (q (w 0x278c20e896301f6 0x3ee61089b718c6 0x84c07b842900ca 0x1e6c07d412d84e2) (w 0x1c08f884081f7 0x197411785ef0c52 0x217c129864f0e9a 0x84c011812d0f5e)) (q (w 0x9040df8271031e 0x9dc65d82830252 0x1eba003c2f505ee 0x8543a6825301f6) (w 0x10a41418277000e 0x1e138821301ee 0x7ca011cc411789 0x18ac3c140f7844e))) (q (q (w 0x18ac40f40fb9862 0x38e071811a8253 0x1afa096c4f514b5 0x2143858731029e) (w 0x4ce08d802c810b 0xb2007c303001d 0x194070407980f2 0x3be2fa80ee81c3)) (q (w 0x81a09ac2d101f5 0xbac102413785e2 0x37e07c80de8273 0xb204ac1610129) (w 0x1743144135826a 0x3a4209890680bb 0x63401888a309be 0x2eac23d83f106f2)))) (q (q (q (w 0x1cc246811714ea 0x38c02e862911d2 0x310425a8ba902fa 0x43449d40318236) (w 0xc407c8063183e 0x48a018c0e3075e 0x1d3425a83af0ff6 0x46c07180310ab2)) (q (w 0xfdc174403181f6 0x122c244867080bb 0x1b6431586d680e7 0x14ac0ef854281d3) (w 0x1a7418c8531021b 0xf3404a86710d22 0x25630d8617011a 0x18424c80ab025d))) (q (q (w 0x240405f868b0c6e 0x20dc3f887650cda 0x40c1fa897c80c3 0xdf401a827f00c2) (w 0x1fc43b280950706 0x112406d8037106e 0x1ef41688af4806b 0xd0c01a81131912)) (q (w 0x2a3c517833d0682 0x1b2441e883f0892 0x38c41186ef0e2a 0x5f40c0814b097a) (w 0x17dc5d4811b0306 0x239201ac6190062 0x7201bc61b0c2e 0x3c42458037012a))))) (q (q (q (q (w 0x45c043837f13da 0xb4444b401d8c36 0x1f1c0e4805a806f 0x17c02681c5006e) (w 0xe0402183cd13d2 0x215c369886f10ce 0xd041a1801d0eea 0x2a3c51783f3067a)) (q (w 0x17dc071844901b6 0x238200ec1170c32 0x404026874d182a 0x27a448086f700be) (w 0xf441a0834307f2 0xee423e848b0912 0x1abc1bf89ed011a 0x7436f86f90de6))) (q (q (w 0x186c08b80870c2e 0x42c3a6401d81c6 0x136c20987bb00ce 0x4058834709f2) (w 0xfc448089b50cd6 0x11f4245848907a2 0xdfc4f6808d0772 0x1b1c413882f105a)) (q (w 0x12f408b8087003a 0x132c473861b0c2e 0x6040c18031006a 0x6071811b1752) (w 0x474345849d0249 0xcf41e689e90cda 0xfcc5178043003e 0x2a3c22480db06fe)))) (q (q (q (w 0x1c4c35886db0e3e 0x438687030e32 0x5f40c084bd01c6 0x17dc5d4811b0306) (w 0xd430d86190062 0x151460f8b548003 0x7601880e3075e 0x1430640018002)) (q (w 0x1627b84f510ba 0x608d84b50001 0x1d8c04b8a910dc1 0x46c0c084b5003f) (w 0x1ca000c0011752 0xdfc092808d07a2 0x46184035822e 0x79c138893a8003))) (q (q (w 0xbc53486f8806f 0xbe2d780e3006e 0x4843148c9b0e99 0x18344dc8611127a) (w 0xebc2d7802f0b16 0x239c620818101c6 0x4018811b0996 0x4340ee402f803a)) (q (w 0x1a4434e85ad0632 0xdfc01a8629011a 0x1c4c41685f10aa2 0x1fb441186c7104e) (w 0x60c0be80e3005e 0x12d401885f71752 0x7408d80011882 0x10b423e402f8ada)))))) (q (q (q (q (w 0x45c1bf86290772 0x2104004883110e2 0x261d787230322 0x12d4620801d005e) (w 0x46c0be8ba90002 0x7c5a8402f81c6 0x74004802f003f 0x38c00084b51882)) (q (w 0x2ea408d817d0302 0x1ae436780668003 0x2ea4000807f00ee 0x608d80e30306) (w 0x2ea4071807f099d 0x1d64079826e8013 0x2e0c00b8169001a 0xa2c08d83ed096a))) (q (q (w 0x760008223061e 0x1e0c03783451771 0x38c2678559012e 0x7a017c11b096a) (w 0x30c45d48c510096 0x7e017811b096a 0xa2c16d80390f05 0x38c08d801f017a)) (q (w 0x464664401f81f6 0xc341098138805f 0xd940e5802f056e 0x24c3548bb90182) (w 0x2400f809718a2 0x38c00084cf03d6 0xb5407d8ce48013 0x12d40378ba9038e)))) (q (q (q (w 0xec07184cf0ab2 0x2404b85f5003a 0x4a000c0010236 0xebc004c1c1183e) (w 0x41b2401d81c6 0x2a4a000cbb9003a 0x3ec6248b511882 0x314461880010d52)) (q (w 0x38c2678559012e 0x6b4288400182fe 0x7e25c8008803b 0x12e409d855106ca) (w 0xc652d83a0805f 0x20d43df8a210fb1 0x67201ac73d10a2 0xde5868ab5066e))) (q (q (w 0x4ac09380510291 0x10e0d487588073 0x162421c81690a21 0x104a021c1a90086) (w 0x30843ac4025804a 0xa34518404b84de 0x1e0c5dc876b177e 0x9bc02582130eb2)) (w 0x960128001096a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,15033811097),(2,1139536614236209266),(3,38383223108874397707241845973464588306),(4,1925326),(6,1867911),(7,139104932790350),(9,1867915),(10,38688024583651682276335645),(11,1867923),(12,8929088889881470099503),(13,76473524266718039268630722),(14,1040455772025577647),(15,1925335),(16,1139547611231690973),(17,63),(18,76171292771273186416574614),(19,55010478503320989481549846),(20,83569393803297),(22,1572993),(23,1761391),(24,129207918936269),(25,129757473382576),(26,76170591641860051110199346),(27,133605831139541),(28,66497856892333821424468114),(29,1179664),(30,117659959230487),(33,133606166773975),(34,96766688043142),(35,846779546229506194),(36,105563586494497),(39,112160656187533),(41,3772914467097519902877541598494736),(44,136904298209394),(46,4243165518152532975647),(49,16913350779),(50,16711999683),(52,1843286),(53,579413972580698003049355411487),(55,16644751479),(56,7896071217903967928342),(60,136904298471553),(61,16309321942),(62,136345952133207),(64,1139547610426384589),(65,136901412896870),(66,105563586428961),(69,4464404833902378016800),(71,136351656190009),(73,1277980),(75,90),(76,133056343752823),(77,16912957563),(79,626464155336925249224145371161),(81,74962034901242087692312619),(84,4722659249833994739744),(86,136354877857822),(87,1139547611231715554),(89,65289816507427531120648328),(90,14832328853),(91,116560246309013),(93,103366643605651),(96,1139539913509126318),(97,702611573675876402),(98,116010960470195),(99,74961702720238272520626328),(101,9150454358654328242328),(102,1007731),(103,16711606425),(105,4685796203007814641245713563271190),(108,4243142982560129671199),(110,83568722632727),(111,73148646090753145775243290),(112,9335174027362124439768),(114,16980410555),(116,1135043455203942416),(117,824242854582894678),(118,9187519004480456212680),(119,409872651033993247),(123,806203161198420015),(124,1982587),(125,16913465473),(126,34760565381073157854027831),(127,15302353052),(130,75264044999730357515862200),(131,16241320023),(135,1089976670859673662),(136,8928800659505318387774),(138,1062978719843836079),(146,481935743771074586),(148,1117005965943611470),(150,1941675),(153,15033884801),(154,136352126951553),(155,4058495388490882342926),(157,1687630),(160,1117019163908300858),(162,9298212957725321977899),(163,16242262139),(169,8486322008206566809616),(180,1867943),(194,136354878759031),(205,15571148995),(209,4612231007314721300512),(220,128658297176175),(231,139100905775162),(241,11677851755),(242,391843957598109727),(247,4722659249834464370713),(248,4722659247634904252433),(252,576525630670594095),(255,4722659247634904244241),(269,563013731606028348),(276,517946396499173398),(277,9298280542513307254996),(289,37783396411907901565132825),(290,1117010364996706320),(299,16644833409),(309,62266542475474453322645566),(317,1116998270905163831),(320,1035941176476033082),(322,8486466157489234174016),(328,6530723898583572258833),(333,534854176644378894203255701640),(335,136904567431383),(336,1049465170840576134),(339,1121522214183026840),(341,534854175943384603354314457224),(342,1139539913509290188),(349,70729761343769473827946527),(355,4722659249284775673885),(357,1117019165250478158),(358,126451958341722),(372,414381199000559647),(385,16980582593),(392,80273610948675),(422,1044962122311327951),(429,128656685785178),(430,102266997989527),(432,1121514516997619865),(433,139103993184460),(434,1917034),(441,1053892896447127578),(457,127008962429102),(460,73446855664506345747865631),(470,1116946039942357079),(518,16980484202),(553,9335142501613433372873),(565,1121523314298642585),(586,16980467940),(624,16242262243),(625,16242229475),(685,14352066847185631297582),(715,139103993299061),(722,136355885498580),(724,138555110105300),(833,1035908187906162790),(849,544971292731129894),(850,517963990832963606),(852,16980123835),(854,563003285842886688),(865,4353823459647710224415),(880,1245208),(916,1099011914909532372),(934,1425454),(936,1490998),(940,1867955),(945,1753174),(949,1835104),(961,2064508),(1021,125908444364911),(1086,4464607518978239905862),(1087,33247747651866065744683025),(1093,4722897968104921874491),(1094,63775338472160867306135583),(1096,15839617219),(1097,1058448728514674830),(1111,123158188392481),(1117,139103993397456),(1119,129757943177423),(1120,1044962122311065775),(1121,1121523864993988761),(1122,139103993348298),(1126,7969714099905478328377),(1135,9335079445721964413122),(1139,16980418780),(1146,1040432131183337622),(1147,9150593984536427307062),(1148,1121530462063755417),(1152,14315123807345938333762),(1154,16980418748),(1155,1117010367815278650),(1160,16309330098),(1173,1139547611231748312),(1176,138555109933185),(1181,15302328503),(1182,15704998011),(1183,136354811527287),(1185,1040432130981970062),(1188,128656685785118),(1189,139104933011684),(1192,8929061886975671803965),(1194,15503745190),(1196,16309330130),(1199,16711983288),(1218,6973445756352803045408),(1223,4722911482202070376473),(1224,9335110972568355045570),(1243,136905574113464),(1245,9187505493132019597506),(1247,139104060407869),(1248,33248374904215516744073233),(1250,139103993299132),(1254,1139547611231781084),(1257,4722659249284238778385),(1265,136904701509808),(1276,1099011914909311159),(1293,4722929497701635285054),(1317,16912490593),(1325,1867947),(1328,396364600662482975),(1331,4722897966455654572094),(1332,4722915986902551748670),(1341,4722915988552020377655),(1353,4722911481653858361406),(1364,436899747295928349),(1386,1044962122311057582),(1391,74961887282221612415172670),(1398,76473229105300411766177986),(1401,1062978719843991756),(1403,76472823227382396752470203),(1404,626472924476854022259514900667),(1419,4243161012903637934105),(1432,34760565381070958293868591),(1448,1982578),(1461,8966135548799832473746),(1470,15369437304),(1472,125908511481958),(1473,1876176),(1476,136904701657254),(1489,37782990610577471851446327),(1492,30),(1496,516151),(1497,1491007),(1499,16309330134),(1500,1523770),(1503,1572928),(1505,1135043461848514738),(1506,1572927),(1507,8523413693231168536710),(1510,85768014356507),(1520,1139547611231781052),(1523,1058470170803527855),(1530,963872035351486494),(1546,12953460782),(1552,1876144),(1554,1062978719843827886),(1556,125357346119822),(1557,15302254734),(1558,1884262),(1560,2031736),(1562,1058470171273412785),(1563,1441967),(1564,1581231),(1566,1523775),(1574,138555110080629),(1576,227),(1583,4464630029828476837910),(1590,302093037140562511778227478578),(1596,1121523315976356014),(1602,4058499894839288782865),(1604,85765866643483),(1605,481917598943272974),(1613,1139541011677962287),(1619,127557241938065),(1631,16711983320),(1638,4612122903329330561041),(1648,1121530462734844057),(1650,576527830432464955),(1655,4501550554418610970686),(1656,576525630872182843),(1662,4501523500931586908202),(1663,15772237994),(1683,1089999766509469807),(1707,15369650290),(1715,4722884457306039967806),(1717,9335083948771232022684),(1720,7084126219145658695712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2067886 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10ec2c489590eb1 0x10ec2c44025804a 0xdfc077404b84ce 0x1d2c42187cd10e6) (w 0x3bc056404d9042 0x9aa028c37f14ce 0x1440a0405b8596 0x18a2028c05b14ce)) (q (w 0x2f140288841059a 0x1f1c1cc87e080a3 0x1340288745107a 0x9841f888f9006a) (w 0x12e42c28583044e 0x7c0318043005e 0x9425a80010266 0x1604150843c809b))) (q (q (w 0xa3c1b084611186 0xc0d5804d0b52 0x10c01b84b50972 0x256201bc0250096) (w 0x940b48cbf086e 0x2efc1218c308097 0xd43c186e11772 0xdc0258bc3044e)) (q (w 0x2f1400f8063096a 0x13dc0b4401f8002 0x7e012801f13f2 0x2e00580110121) (w 0x1e0c6168ba3012d 0x10c00f8bb30ea2 0x4625a876b005e 0x4ec5dc888d16d5)))) (q (q (q (w 0xd9400b80971752 0x12e42b68005127a 0xa5c49d401f8022 0x3ac13740258002) (w 0x5a43ac8013004a 0x15b400880050852 0x14057801f0972 0x7e25c856d0022)) (q (w 0x7c012c0310559 0x12e4008856d000a 0x15b4008800501ca 0x18a2008cc510972) (w 0x50a00fc02d187a 0x4407c40318072 0x14cc096853a806b 0x15f411388f4806f))) (q (q (w 0xe62b684d509c6 0x1f0a021c3bb1869 0x252a025c8390bea 0x13607c809b0f86) (w 0x13602685f5012d 0x6e2028c28f19c1 0x16e25b84a306c6 0x13e052804f014d)) (q (w 0xbfc02fc2710165 0x11e05d804680c3 0x128c253809d009d 0xa6a031c4cb0992) (w 0x545df406786ba 0x18c05382130126 0xb426584c9094e 0x18e1388ba9178a))))) (q (q (q (q (w 0x18c050801300d9 0x132c26484a3094e 0x127c25380b30662 0x2ca031c4c70996) (w 0x131c265849f094e 0x24c00a87d080db 0x2f1401684a711be 0x18c03682711752)) (q (w 0x543ee40638426 0x129c10980630e36 0x9c45d48bc5005a 0x128c253804f00da) (w 0x2002027c4cb0992 0x1fac031c125055a 0x1aea039c1170642 0x16f412286d108d6))) (q (q (w 0x1f9203bc6c70b72 0x16c3ef828510fa 0x6c01084d50a26 0x1ac22982ad15da) (w 0x11fc25a84b70fa6 0x129c26484a3093e 0x17c00a402191be 0x11fc25b80730042)) (q (w 0x131c26584a3093e 0x129c04b8bc5005a 0x562648b830426 0x127c00a80610e15) (w 0x2f1401684c70996 0x13c10984a7010a 0x2d415840159752 0x9a02fc109016e)))) (q (q (q (w 0x35c023822704c6 0x2fd41388bc500be 0x2cc13889850166 0x1cc40428bc5005a) (w 0xbec06488cc804f 0x1cbc08c82bd0262 0x12d43808731004e 0x131c265849f08fe)) (q (w 0x21404b8bc5005a 0x83a013c4a7009e 0x62023c90502d2 0x182464d858701f2) (w 0x12d43b184b70066 0x1d3416b80468033 0x129c06a80b90032 0xb1c3ca4019893e))) (q (q (w 0x9940f287070f2e 0xce138802d0342 0x82023c1ff00a5 0x11c029c7d10fba) (w 0x424019820f0e9a 0x1b413880670032 0x132c24f84b50ec6 0x25c5e2802d098e)) (q (w 0x54253804f010a 0x1b3c07f4019804e 0x9c4042802d03e2 0xce25380530e9a) (w 0x35c2023c90514b5 0xcc1068047056e 0x9c00c80b304e2 0x131c265849f002a)))))) (q (q (q (q (q (w 0x21404b8bc5005a 0xad200ac4a7009e 0x29a200cc0b304c6 0x4ec009893f127a) (w 0xb4147800906ca 0x15c00c806d178a 0xac07a809100aa 0x13c00a800b0556)) (q (w 0x127c25384b5096e 0x1cba005c4c70996 0xb43808731058e 0xbfc1098044802b) (w 0x2bb415d401984e2 0x45c5e68708804f 0x1f443ee88de8057 0x1c6c38788de8067))) (q (q (w 0x11e1638045894e 0x13e3e187b711bd 0x1140278151008d 0xce0168ba90066) (w 0x2f1401680190041 0x129c1388085002a 0xc9c1988041007e 0x2c04b82710066)) (q (w 0x13c1ba8026802b 0x12dc3e187b70e5e 0x2c24f84a708fe 0x84c4e9871e8033) (w 0x9e09285691176 0xfdc02d801b0da9 0x49423c888b0da6 0x129c5e685f508fe)))) (q (q (q (w 0x11fc25a802700ee 0x2f345e2802d0992 0xdd419384a7012e 0x15a200dc00b0082) (w 0x6c38886c50522 0xb426484a7096e 0x1d8c005804106ea 0x237a005c019096a)) (q (w 0x11fc25b8b8300e6 0x1145d484c90946 0xc845e680628037 0x12dc27988df0fd6) (w 0x9e25384a308fe 0x2172019c19b15bd 0xcc46f803f976e 0x17d425a87631ace))) (q (q (w 0x237a019c4c70bc2 0xcc02d87fb0336 0xb425b800b004e 0x5425a8097178a) (w 0x84398400b8032 0x25c00587d10fba 0x5600d80968017 0x2c00a833101fd)) (q (w 0xdcc04b400b894e 0x11fc25b80090276 0x322401587bc802b 0x2c25380150d52) (w 0x2edc03d400b9752 0x1745dc4015896a 0x25c00a86a916a2 0x11fc25a87631752))))) (q (q (q (q (w 0x30c00382fc8033 0x1c843e482c712a2 0xfe41fb87e30df6 0x41c314805b08f2) (w 0x11fc25a87630056 0x640248bc5005a 0x1e07c84a70016 0xfdc23c81170125)) (q (w 0x20a407f400b96a2 0x11fc25a80070016 0x1e5d480f9094e 0x237c314845306b5) (w 0x208c41c87f3020e 0x132425a84b7000e 0x3e400c8bc5005a 0x3c40f4007802a))) (q (q (w 0x11f421a843f0766 0x12dc1fb86a518be 0x2e2b680f90b6a 0x1c30985510819) (w 0x30f431484b70276 0x1d8c08380f9005a 0x3e400f400f896a 0x6e42718024802b)) (q (w 0xb5c007401991ce 0x1c473807a801f 0x3e007801b896a 0x1a0a00fc4b70011) (w 0x25c1b28bc701fa 0x5c00687511772 0x5a462880090026 0x1c47384b716a2)))) (q (q (q (w 0x3c00084b50ec6 0x2c1ad400f8036 0x401686291a4e 0x3e461e84b701be) (w 0x2425a8763020e 0x47c04b400b896e 0xecc21a400b8016 0x4016862908fa)) (q (w 0x1b8c37d811f07ee 0x12dc00586eb0dde 0x1d8c08380f9187a 0xe4012400b896a) (w 0x15442ac86f90e9a 0xb437588e70c52 0x1bbc37d83f70002 0x2c06b803d01b6))) (q (q (w 0x3e461e8007096e 0x2e25a8763020e 0xb431480091291 0x41c005872d0002) (w 0x12d43b184b701f2 0xb54065400b987a 0x1ec00540218002 0x2e00388e7096a)) (q (w 0x7ba012c2290df5 0x1f8c6938545137e 0xb400384b701b2 0x6c13d810f004a) (w 0x12d43b185bd01ba 0x263a012cc3d0016 0x1b743a489490b2e 0x12dc016810f004a))))))) (q (q (q (q (q (q (w 0x2c2de8c3d000e 0x9600d84b50ec6 0x3c01282d5018d 0x134a012c00b049e) (w 0x184c30885d50ac2 0xb540be830d0616 0x93c1494027800e 0xce00389c48057)) (q (w 0x6e201cc5bd021d 0xcc270803901da 0x30f425a8763096e 0x94013801b0016) (w 0xcb40824033801e 0x239c0158033064e 0x3c013800b000e 0x26ec0704033804a))) (q (q (w 0xe400c808100ca 0x239c25b80330c16 0x30f425a8763000e 0x94013801b0016) (w 0x26dc00c4033801e 0x9c00380330056 0x2c00d800f004a 0x9c0168629096e)) (q (w 0x16f400d80f9004a 0x30f425a87630016 0x134314400b801e 0x41a00ccc3d005a) (w 0x1c47380191296 0x38200cc4b50ec6 0x1f1c04085451322 0x239c00c82810aa2)))) (q (q (q (w 0x2c3dc87b7000e 0x243e34019896e 0x9625b87b90aa2 0x241c012809f19dd) (w 0x1ecc0ab80190f96 0x1b9461e8763000e 0x2e25a800b0e5e 0x2c0be80270041)) (q (w 0x344018400b801e 0x184403d80170b4a 0x239c25a82d5004e 0x3c0058177000e) (w 0x1d8c00d8107002a 0x15441b2400b896a 0x2c004c13b0012 0x73c157400b896e))) (q (q (w 0x239c07f875914b6 0x1e00580070532 0x12a005c4b70011 0x13c427b80f913f2) (w 0x560088b50801f 0x660b48c511711 0x240200dc075026d 0x1bc2010c4810906)) (q (w 0x1a9442040258052 0xa618180a2804f 0xa43df862d0289 0xd940e581eb005a) (w 0xae09488208053 0x43a88b311859 0x4ec02c8031805a 0x1642b684e118f2))))) (q (q (q (q (w 0xd940f5800101f6 0x1a425b802d000e 0xce525876a800f 0xf601680398606) (w 0xb401e86a91261 0x95a014c0070052 0x2ea201ec02d0606 0xec0d3861b0036)) (q (w 0xb401480010ea2 0x404181348037 0x33f43d44041805a 0x15b42708c790f8a) (w 0xb4000861700b2 0x6c02082b70052 0x6e07d81eb0066 0x278c09d803100d1))) (q (q (w 0x3ec1b28059096e 0x6e00d803307da 0xc240c080790529 0xcc0168001061a) (w 0x21fc3a1401b8036 0x6c109861d0c36 0x15b42708c790052 0xb4000803300b2)) (q (w 0x138463c815303d6 0x401980590ada 0xb400d822303d6 0x69c43f872c8063) (w 0x187430d81530062 0xa400d82230426 0x1642b684e118f2 0x7ac01680010066)))) (q (q (q (w 0x84c30e861b0402 0x2702018c0290036 0xa4109861d0c36 0xb400d822301d2) (w 0x12dc015401b8062 0xf401980310036 0xe4003c01f000e 0x1e0038257005a)) (q (w 0x1d3461b802d182a 0x6e3148007800e 0x1ea00fc0071435 0x1c53d40118022) (w 0xae2b684e08053 0xbe2016c00705fd 0x1c2e64031800e 0xe600382fa8067))) (q (q (w 0x8aa01ec56d09c5 0x27345a840418ada 0x1260038ce4808f 0x2d42026c0071525) (w 0x1ca45a8404f95f2 0x1562b68c4c80a7 0x2d4202bc9f916a1 0x1c0fc405997c2)) (q (w 0x1760038cf080b7 0x26202fc0070151 0x1ec5a840618ada 0x1964958b5080c7) (w 0x1e2b680070221 0x2d42033c56d028d 0x445a840699222 0x1ae2db801a8023)))))) (q (q (q (q (q (w 0x20d2036c0230035 0x5bc0124073875a 0x1160228614804b 0xb2035cbb100d5) (w 0x22fc40b402d82e2 0x1de5d887a680eb 0x219203cc6a51071 0xadc15f82bd008a)) (q (w 0x11627a84f70662 0xea03dc8c110a9 0x84c10c856b07da 0x216201dc4f509e6) (w 0x1f0c03f8c8b15e6 0x16ac1a68057102e 0x13dc278886100de 0xec27a84f3066a))) (q (q (w 0x1d8c2da803e8077 0x23043a6803b053e 0x2ea45df84f309e2 0x16e414f88288077) (w 0xee01d8c2d030a 0x1143e1807900ad 0x1d8c0ab80db0072 0xa7c37a843f04e2)) (q (w 0x13c40288cbf12be 0x2ea45e28bbf09ee 0x216408a874c8073 0x13d4278854f0aae) (w 0x13cc2aa8074807f 0x13cc45f404589ea 0x12c024405189ea 0x30b4022803b0f86)))) (q (q (q (w 0xec02680568077 0x30b401c8861008a 0x20e45e284f709e2 0x30841f682248073) (w 0x230427a84f30ac6 0xe627984f10072 0x79413885df011d 0x13cc27b8a61087e)) (q (w 0xd343b187a7177e 0x13cc28681a10072 0x257c047403b89e2 0x11a465f404984e2) (w 0xcec01d406f854e 0x1fec02288550a16 0x14a01dc4f309e2 0x13dc278803b009a))) (q (q (w 0x218441c8bc5066e 0x20a201dc03900de 0x2efc02481e5096a 0x2182026c0390f4e) (w 0xec01a87a70052 0xa65e2803900de 0x13c4022850d10a9 0x1340d0802909e6)) (q (w 0x33401a80528053 0xe619b84f709e2 0x2182014c0290e81 0x30b402781a70d46) (w 0xe4c43282270e9a 0x179c03481150f4e 0x20e4066804b001e 0x13d419b833509e2))))) (q (q (q (q (w 0x1c6a007c029177e 0x73c21f847f1552 0x13cc02c8065008e 0xa44238bbf09ea) (w 0x179443285f300ce 0x22a01dc00f10b2 0xadc0e7871b02d6 0x21942f98847178a)) (q (w 0x21843d388590bca 0xec49e8057177e 0x13c400784f700ce 0x179443289050052) (w 0x2bda007c00f10b2 0x24140148337066a 0xb4367403b91ce 0x2f145df82130442))) (q (q (w 0x1246108029108e 0x7a016cbbf049e 0x230461685b3007e 0x13cc278802d0f4e) (w 0xb641c8783178a 0x1e0c41c8bc5003d 0x205c021850a803f 0x158c610885510b2)) (q (w 0x13c401f81e30ab2 0x10e3a684f509e6 0xa3c21f80250d59 0x1e9c4308b7d0082) (w 0x10c00f85b70b56 0x211c5df84f3066e 0xb441c87830052 0x7c00a8052803f)))) (q (q (q (w 0x7e19b84f709e2 0x9603480c51aad 0x84c1108ccd0d9d 0xa44238bbf1842) (w 0xb600f87c30f06 0x211c02a821b1071 0x1e0c5df82bf0052 0x257c13880308083)) (q (w 0x2efc15f8bc50082 0x3dc03440318f06 0xc43a68bbf057e 0x30841098c2510b2) (w 0x7c3e184f509e2 0x1d3200fc02d0f06 0x5bc02f402d80b6 0x21845be828f0dea))) (q (q (w 0xb42db85ab0f4e 0x30442c8c210426 0x211c5df84f10e9a 0xb614c801f0052) (w 0x16d42d98b811051 0x308411083ef0036 0xcd4198802d0ac6 0xa45e284f509e6)) (q (w 0xadc482400f801e 0x12007c01f001e 0x13c400780530972 0x1600f833709ee) (w 0x1f0c48282d31ad5 0xa419b8335000a 0x1ec0214005803e 0x3e27984f1007e)))))))) (q (q (q (q (q (w 0x13c406081e310b1 0xc61de8036805b 0x30b42a7885907de 0x3c01682211182) (w 0xa419a833109e2 0x308427a84f30ac6 0xc2007c01f000a 0x13d4279856309e2)) (q (w 0x97c07387408063 0x2e0428687630342 0xc442c854f10aa 0xb4116822107de) (w 0xcd419884f10f86 0x158c3128029178a 0x1461084f509e6 0x1600787a7003e))) (q (q (w 0x9200fc03b003d 0x16007801f000a 0x1d3456a85571859 0x1400084f309e2) (w 0x308411183ee801f 0x13cc19a83310ac6 0xebc00284bd09ea 0x69c6428ba8803f)) (q (w 0x1d3456a800f185a 0x30843678213043e 0x13c400f8817194e 0x1400087a709e6) (w 0x3c0288846801f 0x6e01c801a803f 0x16c4414829f10c1 0x1400087a70b7a)))) (q (q (q (w 0x211a012c00f108e 0x6a007c00f096a 0x7c012800f0ff6 0x6002800100ee) (w 0x452d40058026 0x4e0008016801f 0x1252006c0010019 0x461440178002)) (q (w 0x7e0008c2a8037 0x62012c00100c5 0x400840198002 0x4624282e88003) (w 0x4c00680050621 0x3600a84ba800b 0x96a009c3c30035 0x8c00340158046))) (q (q (w 0x6e01180d2800f 0x1b2002c0050041 0x15cc00a402180c2 0xda00ac2790066) (w 0xbc036402398a2 0x646164029806a 0x342d585b31862 0x3601484b50972)) (q (w 0x1b8422380298ec6 0xa2016c00b0ed6 0xb4003c0cd000e 0x54218402d8002) (w 0xbe00684ba802b 0x25a008c3f70021 0xf0c00f40318d4a 0x2c5c04b403397ce))))) (q (q (q (q (w 0x940068763005a 0x82012cba9001a 0x943704021801a 0x224c1e18cfe804b) (w 0xc0d68bb903a6 0x3c4a1402d804a 0x3e015801d078a 0x760128003005a)) (q (w 0xb6006807d0ec5 0x76017801d0ea1 0x39c0388015004d 0x1d8c016801d002b) (w 0x760038625001a 0x6b44aa80130045 0x3e0128003001e 0x47c42f800508f1))) (q (q (w 0x1cc222844307ee 0x543b140058ec6 0x148c2ad80050ea2 0x13e4012800303d6) (w 0x341d786250c42 0x1c017801d001e 0x8b41fb801a800b 0x1d8c47b807301ce)) (q (w 0x39c0184015801a 0x1401580150ea2 0x3c00687630c4a 0x1dac003802f003a) (w 0x7a002cba90032 0x94001802f0112 0x2244009400f915e 0x30c2009c545118a)))) (q (q (q (w 0x25c01281a3019e 0x4c3c1876b0052 0xc002803d005e 0x13ec0354013804a) (w 0x1ec411686c30afa 0xfdc006806110da 0x2ea406680050022 0x5c5dc80970052)) (q (w 0x31b402e40118026 0x1e8c1fb86c3045a 0x20d439e88490f7e 0x33400680610022) (w 0xcc00980050052 0xf40128003005e 0x19c010400d800a 0xd92008c005001a))) (q (w 0x1461680110a9e 0x1c005800f001a 0x12dc0048006800b 0x9461c8002800f) (w 0x8007000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h84 h86 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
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
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2067886 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4094,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1151 u151 151),Z2106,(R Z3199 u190 190)⟩,⟨Z329,Z1412,Z2330,Z3691⟩,⟨Z598,Z1643,(R Z2616 u179 179),(R Z3940 u79 79)⟩,⟨Z822,Z1867,Z2948,Z4015⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),(R u98 Z2160 98),(R u63 Z3238 63)⟩,⟨Z401,(R Z1469 u157 157),Z2368,Z3823⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R Z2697 u84 84),Z3958⟩,⟨Z917,(R u98 Z1937 98),Z3012,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z185,(R Z4131 u109 109),Z185,Z185⟩,(R u18 Z1290 18),Z2224,Z3328⟩,⟨(R u65 Z449 65),Z1510,(R (R Z2458 u47 47) u176 176),Z3904⟩,⟨Z718,Z1763,(R Z2776 u56 56),(R Z3974 u79 79)⟩,⟨(R u18 Z984 18),(R u111 Z1995 111),Z3074,Z4057⟩⟩,⟨⟨⟨Z261,Z4150,Z261,Z261⟩,Z1369,Z2259,Z3582⟩,⟨Z525,(R u63 Z1560 63),Z2537,Z3921⟩,⟨Z788,(R u34 Z1810 34),(R u120 Z2901 120),Z3995⟩,⟨(R u18 Z1087 18),(R u120 Z2045 120),(R (R Z3122 u123 123) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,(R u34 Z2119 34),Z3220⟩,⟨Z336,Z1418,Z2336,Z3729⟩,⟨Z613,(R (R Z1654 u95 95) u128 128),Z2636,Z3945⟩,⟨(R Z828 u79 79),Z1894,(R (R Z2964 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2170,(R (R u63 (R Z3247 u47 47) 63) u191 191)⟩,⟨Z406,Z1478,Z2374,Z3854⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1731 98),Z2716,(R Z3962 u79 79)⟩,⟨Z941,(R u98 Z1949 98),(R Z3017 u90 90),Z4044⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,(R u18 Z1299 18),Z2233,Z3378⟩,⟨Z459,Z1515,(R u111 Z2463 111),(R Z3908 u109 109)⟩,⟨Z723,Z1778,Z2787,(R Z3979 u79 79)⟩,⟨Z1037,Z2011,(R Z3092 u188 188),Z4062⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,(R (R Z1389 u95 95) u123 123),Z2268,Z3632⟩,⟨Z541,(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z792,(R u98 Z1827 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3999⟩,⟨(R u18 Z1095 18),(R u120 Z2054 120),(R u63 Z3128 63),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4104 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z348 u79 79),Z1439,Z2342,Z3773⟩,⟨Z617,Z1659,(R (R Z2646 u119 119) u123 123),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2978,Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,(R (R Z2193 u47 47) u171 171),(R u63 Z3270 63)⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),(R Z2378 u109 109),Z3896⟩,⟨(R Z694 u142 142),(R u98 Z1737 98),(R Z2726 u181 181),(R Z3966 u79 79)⟩,⟨Z963,Z1964,(R u63 Z3025 63),Z4049⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1343,Z2247,Z3493⟩,⟨Z498,Z1530,Z2476,Z3912⟩,⟨Z780,Z1792,(R u63 Z2820 63),Z3984⟩,⟨Z1063,Z2018,Z3111,Z4066⟩⟩,⟨⟨⟨Z302,Z4160,Z302,Z302⟩,Z1394,Z2281,Z3639⟩,⟨Z558,(R u63 Z1573 63),(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨Z797,(R u98 Z1838 98),Z2918,Z4005⟩,⟨Z1133,Z2064,(R u63 Z3138 63),(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,(R u98 Z2151 98),(R u63 Z3233 63)⟩,⟨(R Z377 u136 136),Z1447,Z2350,Z3800⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u120 Z2678 120),Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1923 34),Z2992,Z4036⟩⟩,⟨⟨⟨Z159,(R Z4126 u109 109),Z159,Z159⟩,Z1280,(R u111 Z2207 111),Z3318⟩,⟨(R u65 Z441 65),Z1501,(R u127 (R u111 Z2425 111) 127),Z3900⟩,⟨Z701,(R u98 (R Z1745 u66 66) 98),(R Z2751 u125 125),(R Z3970 u79 79)⟩,⟨(R u18 Z971 18),(R (R Z1984 u47 47) u167 167),(R u63 Z3035 63),Z4053⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1363 u155 155),Z2255,Z3521⟩,⟨Z518,(R (R Z1548 u86 86) u90 90),Z2511,Z3917⟩,⟨Z784,Z1798,(R u63 Z2826 63),Z3991⟩,⟨(R Z1072 u86 86),(R Z2034 u56 56),(R (R Z3118 u123 123) u128 128),Z4070⟩⟩,⟨⟨⟨Z310,Z4167,Z310,Z310⟩,Z1401,(R (R Z2299 u47 47) u173 173),Z3645⟩,⟨(R Z587 u140 140),(R Z1628 u160 160),Z2594,Z3935⟩,⟨Z817,Z1852,(R Z2934 u185 185),Z4011⟩,⟨Z1142,Z2077,Z3184,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4097,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1153 u151 151),(R Z2111 u109 109),(R Z3200 u190 190)⟩,⟨Z330,Z1413,Z2331,Z3694⟩,⟨Z603,Z1644,(R Z2620 u179 179),Z3941⟩,⟨Z823,Z1868,(R (R Z2959 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4114 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1228 120),(R u98 Z2161 98),(R u63 Z3240 63)⟩,⟨Z403,(R Z1470 u157 157),Z2369,Z3843⟩,⟨Z652,(R u34 Z1721 34),Z2700,Z3959⟩,⟨Z922,(R u98 Z1942 98),(R Z3013 u90 90),Z4041⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4132 u109 109),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u18 Z1293 18),Z2228,Z3351⟩,⟨(R u65 Z450 65),Z1512,(R (R Z2459 u47 47) u176 176),Z3905⟩,⟨Z720,Z1764,(R Z2779 u56 56),(R Z3975 u79 79)⟩,⟨(R u18 Z985 18),(R u111 Z1999 111),Z3075,Z4058⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4151,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1370,Z2261,Z3602⟩,⟨Z529,(R u63 Z1562 63),Z2538,Z3923⟩,⟨Z789,(R u34 Z1811 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3996⟩,⟨(R u18 Z1089 18),(R u120 Z2047 120),(R u63 Z3125 63),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3221⟩,⟨Z342,Z1426,Z2338,Z3745⟩,⟨Z614,(R (R Z1655 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u109 109),Z2965,Z4022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1247,Z2173,(R u63 Z3265 63)⟩,⟨(R u1 Z415 1),Z1481,Z2375,Z3866⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1732 98),(R Z2721 u181 181),(R Z3963 u79 79)⟩,⟨Z960,(R u98 Z1950 98),(R u63 Z3019 63),Z4045⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1303 18),Z2235,Z3488⟩,⟨Z460,Z1516,(R u111 Z2465 111),Z3909⟩,⟨Z777,Z1780,(R u120 Z2793 120),(R Z3980 u79 79)⟩,⟨Z1038,Z2013,(R Z3093 u188 188),Z4063⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4156,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3633⟩,⟨Z546,(R u63 Z1569 63),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z793,(R u98 Z1828 98),(R (R u120 Z2911 120) u128 128),Z4000⟩,⟨Z1129,(R u120 Z2056 120),(R u63 Z3135 63),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4105,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z353,(R (R Z1441 u84 84) u90 90),Z2343,Z3774⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2647,Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z2989,Z4032⟩⟩,⟨⟨⟨Z139,Z4123,Z139,Z139⟩,Z1273,(R (R Z2195 u47 47) u171 171),(R u63 Z3271 63)⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),(R Z2379 u109 109),(R Z3897 u79 79)⟩,⟨(R Z695 u142 142),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R Z964 u84 84),Z1970,(R u63 Z3029 63),Z4050⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1344,Z2252,Z3495⟩,⟨(R (R Z509 u66 66) u90 90),Z1536,(R Z2487 u128 128),Z3913⟩,⟨Z781,Z1794,(R u63 Z2821 63),Z3985⟩,⟨Z1064,Z2020,Z3112,Z4067⟩⟩,⟨⟨⟨Z305,Z4161,Z305,Z305⟩,Z1395,Z2282,Z3641⟩,⟨(R Z560 u79 79),Z1606,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨Z814,(R u98 Z1839 98),Z2922,Z4006⟩,⟨Z1135,Z2065,(R u63 Z3139 63),(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4109,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1196,(R u98 Z2154 98),(R u63 Z3234 63)⟩,⟨(R Z378 u136 136),Z1452,Z2354,Z3813⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),(R u120 Z2679 120),Z3954⟩,⟨(R u18 Z896 18),(R u34 Z1924 34),Z2994,Z4037⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4127 u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1282 u90 90),(R u111 Z2209 111),Z3321⟩,⟨(R u65 Z443 65),Z1502,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3901⟩,⟨Z704,Z1746,(R (R Z2752 u119 119) u125 125),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 Z972 18),Z1985,(R u63 Z3036 63),Z4054⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4147,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1364 u155 155),Z2256,Z3553⟩,⟨Z519,(R (R Z1551 u86 86) u90 90),Z2512,Z3918⟩,⟨Z785,(R u34 Z1800 34),(R Z2829 u56 56),Z3992⟩,⟨(R Z1074 u86 86),(R Z2037 u56 56),(R (R Z3119 u123 123) u128 128),Z4071⟩⟩,⟨⟨Z314,Z1404,(R (R Z2300 u47 47) u173 173),Z3661⟩,⟨(R Z588 u140 140),(R Z1629 u160 160),Z2606,Z3937⟩,⟨Z818,Z1854,(R Z2935 u185 185),Z4012⟩,⟨Z1145,Z2088,Z3187,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1154 u151 151),(R Z2112 u109 109),(R Z3201 u190 190)⟩,⟨Z332,Z1414,Z2332,Z3697⟩,⟨Z610,Z1646,Z2624,Z3942⟩,⟨(R Z825 u79 79),Z1875,(R (R Z2960 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1229 u84 84) u86 86),(R u98 Z2163 98),(R u63 Z3241 63)⟩,⟨Z404,(R Z1471 u157 157),Z2370,Z3848⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),Z2701,Z3960⟩,⟨Z934,(R u98 Z1943 98),(R Z3015 u90 90),Z4042⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4133,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z1296 18),Z2229,Z3353⟩,⟨(R u65 Z452 65),Z1513,(R (R Z2460 u47 47) u176 176),Z3906⟩,⟨Z721,Z1769,(R u120 Z2781 120),(R Z3976 u79 79)⟩,⟨Z1023,(R u111 Z2002 111),Z3081,Z4059⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4152,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1375,Z2265,Z3603⟩,⟨Z530,(R u63 Z1563 63),Z2539,Z3924⟩,⟨Z790,(R u34 Z1814 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3997 u109 109)⟩,⟨(R u18 Z1093 18),(R u120 Z2051 120),(R u63 Z3126 63),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z345,Z1427,Z2339,Z3756⟩,⟨Z615,(R (R Z1656 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2966,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1248,Z2184,(R u63 Z3267 63)⟩,⟨(R u1 Z420 1),Z1490,(R Z2376 u109 109),Z3868⟩,⟨Z671,(R u98 Z1735 98),(R Z2722 u181 181),(R Z3964 u79 79)⟩,⟨Z961,Z1955,(R u63 Z3023 63),Z4047⟩⟩,⟨⟨⟨(R Z218 u133 133),Z4138,(R Z218 u133 133),(R Z218 u133 133)⟩,(R u18 Z1306 18),Z2240,Z3489⟩,⟨Z472,Z1525,(R u111 Z2466 111),Z3910⟩,⟨Z778,Z1789,(R Z2804 u86 86),Z3982⟩,⟨Z1039,Z2015,(R Z3094 u188 188),Z4064⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4157,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R (R Z1392 u95 95) u123 123),Z2271,Z3635⟩,⟨Z548,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z795,(R u98 Z1836 98),Z2912,Z4003⟩,⟨Z1130,(R u120 Z2057 120),(R u63 Z3136 63),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4106,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1184,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨Z366,(R (R Z1444 u84 84) u90 90),Z2344,Z3793⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),(R Z2670 u56 56),(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z2990,Z4034⟩⟩,⟨⟨⟨Z146,(R Z4124 u109 109),Z146,Z146⟩,Z1274,(R (R Z2196 u47 47) u171 171),(R u63 Z3274 63)⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3898⟩,⟨Z698,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),(R Z3968 u79 79)⟩,⟨(R Z966 u84 84),(R (R Z1982 u47 47) u167 167),(R u63 Z3030 63),Z4051⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1345,Z2253,Z3496⟩,⟨(R (R Z510 u66 66) u90 90),Z1542,Z2488,Z3915⟩,⟨Z782,Z1795,(R u63 Z2823 63),Z3986⟩,⟨Z1069,Z2026,Z3113,Z4068⟩⟩,⟨⟨⟨Z308,Z4165,Z308,Z308⟩,Z1399,Z2284,Z3642⟩,⟨(R Z564 u79 79),Z1617,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z815,(R u98 Z1841 98),Z2928,Z4007⟩,⟨Z1136,Z2068,(R u63 Z3140 63),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4111,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R u98 Z2157 98),(R u63 Z3236 63)⟩,⟨Z382,Z1456,Z2355,Z3816⟩,⟨Z633,(R u98 (R u65 Z1692 65) 98),Z2681,Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2997,Z4038⟩⟩,⟨⟨⟨Z172,(R Z4128 u109 109),Z172,Z172⟩,(R Z1285 u90 90),(R Z2220 u123 123),Z3325⟩,⟨(R u65 Z446 65),Z1503,Z2435,Z3902⟩,⟨Z707,Z1751,Z2753,(R Z3972 u79 79)⟩,⟨(R u18 Z973 18),(R u111 Z1986 111),(R u63 Z3037 63),(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1366 u155 155),Z2257,Z3559⟩,⟨Z522,(R (R Z1552 u86 86) u90 90),Z2513,(R Z3919 u79 79)⟩,⟨Z786,(R u34 Z1801 34),(R u120 Z2897 120),Z3993⟩,⟨(R u18 Z1081 18),(R u120 Z2040 120),(R (R Z3120 u123 123) u128 128),Z4072⟩⟩,⟨⟨Z317,Z1407,(R (R Z2302 u47 47) u173 173),Z3670⟩,⟨(R Z590 u140 140),(R Z1630 u160 160),Z2613,Z3938⟩,⟨Z819,Z1855,(R Z2938 u185 185),Z4013⟩,⟨Z1148,Z2089,Z3196,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1155 u151 151),(R Z2115 u109 109),(R Z3203 u190 190)⟩,⟨Z333,Z1416,Z2333,Z3726⟩,⟨Z612,Z1649,Z2630,Z3944⟩,⟨(R Z827 u79 79),Z1881,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2166,(R u63 Z3245 63)⟩,⟨Z405,(R Z1473 u157 157),Z2371,Z3849⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1730 98),Z2703,(R Z3961 u79 79)⟩,⟨Z935,(R u98 Z1948 98),(R Z3016 u90 90),Z4043⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4134,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u18 Z1297 18),Z2230,Z3375⟩,⟨Z455,Z1514,(R u111 Z2462 111),Z3907⟩,⟨Z722,Z1770,(R u120 Z2782 120),(R Z3978 u79 79)⟩,⟨Z1025,(R Z2007 u119 119),Z3087,Z4060⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,Z1381,Z2266,Z3613⟩,⟨Z531,(R u63 Z1566 63),Z2541,Z3925⟩,⟨Z791,(R u98 Z1826 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3998 u109 109)⟩,⟨(R u18 Z1094 18),(R u120 Z2053 120),(R u63 Z3127 63),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z347 u79 79),Z1430,Z2341,Z3765⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2977,Z4025⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1256,(R (R Z2191 u47 47) u171 171),(R u63 Z3268 63)⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),(R Z2377 u109 109),Z3895⟩,⟨(R Z693 u142 142),(R u98 Z1736 98),(R Z2724 u181 181),(R Z3965 u79 79)⟩,⟨Z962,Z1958,(R u63 Z3024 63),Z4048⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1341,Z2242,Z3491⟩,⟨Z486,Z1529,Z2472,Z3911⟩,⟨Z779,Z1791,(R u63 Z2817 63),Z3983⟩,⟨Z1048,Z2016,(R Z3096 u188 188),Z4065⟩⟩,⟨⟨⟨Z300,Z4159,Z300,Z300⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3637⟩,⟨Z554,(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),(R Z3930 u109 109)⟩,⟨Z796,(R u98 Z1837 98),Z2915,Z4004⟩,⟨Z1132,Z2059,(R u63 Z3137 63),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,(R u98 Z2148 98),(R u63 Z3232 63)⟩,⟨(R Z374 u136 136),(R (R Z1446 u84 84) u90 90),Z2345,Z3794⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),(R Z2673 u56 56),Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z2991,Z4035⟩⟩,⟨⟨⟨Z158,(R Z4125 u109 109),Z158,Z158⟩,Z1277,(R u111 Z2197 111),Z3317⟩,⟨(R u65 Z440 65),Z1500,(R u127 (R u111 Z2416 111) 127),Z3899⟩,⟨Z700,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),(R Z3969 u79 79)⟩,⟨(R Z967 u84 84),(R (R Z1983 u47 47) u167 167),(R u63 Z3031 63),Z4052⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1350,Z2254,Z3500⟩,⟨Z512,(R (R Z1547 u86 86) u90 90),Z2499,Z3916⟩,⟨Z783,Z1796,(R u63 Z2824 63),Z3988⟩,⟨(R Z1070 u86 86),Z2029,Z3117,(R Z4069 u109 109)⟩⟩,⟨⟨⟨Z309,Z4166,Z309,Z309⟩,Z1400,(R (R Z2297 u47 47) u173 173),Z3644⟩,⟨Z565,Z1624,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z816,Z1850,(R Z2933 u185 185),Z4008⟩,⟨Z1139,Z2076,Z3177,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4112,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u120 Z1217 120),(R u98 Z2158 98),(R u63 Z3237 63)⟩,⟨Z397,(R Z1468 u157 157),Z2367,Z3818⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),(R u120 Z2690 120),Z3956⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u98 Z1936 98),Z3003,Z4039⟩⟩,⟨⟨⟨Z176,(R Z4130 u109 109),Z176,Z176⟩,(R Z1286 u90 90),Z2223,Z3327⟩,⟨(R u65 Z447 65),Z1504,(R (R Z2456 u47 47) u176 176),Z3903⟩,⟨Z713,Z1754,Z2761,(R Z3973 u79 79)⟩,⟨(R u18 Z981 18),(R u111 Z1993 111),Z3071,Z4056⟩⟩,⟨⟨⟨Z249,Z4149,Z249,Z249⟩,(R Z1367 u155 155),Z2258,Z3581⟩,⟨Z524,(R u63 Z1557 63),Z2525,Z3920⟩,⟨Z787,(R u34 Z1802 34),(R u120 Z2898 120),Z3994⟩,⟨(R u18 Z1083 18),(R u120 Z2043 120),(R Z3121 u123 123),Z4073⟩⟩,⟨⟨Z320,Z1410,Z2329,Z3690⟩,⟨Z597,(R Z1631 u160 160),(R Z2615 u179 179),Z3939⟩,⟨Z820,Z1866,Z2947,Z4014⟩,⟨(R Z1150 u151 151),Z2093,(R Z3198 u190 190),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
