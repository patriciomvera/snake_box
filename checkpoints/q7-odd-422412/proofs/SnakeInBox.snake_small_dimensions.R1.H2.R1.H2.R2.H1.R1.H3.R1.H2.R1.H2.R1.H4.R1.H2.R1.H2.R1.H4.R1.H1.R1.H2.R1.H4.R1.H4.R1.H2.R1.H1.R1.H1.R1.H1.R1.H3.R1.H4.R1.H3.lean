import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577048 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11584834534455803985946) (lf 3244315) (lf 141838208024582)) (node (lf 32437673615379) (lf 7583965201) (lf 3506539) (lf 32437673615379)) (node (lf 127005875364007) (lf 194620672491619) (lf 138548935098396) (lf 127005875364007)) (node (lf 7583703087) (lf 1666395641519685682) (lf 7583703087) (lf 7583703087))) (node (node (lf 253969) (lf 95509714816837451367415836) (lf 3309867) (lf 253969)) (node (lf 1286173) (lf 12617996333166656897094) (lf 3375481) (lf 1286173)) (node (lf 32438747504683) (lf 13282196222757367775272) (lf 117659958689846) (lf 32438747504683)) (node (lf 32439284424723) (lf 1990887) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 5570256915) (lf 4094107681) (lf 3178821) (lf 5570256915)) (node (lf 10738720922) (lf 12765570287955625001034) (lf 3539327) (lf 10738720922)) (node (lf 128655344107691) (lf 1941613) (lf 1753174) (lf 128655344107691)) (node (lf 16443187381) (lf 68727329235005) (lf 16443187381) (lf 16443187381))) (node (node (lf 47832447049751) (lf 7047094345) (lf 3539291) (lf 47832447049751)) (node (lf 10805780625) (lf 139103053766813) (lf 1245208) (lf 10805780625)) (node (lf 15906218125) (lf 13577380161132188991568) (lf 131956831289446) (lf 15906218125)) (node (lf 3825655849) (lf 8658034801) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 2617434119) (lf 103366643826858) (lf 3490079) (lf 2617434119)) (node (lf 50031738707987) (lf 63228026216531) (lf 3285391) (lf 50031738707987)) (node (lf 3825541159) (lf 1612345848116297766) (lf 117658348077086) (lf 3825541159)) (node (lf 7583703057) (lf 66528306159669) (lf 7583703057) (lf 7583703057))) (node (node (lf 253959) (lf 139100906021021) (lf 3277107) (lf 253959)) (node (lf 121508719730837) (lf 14497276054) (lf 3187075) (lf 121508719730837)) (node (lf 58827831894059) (lf 136355080093864) (lf 131953610063926) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 1892535) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 1237015) (lf 11806492702015303909408) (lf 3490127) (lf 1237015)) (node (lf 2214846493) (lf 1802459) (lf 102264245534736) (lf 2214846493)) (node (lf 4094009387) (lf 68726792478765) (lf 1966192) (lf 4094009387)) (node (lf 31339772796967) (lf 14020102025498287898684) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 118209782210711) (lf 6107521035) (lf 3260771) (lf 118209782210711)) (node (lf 1482925) (lf 778331) (lf 131951596797976) (lf 1482925)) (node (lf 3288719399) (lf 132507057856689) (lf 136355146301546) (lf 3288719399)) (node (lf 8120639541) (lf 3187075) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 221195) (lf 1548349) (lf 3227941) (lf 221195)) (node (lf 102815008792731) (lf 6241820755) (lf 3391859) (lf 102815008792731)) (node (lf 11879653543) (lf 1908841) (lf 131951999451166) (lf 11879653543)) (node (lf 97318524493969) (lf 13724936103172250435636) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 5436219409) (lf 516151) (lf 3391803) (lf 5436219409)) (node (lf 18144022454295) (lf 66526426882073) (lf 3416479) (lf 18144022454295)) (node (lf 10994736874783114616842) (lf 58830516477995) (lf 117660227125306) (lf 10994736874783114616842)) (node (lf 7852171315) (lf 13872528070710125199416) (lf 7852171315) (lf 7852171315))) (node (node (lf 30238650343447) (lf 178126521466952) (lf 3473751) (lf 30238650343447)) (node (lf 2214830097) (lf 1794202) (lf 126453501706256) (lf 2214830097)) (node (lf 7315365933) (lf 13429788191944845393964) (lf 126458199326806) (lf 7315365933)) (node (lf 11437260579666835849238) (lf 139104060407996) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 7969822186296669536392) (lf 6241787981) (lf 3424615) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 778271) (lf 100066027552796) (lf 56628540153895)) (node (lf 96768768688294) (lf 132506990739632) (lf 138554572243056) (lf 96768768688294)) (node (lf 1116994424628740248) (lf 3293443) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 5033517067) (lf 8389107771) (lf 3162407) (lf 5033517067)) (node (lf 102265185861787) (lf 1761367) (lf 3277173) (lf 102265185861787)) (node (lf 15637815465) (lf 66527500755017) (lf 131953073193006) (lf 15637815465)) (node (lf 1466419) (lf 2040051) (lf 1466419) (lf 1466419))) (node (node (lf 1543675923) (lf 4228341791) (lf 3375425) (lf 1543675923)) (node (lf 86441664369572614550798358) (lf 136354006220952) (lf 3408255) (lf 86441664369572614550798358)) (node (lf 129205167038635) (lf 1630361895557480490) (lf 131953878499386) (lf 129205167038635)) (node (lf 12685058227) (lf 136905641238745) (lf 12685058227) (lf 12685058227))) (node (node (lf 47830836371475) (lf 56630687883271) (lf 3391835) (lf 47830836371475)) (node (lf 10805829785) (lf 51133398229021) (lf 136349106503696) (lf 10805829785)) (node (lf 15906218155) (lf 131957302050988) (lf 131956025983066) (lf 15906218155)) (node (lf 12282388631) (lf 210015311609918) (lf 12282388631) (lf 12282388631))) (node (node (lf 32437673631771) (lf 1504253957957566534) (lf 3342697) (lf 32437673631771)) (node (lf 10846928735012546469894) (lf 14765654176) (lf 126454307012636) (lf 10846928735012546469894)) (node (lf 1450033) (lf 64329148555315) (lf 1450033) (lf 1450033)) (node (lf 33539064487963) (lf 3482023) (lf 33539064487963) (lf 33539064487963))))) (node (node (node (node (lf 188423) (lf 11584834533905444192282) (lf 3277083) (lf 188423)) (node (lf 50029859659795) (lf 16174948497) (lf 3178861) (lf 50029859659795)) (node (lf 100067236446375) (lf 194621209395299) (lf 100066161770526) (lf 100067236446375)) (node (lf 7583703085) (lf 1666395090623021106) (lf 7583703085) (lf 7583703085))) (node (node (lf 385041) (lf 103916399665309) (lf 3522863) (lf 385041)) (node (lf 51129505521691) (lf 12617996333166656897046) (lf 3408249) (lf 51129505521691)) (node (lf 58827026571307) (lf 13282196226605859799080) (lf 119858981978166) (lf 58827026571307)) (node (lf 63225878470707) (lf 1990871) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 15944596496403) (lf 4094042145) (lf 3227973) (lf 15944596496403)) (node (lf 10738720918) (lf 12765570287955625000986) (lf 83572547584016) (lf 10738720918)) (node (lf 128655344124075) (lf 68727060930667) (lf 1785946) (lf 128655344124075)) (node (lf 12685058197) (lf 14020102025498824900700) (lf 12685058197) (lf 12685058197))) (node (node (lf 47832446984199) (lf 6107537483) (lf 3318163) (lf 47832446984199)) (node (lf 160532187676712) (lf 16980353181) (lf 119856968712216) (lf 160532187676712)) (node (lf 1433647) (lf 13577380161132188991536) (lf 136354877866086) (lf 1433647)) (node (lf 3825655833) (lf 1056889) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 4765048839) (lf 103366643826842) (lf 3522847) (lf 4765048839)) (node (lf 50031738707979) (lf 50033618214931) (lf 3375473) (lf 50031738707979)) (node (lf 3825606697) (lf 1612345848116068390) (lf 119857371365406) (lf 3825606697)) (node (lf 91882494582086001678942224) (lf 68727329415221) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 385031) (lf 139100905971869) (lf 3408183) (lf 385031)) (node (lf 8117414157133615939732) (lf 1777753) (lf 3219847) (lf 8117414157133615939732)) (node (lf 58827026554891) (lf 136355549880488) (lf 136351656640566) (lf 58827026554891)) (node (lf 133603213615283) (lf 1761463) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 17044108140563) (lf 11806492702015303843872) (lf 3359063) (lf 17044108140563)) (node (lf 2214846489) (lf 14765744282) (lf 1179664) (lf 2214846489)) (node (lf 7315234859) (lf 68727060930637) (lf 1982578) (lf 7315234859)) (node (lf 30239992635415) (lf 139104597410012) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 117659959279767) (lf 7181262859) (lf 3309923) (lf 117659959279767)) (node (lf 12081004712) (lf 6376087583) (lf 136349643374616) (lf 12081004712)) (node (lf 3154468903) (lf 132507057660081) (lf 138554169589866) (lf 3154468903)) (node (lf 8120639529) (lf 3195139) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 352267) (lf 4094124085) (lf 3260709) (lf 352267)) (node (lf 120407194837147) (lf 7852433491) (lf 3424627) (lf 120407194837147)) (node (lf 12416524455) (lf 66528037642343) (lf 136350046027806) (lf 12416524455)) (node (lf 132503030849705) (lf 139104933028083) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 114910844559497) (lf 516143) (lf 3522875) (lf 114910844559497)) (node (lf 2214846491) (lf 16711885015) (lf 3441021) (lf 2214846491)) (node (lf 10994736881380184383498) (lf 1630362445917470794) (lf 119859250413626) (lf 10994736881380184383498)) (node (lf 4094107701) (lf 13872528070710125068344) (lf 4094107701) (lf 4094107701))) (node (node (lf 47830836387863) (lf 6912925767) (lf 3490135) (lf 47830836387863)) (node (lf 2214797329) (lf 1810525) (lf 128652524994576) (lf 2214797329)) (node (lf 11879686315) (lf 13429788193594314162220) (lf 131955757547606) (lf 11879686315)) (node (lf 11437260579116744491030) (lf 1139544861982818492) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 7969822190145161576584) (lf 7315529805) (lf 3457383) (lf 7969822190145161576584)) (node (lf 30239724199943) (lf 14832836817) (lf 102265050841116) (lf 30239724199943)) (node (lf 11812593834) (lf 132506990543024) (lf 138555109113976) (lf 11812593834)) (node (lf 1116994424628641944) (lf 3326211) (lf 1116994424628641944) (lf 1116994424628641944)))) (node (node (node (lf 11544002701) (lf 68723570860085) (lf 3211559) (lf 11544002701)) (node (lf 119857371906203) (lf 48934106587207) (lf 3309941) (lf 119857371906203)) (node (lf 15637881001) (lf 66527500754985) (lf 136351119769646) (lf 15637881001)) (node (lf 32439284441139) (lf 2040039) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 3422740499) (lf 4228309039) (lf 3408193) (lf 3422740499)) (node (lf 88521357615255) (lf 1794139) (lf 3441023) (lf 88521357615255)) (node (lf 129205167055019) (lf 1933547) (lf 133053390143546) (lf 129205167055019)) (node (lf 12148170901) (lf 1121530463204868280) (lf 12148170901) (lf 12148170901))) (node (node (lf 47832446984211) (lf 5973286983) (lf 3440987) (lf 47832446984211)) (node (lf 10805829777) (lf 68725718605853) (lf 85772107743256) (lf 10805829777)) (node (lf 12685025453) (lf 138554573168812) (lf 136354072559706) (lf 12685025453)) (node (lf 828762948696850582) (lf 8658067577) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 50029859676187) (lf 1712209) (lf 3391851) (lf 50029859676187)) (node (lf 10847144907794660253702) (lf 14497218720) (lf 128653330300956) (lf 10847144907794660253702)) (node (lf 3288719405) (lf 63228563054643) (lf 3288719405) (lf 3288719405)) (node (lf 33539064422427) (lf 3514795) (lf 33539064422427) (lf 33539064422427))))) (node (node (node (node (lf 319495) (lf 103916399583387) (lf 3490077) (lf 319495)) (node (lf 32437673615371) (lf 50033618231379) (lf 3244397) (lf 32437673615371)) (node (lf 126456052383911) (lf 1892455) (lf 102265185058846) (lf 126456052383911)) (node (lf 3288670225) (lf 2007157) (lf 3288670225) (lf 3288670225))) (node (node (lf 253963) (lf 139100906021045) (lf 3211569) (lf 253963)) (node (lf 85837127663781805736280084) (lf 12617996333166656798742) (lf 3424633) (lf 85837127663781805736280084)) (node (lf 58827831877675) (lf 136905372803303) (lf 126456051843126) (lf 58827831877675)) (node (lf 63225610002451) (lf 1990839) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 99516339658901) (lf 3825606689) (lf 3293509) (lf 99516339658901)) (node (lf 10671571094) (lf 12765570287955624935450) (lf 86871082516496) (lf 10671571094)) (node (lf 1417261) (lf 62129722712141) (lf 1884262) (lf 1417261)) (node (lf 16443220149) (lf 14020102025498824900668) (lf 16443220149) (lf 16443220149))) (node (node (lf 100615985504407) (lf 7181279307) (lf 3514795) (lf 100615985504407)) (node (lf 1417385) (lf 138553297944732) (lf 126454038577176) (lf 1417385)) (node (lf 26941189349415) (lf 13577380161132188794928) (lf 138553901154406) (lf 26941189349415)) (node (lf 8120639543) (lf 1056881) (lf 8120639543) (lf 8120639543)))) (node (node (node (lf 92919001391241) (lf 103366643761306) (lf 3178789) (lf 92919001391241)) (node (lf 85231410240267290920763402) (lf 63227757748243) (lf 3457393) (lf 85231410240267290920763402)) (node (lf 7046832169) (lf 1612345298024710182) (lf 126454441230366) (lf 7046832169)) (node (lf 97318524526737) (lf 13724918087124272185396) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 385055) (lf 139100905906333) (lf 3424567) (lf 385055)) (node (lf 8117414157133615939724) (lf 66526426882133) (lf 3375485) (lf 8117414157133615939724)) (node (lf 58827831861259) (lf 1925227) (lf 138550679928886) (lf 58827831861259)) (node (lf 133053122248883) (lf 2039929) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 47830433718291) (lf 11806492702015035408416) (lf 3408215) (lf 47830433718291)) (node (lf 2214846481) (lf 14765744282) (lf 117657408552976) (lf 2214846481)) (node (lf 4094042157) (lf 68727060930605) (lf 2031736) (lf 4094042157)) (node (lf 11437260579666835947558) (lf 139104597409980) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 6789122479188201341064) (lf 6241755211) (lf 3342691) (lf 6789122479188201341064)) (node (lf 1368103) (lf 778327) (lf 138548666662936) (lf 1368103)) (node (lf 11142112670088899674150) (lf 132506789224625) (lf 133057014022256) (lf 11142112670088899674150)) (node (lf 8120639513) (lf 3227907) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 614411) (lf 4094124077) (lf 3309861) (lf 614411)) (node (lf 120409073885339) (lf 6241853525) (lf 3506547) (lf 120409073885339)) (node (lf 15637749927) (lf 62129454243913) (lf 138549069316126) (lf 15637749927)) (node (lf 132503030849681) (lf 139104933028021) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 792721505079361672) (lf 516127) (lf 3277117) (lf 792721505079361672)) (node (lf 2214846487) (lf 14564384921) (lf 3359103) (lf 2214846487)) (node (lf 102816082665643) (lf 1630362445917470762) (lf 126456320278586) (lf 102816082665643)) (node (lf 7852204085) (lf 13872528070709319761976) (lf 7852204085) (lf 7852204085))) (node (node (lf 47832447000599) (lf 5839052807) (lf 3539287) (lf 47832447000599)) (node (lf 10805829789) (lf 68725718605909) (lf 131951059927056) (lf 10805829789)) (node (lf 12684992683) (lf 139104396091627) (lf 126458467762266) (lf 12684992683)) (node (lf 101717107859607) (lf 1056831) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 7969822190145161560200) (lf 7315628109) (lf 3506535) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 14765719760) (lf 1277980) (lf 56628540203047)) (node (lf 11812593830) (lf 1085497268139327664) (lf 11812593830) (lf 11812593830)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963)))) (node (node (node (lf 2080514059) (lf 8389107765) (lf 3162411) (lf 2080514059)) (node (lf 119859250954395) (lf 48934106587159) (lf 3342709) (lf 119859250954395)) (node (lf 15637749897) (lf 66528037642313) (lf 102266795671606) (lf 15637749897)) (node (lf 63225610018867) (lf 2040023) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 5570224147) (lf 4228309023) (lf 3522881) (lf 5570224147)) (node (lf 87971601793174) (lf 51133398278219) (lf 3473791) (lf 87971601793174)) (node (lf 102266259734699) (lf 15839617194) (lf 136351925076026) (lf 102266259734699)) (node (lf 16443154611) (lf 2072701) (lf 16443154611) (lf 16443154611))) (node (node (lf 30238650327047) (lf 7047028807) (lf 3473755) (lf 30238650327047)) (node (lf 10805813401) (lf 16980353243) (lf 100065759117336) (lf 10805813401)) (node (lf 15906250925) (lf 1974385) (lf 138553095848026) (lf 15906250925)) (node (lf 1515577) (lf 8658067569) (lf 1515577) (lf 1515577))) (node (node (lf 50029725442067) (lf 7583965261) (lf 3441003) (lf 50029725442067)) (node (lf 100617059377319) (lf 120960776274080) (lf 131951865233436) (lf 100617059377319)) (node (lf 3288719401) (lf 1666395641519816786) (lf 3288719401) (lf 3288719401)) (node (lf 11584834534455804051498) (lf 3547567) (lf 11584834534455804051498) (lf 11584834534455804051498))))) (node (node (node (node (lf 581639) (lf 102816351084699) (lf 3522845) (lf 581639)) (node (lf 50031738740763) (lf 63227623530515) (lf 3342701) (lf 50031738740763)) (node (lf 3288670247) (lf 1612345848116297798) (lf 1294366) (lf 3288670247)) (node (lf 7583703081) (lf 68727597867123) (lf 7583703081) (lf 7583703081))) (node (node (lf 385035) (lf 139100906021037) (lf 3162419) (lf 385035)) (node (lf 121508719730843) (lf 12617996332616565440534) (lf 3449251) (lf 121508719730843)) (node (lf 32438747488267) (lf 132506789404841) (lf 128655075131446) (lf 32438747488267)) (node (lf 63225878437907) (lf 1892567) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 12080873621) (lf 11806492702015303909424) (lf 3440975) (lf 12080873621)) (node (lf 1318945) (lf 12765570287405265141786) (lf 100065222246416) (lf 1318945)) (node (lf 3288703019) (lf 62129722712109) (lf 1917034) (lf 3288703019)) (node (lf 1499191) (lf 14020102025498824769596) (lf 1499191) (lf 1499191))) (node (node (lf 118208171548823) (lf 7181393995) (lf 3162467) (lf 118208171548823)) (node (lf 1482921) (lf 6376087639) (lf 128653061865496) (lf 1482921)) (node (lf 3288719403) (lf 13577380161131920359472) (lf 131957099724906) (lf 3288719403)) (node (lf 66524279136281) (lf 3162371) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11275534473) (lf 102816283967642) (lf 3195173) (lf 11275534473)) (node (lf 85232590831888008332066826) (lf 63228026183699) (lf 3482023) (lf 85232590831888008332066826)) (node (lf 7046897705) (lf 15571148966) (lf 128653464518686) (lf 7046897705)) (node (lf 132503030849709) (lf 13724936101522781667380) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 5436088337) (lf 516155) (lf 3522871) (lf 5436088337)) (node (lf 1302559) (lf 66526426882121) (lf 3391869) (lf 1302559)) (node (lf 10994520702001000833034) (lf 59930565173323) (lf 1523770) (lf 10994520702001000833034)) (node (lf 1482805) (lf 13872528070710125199448) (lf 1482805) (lf 1482805))) (node (node (lf 17044108140551) (lf 11806492700915523780640) (lf 3424599) (lf 17044108140551)) (node (lf 2214830105) (lf 14765744282) (lf 119856431841296) (lf 2214830105)) (node (lf 7315267629) (lf 13429734148749316948012) (lf 2064508) (lf 7315267629)) (node (lf 11437260579666835947542) (lf 139104597278908) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 7969822190145161576596) (lf 7315497035) (lf 3359079) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 6376054815) (lf 86871887822876) (lf 30239724216359)) (node (lf 96768768688294) (lf 132506990739664) (lf 136355548954736) (lf 96768768688294)) (node (lf 136901614280857) (lf 3260675) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 2885902347) (lf 4094124061) (lf 3326245) (lf 2885902347)) (node (lf 120409073901723) (lf 7852499029) (lf 3178869) (lf 120409073901723)) (node (lf 12416589993) (lf 62129454243881) (lf 1425454) (lf 12416589993)) (node (lf 1080961228892078224) (lf 136355885498548) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 936845490254913676) (lf 4228341815) (lf 3350935) (lf 936845490254913676)) (node (lf 2080595991) (lf 16711884953) (lf 3383707) (lf 2080595991)) (node (lf 129204361732267) (lf 1630362445917274154) (lf 128655343566906) (lf 129204361732267)) (node (lf 12416622771) (lf 16712114409) (lf 12416622771) (lf 12416622771))) (node (node (lf 30238650327059) (lf 6912794631) (lf 3359067) (lf 30238650327059)) (node (lf 88521357598865) (lf 68725718605901) (lf 133050571571216) (lf 88521357598865)) (node (lf 11611234445) (lf 139104396091565) (lf 128657491050586) (lf 11611234445)) (node (lf 12282388647) (lf 778303) (lf 12282388647) (lf 12282388647))) (node (node (lf 1269787) (lf 614471) (lf 3539303) (lf 1269787)) (node (lf 56628540137479) (lf 14765719712) (lf 119857237147676) (lf 56628540137479)) (node (lf 11745444006) (lf 1990771) (lf 11745444006) (lf 11745444006)) (node (lf 33539064487979) (lf 3449251) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 2080514055) (lf 8389107741) (lf 3244331) (lf 2080514055)) (node (lf 119859250970779) (lf 47834326425623) (lf 3252619) (lf 119859250970779)) (node (lf 1400875) (lf 66528037642281) (lf 1490998) (lf 1400875)) (node (lf 63225475784723) (lf 2039991) (lf 63225475784723) (lf 63225475784723))) (node (node (lf 3422773267) (lf 4094107697) (lf 3547567) (lf 3422773267)) (node (lf 87971601793174) (lf 51133398278171) (lf 3506559) (lf 87971601793174)) (node (lf 128654538801323) (lf 1925290) (lf 138550948364346) (lf 128654538801323)) (node (lf 12685090997) (lf 68727329366077) (lf 12685090997) (lf 12685090997))) (node (node (lf 47830836371463) (lf 5973352521) (lf 3490139) (lf 47830836371463)) (node (lf 10805813393) (lf 14832853149) (lf 102264782405656) (lf 10805813393)) (node (lf 15906349229) (lf 62129722695729) (lf 128658296356966) (lf 15906349229)) (node (lf 3825655861) (lf 1056893) (lf 3825655861) (lf 3825655861))) (node (node (lf 50031738724379) (lf 7583965257) (lf 3457387) (lf 50031738724379)) (node (lf 127005338443943) (lf 63229100089443) (lf 136349911810076) (lf 127005338443943)) (node (lf 3288719377) (lf 1666395641519816754) (lf 3288719377) (lf 3288719377)) (node (lf 11584834534455804051482) (lf 3383707) (lf 11584834534455804051482) (lf 11584834534455804051482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e2237c4b708dd 0x21c05c4575896e 0xff421e4577846a 0x15e618983ae887b) (w 0x15ee1ff84b507b1 0x10522bec4b70969 0x944071844508c6 0x11ce1fc84728aff)) (q (w 0x15f42504581861a 0x15e42c1c3d90afb 0x12d425b848a8b0b 0x16261fe840a8b0f) (w 0xd44208849f0909 0x4ec0bb435181c6 0x163607a816c8b17 0xf622c7c1810499))) (q (q (w 0xff42604591897e 0x102e205859387b2 0x147227ec21709f9 0x30a2cac22f0462) (w 0x12a4213459781b6 0x16660f281cc884f 0x5ca2cdc219048d 0x5641e6459d831e)) (q (w 0xd5419d459f82aa 0x168e03380c28b43 0xeea2d2c22f0495 0x119422445a7856e) (w 0x10b61fb842c8893 0x10ee25784b10875 0x10c22d4c4b708ad 0x2542a144318962)))) (q (q (q (w 0x16a425645ab8a5e 0x12ee25d83d88b5b 0x15022c9c593085d 0x129c22745af85da) (w 0x112e25b844a889f 0xff421144b78942 0x16c625884ae8847 0x105a1fdc3fb0811)) (q (w 0x150a1fac0e307ea 0x8c428f4409812e 0x16ce03480c2882f 0x113422cc4b108b1) (w 0x70c0548046889b 0x2a61448554808f 0x70e10c82170a01 0xf6412585750969))) (q (q (w 0x13e2280c21f096b 0xc2a2bac535042e 0xbfc28745b58626 0xca619483708b6f) (w 0x123225fc465097d 0x39c0f843f987f2 0x5fc12641f183e6 0x1236253849283e7)) (q (w 0x10ee1e3843b0491 0x16e629180f50aa9 0x12941e383f70965 0x6dc0df820a87ef) (w 0x129609a8172836f 0xf9a259c4390491 0x420685bb8952 0x48c09585bd81c6))))) (q (q (q (q (w 0x4ae1c385128247 0x1452248c4b10921 0xf9c000412b8256 0xe1c1c043e787d2) (w 0x5d40a9814087d3 0x79427545bf82ee 0x4a428d44eb83c6 0xff4219451b8a7a)) (q (w 0x10ce1c383c687fb 0x9322e0c0f50619 0xd5419e45c383ca 0xe1410883ce867b) (w 0x171e21c824c8b8b 0x167a2e4c1e50a99 0x172e09f80e9072e 0x5ca2e6c48f08fd))) (q (q (w 0x5ca2e7c15502b6 0x44408245d18222 0x7fa088c17302ee 0x12c423d45d38346) (w 0x124c253847c88f7 0x7f2249c37d0666 0x3b418745d587fa 0x1766188830e8baf)) (q (w 0x13522ebc3110bad 0x58c0c0851902fe 0x13561a183c882ff 0x11c22edc34306c9) (w 0x35417c4471894e 0xcde2e68336894f 0xffe1ff84ad0791 0x94400085bb0881)))) (q (q (q (w 0x66c0d085bc8883 0x177617485428b77 0x2e22efc0db0181 0xeca029c2ef00a6) (w 0xe1c2bec3d90afa 0x178e22c84b88bc3 0x11022f2c3d90582 0xf2a2f3c26304d2)) (q (w 0x25c10545e982be 0xb041ff84568bd7 0x115e1a1833287ff 0x17b614582850881) (w 0xb0423f848f08b9 0x1e405c447f8672 0x17440bb42398472 0xdf42328494891f))) (q (q (w 0x35c061449588be 0x164e2c981ce81af 0x2f22e8c40b0171 0x12fc22945ef8092) (w 0x102c2bb44bf87b2 0x12e625c83d88817 0xf0c257c4af0962 0x114e23284528963)) (q (w 0x80c2bbc3fd0981 0x31c060420387b2 0x10be21f842e8be3 0xf622f9c0610171) (w 0xc4c18345878b0e 0x110e22182508beb 0xb122fbc0c705f5 0x111412845f9810e)))))) (q (q (q (q (q (w 0x111625e83d884a3 0xf6222fc46508bd 0x1840e744bd8aee 0x17ee03280c28aef) (w 0xb0a25ec4bd03fd 0x9e22f1c3d90bc6 0x78c12645fd84a6 0x15e61f085788bff)) (q (w 0x16622cdc22f0b35 0x8f42f945998462 0x14061ef85008be7 0x21f8c3f10001) (w 0xfac00043f387e6 0xfb61f6800087d7 0x38a000c3ef0001 0x103c07143ef881a))) (q (q (w 0x103e20880e2881b 0x38a208c41301c5 0x13041ec40e3882a 0x1016232840487b3) (w 0x119a203c43f080d 0x12a420c44138952 0x1066254841c882b 0x10321f5c4ab07d5)) (q (w 0x127c1f6440d8956 0x103e24f840e87db 0x11a220ec49f0885 0x1224000443f8912) (w 0x104624484108003 0x9421f8c46307e1 0x10dc1f9425188c6 0x10de1ef859a87e7)))) (q (q (q (w 0x942221c2ef0be5 0xc0a231c2af055a 0x99c2fe446588d6 0x11a611f83b088cf) (w 0x16c42508363078a 0x111425c857b07f2 0x127e10b82488913 0x10e2254c2670bc9)) (q (w 0x161c1b244ab8af6 0xecc25b82a28983 0x113622682c68b0f 0x57e1e7815f06b1) (w 0xbe21f9c3f308d9 0x12ac126446d81be 0x166e03b85ee8957 0x13022f2c1250afd))) (q (q (w 0x123422344c18686 0x16b4161444786fa 0x161e02a85868bdf 0x17ce1a1826707fd) (w 0xc1c160845f08e9 0xf0a23ac26704a6 0x16c4160837d065e 0x17f61a0833a865f)) (q (w 0x161a300c0490185 0xfdc1d9458783ce 0xfce1f9830087ef 0xccc301c5cd08a1) (w 0x99c12982ff0542 0x3642d146058512 0xd341a5857e8b47 0x57e0af83ca8c0f))))) (q (q (q (q (w 0xb0a304c2190969 0xe5a03dc07b05b6 0x66410541c5838a 0x125416042c380ee) (w 0xdbe188836e892b 0x7161e581c507a1 0x121a05fc077017d 0xd0c1e1460b87ea)) (q (w 0xd3e242834e8c1b 0x95612a80030549 0xe3a307c01107cd 0xe3e1d783b5036a) (w 0x9b6138826d04f1 0x11e2308c46b0601 0xe1c306461387ea 0xdbe1b783068c1b))) (q (q (w 0x83c10681b90359 0x185e02f85e68c2b 0xd6a30cc2530541 0x4e619f833b0272) (w 0xd6e13e834b06c1 0x186e140818906cd 0x17162be85c50491 0x1876207841f0261)) (q (w 0x169230fc2190491 0x6b410445a58432 0xfbc20c812e8c43 0x12ec246837c8c47) (w 0x166e063859a8c4b 0x12fc30cc2890c31 0x189e1ab83cc897f 0x109209ec1590279)))) (q (q (q (w 0xe420c5c18b081a 0x10961be83830362 0x18a60c1818707e9 0x946128849b0719) (w 0xc1a214c4290351 0x4b419c449b84c2 0x18b614482a28c57 0x8022c1c5830769)) (q (w 0xe1c1fb462f87fa 0x106409943f787aa 0x7b4295441987de 0x18ce09d820e8c63) (w 0x181a31ac11f02e5 0x92231bc31d063e 0xf1a31cc1e9043a 0x18ee10e8249036a))) (q (q (w 0x5ee0bd817d07dd 0x83a31ec09705a1 0xf4231fc20d0372 0x6540b942298452) (w 0x6e60dc83ce8c83 0x3020cac19502e9 0x1916048864381aa 0x1862323c0d90185)) (q (w 0xcfa226c289089a 0x3b40bb46498276 0xdbe239836e8c97 0xca2326c1a306fd) (w 0x16f2327c0e5031e 0x4f419d46518292 0x12441c0413d867e 0x194e211816c8703))))))) (q (q (q (q (q (q (w 0x17fa32ac1a30399 0x86c0fe45ff8302 0x155a10dc2370336 0x10c052423785fe) (w 0xbfc1bf404380fa 0x8c01684c480fb 0x196603082a28caf 0x8642eac5d507b1)) (q (w 0x19761cf853c8cb7 0x4bc210c3f10841 0x19861cb83cc8cbf 0x832331c2350a0d) (w 0x31433146658b9e 0x19a62c0845c8ccf 0x193a310c2270c41 0x4d4332464f86ae))) (q (q (w 0x19ae03286468ccb 0xbd2336c663082e 0x99c13c466f85a6 0x19b41ce81f084f3) (w 0xeac20b41f18756 0x6dc0d6820a8ce3 0x19d617282f68ce7 0x148a1c9c3930799)) (q (w 0x8c429646778462 0x19e611884c68a5b 0xbda1acc3590799 0x19f6169867b8556) (w 0xf2a33fc31306c5 0x99c1624395872a 0xb3604a82cc8d03 0xfba2c3c2b10b0d)))) (q (q (q (w 0x16042224427884e 0xac426f458185fe 0xac426e46838a7a 0xac42a6452b8a56) (w 0x47c0b7468589c2 0x195e141865682df 0x45608c811502e9 0x99c17f8669058d)) (q (w 0x19242a3411987ae 0xa2412981190cd3 0xe94080854b0a8a 0x19c42a082310a3e) (w 0x31407680770812 0x1d602280748233 0x1692338c0690a81 0xbac2fc45a587be))) (q (q (w 0x176e1ee85da8bf3 0x1352219c3db0865 0xbbc32c44d587ba 0xb9e173862c85df) (w 0x1ea233c2e908cd 0xba430c407b85d6 0x18661ed863885d7 0x17fa25fc2e9097d)) (q (w 0xf842c245ff8462 0x17861ed85e08b0b 0x10ea12ac2ed04a9 0xba4226443b87be) (w 0x18b61ef863a889b 0x196a304c22f0c11 0xbb423a4639845e 0x12261ed848888eb))))) (q (q (q (q (w 0x18321adc3dd06b5 0xf942ff460d87c2 0x12a617484a88bff 0x18e2304c3df0c11) (w 0xbb4302463987be 0x181610f843a85db 0xc2a31dc2ff0611 0x94c2b2430b84a6)) (q (w 0x40407e83288cb3 0x106c07c410182ea 0xc86309832081f3 0xf1a309c2670671) (w 0xf4203dc07b0b5a 0xe5c31345ad86ae 0x196e0a486228c4f 0x148221ac4110869))) (q (q (w 0xc4c1d845218a56 0xd661cb83588a57 0xf5c16d85ef0865 0x3f40ba45ef8512) (w 0xf6c257843281fb 0x18dc15783ae895f 0x73a303c3db0c0e 0x89410546378346)) (q (w 0x17a62f483ce8d0f 0x5ba344c0230995 0x8bc32a416f81da 0x194e32983d88cab) (w 0x1a2e11783dd0889 0x1942346c06103a1 0x12f2328c16d0026 0x60412544bd845e)))) (q (q (q (w 0x6860d081d28d1f 0x6d608481b501c5 0x12aa348c4370ad5 0xf7c03d44ab83ca) (w 0x3ea03dc21f05b6 0xefc1b140098012 0x109c0d443bf8762 0x109e2e683348353)) (q (w 0x15ea349c08507cd 0x103c1a74695845e 0xdce1418372869f 0x2f2207c62f07b1) (w 0x1741f340bd818e 0xe4614983908c5f 0x30a20ac41507dd 0x1a66024869781aa))) (q (q (w 0x12f22e9c22f0ba5 0xf84295469b8346 0x1a760c086088a57 0xc24186825d0645) (w 0x2060408692861b 0x175202bc0570c5d 0xe0a191c22f0252 0xc041c8c37f0722)) (q (w 0xfbc1fa8413093a 0x104e090816c8603 0x175606d828305f1 0xf42236c28308d9) (w 0x31c2fd462f85c6 0x1a4e09481fc8bf7 0x6fe0e081bf0799 0xd4a0e0c2ff0705)))))) (q (q (q (q (q (w 0x9bc1a9460b8c16 0xfd423c830c8d3f 0x1a8e03285968d43 0xf8c18984690cfd) (w 0x9241e083b288d3 0x63425246a58942 0x1aa60ba85168d4f 0x5a60bc80ed02d2)) (q (w 0x1702110c4350441 0x77c1f7443584a6 0x13ac31884dc8d57 0x3f60c880fc89bb) (w 0x16b2275c1810969 0x8cc28b45ad844e 0x1ab61f384828c63 0x2aa357c0870a39))) (q (q (w 0x15a2115c0450456 0x984128451b8a36 0xf8c0c084aa84a3 0x13ae1f284ea8d63) (w 0x2361f684010119 0xf42185c0f50615 0xa241c143ed85c2 0x22c1f844018346)) (q (w 0xaac03740898112 0x1ace07a863a8117 0x159a35ac0ed0ca9 0x160a35bc5390252) (w 0xe7c33046b98626 0x3e00780348d77 0x1524189822f0b05 0xd62a2854d0a5e)))) (q (q (q (w 0x138200dc1610035 0x8bc0ff416180ca 0x806117820083ff 0x9e20fec22f03f9) (w 0xf9430d427985d2 0x163e1f2858e8c37 0x7ca33fc3e10cfd 0x3a431341f38466)) (q (w 0x1ac611d86b08c4f 0x12aa101c22f0405 0x8bc20744ab8462 0x1a3611e868c881f) (w 0x163a31bc22f0c6d 0x8f42bb458f8466 0xba61748680847b 0x12aa2bbc22f0d25))) (q (q (w 0xf7426044ab87c6 0x1a0617f85448983 0xcba0a9c153027d 0x1432197c4590922) (w 0xae417d469384a6 0x14c634185308d7b 0x1a0e29982db09e5 0x155235fc3a90a89)) (q (w 0x1b0615282e704a6 0x1b0e27c807f0aa9 0x1392214c0010851 0x7fa2a8c5510562) (w 0xb7416446c580f2 0x1b2609a80ea8d8f 0x5b2365c1ed09c1 0xeac2a0416d8302))))) (q (q (q (q (w 0x11e02380708d9b 0x702038c09109e9 0x10e42e241c18512 0x6f40dc45c58af6) (w 0x6f617f86128373 0x5d40bb81170d91 0x15de0e185768d93 0x16ba178c2f10a0d)) (q (w 0x76410746cf8756 0x1b46159854c841f 0x1772369c21f09a9 0x19c06b46d58592) (w 0x19be155866e80cf 0x16ba36bc61b09a5 0xf5c30246d9873a 0xbc62d182f087af))) (q (q (w 0x16ba302c0d905ed 0x33c1eb46db8746 0x153c2a584f5070e 0x1b3c26e86db0a9a) (w 0x13842ee82df05a6 0x16bc17886d50db2 0xbc436385dc85e3 0x15ba1ebc57b05e3)) (q (w 0x187a2bdc3db07ba 0xbc430445af845e 0x17ce17885f28bbb 0x1a72304c2f10d29) (w 0xc4c30d461f85e2 0x133e06884ce8c37 0x12d234ac181048d 0x33c27044b585e2)))) (q (q (q (w 0x8cc347469d89ea 0x1b3e08a832a8d1f 0x12ea053c0a70411 0xbc425544bb85e2) (w 0x178e17885e28957 0xa8205cc2f10171 0xbc416242a185e2 0xb0617882c0858b)) (q (w 0xa9a152c2f10549 0xbc415142a785e2 0xb1e17882c68547 0xffa280c2f10a01) (w 0xbc42f043ff85e2 0x8e617882388bc3 0x15f22c9c2f10b25 0xbc4244457d85e2))) (q (q (w 0xf6617883d88913 0x164225cc2f10971 0xbc4222459185e2 0x12561788494888b) (w 0x80a2c3c2f10b0d 0xbc42e8420385e2 0x9b6178826c8ba3 0x18e223fc2f108fd)) (q (w 0xbc42c0463985e2 0x189617886248b03 0x12c22c2c2f10b09 0xbc425744b185e2) (w 0x12f617884bc895f 0xc8a345c2f10d15 0xbc4260432385e2 0x194e17886528983)))))))) (q (q (q (q (q (q (q (w 0x1ac2207c2f1081d 0xbc427546b185e2 0x1a6e178869a89d7 0x1b0235cc2f10d71) (w 0xbc401a46c185e2 0x160e1788582806b 0x102a197c2f1065d 0xbc42e2440b85e2)) (q (w 0x17160b9851685e3 0x114c15246d58046 0x1b6e1ef854e8db3 0x141a1ccc3990a95) (w 0x26416846dd805a 0xdb61b682fa8dbf 0x1b8614880410881 0xc82371c0910189))) (q (q (w 0xf5c2564321821e 0x13aa373c3c90dcb 0x4a410144eb8466 0xbc61f182f08dd3) (w 0xe0c1be81b10351 0xa242f141a9845e 0x1bb614482c68dd7 0x11d62a382ff08e9)) (q (w 0x1522356c6ad06a5 0x68c29c46ef87ca 0xf8e1f1854c8de3 0xbac1a0836f08a1) (w 0xdbe17f825305da 0x4b609681250d59 0xafc21282970925 0xafe199847d091a)))) (q (q (q (w 0x1b6c1e583b907c5 0x3aa1dcc37105e6 0x63c0c983e3072a 0x63e17986db0772) (w 0x150c176839b0a89 0xe6415985410592 0x151c1a082f30556 0xf8c0c786db06aa)) (q (w 0x145c1418688831f 0xdbc2a2418f831e 0x151c2a0839b0a86 0xacc2a5818f0556) (w 0x168436d86c707c6 0xe641f1418f8db6 0x1bbc0c783770327 0xb8c06f82f6831f))) (q (q (w 0x119c17f844685db 0xbfc24a42f38512 0xb4c174436f84ce 0xb8c06a82f6872b) (w 0x15041ce83e28773 0xe742a044258512 0x64e2128192888f 0x64c36d86c70a85)) (q (w 0x10960ad83708327 0x9ec13c82570c1d 0xafc169849705ea 0xe0c16382c1007e) (w 0x1204246844908be 0xeb417f833308fa 0xd041de854504ce 0x63c0c983990736))))) (q (q (q (q (w 0xd542a385430db6 0x1b6c36386db0dde 0x150c1798546807f 0xe74164833b0a82) (w 0xbce19d8546857f 0xf2c1c282bf0a89 0xafe1cc82f504f6 0x15142a1836f0a8d)) (q (w 0xe640c983850b42 0xfc15f82dd05a6 0xafe36d818f0dde 0xdc4212811701d5) (w 0xafc1dd81bf079a 0xfc377818f0db6 0x11d42a041178736 0xb742a185a10a8a))) (q (q (w 0xc441ce83cb05a6 0xfc08b83b7064a 0x1b6c37781930732 0xf5c2e3403f87c6) (w 0x63e14482a6822f 0xfc0c9c3d70965 0xd9215fc211037f 0x32c02943258312)) (q (w 0xd5622982a680a7 0x16421b7c6e50789 0x60408b43b7807e 0xe061c084b88777) (w 0xf8e1638277054d 0xeda19bc3370889 0x1112212c0b907f6 0xf741b744518b9a)))) (q (q (q (w 0xf941dd436f8686 0x11d601f83d68777 0x12aa23ec2e305ed 0x724186448182f2) (w 0x124e2248590861b 0xcda24ac0770589 0xfc1ec433784ce 0xa2413382c6892f)) (q (w 0x12d2259c5230a4e 0x4942de45c7818e 0x174410080130006 0x80611784b90862) (w 0x103a233c49308cd 0x184a307c07f042e 0xfc25a46038c06 0x1ab60688217096b))) (q (q (w 0x1b6612986d90b21 0x12ea36dc1890bb9 0x1bbe22786e5807e 0x12c2373c2190dcd) (w 0x198c25c44b1870e 0x114419c46f3807e 0x11460f2853c8673 0x198c37ac03f022d)) (q (w 0x1be601f83388def 0xc8a37dc03f0971 0xd5c19446fd807e 0x68c101432981ca) (w 0x13641cf84c68407 0xe32263c1ed03c6 0x86437383c5052e 0xfba1c6c3d7095a)))))) (q (q (q (q (q (w 0x2dc02b81ff0426 0x164c04086aa80af 0xff42dd80570ba2 0xa402bc03f07b2) (w 0x93410a81e1004a 0xfc1eb84390496 0xb8c06e82f88d57 0x63e129818e8dff)) (q (w 0x45a03ec07d09f5 0x8bc205411782f2 0xc8613083208817 0x442380c0550549) (w 0xeac15c4703874e 0x188607486208573 0x1a3a2d7c3df0b5d 0xb8c25343e587ca))) (q (q (w 0x8ee11d858c894f 0x127a029c23500a5 0x8cc0b64235845e 0x19e033854082db) (w 0x1ab21eec3dd0be5 0x8bc373449f845e 0xefe1f083be8b1b 0x12c21f0c3e10d71)) (q (w 0xf7c2c643db87b6 0x12c60f2850287bf 0x144428686930b69 0xa92281c5090a26) (w 0x7b429e45098556 0x12c4289458d89be 0x1146228851c8be7 0x1a3e29481e50add)))) (q (q (q (w 0x1312356c1e50b5d 0x14fa262c5110312 0x70e0e184f3043e 0xa82055c09f0155) (w 0xfc10142a184a6 0x1494030850c8407 0x18b40a783ee8d73 0x92c124810b0792)) (q (w 0x5c0a3861c8497 0x15021e4c1ff03fa 0x170c2b4462d874e 0xfc37545c38a4e) (w 0x1c1601f84448dcf 0x1892383c4590df5 0xbfc2fa4625807e 0xb8c27a470984a6))) (q (q (w 0x1c3606484f48e17 0x138a387c129081d 0x1abc291471183c6 0x9ec1b085488a47) (w 0xa0419246af8682 0x17a41cf8396864b 0x7042b045e981d2 0x154c2b685590ace)) (q (w 0x89c07486ba8e27 0x163c26384c28d77 0x145c21e83f9064a 0x18c401f83d9088a) (w 0x30c32380db018e 0x146411986ea864b 0xc942a9856d0ab2 0xeac0ec81d702e2))))) (q (q (q (q (w 0x824169803f0136 0x5740ac820d00ee 0xb8c11386bb0682 0x189a0aec5e905ba) (w 0xe94113815d073e 0x5c60f684da82bb 0x12b4219839f09b1 0x135c14482c10b52)) (q (w 0xeac2668267074a 0x75e10f82db0cf2 0x7840bd841307dd 0x16c0d0417b83be) (w 0x43c08483088343 0x10e40e484368213 0x4a41eb83230ca6 0xbfc29a410f8432))) (q (q (w 0x4a411d41c98a6e 0x8ce06684ca841b 0x1bb42ae850109ed 0x142c0e0850e8613) (w 0x10f435243238a1a 0x134a192c4550896 0xea428f44138312 0x14ba22ac2310867)) (q (w 0x198c32284c7845e 0x4240c2824e899b 0x12340eb80430352 0x190421e840708e6) (w 0x52c230845d08b6 0xb041ff8549023e 0x8c41ea83dd08fe 0xbfc067821f05b6)))) (q (q (q (w 0x151c2a5828904ce 0x19c40b08649074a 0x13d433184550a8a 0xe7c2a64043899a) (w 0x15041d2854b0bde 0x10c1d5866700ee 0x1c43334109843e 0x147c33180430212)) (q (w 0xe9429d40438462 0x14ec1c3865c8213 0x8bc0218595074a 0xbac06c8530830b) (w 0xeac1d285410a76 0xf1c256844b073e 0x14d433183d5030a 0x8bc341859508aa))) (q (q (w 0xef402181c30576 0xe942ca4185899a 0x14f41fb81088353 0x1a0c33185b30a62) (w 0x70c2c6822f0576 0x8bc2ca8185099a 0x16541cf83bd0086 0x17bc32e41098086)) (q (w 0x14ec33185b30a82 0x1940d480bf045e 0x13cc0e181850212 0x8bc26680430b2a) (w 0x10e31883bd0cc6 0x18a41bc849d0719 0xd0c10d83350c72 0xf641fe868b0b9a))))))) (q (q (q (q (q (q (w 0x426117821906de 0x16bc25e80b1039d 0x10bc21e81df0336 0x61610c822f07b2) (w 0x4241bc825106c5 0xfe410d83350c72 0xf641fe868b0b9a 0x8bc10c836f052e)) (q (w 0x6a61a183df04e2 0x9c40d482610bc9 0x10dc260836303c2 0xf6421e868b07f2) (w 0x8bc10c836f052e 0x145a0d4c34307be 0x5e40c081090c6a 0x15a41ae857b0352))) (q (q (w 0x166c28941098a7a 0x6142d781cf097a 0x10f408481df0336 0xd742bd83d9085e) (w 0x42629e8219045e 0x5e4060822f0b8d 0x14f40fd80770c6a 0x61601f851b0a26)) (q (w 0x8bc05c801f0101 0x174401e82c6803f 0x2e62c8845f0106 0x1c020cdc27306a1) (w 0x86420741d78562 0xfc20741fb807e 0x4d40ae86208437 0xa2c02c83e282bb)))) (q (q (q (w 0x64c0fc859280b3 0xe0a0c9c03f0ba2 0xf9c20e819f050e 0xd4c3058483090a) (w 0x1c0a7810d06be 0x18ec329825d002a 0x12e4248844508e6 0x5617f833904de)) (q (w 0x152a0cfc38706dd 0x124c13c424f8746 0x19540b781fc84a3 0x5be0d1842f07fa) (w 0x7f212ec3a10a95 0x5960d1865502ca 0xa2427182b10ab5 0x1382130c2a5054e))) (q (q (w 0xdec1cc405180a2 0x9c6217849684df 0x95c20e849b04a1 0xce4097865f083e) (w 0xfc25d847104ce 0x95e26286f6825f 0x9fc1b382450b05 0xa1e386850684f3)) (q (w 0xf5c245831d04f1 0xfc34a4279807e 0x4e609c8546852f 0xf2202cc08300b1) (w 0x20e08581a303be 0x152a152c3a50a95 0xddc1cb41ab8356 0x93601f824c8577))))) (q (q (q (q (w 0x6b2123c03f048d 0xfc1d941ad86ee 0xc7601f83b485d7 0xec219cc03f075d) (w 0xfc1b24351807e 0xd8601f836086a7 0xd8a1b2c03f0785 0xfc1e24363807e)) (q (w 0x92601f824886df 0x172a1b3c03f06cd 0xfc2c9437986ee 0xe3601f857c86f7) (w 0xe3a1cbc03f0951 0xfc2c3438f807e 0xe8e01f84be8743 0x18220e2c3770389))) (q (q (w 0xfc2c043a5807e 0xec61bb8672875f 0x152a1d9c3770c4d 0xddc33043938726) (w 0xd661bb8358876b 0x194a1e1c03f0979 0xfc0f943c5807e 0xf1e01f869a83e7)) (q (w 0x160a01ac03f0069 0xfc19743c9807e 0xf5601f840a865f 0x8021ebc03f0bc5) (w 0xfc11a4201807e 0xf6601f86d8846b 0x119a19bc03f066d 0xddc30a43dd807e)))) (q (q (q (w 0xe0601f838087bf 0x183a1f1c3770e25 0xfc37443f7807e 0x92e01f824a87ff) (w 0x1aba203c03f0b85 0xfc08b440b807e 0x103e01f870e822f 0x43a0d4c03f0351)) (q (w 0xfc192410f807e 0x2e601f80b8864b 0x520aec37702b9 0xfc1284015807e) (w 0x94627e8538807f 0x10e33b80430a59 0x1be21bbc3ab0e05 0x47c1d3824f0d02))) (q (q (w 0x10241338377083b 0x147c11886490a8e 0x10741ef43778756 0x8c40e3837704ce) (w 0xddc31e854286ef 0x147a1bbc669049e 0xdde1bb841d8756 0x74220fc5a309c1)) (q (w 0x68c1bd444584e2 0x5040dc820a88ab 0xbfc21341b981d2 0x11d421c44278e0a) (w 0x14dc1d7853488c3 0x2b604f80ac88cf 0xd8a23fc3130c75 0x1472190c3530642)))))) (q (q (q (q (q (w 0x120e29b85350d66 0xffa242c4990721 0x24c32143ff8346 0x126e37782e68927) (w 0x10a2230c461048d 0x6140fe44298362 0xca612e8328830b 0xb741e8815b82b6)) (q (w 0xf1a254c39906ae 0x84429782cf00ee 0x12a42d6835707a2 0x89c1da42cf85ba) (w 0x173c28b42dd81d2 0xd5c17982110dfa 0xb7429781a30766 0x132a254c357076b))) (q (q (w 0xa0c25cc70b01a2 0xbec155838c8977 0xe14118854d0976 0x31c1ab83d1079a) (w 0x56e2e484a902b6 0xadc17d84bb05ed 0x8b4254c69d018e 0xe8c2a044bb82b6)) (q (w 0xaac159839b0a8a 0x150c25482e305ee 0x56c11884bb0726 0x56e1678357018e) (w 0x8b611683570c5d 0x12a634686550a09 0xf1a25dc0610849 0xc341c844bd842e)))) (q (q (q (w 0x10441fa849908f2 0x1a82186c1df03c2 0x129428b80f502fa 0x5141ae86f5022e) (w 0xc3411886e508e2 0xf341c2837f033a 0xef41ae852f044e 0x11c40ad8357028a)) (q (w 0x45e11886e5091a 0xeb408b82ff0a8d 0x114415f41178b42 0x89e1ab83b305ba) (w 0x71c11381170a89 0x13e208bc23102b6 0xc32113c6c3097a 0x1fc08f833d046e))) (q (q (w 0x8d42e981fd03ca 0x5141de835d042e 0xff421e81a302b6 0x1b942468471092e) (w 0x8b408b82270462 0xbfc27d4237859e 0xe142d0807c857f 0xc3203ec357079a)) (q (w 0x6fc19e81e5057e 0x8dc03e821102aa 0x1b94238848d044e 0xef41ae81170346) (w 0x8c4116815b028a 0xe6c1da407d859e 0xca403ec35700fa 0x12d208bc07d0732))))) (q (q (q (q (w 0x45c0bc823102b6 0x3d414e81d0822f 0xe3428b8541085e 0xe5c327824f092e) (w 0x15342e4825d0a8a 0x8c4167854305e6 0xf44169807d0726 0x45c10883cd070a)) (q (w 0x240e6407d86ae 0xe9c2a24009839e 0x5161218164822f 0x90408f864b0399) (w 0x1b9421685d30406 0x56e0d186fb0862 0xe5a0e7c3870741 0x172428f42278512))) (q (q (w 0x8de10a8300845b 0x1bb215fc2030a5d 0x116413381cd0586 0x1b9437d8543085a) (w 0x1724075863d044a 0x192407682310a8e 0xea428f839b01fe 0x151a167c58b0587)) (q (w 0x102437682dd84ce 0x89c2a142f380ee 0x8940dc82d30a8e 0x89638382f28373) (w 0x5d2113c1e50491 0x1504161851f0902 0x89406042498752 0x1532194c0c70587)))) (q (q (q (w 0xb3c11883290492 0xea42a0839b0a3e 0xd541db42498a2e 0x46411280c4859f) (w 0x10c11681be844b 0x81406082d1018e 0x1182021c21102e6 0x8440218179045a)) (q (w 0x111428f4043882e 0x894116804901da 0x5ce32484170a82 0xdec2ad81990bd5) (w 0xc3c188851f0792 0xdb419542058936 0x664187820b0176 0x814155852106f6))) (q (q (w 0xb0a05dc54109ba 0x105c2a080bb01b2 0x2ee0ba80e70c92 0x12ac18482670ab5) (w 0x24406384b3080e 0x3140618077012e 0x125c21e86fb08b2 0x25c02480ba812f)) (q (w 0x5e432484170a82 0xc3a04bc17302ea 0x25c07580ff022a 0xe6c021c2490086) (w 0xe0204bc5170752 0xa241e386e70782 0xd0c21340bb8346 0x5ce1698604822b))))))))) (q (q (q (q (q (q (q (q (w 0x1a72102c27b06c1 0xb7c16642258c8a 0xb0e15583388493 0xb22166c27b05f9) (w 0x26604c82fd85be 0xc2615184b70639 0xeea18ec3bb0a71 0x89a194c5110be6)) (q (w 0x20c2d2433d8432 0x1062041c2190b5e 0x85c36243558292 0x141c06584e086af) (w 0xd8606782348197 0x14a42b7833d0a71 0x96c19c433d8ae2 0x76a12dc319060e))) (q (q (w 0x18c42638177040e 0x198c08c8663018a 0x180a0edc631098e 0x151c2a186c105fe) (w 0x19c42a2868505a2 0xea4319820f023e 0x19402484c70c62 0x7641cf82a50cc6)) (q (w 0xb7422641d983b6 0x19c42a286850c92 0xe7c0ec80770812 0x18c40ed8065054a) (w 0x76626386630752 0xc009804d0851 0x184c15381c106fa 0x116c2e6844f091a)))) (q (q (q (w 0xbcc14482ff08ba 0x8bc20484e10a8e 0x94c33184c70462 0xa94263866d0c92) (w 0x7c42a086bf0c62 0x6dc263404d83b2 0x131c364804d03b2 0x198a026c63103b2)) (q (w 0x76402681d50232 0x8c428f8631098e 0xbc018824c809b 0x13424b843d007e) (w 0x441368440805f 0xab42f382c1058e 0x9c2018c289055e 0x1341db403f809a))) (q (q (w 0x6de02684968233 0xdea0eac04d08e9 0x3dc1f841d9809a 0x18411e81d3036a) (w 0xbfc2b341b5809a 0x516122814483b7 0x1b9a0f8c2bd0541 0x13425d420f809a)) (q (w 0x8c60268424845f 0x91a11ec04d0499 0x1340e84247809a 0x73602681cc83a3) (w 0x17820e9c04d03a5 0x1341c6424d809a 0xab6026848884e3 0x1bea16ec04d0dc9))))) (q (q (q (q (w 0x1343824319809a 0xdee026839686db 0xe8a1bec04d0875 0x13430c438d809a) (w 0xe5e02683ae8727 0x16121d0c04d0c49 0x13432843a3809a 0xece02684ae875f)) (q (w 0x12d21dac04d0981 0x1341e243b7809a 0xf1602683e08783 0xbc21e4c04d0791) (w 0x1341eb42f1809a 0xf8602686f487af 0xf6a02bc04d00ad 0x1341ec43db809a))) (q (q (w 0x102602686aa87b3 0xcda20bc04d0df1 0x1341ee4337809a 0xe06026838087bb) (w 0x6820dfc04d037d 0x13412541a1809a 0x101e02684068497 0xeea0bdc04d02f5)) (q (w 0x13408743bb809a 0xc960268324821f 0x5205cc04d0171 0x1340974015809a) (w 0x64e0268192825f 0xa5a0cfc04d033d 0x13413c4297809a 0xca6026832884f3)))) (q (q (q (w 0x89a0dcc04d0371 0x13408a4227809a 0xb3e02682ce822b 0x56a20cc04d08a9) (w 0x134213415b809a 0x109e0268466884b 0x22214c04d08c1 0x13405d4009809a)) (q (w 0xc76026831c8177 0x762026c04d0679 0xe7c15c41998332 0x10e1bb80428573) (w 0x15a219ec0790435 0x15ac29385370d5a 0xd4e1a083528877 0x184c199814b0cbd))) (q (q (w 0x11cc1b6414b84ce 0x114c08c44418c76 0x9ae135862a888b 0x5e0fe801703fd) (w 0x854239848d0619 0xdb416e83e105fe 0x159c25585dd076e 0x113e009861c889b)) (q (w 0x1156187839b0d9d 0xf642a282bf04b9 0x7ec2a742bf8556 0x14bc15f83b903f7) (w 0x18dc12081fc857f 0xb740db842d07fa 0x31428344598346 0x80a062c04900c2)))))) (q (q (q (q (q (w 0xfc0e980c500ee 0xfe0d1811f01da 0x16fc0ba83690675 0xfc062c455061e) (w 0x71c297851f04ba 0x4f609e8142807f 0x10cc09e803f0c59 0x40c195830e807f)) (q (w 0xcda081c13b0b42 0x151c17182290682 0x39c1cd8103023e 0x7d42d5803f0752) (w 0x26a0a1c03f0d0e 0x97402181430d8e 0x3a409f81630d0e 0xea4073839b0206))) (q (q (w 0x6e42a0409b807e 0x6ac10382d1074e 0x39c1cd81030136 0x1a1204dc03f0752) (w 0xd640af82ab008e 0x46c08e80610612 0x141c0358311064e 0x192407f8043061e)) (q (w 0x15042a6851f02c6 0xd8a021c0eb0576 0xf0424580ed0bb2 0xd042a4818103aa) (w 0x145c1bc833b0b42 0x1724144859f0086 0xe9c12e85410576 0x147c2a1803f023e)))) (q (q (q (w 0x1b1c1cd809b0752 0xe9c11785408087 0xb4403b80950e1a 0x18f428383a90a3e) (w 0xdec09c4047807e 0x6ec03740958506 0x84410583b1035a 0x25426580cd06fa)) (q (w 0xa2417d820f00ee 0x12dc175406f870e 0x37403782ab05ce 0x13842e4807b09ea) (w 0xa240308387039e 0xe6c2a0806b0a9a 0x10c2a7803f074e 0x147c05780470a86))) (q (q (w 0x1724175406f8752 0xb9c22584a100f7 0x138406e82f70556 0xa240308387039e) (w 0xe9c1cd85410a9a 0x1bc16982db09ea 0x11c2a180430a9e 0x1be1d4851f04ba)) (q (w 0x172417385f10649 0x13d403886e30092 0x15041cd854d05b6 0x1c6155851f074e) (w 0xcbc1b285fd0a8d 0x128c03d40958b62 0xe1c1558071012a 0x1504144839b0a9a))))) (q (q (q (q (w 0x742038c51f074e 0x10ac2e483510bae 0x1b8c04a80490946 0x1c417b867505a6) (w 0x73c270838701b2 0x150c144839b0a9a 0x147c2a783a70a82 0x11c12e806f0a0e)) (q (w 0xfe02183a9007e 0x152200ac0150849 0xf04188835f06e2 0x54c212844102b2) (w 0x3d408f8547027e 0x145c01f85450a3e 0x191417285d48087 0x168436e86890c7a))) (q (q (w 0x6041e040478a2e 0x152428b80f50a2e 0x47c28f8043008e 0x10e09e803f0a8a) (w 0xa2416780490b2d 0x10742a1854104a6 0x71c36e86890c7a 0x151428b813d0086)) (q (w 0x93c2a04043807e 0xc4c1858066808f 0x36c2a68549001e 0xdb4239839906e6) (w 0x55c0ac86dd0d12 0x145c09f815301ca 0x151402182a50a3e 0xa2c153400f807e)))) (q (q (q (w 0x18f41f8854300b6 0x19e36e80270056 0xa0c20583130a91 0x6c1cc80370a9a) (w 0x1b74344864501b6 0x108c245823b02f2 0x119200dc47708de 0x1504129843500ce)) (q (w 0xcec00d832d049e 0x4f4152851f001e 0xfc2a285170086 0x3e08c8453023e) (w 0x37c176822b0571 0x13d4075854f05c6 0x147c10b80fd0432 0x27c04382030436))) (q (q (w 0x151c09d81370a5e 0x47c1b685cd037a 0x150c01f8545001e 0x184023401b815e) (w 0x97c2f682ce806f 0xf7412983d904e6 0x93c2a38541066e 0x2dc043852f0c92)) (q (w 0xfc2a2800f023e 0x147a021c0250052 0x10c1188037054a 0x84265801b0a86) (w 0xde1cc854c8037 0x1dc1ec867d05d1 0x36432380c10092 0x150412981d709c2))))))) (q (q (q (q (q (q (w 0xddc28f85470a9a 0x150c15286490732 0x3c08c845f08a6 0x272021c03f0a8a) (w 0x3040248077057e 0x75c27080d90c8e 0x1534127854104a6 0x114c08f851f0732)) (q (w 0x10c01f85450232 0x6c28382a50087 0x63c34c84f4808f 0x114c1d5854107ee) (w 0x190c27a40678232 0x147c101807700fe 0x151c09d852f00ce 0x11c1b685cd037a))) (q (q (w 0x151408f801b0a0e 0x6e0078543007e 0x24429782030085 0x47c28f85f100ee) (w 0xa2415240478036 0xeac2a08253059e 0x150c01f8545008e 0x19e335869c808f)) (q (w 0x15042ef864905e5 0x168c265852f0086 0x47c34e80d107ee 0x46422f84f50a86) (w 0x6c023800f00ce 0x10e00d80c70c02 0xe7415b806b00e5 0x74400681130b92)))) (q (q (q (w 0x1aa006c0ed020a 0x11403a806d056a 0x1ac04583d8808f 0x4e429740678a82) (w 0x19c12781bd02b6 0x31c02380330dfe 0x64407580450a3e 0x16ec1104033831a)) (q (w 0x19fc1898151077e 0x10a40e8854d01e2 0xcc0ee81ef03b2 0x6442a480eb035e) (w 0x5d40ca8179031a 0x32c38680c9001a 0x122c28380c70a3e 0xdb42e681d50942))) (q (q (w 0x362a282dd085a 0x5542a383950159 0x3c09b813502ae 0xb8c05540338a86) (w 0x86c10c82110a9e 0x6f42a340478a5e 0x11402382a50c92 0x32c386803301d6)) (q (w 0x117c2e6800d01fa 0x151408f811906da 0x31c0078543007e 0x2d405984cb0a0e) (w 0x141c0108029004a 0x7ea006c01b0086 0x1c32007c52f0d8e 0x141c059800f0492))))) (q (q (q (q (w 0x8c401c83e6801f 0x1dc16980a50496 0x87c2028439095a 0x4640ea82d10592) (w 0x1b1c124854f09ea 0xa4012811f001e 0x7ea007c00d0a0e 0xb2436f807705c2)) (q (w 0x14bc08f800d05a2 0x264168400f801e 0x13d410b821a8037 0x47c16880770126) (w 0x34007863d0a5e 0x3e3788528801b 0x153402481e70831 0xa6422382a9049e))) (q (q (w 0x49c2dd40338a5e 0xff40ff821b0242 0x111c2a64039836e 0x1240e8403f8532) (w 0x1160e183c68087 0x11e26580d3083d 0x93a033c6410a2d 0x13d4253854f049a)) (q (w 0x1a42a684dd019e 0x165c15982ab09c2 0x147a034c5a30bee 0x138406385b30066) (w 0x1b2c1e281168067 0xcc15586d10a92 0x11c2d180690506 0xf42023c2870067)))) (q (q (q (w 0x28410c854f0e16 0x9ec12183530422 0x2c428340698a5e 0x15ca035c2450832) (w 0x79401f406d8212 0x1a41e3806b048e 0x14bc0ea84390916 0xeac28f85490066)) (q (w 0xfe023824f0506 0x1062023c2330a0d 0x11a034c3c70482 0xad42fb8033007e) (w 0x822019c0330196 0x8b4024851f0332 0x3422382a90756 0xad401982990446))) (q (q (w 0x29c386403f850e 0x141c00681ad07be 0x31c1d5824f05ee 0x32c01f82b50066) (w 0xcc11285a3007f 0x1c1cb4033807e 0x199428b4007800a 0x10d413781d2807f)) (q (w 0x167428b404781ea 0x1be006833e80d7 0xc64248800f07c5 0x75421c8082801f) (w 0x187c038c3190862 0x2620a800880e7 0xd8203ac1790b89 0x93429f407b83da)))))) (q (q (q (q (q (w 0x31203fc53d08a2 0x10bc28f85c90d6a 0x14bc0168517036e 0x4c2016c25d0752) (w 0x61c00440838842 0x15a045c2150426 0x60c0c380250052 0x2bc00d40578812)) (q (w 0x22e04582268037 0x145a048c12503f9 0x14fa04ac6570202 0x14f429b8539033e) (w 0x1a3c0f2806c8133 0x26e10b833c80db 0x105c19980b90259 0x17e413a83d50006))) (q (q (w 0x2041f7409f8666 0x794358808a8103 0x158429281a30956 0xb7421681d50872) (w 0x28630386cc8117 0x29609283490669 0x7dc19a869f082d 0xfd4243849d0722)) (q (w 0xb742468213042a 0x4940a78334814f 0x43408384408157 0xbfc0df83e1014e) (w 0x12c00e83f0815b 0xfbc0c5801f009e 0x14431b401d81c6 0x12e2d0854e803f)))) (q (q (q (w 0x150c17f8267013d 0xd742a286c70a8e 0x11ec025811908be 0x14bc01680af0de6) (w 0x13e0d382008097 0x66a025c04b0a9d 0x8fc33f836702a2 0x27e18981e903d6)) (q (w 0x11a42a440b184a2 0xf3c1e883850682 0xcb42a280b105c6 0xac436640b18422) (w 0x94426d84f1078a 0xc6c0bf801c816f 0x14ac1a882ed09d2 0xf3c17883850556))) (q (q (w 0x7c2a280b705c6 0x4641fd81d50942 0x85c10882dd085a 0x761f082150426) (w 0xb8c06e867b05e1 0x85c058801d09ea 0x760ea84a10916 0x812058c44f0135)) (q (w 0x71417c80b78682 0x2c40b882e301be 0x6240c081830986 0x122c27484e50626) (w 0x7ac0f681e903aa 0xc0d380828163 0xd5c0b381470026 0x4641fd809b0472))))) (q (q (q (q (w 0x1502041c1b707fa 0xaac15a8543071a 0xb8c06e82f70d8e 0x2c4041854509ea) (w 0xcb400e81bf076e 0x14bc016804b0a9a 0x15241898366803b 0x13d437f827b0a8a)) (q (w 0x122c0f6823f09c2 0x3e204dc21703aa 0x1034183800b8016 0x163c0c3847f05fe) (w 0x9442ba84fb0626 0xbd405b83d28163 0xf1429582ab070a 0xb8c2a485450626))) (q (q (w 0x122c21c801f0162 0x11c421681d50942 0x84c10b821105ba 0x7e04d83e1042a) (w 0x151415583c50a91 0x13d417180dd05ee 0x7e10b809b003e 0x604206800b0be9)) (q (w 0x139417f847f0156 0x20a005c4e709d2 0x13d403c8357009e 0x7ac0f481b707fa) (w 0x712027c3b7037e 0x15142a483130816 0x2c02782e30dfe 0x89c0f481ed03d6)))) (q (q (q (w 0x7400f81bf076e 0x10e4025854d0a5e 0xb7423881d50916 0xb405786f308f6) (w 0xc44161400b8a9e 0x150200ec37505ea 0x25428f401f856a 0xb4c1b78341003a)) (q (w 0x1284256817903ca 0x7542ee81bf0766 0x15342978219070e 0x1b3200ec00b015e) (w 0xd34071804b88c6 0xe4c22881eb0696 0x10e42508351055a 0x14e41d181d50626))) (q (q (w 0xce2027c3870a6a 0x15841af80e30096 0xa54050404b829e 0x147c025834f0af2) (w 0x7a40f2810b0942 0x53c1d98275037e 0x8640ea84ad06de 0x12e2ee854d070e)) (q (w 0xe8412d82910afd 0x12c1a1856105fe 0x7a41b78275029e 0x128425684710216) (w 0xb742ee81bf0766 0x13c10c838703aa 0x2c016801d0a9a 0x760bb85168017)))))))) (q (q (q (q (q (q (q (w 0x17404080f10b31 0x64c0a6821303f2 0x10e425581e5044e 0x12e16e842d03aa) (w 0x155402582a50a45 0xb429780870ab6 0x2c152404b8016 0x1dc168804a80bb)) (q (w 0x20615582f08097 0x93c2a084430a3d 0x2c02e811907f6 0x17c018400b8096) (w 0xe341298059031e 0x46422f84530892 0x158c0c7855a8063 0x156c05a818e8097))) (q (q (w 0x46422985410ac6 0xb42a2405d8066 0x17c018854280bf 0x2c02e80330a82) (w 0x2cc0054031805a 0xf6415785ec80bb 0xb1c05a8029004a 0x185a041c0330a82)) (q (w 0xaf415082cf055e 0x16416b82d50106 0x94c08c845f08a6 0xe3a02cc0330a82) (w 0xb14142826308c6 0x117c0ea84a107ae 0x10fc24c846b0232 0x20c23181f0812b)))) (q (q (q (w 0x1124235809504da 0x94c08c845f08a6 0x20a04ac0330a82 0x94c174826704da) (w 0x16d2041c0330a82 0xabc14d85ed000a 0x15041578278800b 0x2d41ec409b8066)) (q (w 0xaac050c0330a82 0x31c119828305f6 0xf1412283668163 0x11f417c82ab04f6) (w 0x2d618980c705c6 0x112404180950605 0x19642fa811908be 0x15042a48313016a))) (q (q (w 0x122c05782870066 0x20e16e847103aa 0x2c02f80b10a91 0x9a400280a0812b) (w 0x122c019854106b6 0xb74238831303aa 0x46422f82c507ae 0x153402e80b10106)) (q (w 0xb4005803100be 0x2c40418059012a 0x17c2a6803100ba 0x6c2a1802d0016) (w 0x7840c3823c800b 0x9fc13e85ec8017 0xc61cf80048037 0xbfc05680ab0619))))) (q (q (q (q (w 0x176038856a80b3 0x113202fc6390ac9 0xe141c0405980b2 0x5608a801480e3) (w 0x67400a82590245 0x74c2138317034a 0x147429a80f50906 0xb74238842d0a6e)) (q (w 0x14d40c78532802b 0x18400f4083888a 0xb7c165401f80a2 0x21c03c854309ea) (w 0xaa42a0405180ee 0x8c42218049003e 0x14bc028811907f6 0x18c1f98400803f))) (q (q (w 0x1004044861080f3 0x16dc095864c810f 0x145a04ac5050a1a 0x44428b40a1891e) (w 0x2c635385168157 0x145a05ac15d0a2d 0x5bc28b40b78c92 0x3361bb8516818b)) (q (w 0x2aa019c0330a81 0x5e436a40ab801a 0x3b40bc86a8819f 0x10bc32a83e101a7) (w 0x47c03a40d9836e 0xe605f803880eb 0x3d40e8804900c6 0x10a40be81b7085e)))) (q (q (q (w 0x5f401c40dd83ca 0x744214804900c6 0x13ba01cc1b7085e 0x95c10b82ab05da) (w 0x37e28881bf078a 0xa1a072c0050a0d 0x202073c0c708fa 0x137a040c3b905c6)) (q (w 0x744024805501ae 0x62435484c901da 0x6dc21783e102f2 0x68403183ae80ab) (w 0x7dc06bc0f503a6 0x8ec009835481d3 0x35c18040f18a6a 0x6cc07881a3042a))) (q (q (w 0x604275800b0776 0x10bc21181d50872 0x35e16e848d036e 0x524099803b0841) (w 0x7340e880130006 0xee07a823b0caa 0x195410980ef0601 0xec29a81a3042a)) (q (w 0xa5a078c181052e 0x111a01dc1810076 0xadc06540d781ae 0xf9a07cc0e70197) (w 0x3d40d081d30006 0x7f4090830107de 0x9040f081df002e 0xe0d1803301e2)))))) (q (q (q (q (q (w 0x3c61d6861f01ad 0x141a07ec0490179 0x3fe10c83c700a2 0xf9a080c18f0a85) (w 0x74c0d08063002e 0x784074410382f6 0xedc1f0823b0366 0x3a60db842f0846)) (q (w 0x18c04780010805 0x7641e1801700b6 0x14d2000c1b707fa 0x41c004408f886a) (w 0xf8432a82150426 0x68c0db842f037e 0x103410a80168013 0x12a407d841b07d6))) (q (q (w 0x18c02d831f0712 0xf241388431085e 0x68c37981b703b2 0xfa4073851481f7) (w 0x3ec24882ab053a 0x12c401986f303b2 0x39e28281a3038e 0x177a07dc0770bbd)) (q (w 0x133c27b409d813a 0x3140bc8246820b 0x5ac10140c5887a 0x12432a80bd00ee) (w 0x68c0db81d9085e 0xff40b28436817b 0x41e10c843d085e 0x42603180f303a5)))) (q (q (q (w 0x6dc05e81070a29 0x2c0ef82368217 0x1a2086c3bb09d6 0x10bc03081b5010a) (w 0x2160d18033036e 0x8640d482450001 0x2941c580850a22 0x100418c847b070e)) (q (w 0xbfc1c1828d06fe 0xcc0d182dd091a 0x21604585628003 0xf40c182130b79) (w 0x18dc1f081bf01ee 0x2c0db842f0caa 0x9ac01ec1d50872 0x11c402c8560814b))) (q (q (w 0xb74246831908f6 0x1dc049804480b3 0x1dc0248068808b 0x24e06380c30182) (w 0x188a088c21d0cb5 0x6fc1db81df0306 0x45422b80190222 0x14e400586c70a7e)) (q (w 0x10e429a81c90a6e 0x1bc18c847b03aa 0x44e02b850e8223 0x141a08ac1db0ac1) (w 0x14095401f803e 0xbfc02b850c822f 0x1b6c2684115822a 0x1b4052411b8aca))))) (q (q (q (q (w 0xe0c18c847b038e 0x1bc16e848d05fe 0x114168411d8346 0x7e08886c7003e) (w 0xa4c1478013025d 0xb74246838306fe 0xccc1a28347037a 0x11618c847b04ce)) (q (w 0x1140ce80130c45 0x6f41338333068e 0x72429a831908f6 0x2c00f85330a6e) (w 0x1bc0ea84390a72 0x11608985668027 0x1428985f301bd 0x15c19140df838e))) (q (q (w 0xb7424681a30a82 0x71c06f808480af 0xe7402b805881bf 0xef402280df075a) (w 0x116037801f0026 0x29202cc06f0a8d 0x104424c839103ca 0x10e4005831908f6)) (q (w 0x123417f838303aa 0x85410981a305ba 0x89c0c283c6814b 0x6dc1fe81d50872) (w 0x29406fc1a300de 0x169a052c1c7010a 0xc1c0ee87110622 0x7041358253007a)))) (q (q (q (w 0xdfc1c2839d0a82 0x123423882ff0706 0x68c18c847b05ba 0x2a4169837a807b) (w 0x13942a082b70c0a 0x242aa81e3073a 0xef402c80a5007a 0x114057801f0026)) (q (w 0xe7408b40458a92 0x123408a805706fe 0x7c02e81a305ba 0x15e009806f008a) (w 0x1660e3811d0109 0x155408d80fb0175 0xe7401e85410aca 0x7c02e805700b2))) (q (q (w 0x4e009806f008a 0x4c007839d0099 0x10e40e3801f008a 0x109a007c06f03aa) (w 0x20c12981c10396 0x1bc29a85370a66 0x1404983228027 0x1bc16e848d0066)) (q (w 0x24c07c401f8346 0x12343638013003e 0x3c009c03305ba 0xf60028094803f) (w 0x606480010a9d 0x99407b83150dc1 0xe5c18383c709aa 0x1a4c135821908ae))))))) (q (q (q (q (q (q (w 0xbfc1c180010a2a 0x11ec23881d5095a 0x12340d180330632 0x151c2a2854905ba) (w 0x3c00f852f0126 0x694242400180de 0x52400381230822 0xc5c1f281df02da)) (q (w 0x14e418e80f50626 0x14d40e484830a6e 0x108c0ea8439038e 0xb742468471036e) (w 0x159a003c00100de 0xeb4037800101ae 0x42b386b10ad2 0x8fc32a400f80de))) (q (q (w 0x68c37e80f5041a 0x2241f685b8803f 0xc8407180f30682 0x6041dd800b02da) (w 0x7c2b0808b0aea 0x1bf41088213042a 0x68c007812907fe 0x122c21c81c7000e)) (q (w 0x6dc217842303aa 0xe82003c3bd0002 0xa7c09183830362 0xc5c031805b02da) (w 0x14e400a80f50b82 0x14d40e484830a6e 0x11c40db8423038e 0x403782dd091a)))) (q (q (q (w 0xc0f2803a801f 0x75421c85670abe 0x6dc1fe842f0846 0x403782dd091a) (w 0x1c019800f077a 0x1dc07e86b88007 0x4a41ff801f08b2 0x1c019800f0006)) (q (w 0x6dc2178423038e 0x9dc22b40038002 0x14dc29c853f0b82 0xb7423885350392) (w 0x4037831908f6 0x3c421d40078006 0x75421c81c70ace 0x1c001800100de))) (q (q (w 0x4a400f805e801f 0x40c01940158346 0x3c083821901ea 0x68c00a856b0abe) (w 0xff40008003000e 0x1bc0db8423085e 0x141402a862c8003 0x40e3802d08a2)) (q (w 0xe6c00040038a72 0x172400440038006 0xc1cd8007860a 0x16c04640038002) (w 0xa8c17782550022 0xb4c05182f70556 0x99c14486ed0582 0x31c29b86c70a66))))) (q (q (q (q (w 0x46422f84530066 0x39c289400f80de 0x3e400fc549005a 0xee0018001060a) (w 0x6402d833100f1 0x117c10180690dda 0x123401984010232 0x24c01d401985ba)) (q (w 0x18e2007c003001e 0x7a01dc5dd00ea 0x7e0018001060a 0x135416980cb05ed) (w 0x151c2a4854f0432 0x31c007852f003e 0x1bc0ea84ad0006 0xb4c16683b4803f))) (q (q (w 0x1fc30682430556 0x31c0e3853d0132 0x14dc00181d5095a 0x3c29f853900de) (w 0x7c04980010736 0xb419440038006 0xc0e380010736 0x163c1cd8450801f)) (q (w 0x71c0ea84390a72 0x101a00fc0030002 0x159a016c5670302 0x68c0ea8439021a) (w 0xf32022c2dd091a 0xd041f3804100e2 0xfbc19080f30022 0x604005858f02da)))) (q (q (q (w 0x108c0ea848b0872 0x8441ff8129036e 0x68c37e82150426 0xb4020c5490d62) (w 0xb60ea8439038e 0xb41d680410089 0xc0008305077a 0x15aa016c01f00de)) (q (w 0x1812020c56700e6 0x1b427682df056e 0x38c07980890aba 0x2c2c785ff02da) (w 0x18e410982150ae2 0x4a41ff86fd0aee 0x7c0d1802d0082 0x75421c81c7001e))) (q (q (w 0xc0db83fd0846 0x3bc2de400b80de 0x5b4109821500b6 0xffc37e801108b2) (w 0x21c00c400f8252 0xcc16e848d0aae 0x42421186c7001e 0x1bc0db842f0346)) (q (w 0x3f4288400f8066 0xffc22c80770166 0x14bc00785670d6e 0x1bc0018001060a) (w 0xadc17d400f8016 0x1a441cd806c8023 0x75421c8001038e 0x6297800f00de)))))) (q (q (q (q (q (w 0x1dc05980fd0a29 0x4a41ff810f08b2 0x14bc007800b0002 0x2c29781450006) (w 0xc0db842f07fa 0xe10c854e8003 0x2e2a486b10a99 0x3e26980d109f5)) (q (w 0x13e200cc3dd09a1 0xcc00c80d107ba 0x71c12e80aa8033 0x8342a2401f8002) (w 0x14bc000854704ba 0x1bc00f81b70846 0x62a4801f0302 0x7e2cc80d30955))) (q (q (w 0x158c17f830d0159 0x37c10a801f0ad2 0x10bc00283bd06ba 0xc6423d8471036e) (w 0x14bc0d182dd091a 0x24c003800100de 0x13d2003c52f01ca 0x10e40f28081046a)) (q (w 0x7e29780e503aa 0x3541dc86010a11 0x7e00f854c805b 0xe141e5836b0b89) (w 0xee4155814104e2 0x1bc03e82e3094e 0x12e417c40418002 0x414007801904f6)))) (q (q (q (w 0x31c363806f013a 0x3c0f28040801f 0x14003850704ba 0x94c0164019803e) (w 0x114c00780190ac6 0xcc283825d0232 0x1e0028007003e 0x15d2007c2e308d9)) (q (w 0x97200cc243041a 0x3742a2402d817a 0x9c41c283cf0422 0x79417183b90556) (w 0x3d402180be8083 0x151c00c840f0d86 0x394003852f0082 0x7c06386c70066))) (q (q (w 0x6dc217842303ca 0x14bc003802d00de 0x15340f280e5003e 0x29c048830c800f) (w 0x11c40db83fd05fe 0x12340d1831908f6 0x151400cc1e105ba 0x1c1d683bd06ba)) (q (w 0x5a00fc0d90002 0x68407483e7047e 0x5ec1ce854100c6 0x10bc21180f503a6) (w 0xb60d181b707fa 0x15d2020c0d90a5d 0x3d40df84d1001e 0x432a804103e6))))) (q (q (q (w 0x6dc21781d50872 0x7c2a3400f8a5e 0x151200fc06f0a5e 0x14bc007801f005a) (w 0xe6c0038399000e 0x1c1cc8013000e 0x1592003c0070736 0x22007c03b0032)) (q (w 0x75421c85af015a 0x26007831908f6 0x3e2af802d020d 0x4e03780070079) (w 0x4c004c3ad0011 0x68c02e800106ba 0x1c16e848d0a5e 0xc06f401380de))) (w 0x24001c0af000e 0x14bc0d1805d0026 0x4037800706ba 0x3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8486340006662694617120),(1,74960263721037995415363616),(2,16644522015),(3,16980066359),(5,1117024652674588704),(6,171),(7,589410436475087561680846196704798858141728),(8,136903157612697),(10,6288294769086558857078016349495343),(11,1414163272303001611),(13,34155512103393492073529350),(14,11409866798),(23,481935192605786129),(24,12483747871),(25,704545),(26,9150666050926826684472),(27,983154),(28,3245579227813110470409175855128614),(31,102815948292142),(35,7261870236191087639692204715663382),(37,846825948758500339643409162262),(39,5030631862444568627323948990152736),(40,3959676955),(41,1288077324264357913),(51,132502560841774),(53,132502762373166),(55,235),(61,1441218405171699737),(71,886434588225590314021402632239),(73,716135566630379553),(75,69823362131476081516896302),(77,66528037380129),(79,911161350079068966706804662329),(80,11409891374),(85,15436529710),(88,102815948218414),(90,1139513521672708142),(91,15772114990),(92,409868250168680467),(98,130870462994668978352611374),(102,118210050646062),(103,11408908305),(110,3245579238090566483226851719700527),(114,16644522142),(125,10671497243),(127,711637468319277111),(128,12618554794364931596310),(131,130870832177248432049020975),(132,11437373169107428827143),(133,623956538594113611654515400734),(140,428),(141,76170812786576019994140704),(165,7342497225312351914061631659786246),(176,100615985487896),(180,401447),(185,118757927362653),(189,117276946601783268303298598),(208,11437373171306787553299),(213,102816485367922),(219,432),(228,8634112156672665083962),(234,413),(262,91277847448039477437923375),(295,1761394),(302,1892466),(304,846825948315481241548315213846),(338,1499250),(339,1540278906820018198),(354,1558296054712582170),(355,1558295504352788506),(359,47834259308566),(366,420),(372,1558304301117038618),(382,1794205),(389,13208337187767973240879),(396,416),(438,424),(454,517970588104065111),(460,2039922),(466,3383355),(475,4026925088),(492,56630755123222),(493,563016481593196636),(494,481941791085092944),(496,3758489632),(499,213856219643910),(507,50031738830877),(508,3481969),(510,3547451),(521,1053921485226065969),(526,1761334),(529,3547439),(535,3547447),(541,792357796619918102712984354848),(553,3514711),(559,3514715),(568,3449191),(569,3481959),(573,3416427),(585,14698143901),(586,1558330689396105290),(591,32438814482449),(641,886440030384621484789832400926),(680,8486466127797655748697),(708,3547423),(715,10671538321),(720,16980517099),(728,3416445),(740,16643465271),(746,132505916399761),(749,13577366650333239574576),(750,68723436552224),(751,10671571089),(758,27506272503542194532073478),(765,100615985504289),(781,1657391190909968401),(790,1892438),(798,14698373279),(799,102816485294234),(802,12550660253),(803,10671562902),(821,12282224793),(823,13959405657),(824,100615985487958),(834,136349643120727),(836,1179695),(838,11437373169657520111647),(843,10671595670),(849,100615985504401),(854,11806479223651947700256),(856,544997681010171936),(862,1117010369292009624),(864,103371644061172647422779414),(867,2072795),(869,10201538617),(870,1499222),(873,14020088508102268911645),(874,11812552721),(875,13577857559735456055400),(877,563012079787966481),(878,1294383),(886,12765664862997775466522),(900,108203325485551235583762519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577048,get4 s2577048 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577048 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x14bc00380ff0a9d 0x6000852f0126 0x542b5800f0875 0x75421c81c70a5e) (w 0x1c0db842f0846 0x23a004c00100de 0x1bc16e84710392 0x3e00480330002)) (q (w 0x5ec00b81a107cd 0x157c083821901ea 0x68c08480150ad6 0x40048033001e) (w 0x6dc211842f07fa 0xe64000c06f000e 0x3e003854e8013 0x400786ad006d))) (q (q (w 0x629781d50872 0x90c007c2450071 0x31c2b2820d01ea 0x71c05540138066) (w 0x37200bc6dd002b 0x662b585690432 0x4c1068219001d 0xcc06380f50032)) (q (w 0x14bc0db84230a8a 0x54000806f000e 0x972000c009002e 0x4072852f0006) (w 0x794062825c8007 0x6dc297854f0432 0x262a68001000e 0x794297810b04b9)))) (q (q (q (w 0x40048003000a 0x41cd854d000e 0x1772001c51f0003 0xf82003c56b0826) (w 0x262ee83b7013e 0xcb41d5850302d2 0xe9424585110a26 0x11cc00285050a1a)) (q (w 0x1b32007c00306da 0x3c28780138e12 0x14288850d0a26 0x3e001836d08e6) (w 0x14f402786c70a7d 0xdb42398708802b 0x136436d8572802f 0x1b1c08d8007002e))) (q (q (w 0xeac2a0801500de 0x1a141ec40078006 0x165c35180490a8a 0xc1d58541000e) (w 0xeac0014007801e 0x14d430d84c8802b 0xfe400440178a7a 0x624265400986da)) (q (w 0x1b5a004c32d0012 0xfe418980090e12 0x13fa004c36d08e6 0x13640c4849f0d2e) (w 0x5c2a285970012 0x261b683f90b2e 0x94c02585510d81 0x24024806504c2))))) (q (q (q (q (w 0x46422980150a82 0x15240078003000e 0x1c1cf8002800f 0xa003c003054a) (w 0x1e00380038752 0x428f80310a0d 0x1c000851f0bf6 0x1b2c1d480348013)) (q (w 0xcc2a680090d0a 0xe7c00380010a3e 0x1af2003c0010a3e 0x38400840098cd6) (w 0x14c26584e10506 0x6dc2a085890042 0x14bc0028051073a 0x33c24f4005800e))) (q (q (w 0x14bc006849309ea 0x1a12007c0050a0e 0x153c1ed82ab02e6 0xa942d08341071a) (w 0xeac2a085450676 0x132c00785430a9a 0x147c002850700ce 0x46003800d0002)) (q (w 0x1b2c00ac1610c8d 0x442a3802f03da 0x19c265800f0a86 0x1504129800d000e) (w 0x147c00285070756 0x1e2a685450002 0x10e403d801509c1 0x14bc24984f503aa)))) (q (q (q (w 0x428f80050a0e 0x354004400f8a9a 0xf741fb827b09ea 0x150c03785470252) (w 0x15142978007001e 0x1428383ab0a82 0x147c1cf80010a3e 0x7d4000c0030002)) (q (w 0x160d580008007 0x2003c2090001 0xfc00040098c8a 0x460588000801f) (w 0x200ac63d0001 0x18fc0004017816a 0x7e05b80008033 0x2016c0cd0001))) (q (q (w 0xc0a54001812e 0x3c05080ea8007 0xa4001400f8032 0x4042a2400385fe) (w 0xa9a00cc0490ce2 0x1ac42a4402f808e 0xba018c54d0a3e 0xe6c2e4402f8092)) (q (w 0x10bc00e80ed0d1a 0xe9c28f8541036e 0x3428386dd0752 0xc404d85ec803b) (w 0xb141cc82d90a9a 0x1dc22f86ed058e 0x36c27a80c10232 0x15240e3862d0012)))))) (q (q (q (q (w 0x150c037854704ce 0x9c344801d002a 0x3ec37640278056 0x1504152811908be) (w 0x1a24013841d0a3e 0x150c037854704ce 0x972013c01d002a 0x601680110002)) (q (w 0x153c12e8017032d 0x1b5405081790bb6 0xfe400084cb0502 0x1bc2a3802706da) (w 0x60068549003a 0x13d42a782d30da5 0x151c17e86c70592 0xc1274011803e))) (q (q (w 0x141c01985410172 0x151c133831908f6 0x6c1674003803e 0xc030825307ba) (w 0x7c2a380250052 0xc642d880110a86 0x4c2a640038a0e 0xc28f82a5073e)) (q (w 0x7c2a382dd08e2 0x42a285490dba 0x15041ce800a8007 0xbc061400b8066) (w 0xc4c265854d01b6 0x2c18582530046 0x46422980030a92 0xb7423881b7085e)))) (q (q (q (w 0x1a22005c0010a8a 0x147c15280190b2e 0x408c84530016 0xba2005c003002a) (w 0x12403b83d90cde 0xa0426585970bbe 0x4641ee845f04f6 0x7c01685470a82)) (q (w 0xc00a85430016 0x62a480010a8a 0x8436e80670995 0xe00680010a0e) (w 0x175406082d30929 0x46422f868901b6 0xc00a854304ce 0x2e000806f0a8e))) (q (q (w 0x1c03b86ed0009 0x3441db8211001e 0x240bc80eb09ea 0x117c36a806b0142) (w 0xb426585410232 0x150c133800b00ce 0x1bc2a38003002a 0xd0002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h96 h97 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u103 := (R (R (R (R (R Z2010 u71 71) u99 99) u101 101) u111 111) u119 119)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have good : Claims4 f s2577048 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1471 u61 61),Z3445,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z630,(R u39 Z2021 39),Z3808,Z630⟩,⟨Z961,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3960,Z961⟩,⟨(R u32 Z1191 32),(R (R Z2935 u59 59) u61 61),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u39 (R u7 Z309 7) 39),Z1525,Z3524,(R u39 (R u7 Z309 7) 39)⟩,⟨Z671,(R Z2191 u59 59),Z3858,Z671⟩,⟨Z1025,(R Z2671 u50 50),Z4039,Z1025⟩,⟨Z1247,(R u127 (R u123 Z3055 123) 127),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1618 32),Z3632,(R u1 Z424 1)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z2297 u61 61),Z3886,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2753,(R u97 Z4082 97),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z3196,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z531,(R u34 Z1811 34),Z3741,Z531⟩,⟨(R u112 Z821 112),Z2365,(R u97 Z3927 97),(R u112 Z821 112)⟩,⟨(R u82 Z1121 82),(R Z2880 u55 55),Z4154,(R u82 Z1121 82)⟩,⟨(R u32 Z1399 32),(R u63 Z3269 63),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1495 u95 95) u125 125),Z3465,(R u1 Z102 1)⟩,⟨Z637,Z2076,Z3823,Z637⟩,⟨(R u18 Z972 18),(R (R Z2616 u55 55) u59 59),Z3970,(R u18 Z972 18)⟩,⟨(R u32 Z1202 32),Z2969,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u39 (R u7 Z318 7) 39),Z1536,Z3559,(R u39 (R u7 Z318 7) 39)⟩,⟨Z716,(R (R (R Z2218 u99 99) u105 105) u111 111),Z3866,Z716⟩,⟨Z1038,(R (R Z2697 u100 100) u114 114),Z4046,Z1038⟩,⟨(R Z1256 u17 17),(R u127 (R u123 Z3062 123) 127),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z512,(R u32 Z1629 32),Z3686,Z512⟩,⟨(R u32 Z780 32),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3902,(R u32 Z780 32)⟩,⟨(R u18 Z1081 18),Z2762,(R u97 Z4096 97),(R u18 Z1081 18)⟩,⟨Z1343,(R Z3201 u61 61),Z1343,Z1343⟩⟩,⟨⟨Z557,(R u39 Z1867 39),Z3771,Z557⟩,⟨(R u82 Z910 82),(R u63 (R u39 Z2396 39) 63),Z3936,(R u82 Z910 82)⟩,⟨(R u7 Z1135 7),Z2898,Z4160,(R u7 Z1135 7)⟩,⟨(R u32 Z1407 32),Z3318,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1500,Z3491,(R u7 (R u1 Z205 1) 7)⟩,⟨Z647,(R u34 Z2122 34),Z3835,Z647⟩,⟨(R u82 Z997 82),Z2647,Z3977,(R u82 Z997 82)⟩,⟨Z1214,(R Z2991 u50 50),Z1214,Z1214⟩⟩,⟨⟨(R u7 Z363 7),(R u63 (R u32 Z1560 32) 63),Z3591,(R u7 Z363 7)⟩,⟨Z725,Z2233,Z3875,Z725⟩,⟨(R Z1046 u17 17),Z2719,Z4054,(R Z1046 u17 17)⟩,⟨(R u18 Z1297 18),(R Z3093 u59 59),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z518,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3721,Z518⟩,⟨(R u32 Z791 32),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3912,(R u32 Z791 32)⟩,⟨(R u18 Z1094 18),(R Z2778 u50 50),Z4118,(R u18 Z1094 18)⟩,⟨(R Z1366 u59 59),(R (R Z3227 u125 125) u128 128),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z615,(R u34 Z1916 34),Z3787,Z615⟩,⟨Z926,(R u63 (R u39 Z2402 39) 63),Z3944,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2907 u119 119) u128 128),Z4164,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1443 u96 96),Z3325,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u32 Z1504 32),Z3498,(R u1 Z213 1)⟩,⟨(R (R Z665 u69 69) u73 73),Z2170,Z3847,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1009 82),Z2655,Z4030,(R u82 Z1009 82)⟩,⟨Z1235,(R u127 (R u123 Z3045 123) 127),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1569 63),Z3614,(R u1 Z408 1)⟩,⟨Z747,(R (R Z2273 u100 100) u106 106),Z3882,Z747⟩,⟨Z1058,(R (R Z2726 u55 55) u61 61),Z4061,Z1058⟩,⟨(R u82 Z1319 82),Z3111,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z525,Z1766,Z3735,Z525⟩,⟨(R u112 Z810 112),Z2338,Z3916,(R u112 Z810 112)⟩,⟨(R u82 Z1109 82),(R (R Z2802 u102 102) u114 114),Z4129,(R u82 Z1109 82)⟩,⟨(R u123 Z1383 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u123 Z1383 123),(R u123 Z1383 123)⟩⟩,⟨⟨Z621,(R (R u39 Z1979 39) u55 55),Z3800,Z621⟩,⟨(R Z938 u17 17),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3955,(R Z938 u17 17)⟩,⟨Z1182,Z2921,Z1182,Z1182⟩,⟨Z1453,Z3335,Z1453,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1473 u61 61),Z3446,(R u7 (R u1 Z99 1) 7)⟩,⟨Z631,(R u112 Z2057 112),Z3810,Z631⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3964,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1197 32),(R (R Z2938 u59 59) u61 61),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1532,Z3543,(R u39 (R u7 Z310 7) 39)⟩,⟨Z675,(R Z2193 u59 59),Z3859,Z675⟩,⟨Z1027,(R Z2673 u50 50),Z4040,Z1027⟩,⟨Z1248,(R u127 (R u123 Z3056 123) 127),Z1248,Z1248⟩⟩,⟨⟨Z460,(R u32 Z1620 32),Z3635,Z460⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z2299 u61 61),Z3895,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2755,(R u97 Z4084 97),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1331 82),(R Z3198 u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z532,(R u39 Z1854 39),Z3756,Z532⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2371 112),Z3930,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R Z2881 u55 55),Z4156,Z1129⟩,⟨(R u32 Z1400 32),(R u63 (R u32 Z3271 32) 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1496 u95 95) u125 125),Z3467,(R u1 Z104 1)⟩,⟨Z638,Z2077,Z3826,Z638⟩,⟨(R u18 Z981 18),(R (R Z2619 u55 55) u59 59),Z3971,(R u18 Z981 18)⟩,⟨Z1205,Z2972,Z1205,Z1205⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1545,Z3574,(R u39 (R u7 Z319 7) 39)⟩,⟨Z720,Z2223,Z3868,Z720⟩,⟨Z1039,(R (R Z2699 u100 100) u114 114),Z4048,Z1039⟩,⟨Z1268,(R u127 (R u123 Z3063 123) 127),Z1268,Z1268⟩⟩,⟨⟨Z513,(R u32 Z1630 32),Z3716,Z513⟩,⟨(R u32 Z783 32),(R (R (R Z2324 u101 101) u105 105) u111 111),(R u97 Z3905 97),(R u32 Z783 32)⟩,⟨(R u18 Z1083 18),Z2767,(R u97 Z4098 97),(R u18 Z1083 18)⟩,⟨Z1355,(R (R Z3224 u125 125) u128 128),Z1355,Z1355⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u39 Z1868 39),Z3773,(R (R Z564 u67 67) u73 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2398 63),Z3938,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u7 Z1141 7),Z2901,Z4161,(R u7 Z1141 7)⟩,⟨(R u32 Z1412 32),Z3319,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1501 32),Z3493,(R u7 (R u1 Z206 1) 7)⟩,⟨Z648,(R u34 Z2125 34),Z3837,Z648⟩,⟨(R u82 Z998 82),Z2652,Z3979,(R u82 Z998 82)⟩,⟨Z1215,Z2992,Z1215,Z1215⟩⟩,⟨⟨Z398,(R u63 (R u32 Z1562 32) 63),Z3596,Z398⟩,⟨(R u7 Z726 7),(R u112 Z2255 112),Z3876,(R u7 Z726 7)⟩,⟨(R Z1048 u17 17),(R (R Z2721 u55 55) u61 61),Z4055,(R Z1048 u17 17)⟩,⟨(R u18 Z1299 18),(R Z3094 u59 59),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z519,(R u39 Z1763 39),Z3722,Z519⟩,⟨(R u32 Z794 32),Z2329,Z3913,(R u32 Z794 32)⟩,⟨(R u82 Z1103 82),(R Z2779 u50 50),Z4120,(R u82 Z1103 82)⟩,⟨(R Z1367 u59 59),(R Z3229 u128 128),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z616,(R u34 Z1917 34),Z3789,Z616⟩,⟨Z934,(R u112 Z2472 112),Z3945,Z934⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2909 u119 119) u128 128),Z4167,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R Z1445 u96 96),Z3327,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1507,Z3500,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R (R Z666 u69 69) u73 73),Z2172,Z3848,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1011 82),Z2656,Z4032,(R u82 Z1011 82)⟩,⟨Z1236,(R u127 (R u123 Z3049 123) 127),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1571 63),Z3615,(R u1 Z420 1)⟩,⟨Z751,Z2276,Z3883,Z751⟩,⟨Z1064,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z4062,Z1064⟩,⟨(R u82 Z1322 82),(R Z3123 u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z528,(R u34 Z1801 34),Z3737,Z528⟩,⟨(R u112 Z812 112),Z2339,Z3918,(R u112 Z812 112)⟩,⟨(R u82 Z1113 82),(R (R Z2805 u102 102) u114 114),Z4131,(R u82 Z1113 82)⟩,⟨(R Z1388 u95 95),(R u63 Z3265 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z622,Z2011,Z3803,Z622⟩,⟨(R Z940 u17 17),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3956,(R Z940 u17 17)⟩,⟨(R u32 Z1184 32),Z2932,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1455,Z3337,Z1455,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1481,Z3456,(R u7 (R u1 Z100 1) 7)⟩,⟨Z632,Z2065,Z3813,Z632⟩,⟨(R (R Z967 u67 67) u81 81),Z2594,Z3965,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),Z2965,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u39 (R u7 Z315 7) 39),Z1533,Z3546,(R u39 (R u7 Z315 7) 39)⟩,⟨Z694,(R Z2195 u59 59),Z3860,Z694⟩,⟨Z1032,Z2678,Z4044,Z1032⟩,⟨Z1251,(R u127 (R u123 Z3057 123) 127),Z1251,Z1251⟩⟩,⟨⟨Z497,(R u32 Z1623 32),Z3639,Z497⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z2300 u61 61),Z3897,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨Z1076,Z2756,(R u97 Z4092 97),Z1076⟩,⟨(R u82 Z1332 82),(R Z3199 u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z544,(R u39 Z1855 39),Z3763,Z544⟩,⟨(R u82 Z906 82),(R (R Z2380 u102 102) u106 106),Z3934,(R u82 Z906 82)⟩,⟨Z1130,(R Z2883 u55 55),Z4157,Z1130⟩,⟨(R u32 Z1401 32),(R u63 (R u32 Z3273 32) 63),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1497 u95 95) u125 125),Z3488,Z184⟩,⟨Z639,Z2080,Z3829,Z639⟩,⟨(R u18 Z983 18),(R (R Z2620 u55 55) u59 59),Z3975,(R u18 Z983 18)⟩,⟨Z1211,(R Z2989 u50 50),Z1211,Z1211⟩⟩,⟨⟨(R u39 (R u7 Z320 7) 39),Z1546,Z3575,(R u39 (R u7 Z320 7) 39)⟩,⟨Z721,Z2226,Z3873,Z721⟩,⟨Z1043,Z2700,Z4049,Z1043⟩,⟨(R (R Z1285 u73 73) u81 81),Z3071,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z516,(R u32 Z1631 32),Z3718,Z516⟩,⟨(R u32 Z785 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3907,(R u32 Z785 32)⟩,⟨(R u18 Z1087 18),Z2768,(R u97 Z4100 97),(R u18 Z1087 18)⟩,⟨(R Z1363 u59 59),(R (R Z3225 u125 125) u128 128),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z612,(R u34 Z1910 34),Z3774,Z612⟩,⟨Z917,(R u63 (R u39 Z2399 39) 63),Z3939,Z917⟩,⟨(R Z1151 u55 55),Z2904,Z4162,(R Z1151 u55 55)⟩,⟨(R u32 Z1413 32),Z3321,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1502 32),Z3495,(R u7 (R u1 Z207 1) 7)⟩,⟨Z654,(R u34 Z2128 34),Z3840,Z654⟩,⟨(R u82 Z1000 82),Z2653,Z3980,(R u82 Z1000 82)⟩,⟨Z1218,Z3004,Z1218,Z1218⟩⟩,⟨⟨(R Z400 u71 71),(R u63 (R u32 Z1563 32) 63),Z3602,(R Z400 u71 71)⟩,⟨(R u7 Z729 7),(R u112 Z2256 112),Z3880,(R u7 Z729 7)⟩,⟨Z1051,(R (R Z2722 u55 55) u61 61),Z4059,Z1051⟩,⟨(R u18 Z1303 18),(R Z3096 u59 59),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z522,(R u39 Z1764 39),Z3724,Z522⟩,⟨(R u112 Z807 112),Z2335,Z3914,(R u112 Z807 112)⟩,⟨(R u82 Z1107 82),Z2781,Z4127,(R u82 Z1107 82)⟩,⟨Z1375,(R u63 Z3236 63),Z1375,Z1375⟩⟩,⟨⟨Z617,(R u34 Z1922 34),Z3791,Z617⟩,⟨Z935,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u97 Z3948 97),Z935⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2911 u128 128),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1447,Z3328,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R u32 Z1513 32),Z3517,(R u7 Z302 7)⟩,⟨(R (R Z669 u69 69) u73 73),Z2174,Z3849,(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1012 82),Z2664,Z4034,(R u82 Z1012 82)⟩,⟨Z1239,(R u127 (R u123 Z3050 123) 127),Z1239,Z1239⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1572 63),Z3619,(R u1 Z421 1)⟩,⟨(R (R Z771 u71 71) u95 95),Z2281,Z3884,(R (R Z771 u71 71) u95 95)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4063,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),Z3177,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z529,(R u34 Z1802 34),Z3738,Z529⟩,⟨(R u112 Z816 112),(R u112 Z2358 112),Z3923,(R u112 Z816 112)⟩,⟨(R u82 Z1115 82),Z2859,Z4132,(R u82 Z1115 82)⟩,⟨Z1394,(R u63 Z3266 63),Z1394,Z1394⟩⟩,⟨⟨Z625,(R u39 Z2014 39),Z3805,Z625⟩,⟨Z948,(R (R u112 Z2487 112) u128 128),Z3957,Z948⟩,⟨(R u32 Z1187 32),(R (R Z2933 u59 59) u61 61),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1469 u61 61),Z3339,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1490,Z3458,(R u7 (R u1 Z101 1) 7)⟩,⟨Z634,Z2074,Z3817,Z634⟩,⟨(R u18 Z971 18),(R (R Z2615 u55 55) u59 59),(R u97 Z3968 97),(R u18 Z971 18)⟩,⟨(R u32 Z1200 32),Z2966,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1535,Z3553,(R u39 (R u7 Z316 7) 39)⟩,⟨Z707,(R Z2196 u59 59),Z3861,Z707⟩,⟨Z1037,Z2680,Z4045,Z1037⟩,⟨Z1254,(R u127 (R u123 Z3061 123) 127),Z1254,Z1254⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u32 Z1628 32),Z3683,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z777,(R Z2302 u61 61),Z3901,Z777⟩,⟨(R u18 Z1077 18),Z2757,(R u97 Z4094 97),(R u18 Z1077 18)⟩,⟨Z1341,(R Z3200 u61 61),Z1341,Z1341⟩⟩,⟨⟨Z545,(R u39 Z1866 39),Z3765,Z545⟩,⟨(R u82 Z907 82),(R u63 Z2394 63),Z3935,(R u82 Z907 82)⟩,⟨(R u7 Z1132 7),(R Z2884 u55 55),Z4158,(R u7 Z1132 7)⟩,⟨Z1404,Z3317,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z1499 u95 95) u125 125),Z3489,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z640,Z2083,Z3830,Z640⟩,⟨(R u18 Z985 18),(R (R (R Z2643 u99 99) u113 113) u119 119),Z3976,(R u18 Z985 18)⟩,⟨Z1212,(R Z2990 u50 50),Z1212,Z1212⟩⟩,⟨⟨(R u7 Z362 7),(R u63 (R u32 Z1557 32) 63),Z3579,(R u7 Z362 7)⟩,⟨Z724,Z2231,Z3874,Z724⟩,⟨(R Z1044 u17 17),Z2706,(R u97 Z4052 97),(R Z1044 u17 17)⟩,⟨Z1288,(R Z3092 u59 59),Z1288,Z1288⟩⟩,⟨⟨Z517,(R u32 Z1632 32),Z3719,Z517⟩,⟨(R u32 Z789 32),(R (R (R Z2327 u101 101) u105 105) u125 125),Z3908,(R u32 Z789 32)⟩,⟨(R u18 Z1089 18),(R Z2776 u50 50),(R u97 Z4102 97),(R u18 Z1089 18)⟩,⟨(R Z1364 u59 59),(R (R Z3226 u125 125) u128 128),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z614,(R u34 Z1911 34),Z3784,Z614⟩,⟨Z922,(R u63 Z2401 63),Z3940,Z922⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2906 u119 119) u128 128),Z4163,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1436,Z3323,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1503 32),Z3496,(R u1 Z211 1)⟩,⟨Z660,(R u34 Z2134 34),Z3842,Z660⟩,⟨(R u82 Z1007 82),Z2654,(R u97 Z4021 97),(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),(R (R Z3015 u106 106) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R Z403 u71 71),(R u63 Z1566 63),Z3613,(R Z403 u71 71)⟩,⟨(R u7 Z735 7),(R u112 Z2268 112),Z3881,(R u7 Z735 7)⟩,⟨Z1053,(R (R Z2724 u55 55) u61 61),Z4060,Z1053⟩,⟨(R u82 Z1316 82),(R u123 Z3099 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z524,(R u39 Z1765 39),Z3733,Z524⟩,⟨Z808,Z2337,Z3915,Z808⟩,⟨(R u82 Z1108 82),Z2794,Z4128,(R u82 Z1108 82)⟩,⟨(R u123 Z1382 123),(R u63 Z3246 63),(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩,⟨⟨Z618,(R u39 (R u7 Z1971 7) 39),Z3792,Z618⟩,⟨Z937,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3951,Z937⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2912,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1452,Z3333,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u32 Z1516 32),Z3521,(R u7 Z305 7)⟩,⟨(R (R Z670 u69 69) u73 73),Z2185,Z3854,(R (R Z670 u69 69) u73 73)⟩,⟨Z1023,Z2665,(R u97 Z4037 97),Z1023⟩,⟨Z1245,(R u127 (R u123 Z3051 123) 127),Z1245,Z1245⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1617 32),Z3620,(R u1 Z423 1)⟩,⟨(R (R Z772 u71 71) u111 111),Z2283,Z3885,(R (R Z772 u71 71) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z4064,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),Z3195,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z530,(R u34 Z1810 34),Z3739,Z530⟩,⟨(R u112 Z818 112),(R u112 Z2359 112),Z3924,(R u112 Z818 112)⟩,⟨(R u82 Z1120 82),Z2872,Z4153,(R u82 Z1120 82)⟩,⟨(R u32 Z1395 32),(R u63 (R u32 Z3268 32) 63),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z628,(R u39 Z2017 39),Z3806,Z628⟩,⟨Z950,Z2499,Z3959,Z950⟩,⟨(R u32 Z1190 32),(R (R Z2934 u59 59) u61 61),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1470 u61 61),Z3341,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
