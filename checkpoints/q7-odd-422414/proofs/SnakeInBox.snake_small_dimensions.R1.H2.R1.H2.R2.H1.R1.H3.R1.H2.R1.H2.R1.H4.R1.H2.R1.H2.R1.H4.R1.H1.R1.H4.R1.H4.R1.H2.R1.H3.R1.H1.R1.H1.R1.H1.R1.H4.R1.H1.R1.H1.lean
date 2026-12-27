import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 6913024071) (lf 9664503824)) (node (lf 114910844690577) (lf 68723570860085) (lf 2007157) (lf 12482723875)) (node (lf 102814874558603) (lf 1663051) (lf 3490065) (lf 12885688384)) (node (lf 127005875364007) (lf 118761350283414) (lf 3539279) (lf 16912449637))) (node (node (lf 1543626759) (lf 31339772698647) (lf 1117020816129425608) (lf 10201284632)) (node (lf 14161436819) (lf 1581121) (lf 991287) (lf 16107044899)) (node (lf 1288047087694561294) (lf 15906480331) (lf 3490079) (lf 1876163)) (node (lf 90068884532266470469812234) (lf 51133398278219) (lf 3539297) (lf 138555109113976))) (node (node (lf 84122371432583) (lf 66524816023607) (lf 68726792478765) (lf 10469621788)) (node (lf 100615582834823) (lf 1630403) (lf 136905573990584) (lf 105565330604086)) (node (lf 53328528744465) (lf 62128917192777) (lf 3522863) (lf 15704342606)) (node (lf 11142049619144025096206) (lf 68725987057693) (lf 3457393) (lf 11142049619144025096206))) (node (node (lf 1171471) (lf 11584825526706189451290) (lf 132506990739664) (lf 548894)) (node (lf 1269787) (lf 12027736542807803314182) (lf 3187075) (lf 13087752250)) (node (lf 1466531) (lf 7852433429) (lf 3522881) (lf 15435874400)) (node (lf 62126769446957) (lf 106994141352965631956762658) (lf 3506557) (lf 62126769446957)))) (node (node (node (lf 1138823) (lf 1089971177395601554) (lf 127008828350631) (lf 131951059927056)) (node (lf 1812127763) (lf 68723839311925) (lf 112434528969722038816768052) (lf 1597603)) (node (lf 85837127663781805736280084) (lf 99739700883462732043010058) (lf 3326229) (lf 128655746220096)) (node (lf 1035923583015338118) (lf 66526963769417) (lf 3359067) (lf 133056342933606))) (node (node (lf 4764917767) (lf 3691307031) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 117108525703317) (lf 1441187618913452064) (lf 2039929) (lf 16644333688)) (node (lf 18144022470673) (lf 1504246261309063238) (lf 3227941) (lf 15705071722)) (node (lf 129205167022219) (lf 1558296054712582170) (lf 3211625) (lf 129205167022219))) (node (node (lf 1812062219) (lf 66524816023593) (lf 132507057873101) (lf 15369207836)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 12214550582)) (node (lf 106113677893785) (lf 114912656949392) (lf 3359035) (lf 16912449614)) (node (lf 1360112928808026126) (lf 138553297895628) (lf 3391859) (lf 1360112928808026126))) (node (node (lf 43433863553039) (lf 1414162721943142426) (lf 1990771) (lf 786462)) (node (lf 50029859676187) (lf 1646665) (lf 3326211) (lf 12483076154)) (node (lf 368681) (lf 14832836821) (lf 3227973) (lf 16643981408)) (node (lf 91882494582086001678942224) (lf 8929278099347788546210) (lf 85771570872336) (lf 91882494582086001678942224)))) (node (node (node (lf 1204363) (lf 3557187605) (lf 127008761233574) (lf 85772107743256)) (node (lf 5570453523) (lf 95509714816837451367415836) (lf 139104664576213) (lf 1335386)) (node (lf 121508719730843) (lf 6241755211) (lf 3375389) (lf 639043)) (node (lf 3825606697) (lf 16711885013) (lf 3539291) (lf 133056611369066))) (node (node (lf 10134610055) (lf 101167352135846) (lf 129758144512202) (lf 10469228572)) (node (lf 17044108140563) (lf 106115490054320) (lf 8121032793) (lf 105564793733166)) (node (lf 35736342749209) (lf 1712209) (lf 3211559) (lf 16643981379)) (node (lf 3288703019) (lf 53332555817037) (lf 3457387) (lf 3288703019))) (node (node (lf 10403045515) (lf 136902151184567) (lf 1135037413930598604) (lf 133051376877596)) (node (lf 48932092846089) (lf 1745097) (lf 139104664527069) (lf 126456051843126)) (node (lf 105563922071696) (lf 16309199059) (lf 3522875) (lf 15435874394)) (node (lf 96218677297294) (lf 53332555800657) (lf 3252619) (lf 96218677297294))) (node (node (lf 43432789794823) (lf 103366643761306) (lf 134706483716307) (lf 15704342558)) (node (lf 32437673615371) (lf 7047159881) (lf 3547567) (lf 131953878499386)) (node (lf 1867938) (lf 16443416725) (lf 3162439) (lf 15704342629)) (node (lf 132504104607889) (lf 893029) (lf 100065222246416) (lf 132504104607889)))) (node (node (node (lf 1597587) (lf 4094074901) (lf 132506789404873) (lf 102264782405656)) (node (lf 10403111059) (lf 139101174472861) (lf 1135041812513980628) (lf 15435874339)) (node (lf 8117414157133615939724) (lf 6241755149) (lf 3359007) (lf 786499)) (node (lf 32438747504683) (lf 16711884953) (lf 3408225) (lf 136355548954736))) (node (node (lf 13356032135) (lf 1515577) (lf 129207784521898) (lf 102265050841116)) (node (lf 30238650327047) (lf 581699) (lf 136905641238713) (lf 15369355310)) (node (lf 53330676293663) (lf 53331750412305) (lf 3359023) (lf 786510)) (node (lf 7315365933) (lf 68725987057749) (lf 3309933) (lf 7315365933))) (node (node (lf 9887797121270329483274) (lf 136351858475160) (lf 13577312604388730732592) (lf 1335326)) (node (lf 7969822190145161576596) (lf 1876181) (lf 139104597409980) (lf 136351656640566)) (node (lf 417827) (lf 7852433491) (lf 3375425) (lf 16643981402)) (node (lf 35737416622097) (lf 1585320401054597152) (lf 3375485) (lf 35737416622097))) (node (node (lf 1187857) (lf 35738222026805) (lf 134156727894226) (lf 16912449566)) (node (lf 50031738707979) (lf 15638012103) (lf 3244301) (lf 12885450816)) (node (lf 56628540203047) (lf 1777815) (lf 3359055) (lf 16241279077)) (node (lf 32439284424723) (lf 1941733) (lf 13087408144) (lf 32439284424723))))) (node (node (node (node (lf 155655) (lf 133602945163411) (lf 6912794663) (lf 15369109520)) (node (lf 7674566190327676371080) (lf 68723570860077) (lf 68727597867123) (lf 12483584058)) (node (lf 85772310036618) (lf 50033081294923) (lf 3522833) (lf 12885729344)) (node (lf 127005338427527) (lf 1777753) (lf 3162451) (lf 16913309820))) (node (node (lf 2617368583) (lf 3825655847) (lf 1117024664621449416) (lf 10201333784)) (node (lf 10182981059645284720658) (lf 35738222010417) (lf 942183) (lf 16107462768)) (node (lf 1288046537603203086) (lf 14832771277) (lf 3522847) (lf 15435874371)) (node (lf 102816082649227) (lf 51133398212635) (lf 3162467) (lf 102816082649227))) (node (node (lf 110511187435657) (lf 35737953542169) (lf 110016382146554406048989228) (lf 10469720092)) (node (lf 12282175639) (lf 1663171) (lf 136904768684216) (lf 12214362166)) (node (lf 53330676293657) (lf 62128917192721) (lf 3326257) (lf 16107044942)) (node (lf 1360113478899417126) (lf 105181121517887267174711324) (lf 3482023) (lf 1360113478899417126))) (node (node (lf 43431850270727) (lf 1414163272303001642) (lf 132506990739632) (lf 1597470)) (node (lf 17044376608787) (lf 15503794375) (lf 3195139) (lf 12482887738)) (node (lf 1859747) (lf 14564368595) (lf 3547567) (lf 15704342624)) (node (lf 35737416572945) (lf 133606435250403) (lf 3539325) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 1089973376418857106) (lf 127558852821190) (lf 133050571571216)) (node (lf 3422740499) (lf 35738221912093) (lf 112434676557187076642734132) (lf 639011)) (node (lf 85837127663781805736280076) (lf 112163810721930) (lf 3211543) (lf 131954281152576)) (node (lf 3288670247) (lf 53332287234073) (lf 3391835) (lf 136354877866086))) (node (node (lf 4765048839) (lf 101717107957927) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 116558434312338) (lf 1441187618913386528) (lf 8121131113) (lf 16912449571)) (node (lf 35736342749213) (lf 1504246261309063182) (lf 3260709) (lf 16107044931)) (node (lf 837765199679471754) (lf 1558295504352788506) (lf 3342697) (lf 837765199679471754))) (node (node (lf 2885902347) (lf 66524816023577) (lf 139104127639757) (lf 126454307012636)) (node (lf 48929945346057) (lf 1679555) (lf 1711436585663037500) (lf 12214599734)) (node (lf 106113677893777) (lf 1728595) (lf 3391803) (lf 786522)) (node (lf 96768768688294) (lf 121510263619740) (lf 3277173) (lf 96768768688294))) (node (node (lf 25840603750411) (lf 103916399648939) (lf 7852679251) (lf 827422)) (node (lf 50031738724379) (lf 5973286983) (lf 3350935) (lf 15369453626)) (node (lf 434217) (lf 16443449557) (lf 3260741) (lf 16912449632)) (node (lf 106114751783057) (lf 1876069) (lf 9663922192) (lf 106114751783057)))) (node (node (node (lf 1335435) (lf 7852171315) (lf 1908841) (lf 10200793112)) (node (lf 82814444134824463330082835) (lf 106115557187741) (lf 139104933028053) (lf 786467)) (node (lf 121508719763613) (lf 7315529805) (lf 3391773) (lf 1597518)) (node (lf 7046832169) (lf 14564368537) (lf 3244381) (lf 136355146301546))) (node (node (lf 11208351879) (lf 101167352135830) (lf 129758144512170) (lf 10469269532)) (node (lf 17044108140551) (lf 106115490054304) (lf 8121032761) (lf 11677491246)) (node (lf 53328528793625) (lf 53331750412365) (lf 3326247) (lf 16644595832)) (node (lf 4094009387) (lf 68725987057755) (lf 3506539) (lf 4094009387))) (node (node (lf 11476787339) (lf 136901614297241) (lf 1135039063399366860) (lf 136349911810076)) (node (lf 84626873552489231146975240) (lf 1876169) (lf 139104664527037) (lf 128655075131446)) (node (lf 105563922038928) (lf 16309182611) (lf 3277117) (lf 15704342618)) (node (lf 1450033) (lf 1585320401323098192) (lf 3449251) (lf 1450033))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 134706483716275) (lf 16107044894)) (node (lf 50029859659787) (lf 5973286921) (lf 3383707) (lf 133053390143546)) (node (lf 1368103) (lf 9003002018649834406036) (lf 3211591) (lf 15705350250)) (node (lf 131953275027600) (lf 958565) (lf 102264245534736) (lf 131953275027600)))) (node (node (node (lf 873787397950750854) (lf 7852236853) (lf 136904835915977) (lf 105563317338136)) (node (lf 12013723795) (lf 105565801365660) (lf 1135043461982748884) (lf 15436374118)) (node (lf 8117414155484147122316) (lf 7315496973) (lf 3408159) (lf 1597536)) (node (lf 32438747488267) (lf 136903762026649) (lf 3473761) (lf 138554572243056))) (node (node (lf 13745036271623) (lf 35737953558581) (lf 1941613) (lf 105563585773596)) (node (lf 10256632912558071889926) (lf 614467) (lf 136905641107641) (lf 131953073193006)) (node (lf 53328528777241) (lf 62127843434513) (lf 3408175) (lf 827470)) (node (lf 7315234829) (lf 53332555767837) (lf 3285391) (lf 7315234829))) (node (node (lf 9887797121271134789642) (lf 136352328261784) (lf 1657386792527724592) (lf 12214255646)) (node (lf 7969822186296669536392) (lf 1026937276964864194) (lf 139104597278908) (lf 138550679928886)) (node (lf 811043) (lf 6241853525) (lf 3408193) (lf 16912449626)) (node (lf 62126769446959) (lf 12986944727638820388896) (lf 3391869) (lf 62126769446959))) (node (node (lf 82209907356971112272592904) (lf 35738222026797) (lf 134156727894194) (lf 11678277678)) (node (lf 85231410240267290920763402) (lf 14564335817) (lf 3293453) (lf 13087801408)) (node (lf 88859811120685952419553314) (lf 1728711) (lf 3408207) (lf 16242221170)) (node (lf 63225878470707) (lf 2007269) (lf 9664315408) (lf 63225878470707))))) (node (node (node (node (lf 286727) (lf 133603213598867) (lf 128108608643271) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 68723570860061) (lf 68727597867093) (lf 12885426211)) (node (lf 1286173) (lf 58829979639883) (lf 3424531) (lf 15369502784)) (node (lf 127005875298439) (lf 66526963769429) (lf 3277139) (lf 128658296356966))) (node (node (lf 4764852231) (lf 3825655831) (lf 1925227) (lf 15369175064)) (node (lf 10182981059645553156114) (lf 35738221944865) (lf 942135) (lf 16241680498)) (node (lf 1318945) (lf 15906611405) (lf 3178789) (lf 15436636262)) (node (lf 129205167055019) (lf 1558296054712647754) (lf 3195235) (lf 129205167055019))) (node (node (lf 1006739467) (lf 66524816023605) (lf 110016824868412175078228012) (lf 10469769244)) (node (lf 12282159251) (lf 1728707) (lf 1121530463204868280) (lf 13087719478)) (node (lf 53330676293649) (lf 132505178579089) (lf 3162419) (lf 16241279054)) (node (lf 1360113478899417102) (lf 139103053717661) (lf 3506545) (lf 1360113478899417102))) (node (node (lf 25840603766799) (lf 1414163272303001626) (lf 132506990543024) (lf 639006)) (node (lf 17044376608779) (lf 15503777927) (lf 3227907) (lf 12482986042)) (node (lf 368675) (lf 14832804051) (lf 3178821) (lf 16107044960)) (node (lf 62126769446953) (lf 8634112179769926238370) (lf 3383707) (lf 62126769446953)))) (node (node (node (lf 1335431) (lf 3825639475) (lf 127558852821158) (lf 136349106503696)) (node (lf 5570224147) (lf 68723839311917) (lf 139104933028083) (lf 1335374)) (node (lf 103914654638235) (lf 1679437) (lf 3424537) (lf 136352327729216)) (node (lf 3825541159) (lf 66526963769369) (lf 3473755) (lf 138553901154406))) (node (node (lf 79187223900077411688054791) (lf 101717107957911) (lf 1630362445917274154) (lf 136349643374616)) (node (lf 116558702747794) (lf 1441187618644951072) (lf 8121131097) (lf 16912769148)) (node (lf 53328528793629) (lf 1504246261309030414) (lf 3309861) (lf 16107724912)) (node (lf 1053937981793255562) (lf 1810525) (lf 3359083) (lf 1053937981793255562))) (node (node (lf 5033517067) (lf 94300641405253634983526424) (lf 139104396091597) (lf 128653330300956)) (node (lf 48932092846103) (lf 1745091) (lf 1711436585662906428) (lf 12214640694)) (node (lf 106113677861009) (lf 63228026183699) (lf 3473723) (lf 827482)) (node (lf 96768768688270) (lf 138553297895580) (lf 3309941) (lf 96768768688270))) (node (node (lf 43432789794827) (lf 103366643826858) (lf 7718199347) (lf 1875998)) (node (lf 32437673615379) (lf 7047028807) (lf 3482023) (lf 126456320278586)) (node (lf 434221) (lf 16443482325) (lf 3293509) (lf 15435874405)) (node (lf 132504104607919) (lf 827491) (lf 10939924496) (lf 132504104607919)))) (node (node (node (lf 1597579) (lf 4094107701) (lf 108807751456828358694338600) (lf 10939990040)) (node (lf 10134659219) (lf 139101174472891) (lf 1135043461982863588) (lf 1335392)) (node (lf 121506572181645) (lf 5436448781) (lf 3490077) (lf 737347)) (node (lf 7046897705) (lf 16711885001) (lf 3318163) (lf 138554169589866))) (node (node (lf 13355835527) (lf 101167352037526) (lf 129758144315562) (lf 10940022812)) (node (lf 30238650343447) (lf 106115489988768) (lf 8120901689) (lf 11677679662)) (node (lf 35736342749201) (lf 53331750412361) (lf 3162411) (lf 16912449603)) (node (lf 4094042157) (lf 53332555816989) (lf 3539307) (lf 4094042157))) (node (node (lf 11476885643) (lf 136902151184537) (lf 1974385) (lf 138548935098396)) (node (lf 119307817394327) (lf 1745101) (lf 139104664395965) (lf 131953610063926)) (node (lf 319523) (lf 1089987672217763986) (lf 3326269) (lf 16107044954)) (node (lf 35737416622125) (lf 1585320401323098144) (lf 3187075) (lf 35737416622125))) (node (node (lf 96216999387271) (lf 102816283967642) (lf 134706483585203) (lf 16241279006)) (node (lf 50031738740763) (lf 14027399367) (lf 3457287) (lf 136351925076026)) (node (lf 30239724216359) (lf 1777875) (lf 3342663) (lf 16107044965)) (node (lf 1466419) (lf 1876195) (lf 105562780467216) (lf 1466419)))) (node (node (node (lf 2617319431) (lf 1499191) (lf 136905372803273) (lf 13087473688)) (node (lf 14161207443) (lf 138551150198940) (lf 991347) (lf 15704342563)) (node (lf 1288047087694594070) (lf 14027432139) (lf 3440927) (lf 1876035)) (node (lf 58827831894059) (lf 136903761928345) (lf 3490145) (lf 136355683172466))) (node (node (lf 22541666164743) (lf 35737953558569) (lf 68727060930667) (lf 10469531676)) (node (lf 100615582834835) (lf 680003) (lf 136905574121688) (lf 136351119769646)) (node (lf 53328528777233) (lf 62128917192781) (lf 3457327) (lf 1876046)) (node (lf 1433647) (lf 68725987057741) (lf 3375473) (lf 1433647))) (node (node (lf 86321394720907) (lf 1531963) (lf 1657386792259289136) (lf 12482723870)) (node (lf 7969822190145161576584) (lf 1630279) (lf 139104060407996) (lf 105565599039546)) (node (lf 1368227) (lf 7852466261) (lf 3473729) (lf 827488)) (node (lf 62125695688721) (lf 1859683) (lf 3416479) (lf 62125695688721))) (node (node (lf 82209907429036952849072140) (lf 35738222026781) (lf 134156727763122) (lf 12214255651)) (node (lf 85232590957988797898440714) (lf 15638077641) (lf 3326221) (lf 12885540928)) (node (lf 88859811120682653817520134) (lf 1728663) (lf 3457359) (lf 16643981413)) (node (lf 92487031301390908245950482) (lf 1892455) (lf 9664413712) (lf 92487031301390908245950482))))) (node (node (node (node (lf 9518817198302440800262) (lf 837769598262853778) (lf 128108608413863) (lf 128652524994576)) (node (lf 1543675923) (lf 35738221977629) (lf 68727597867061) (lf 12886237248)) (node (lf 33537051025421) (lf 50033081278475) (lf 3178773) (lf 126456722931776)) (node (lf 819750800901554310) (lf 53332287332377) (lf 3277145) (lf 131956831289446))) (node (node (lf 2617434119) (lf 3691405335) (lf 59930564976683) (lf 126454038577176)) (node (lf 86321931657363) (lf 1441187618913452080) (lf 843831) (lf 16643981347)) (node (lf 18144022470681) (lf 14832738445) (lf 3195173) (lf 15704342595)) (node (lf 129204361715851) (lf 1558296054712647706) (lf 3342691) (lf 129204361715851))) (node (node (lf 2885787659) (lf 35737953443865) (lf 139104396091627) (lf 10469810204)) (node (lf 12282159239) (lf 1859779) (lf 2072701) (lf 12214452278)) (node (lf 88521223381137) (lf 132505178546321) (lf 3211577) (lf 16643981390)) (node (lf 1360113478899384334) (lf 139103053652125) (lf 3539313) (lf 1360113478899384334))) (node (node (lf 43432789811215) (lf 1414163272302936090) (lf 132506722107568) (lf 737310)) (node (lf 32437673631771) (lf 1035937878814244998) (lf 3293443) (lf 12483035194)) (node (lf 434211) (lf 16443416787) (lf 3195205) (lf 16241279072)) (node (lf 62126769446929) (lf 8929260084949279064226) (lf 83572547584016) (lf 62126769446929)))) (node (node (node (lf 1597575) (lf 4094074931) (lf 127558852591782) (lf 138548129792016)) (node (lf 5570256915) (lf 68723839311901) (lf 136905641320661) (lf 737315)) (node (lf 121506840682651) (lf 5436448843) (lf 3244315) (lf 138551351017536)) (node (lf 2751782921) (lf 12691900403601361141784) (lf 3490139) (lf 131957099724906))) (node (node (lf 11208302727) (lf 101717107859607) (lf 1630361895557480490) (lf 138548666662936)) (node (lf 1237015) (lf 106115557105825) (lf 8121131065) (lf 100067235512366)) (node (lf 18144022437905) (lf 1504245711217672206) (lf 3326245) (lf 16241942642)) (node (lf 1053944578863022218) (lf 53332555817045) (lf 3391851) (lf 1053944578863022218))) (node (node (lf 11476770955) (lf 106115288719513) (lf 1080994218402152652) (lf 131951865233436)) (node (lf 48932092846101) (lf 1679561) (lf 1711436585126035516) (lf 15369420854)) (node (lf 88521156264080) (lf 12470512450370236071954) (lf 3506491) (lf 1876058)) (node (lf 96768768655502) (lf 138553297830044) (lf 3342709) (lf 96768768655502))) (node (node (lf 25840603750407) (lf 103366643826842) (lf 13651113095330339110962) (lf 15435874334)) (node (lf 50029859659795) (lf 5973352521) (lf 3514795) (lf 128655343566906)) (node (lf 10773348927599370633250) (lf 14832803989) (lf 3342661) (lf 15436914790)) (node (lf 132503030849681) (lf 860261) (lf 95667175669776) (lf 132503030849681)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 136905372803303) (lf 100065759117336)) (node (lf 12013707411) (lf 139100906021021) (lf 1117027414004498644) (lf 1335397)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 3522845) (lf 1597530)) (node (lf 1400875) (lf 14564270233) (lf 3375457) (lf 133057014022256))) (node (node (lf 11208417415) (lf 100617260679318) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 30238650327059) (lf 106115221553312) (lf 136905641238745) (lf 11677728814)) (node (lf 53328528793617) (lf 62128917192783) (lf 3326251) (lf 737358)) (node (lf 7315267629) (lf 68725718605853) (lf 3244397) (lf 7315267629))) (node (node (lf 13624500363) (lf 105565532897432) (lf 1657386792527921232) (lf 286750)) (node (lf 119309428072601) (lf 1876173) (lf 139104597410012) (lf 133053121708086)) (node (lf 352291) (lf 5973385299) (lf 3350935) (lf 16241279066)) (node (lf 35737416622121) (lf 1585320401323032608) (lf 3219847) (lf 35737416622121))) (node (node (lf 79174434898054) (lf 1548349) (lf 133605898215603) (lf 16643981342)) (node (lf 50031738707987) (lf 14564270279) (lf 3227913) (lf 138550948364346)) (node (lf 30239724199943) (lf 1777863) (lf 3162443) (lf 16108003440)) (node (lf 32439284441139) (lf 1908965) (lf 9664225296) (lf 32439284441139)))) (node (node (node (lf 4764803079) (lf 3825655859) (lf 1080992019110461640) (lf 10201186328)) (node (lf 12013756563) (lf 138551351550108) (lf 991335) (lf 15704809578)) (node (lf 1288047087694594062) (lf 14832738507) (lf 3473695) (lf 1597541)) (node (lf 90067113590792198824411146) (lf 1117012018828214424) (lf 3514795) (lf 138554706460786))) (node (node (lf 9740205152083657170950) (lf 35737953558553) (lf 68726792478797) (lf 13087506460)) (node (lf 10268893331) (lf 811075) (lf 136905574121656) (lf 102266795671606)) (node (lf 53330676293661) (lf 53331750395921) (lf 3506479) (lf 15435874382)) (node (lf 26941189349391) (lf 53332555702301) (lf 3408241) (lf 26941189349391))) (node (node (lf 112159850864778) (lf 33539064422427) (lf 132507057856689) (lf 12885426206)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 3162371) (lf 12482797626)) (node (lf 1400995) (lf 5973385237) (lf 3506497) (lf 1876064)) (node (lf 35737416605713) (lf 106993846205060452603936802) (lf 3473789) (lf 35737416605713))) (node (node (lf 82209907429036952849072136) (lf 68723839311931) (lf 133605831098546) (lf 12215148598)) (node (lf 102814874558611) (lf 15638143177) (lf 3457297) (lf 12885639232)) (node (lf 100617059360903) (lf 1630359) (lf 3490127) (lf 16644874360)) (node (lf 102816619585683) (lf 7047274567) (lf 9664462864) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ade2ff81dd0d6d 0x79e0ee81e70d61 0x79c2f781db0be9 0x17be19b832883cf) (w 0x1462358c2fb05b5 0x1e962ac87a38bca 0x15623d3c38d0c4d 0xe3431547a98bca)) (q (w 0x4723d5c7990eca 0x13c42b047ad81ea 0x1d823d7c2ad0ac3 0x157a3d3c78b0f4e) (w 0x1ec629082ad09de 0x102a3d9c0e104dd 0xe5c16d47b587c6 0x1ede2f28538872f))) (q (q (w 0x165a3dcc13907b1 0x1ef609087bb8f46 0x14b22a4c5e50a91 0xb240b7856d0b2a) (w 0x1ea63d485388f7f 0x16f23e0c2390465 0x13c429147c38bca 0x15a42e885b68a47)) (q (w 0x1402222c2c9088a 0x65c13845018b3e 0x14e408f81c501c2 0x8d23e2c4f30a32) (w 0x16f2060c0c102fe 0x76c15647c78f6e 0x14f42e1851e8f93 0x1f360b982368f97)))) (q (q (q (w 0x4e43e7c0f5023d 0x127c25086d08fa3 0x1b64253878a8fa7 0x6740e247d38fa6) (w 0x4e409a85fe8fab 0x584102801a826b 0x14942ea85448faf 0x132a0fec16f03fa)) (q (w 0x6222a2c4870502 0x47a3ecc03905c6 0x9dc3d947db8f96 0x156428f82a9023e) (w 0x14e429e84f309da 0x4cc05a81208a73 0x1f762a485588f67 0x4e413f82a904c6))) (q (q (w 0x1f8622384608fbf 0x130a3f1c1810819 0x123423e47e58732 0x1fa622384308fcf) (w 0x1fae15587a50241 0x1fb62ed85dd0b31 0x157c3f7c59f0b39 0x15f23f9c3d70fe3)) (q (w 0x167c2bf457d8b86 0xf5a3fac53f0aff 0x17742ad47f78f76 0x17942c447f98bb6) (w 0x153a3fec5970ff7 0x17742a547ff89de 0x163a401c51b1003 0x1a4400d47ff8ffe))))) (q (q (q (q (w 0x1fec2ec46918e2e 0x1bec343801a900b 0x1a5438d801a8d0f 0x1b84341801a8d2b) (w 0xe5e1c983968d07 0x14f2403c7f10555 0x15740e3853d89da 0x202e0fa82649013)) (q (w 0x20361fc83fb09ad 0x1b1a28cc7c30a31 0x203e3a387c38942 0x19fe362867f0035) (w 0x8da2a0c4f10a81 0x17742ed46c58302 0x148627785209023 0x95424683990981))) (q (q (w 0x1c0412087689027 0x175c29348158d96 0xb222a3c16f0a8e 0x58413648178aca) (w 0xfec26c481982be 0x20640b8881b87f2 0x1e0c35681709033 0x196c25086768d5b)) (q (w 0x5bc275852e903b 0x14be24684c089d7 0x207e1fa83fb08f5 0x2086137805504d9) (w 0x1c32411c7b70b2d 0x1da2412c6c10942 0x20a636588278942 0x13be277859d07ae)))) (q (q (q (w 0x10ca415c48d08f5 0x17942bc482d87c6 0x162a417c5970af3 0x105c3cd48318bba) (w 0x123425e48338f1a 0x20de2be851e906b 0x11342324839865a 0x5740b082309077)) (q (w 0x604207483d82e2 0x21060c081d0907f 0x210e376827d0c95 0x211616082c70821) (w 0x932423c7b10241 0x1a3400d424d8a8e 0x3a43a545478e26 0xfec23c468d8c8a))) (q (q (w 0x1f2c090484987ea 0x5740c4484b838e 0x118c17e84208313 0xfec25f484d88ca) (w 0x7fc119484f87ee 0xbfc23340bd817a 0x13b42e041ff85f6 0x1dac1db874a89db)) (q (w 0x17942d645c18c8a 0x21460ec82ac8bcb 0x214e26687f90551 0xaa242ac3f908a1) (w 0x175426f48578ab2 0x5bc003852510b3 0x17262ee85c890b7 0xaaa42ec1d308c9)))))) (q (q (q (q (q (w 0x9fc42fc1c50f52 0x137c003486183b2 0x16b421644df89c2 0x16b640885be89c3) (w 0x14ea270c4f309c1 0x152e2a585bf8bba 0x218e11f82410c59 0x219637a819d0d79)) (q (w 0x133a278c4f10aa1 0xfd41f345518876 0x90415643e782c6 0x21a62e185b090cf) (w 0x16ba435c19d0859 0x10ec26e486d8bba 0x21c620c846090df 0x16ba3e3c7c70389))) (q (q (w 0xdb426e45af8b7e 0x15942ea85828b7f 0x15942ea85768b07 0x1822184c2c90612) (w 0x76c2bbc6bb03b2 0x79c2bb46bb837a 0x21ce21e84ce8aef 0xb6a43ac43d08b5)) (q (w 0x1084230487786d2 0x217621d885c8843 0x12f243cc4990979 0x12f243dc4130902) (w 0x185400d487d883e 0x176426746158c3a 0x21642b244f389e6 0x216a2b2c2c9000e)))) (q (q (q (w 0xaca0fcc1f703f2 0xfec43c425984b2 0x80411b461d897a 0x216e1b584d690b3) (w 0xf521f2c3f507c9 0xb541e74807900e 0xd0c1ec43cd879a 0x17162cf85c4879f)) (q (w 0x1efa43cc36d08f1 0x9241b0831b0376 0x42c26684cf048a 0x14442ec82a90212) (w 0x1eec1ea45118ab2 0x2206100847e90ff 0x1592441c5dd0a35 0x1442442c303060e))) (q (q (w 0x1446095828f01d2 0x1142443c28f0551 0x13cc2c44451864a 0x20bc1e944f3874a) (w 0x10a22c4c3370656 0x105c2334889887a 0x22360a482b29117 0x162a447c27f0db5)) (q (w 0xea43d6858b9106 0x3a41d4488381ea 0x11442304891860a 0x16c42e1858c9127) (w 0x47c3dd83d88b63 0x4723ddc0670672 0xb0c185489581ce 0x22661d983a8912f))))) (q (q (q (q (w 0xe9c44dc7fd07a9 0x16762e2859c913b 0x9c22e2c20108f5 0xcdc22b489f84ee) (w 0x19ec35c81709143 0x1ae619a83d88cf7 0x2232451c59907a9 0x15bc16448a58526)) (q (w 0x229e14c888c8adf 0xf5a3fcc7f9099d 0x22ae2cb88a98662 0x22b62d08561110d) (w 0x22be22b859d07a5 0x176e2ee85db099d 0xf52458c33708b5 0xdc0c448b38706))) (q (q (w 0xf5a45ac2310466 0x27411948b78ffa 0x15a62b482c8813b 0x22e622b85ad0991) (w 0x102a45dc4b1095a 0x105c25e48bd8846 0x230624684d6917f 0x9a225dc4bb0465)) (q (w 0x94c11a48c381ea 0x231e07a83a8918b 0x11e22b6c56d0591 0xd1423248c98936) (w 0xcac41783d69197 0xce409b882f80ce 0x160e2c182c8919b 0xdca2c7c59f0b1d)))) (q (q (q (w 0x22b41ea43738152 0x10c402b830a915b 0x19c08f430b8866 0x234611f82ac919f) (w 0x19c41cc839023d 0x1f3605787cc91a7 0xf9a46ac2510981 0x25c05643e7858e)) (q (w 0xf960b183e4812f 0x61a105c1610415 0xfec24b418782ba 0x12661fd8498892f) (w 0x8221f4c16307d1 0xb141aa420982c2 0x6ae0af81aa86ab 0x6b20d7c15f035d))) (q (q (w 0xb0417341ad82be 0x12561fd849485cf 0x126a103c161040d 0xfe4227449b87f6) (w 0x107e1fb841e889f 0x114a211c3f70845 0xa842bb445387f2 0x1f660ae87d88aef)) (q (w 0x682170c2b905c1 0xfbc20a41a182ae 0x122e1f9848a882b 0x110a244c3f30911) (w 0xaf41a7444387e2 0x67e0ab819e869f 0x5ea0bec15502f9 0x56c1f0417b82aa))))))) (q (q (q (q (q (q (w 0x56e0ad83de87c3 0x5c20fec15903f9 0xaec44243df82be 0x139e2738006910b) (w 0x1a274c4e9000d 0x139400344e389c6 0xb627a802c800f 0x5ba049c5050125)) (q (w 0x149c0b744e58a4a 0x1416294816e89eb 0x5ba292c52b02dd 0x159c164416f8a5a) (w 0xb262b582c88a4f 0x1432289c5dd0a25 0x174c049450d8ba6 0x13fe2e184fe8127))) (q (q (w 0x1452016c5c30059 0x158c28145158b3e 0x145e2b185168a07 0x15c2294c5d50b45) (w 0x175429a452b8baa 0x14d62eb85a48a5b 0x13d2271c5d709c5 0x175c29344f58bae)) (q (w 0x13de2e884f68a4f 0x1412003c5d1000d 0x17442b445058ba2 0x14962dd85248ac7) (w 0x13ea164c5bb0591 0x165427344fb8b2a 0x159e2ca856c89cf 0x142227ec55709f9)))) (q (q (q (w 0x155c29945098aae 0x14de2ab85368a67 0x15522a1c5570a85 0x155c27445558aae) (w 0x5760ae801a89d3 0x6a0b1c1630035 0x58400d415f82be 0x155e34b801a82c3)) (q (w 0x6a2b4c6590035 0x1a9400d456b8d36 0x15c6351801a8adb 0x6a2cac6350035) (w 0x1a7c00d459f8d52 0x6e2f6801a8b47 0x5c2006c00d02e1 0x5c0b840138026))) (q (q (w 0x5c63448170802f 0x56a1f0c2bf07c1 0xfb41f0415b857e 0x56e1f6815a87c3) (w 0xfa21f2c2c707c9 0xb1c0b143e987ea 0x155e38f855682c7 0x15a20b8c72102e1)) (q (w 0x1c942b545698cc6 0x15b6397856c8ad7 0x16522b8c72d0ae1 0x1ccc2cf45958c7e) (w 0x168e39485a28b3f 0x206200dc5f90035 0x4dc3dd45a5852a 0x170e418857a8b77))))) (q (q (q (q (w 0x5822e8c22d040d 0x11922e9c013001a 0x1540d645d5864a 0x17760d682748baf) (w 0x21e22f6c25f0859 0xd9c23f45f986ca 0x20dc08f463588f6 0x118232cc32f0c7f)) (q (w 0xa34275468990aa 0x123e24788be8d2f 0xaaa34dc3dd0851 0xf7423f469f8ff2) (w 0x1a961a5847c8d47 0x18fc19546a983ea 0x1a8a31fc0670676 0x224a351c1f50696))) (q (q (w 0x7d43e04725882e 0x10ec0e9869e8e5b 0x1a7e20b846108ce 0x13ce21e830509e5) (w 0x572397c7a50551 0x159c2dc47bb8066 0x39c46745b98886 0x7ce0f982b68f83)) (q (w 0x233a3fcc43d08ad 0xedc1d3485581ea 0x93c446487981d2 0x1a6e21d869a91af) (w 0xe922c1c583069d 0x9417048d9860a 0x23763f783d291b7 0x237e01284e90ae9)))) (q (q (q (w 0x23861e283c705b5 0xd441b948e389ba 0x23c27443738922 0xda442d48e58aea) (w 0x239e0a182a890b7 0x102a221c5b70885 0xf8c2dbc2e30832 0xbe417a846091d3)) (q (w 0x119417e846285eb 0xcac46d832885fb 0x23ae0e982ac91b7 0x11e2476c3e30861) (w 0xdae1b588ef86a2 0x5ba477c49111dd 0x164c1e148f18492 0x7c415b43c38ac6))) (q (q (w 0x164e27585aa8ac7 0xf522d5c7ed07a9 0x23d615488f38fe2 0x103247bc3010655) (w 0x9c247cc41105f2 0xc7c18548fb852a 0x47247ec3e311da 0xbfc3f048ff8fee)) (q (w 0x11c426c42fb85f6 0x1f86080827088e3 0x11c418541a98352 0xede1db85108617) (w 0x37406f80950159 0x2b627585ce812b 0x12fa06fc2390551 0xaa426682390902)))))) (q (q (q (q (q (w 0x16842cc85611022 0x105c34f833107ae 0x144612882b088e3 0x61a2e7c1f108c9) (w 0x1a7e206840b0072 0xb6a480c3830981 0xb6a481c3950722 0xada1cdc39d0736)) (q (w 0xc8c358490584aa 0x95426146b186d2 0x1fc0658120920f 0x242613f82a88197) (w 0x822485c27f0555 0x27e1368271013e 0xe02486c4130815 0x130411a8367080e))) (q (q (w 0x243e12980c30986 0x13b4264887b08ad 0x21ee2cc88110b36 0x9fc403491187ae) (w 0x244e3fe83a8900f 0x22ba25dc4bb08f5 0x11e2457c337087a 0x9fc238491586ea)) (q (w 0x2466100826e922f 0xf2a3fcc3370ff1 0x123446084d9052e 0x246e10088b49183) (w 0x1a7a48ec4170311 0x116a48fc4c304a6 0x120c26649218b3a 0x248e16883ca8907)))) (q (q (q (w 0x24960f081e509d5 0x1222493c0e1023d 0x21da2e6c5670b9a 0x2b42444877863e) (w 0x86c1ae85cc815b 0x216210dc4cf0992 0x216c16d44898312 0x168217dc44705f6)) (q (w 0x162c09147af8f5e 0x247e20b891e90b7 0xf6220dc41b0979 0xd52494c4570b3a) (w 0xbfc45e436386c6 0x167422e48bd8816 0x24b63eb826e9257 0x8c23ffc7ff04cd))) (q (q (w 0x1fec1d4492f83ea 0x24ce05a88829263 0xf3a49ac1d30561 0xe9a1e7c3431242) (w 0xecc403492181d6 0x22b61e088ac900f 0xf5a49bc24b0db1 0x1fcc48549398b42)) (q (w 0xf8c21c493b8766 0x24fe0f581ce927b 0x28e26f85070145 0x141e1c6824b11e9) (w 0x13323dfc3850f7d 0x85e14482a9042e 0x13960ea81d709c9 0x250607780f309cd))))) (q (q (q (q (w 0x250e13c82430551 0x5ba41dc3451075 0x19fa4a2c1d503ae 0x251e36780170026) (w 0x251a4a4c24909d5 0xf744864947801a 0x252e03a81ce921b 0xf4a4a6c1ef0399)) (q (w 0xad2489c0f51226 0xeb41ea494f824a 0x10cc190889692a3 0x1b3c4a349538872) (w 0x816102826e928f 0x47a4aac3250841 0xe64311495781d2 0x18c240ac23f102a))) (q (q (w 0x9dc133413d827a 0x256e0b981c692b3 0x1f1e43a819d0f8d 0x58218ec31d0691) (w 0x81c23f41618136 0x257e0c0823492bb 0x7460af815d03a1 0x98a40ac8150d95)) (q (w 0x16741ed454b8a96 0xc941e543db90ea 0x17ca4b0c4db09b2 0x213c3bf496383ba) (w 0x23460ed88d092cb 0x1623d4c7a90385 0x7224b3c00709f2 0xd4208454b8a96)))) (q (q (q (w 0x76448549698066 0x24be0b9892e92d7 0x150427881c304c6 0x25be0bc876092db) (w 0x1d4a4b8c4170819 0x101c0c44973886a 0x25de24685c492eb 0xc7c21b826b040d)) (q (w 0x9ae22584d709b2 0x28413582c51205 0x10de246847b08f2 0x10dc1fc88c1040d) (w 0x11e4050826b06d6 0x174a135c48d08f6 0x9ac1b5c4bd07ee 0x11ec23c82c50142))) (q (q (w 0xc8421c426b891a 0x1cc2f543218866 0x1942fd443780d2 0x1b024bcc4370cca) (w 0x25f6383897b894e 0x25fe36384a70e7d 0x260636584a70ec1 0x260e36a84a70f0d)) (q (w 0x17d2494c3371251 0x2616380865f026e 0x261e33280e70c81 0x39c32749898dc6) (w 0x19ba4c5c6f10ce6 0xdaa4c6c65b094e 0x11e416280a1122a 0x129c36d436b88f6)))))))) (q (q (q (q (q (q (q (w 0xcdc19549158f1a 0xc842298432931f 0x4c006856c88a7 0x3434149918ef6) (w 0x72a4c9c6eb0026 0x4c006815f02ba 0x1443dd499582e2 0x264a028c1cd0396)) (q (w 0x5c4ca47bb802e 0x340098568932b 0x265e33680170cda 0x1a1a4ccc0c3046d) (w 0x1c140068013002e 0x11ec31a849a9337 0x12542df84968937 0xce41a18742892b))) (q (q (w 0xecc1da8654892f 0x194c1c686108b7f 0x1d641c686208c6b 0x1b9c1da8638933b) (w 0x26862bc832a933f 0xcaa194c3050651 0x5fc11b49a3860a 0x190c1e0875a82ff)) (q (w 0x123426c49a58b7e 0x15464088550934f 0x1702352c4810d49 0x10f433845c1934a) (w 0xc401b81ce934b 0xc8c1e5403182c2 0xfa0b0c36d11c2 0xd2201fc2f3003a)))) (q (q (q (w 0xcdc1eb42d585aa 0x253e0e9894e85e7 0x58626c816109b9 0xea24d4c41708c5) (w 0x105c33749ab860a 0x7140248266935b 0x26be0ce87b70a92 0x1ed2215c19d0855)) (q (w 0x11fa4d8c2ff05ee 0x944118435386a6 0x11d4050820a9367 0x73c02981ca8417) (w 0x207425389ac80a7 0x51443049ad8cb6 0x4c00b85a290c3 0xaca4dac773001a))) (q (q (w 0x19a24dbc2550526 0x4d609a85eb028a 0x5161d6886f08b5 0xfa2437c33707b1) (w 0xfe422843e9858e 0x26e6127894688a3 0x21da09ac1351309 0x63c01f48778586)) (q (w 0x63e0a489b6807f 0x5fa4c2c0170ba5 0xe4c1b9417f818e 0xe4e150881486e7) (w 0x160a40ac8491191 0xfcc2e64583857a 0xe461c8890e8b9b 0x10c42198057112d))))) (q (q (q (q (w 0x23260b88984912f 0x141a1b9c3c506e5 0xb1418545078286 0x1eee37587ba8617) (w 0xf52487c4470da9 0xce430749858fde 0xce432049b78e92 0x14c0d749bb8bd2)) (q (w 0xfe444b41af8396 0xfd44dfc2d7137b 0xfdc1fc84629383 0x270e0c0884c88c7) (w 0x23e620688f90845 0x10c402bc0570355 0x15c47641ab8866 0x164c20a4057905a))) (q (q (w 0x17fc19d87388b27 0x4c00b81d08677 0x167a416c171001a 0x1dfc0068013002e) (w 0x26604c81028b3f 0x8ca2ebc5d704dd 0x80424d49c58186 0x16c62d8842e938f)) (q (w 0x58a4e4c3051341 0xfd40068013002e 0x273600b815c9397 0x13a22a9c5250aa5) (w 0x16b443a49cf8166 0x232413a45ad90e6 0x274e100826c93a3 0x12624eac8c90465)))) (q (q (q (w 0x60411844998402 0x27662de887493af 0x1a961d386a50999 0x120a4edc49f0cdd) (w 0x130a241c3d50fda 0x95c26048b39166 0xa9e40482a693bb 0x189400980170c29)) (q (w 0x126a30ac625001a 0x342a348099396 0x277e39e80170026 0x1b4636b84a30da1) (w 0x1f3c4f0c0e70c85 0x16bc0e349e3823e 0x8c44a345af8852 0x279e20b869e93cb))) (q (q (w 0x232441584a51321 0x12a44b280171396 0x5c006815d13ca 0x12a44b280131192) (w 0x123425f49e582e2 0x1ce4182874a897f 0x278607a89e093d3 0x220a4f5c4a5128d)) (q (w 0x129c2b549ed860a 0x27be4f28251128e 0x27c612884a7128d 0x27bc006876f13ca) (w 0x4c253876e93df 0x2794128894713de 0x5c4f8876e93df 0x6f44f389e513de)))))) (q (q (q (q (q (w 0x27964f289cb04a2 0x27be0f684631329 0x27964f289f18cf6 0x1e22341c0530d05) (w 0x1b4636884a5094e 0x165434a83b50d21 0x27ce0098017001a 0x27d63b384a50d95)) (q (w 0x4c00b800d0d29 0x3ac07a86308d2b 0x1b4c4d186c693ef 0x4bc09985fe93f3) (w 0x7143e587ce93f7 0x6e009801a8f97 0x71234ac75f0d29 0x342b548239046))) (q (q (w 0x27f63b78013002e 0x26424ffc49d0ecd 0x1fd41954991802e 0x1943e54a01838a) (w 0x281624e86509407 0x281e0ce81371405 0x1ef617980730f79 0x212a504c1db0555)) (q (w 0x1944234a0b80e6 0x12044804a0d83b2 0x12f2480c4cd07aa 0x1c2a507c3fb07ee) (w 0xad20f3c6bb03ce 0x111c2e741eb83d6 0x1ffe3ff83a88d77 0x284607a8065023d)))) (q (q (q (w 0x239a501c19d1405 0xa2434b48e78ac2 0xef41dc856e8d2f 0x28561ae85cc9427) (w 0x5f235cc3890d71 0x8e0e181c50046 0xd0422b82f107b1 0x115e1c285668683)) (q (w 0xef41dc83370611 0x21cc43a83410766 0x157c40884ed0fde 0x10f4155855b0aba) (w 0xd0649285748613 0xf5a18bc3170889 0x151427544458766 0x178425a89848a8b))) (q (q (w 0x16e22bac4cd10a6 0x20443f784cb0d72 0x23d2265c55b0abe 0x12be2ba84af095a) (w 0xaaa221c5050885 0x732282c4cf10ba 0x160a0e6c19703a6 0xbbc2e6457585de)) (q (w 0xf540fb830f06ae 0x22641d384cd07ae 0x20c4408859704ca 0xecc28d87a31002) (w 0x204441886a483ef 0x99c4018122861f 0xd0e1a184448247 0xb6a222c0b909bd))))) (q (q (q (q (w 0xd141a3839b091e 0xbbc2b243459116 0xd8404380210737 0xf5c2668315008a) (w 0x42408f811d07aa 0x14843f785d90216 0x9942a785490a2a 0x8614280e70782)) (q (w 0x233c1b0c58b1121 0x200e3d1811e8d4b 0x26a242ec3b51241 0x123426d4899888e) (w 0xaa410f826489b7 0x22a6454846491eb 0xb6a50bc07310bd 0x286623281ff064a))) (q (q (w 0xf8c02b845f0d3d 0x286e110812080af 0x722222c0b70889 0x48c2a682290a7a) (w 0x5d40fc412384ce 0x5de0cc819b02ee 0xb6a0fcc3b30999 0xf8c135454d889a)) (q (w 0x287e4c285b2943b 0x81a510c1d3038d 0x111c2324a238142 0x28661b48a18944b) (w 0x289e0ec8065054d 0x28a61d980f5061d 0x231a515c0f51016 0xc242164a2d860a)))) (q (q (q (w 0x17940ce843d135e 0x9fc0ed82ab0ab2 0x4843e681c88613 0x15640fa87a30f6e) (w 0x4e413f82a90fbe 0x1edc4ad82348f9b 0x1f7e3f58559015e 0x98a454c43b1151)) (q (w 0x84c2dc895b833a 0xc4c1ae85cd02da 0x152440884cf099a 0x201c2ac855b05de) (w 0xecc13f82ab1276 0x1fbc45484ce8427 0xbbe2ad855f1022 0x133419a83331429))) (q (q (w 0xc4e1eb83d5042e 0xc2454c0af0f59 0x6044af823100a6 0x26be4e181ca8063) (w 0x21c2478c8f10559 0xd1c23349c3868e 0x254426e4a158832 0x10ac156843b096a)) (q (w 0x1edc43687ef0ab2 0xf84011853b0a7e 0x13ac27a85a70a62 0x238a011c469033a) (w 0x21b421748e39386 0x23de47b843492a3 0x21aa4e1c0730f9d 0x2bc11a486b860a))))))) (q (q (q (q (q (q (w 0x259a517c12102e6 0x2cc18d80470376 0x42c13384cf0162 0x145c2788811112a) (w 0xa142d085990a46 0x904154404781ce 0x36a0ddc70f0db6 0x764433431b805e)) (q (w 0x65c0b981c08a2f 0x3840578271046a 0xaac08f812104ee 0x7062b085410a46) (w 0x8da387c1a30fc1 0x5c006801302ba 0x9ba3f0c8c902e2 0x143c07e429f853e))) (q (q (w 0x139c4a240fd800e 0x121402280a289cf 0x214c0858109090e 0x221c2ad8513051e) (w 0x146c4088900808b 0xab2051c7a30b2e 0xa420f1c23d03c6 0x1943f5423d8aa6)) (q (w 0xc861f18320890b 0xbcc1c188330985 0x764242448787aa 0x17ec19b8608890b) (w 0xc0449e4497892e 0xcfe19f85648aa7 0x219e089810f04dd 0xf641d983390e6d)))) (q (q (q (w 0x24dc30b489587aa 0x1a3c07e486390c6 0x23ae11c88ea81fb 0x822480c0730241) (w 0xa5c07f810f09b6 0x46c225805e926f 0x82400880a7035a 0x2322008c4db09ba)) (q (w 0x272c415405f941e 0x5c00981028237 0xb6c22684dc8207 0x130c249841d11c2) (w 0x88c0e342098982 0x142a249c8510897 0x214205dc0bb09c6 0x7642b081c10472))) (q (q (w 0x1e6422387928a17 0x18242238606927b 0x28c6424877a92cf 0x3cc1c28389067d) (w 0x1fbc08f83d507ae 0x157c05c80b70f46 0x19428b8a0d0ab2 0x46008826e80cb)) (q (w 0x264219fc5d704d9 0xf7c21945d78ef6 0x208c1eb49919396 0x22c60ed88b09047) (w 0x34009815d0461 0x1f7e3ef82aa941b 0xb64406c3cb1019 0x16741794a3385ae))))) (q (q (q (q (w 0x24ac179459d9162 0xecc2fe492b866e 0xa3c0514a358c1e 0x25e1b88096946f) (w 0x19ec24b81e71045 0x1edc11481c69047 0xce43f94a398ab2 0x193c07487548fe7)) (q (w 0x1fc63f887c89477 0xf7c13a4a3d85e6 0x384520c8c9147f 0x23241364a43823e) (w 0x283c1ef89d1021a 0x286c0e3410d8732 0x15842a0852310a2 0x4340a84a1b83b2))) (q (q (w 0x29161738380821b 0x283c08188c9053d 0x43608681470732 0x17ec1d9824100c9) (w 0x1d1c388868b0e76 0x1d2433286c70dfa 0x148c49340658e6e 0xf5c0cb85a104e2)) (q (w 0x1832411c4971046 0x291e19c89278942 0xf5c2d08a1b124d 0x65c2a94a47948e) (w 0x15e40e2832b13f2 0x16842cb86d70a82 0x7641eb87d3093a 0x17c436486d90672)))) (q (q (q (w 0x154e4bc881d148e 0x1d64524c4a10d91 0x1b6a526c3b31497 0x2934527c7a10942) (w 0x20a403288250aa6 0xccc2b24065824a 0xf5c07180e50172 0x1e8c3f7811f0242)) (q (w 0x15642af83850712 0x1bc05b804481c7 0x15643d1811f023a 0x190412080e9110e) (w 0x1bf43a387110d16 0x1cdc3a486650d8e 0x22b40718886808b 0x1a3c38a86430482))) (q (q (w 0xc4a071c7590e9a 0x1e8c40885590b2e 0xa3c4ab84a50a36 0x128403987310ca6) (w 0x12ba071c07301c6 0x18dc36c80e5851e 0xccc3df40e381c6 0xf540ea81d7050e)) (q (w 0xab40dd86b907ae 0x255c3d185590b2e 0x1d6c36d86550482 0x1cd43c086ab0f42) (w 0x18c2071c07301c6 0x6ee33c867701ca 0x1704022882501c6 0x1940a38829008b)))))) (q (q (q (q (q (w 0x19ec09280c9021a 0x38e24688be80cb 0x129c252873f0e8a 0x1d0c0a28822821b) (w 0x286c2e3810d092e 0x1b1c37e85fb03b2 0x19ec4bc81250cca 0x286c49c410d852e)) (q (w 0x38c30541458672 0xe2625384a50c0a 0x63411e4553828a 0x7140e382150366) (w 0x15842a088510556 0xce40ec83d70b42 0x1596366867d0be2 0x154e33d85531045))) (q (q (w 0x8ec11ec1b30479 0x21440f182ab038a 0xf5c2d085610a82 0x19ac2f5833903b2) (w 0x9742b285530cae 0x266c33d8979098e 0xb24252877883c7 0xd6c175838f0b0e)) (q (w 0xcb41ec82bb0622 0x286c2c085a10656 0x44138438f8672 0xf7c1364011852e) (w 0x78c1d68011126e 0x5440828297021a 0x1940928399141e 0x97452385648023)))) (q (q (q (w 0x19ec4128105098e 0x17ac3f98516821b 0x43432f865b0cee 0x43633d880f12f2) (w 0x24f20f1c74d0785 0xbac0f183050942 0x22c415d831106b6 0x171c195832d07b2)) (q (w 0xce450d85810b42 0x1374493843b098e 0x22c448742eb875a 0x10ec2c085c713f2) (w 0x924122823c86b7 0x150442882ab038a 0xce40ec835b0ac2 0x19f42f886c90db2))) (q (q (w 0x137426382eb0d9a 0x43440e8825075a 0x25e40828297101e 0x19ec12e812502a2) (w 0x1d9a008c0650022 0x129c252876101c6 0x1d8c1ef843481c7 0x116c18089e90876)) (q (w 0x38c3b2833b0656 0x1d7c50d85810b8e 0x17fc0ec873900d2 0x1c0433d81250732) (w 0x19400886690d96 0x4363e2855881c7 0xa5c07187690a2e 0x1a40ec81510cd2))))) (q (q (q (q (w 0x1c0439c86cb0bfe 0x19433d81250022 0x47c1da83608023 0x28ec3aa878f00e6) (w 0x9d2071c64f0ce6 0x17c081c3df0206 0x8f60a383991466 0xbae0ed844b0f91)) (q (w 0x15ba086c10d0559 0x194a1b0c3bf0776 0x12842cf43bb8942 0x25ca1e1c947077f) (w 0xc041d1843b084e 0x47c4c788b105e6 0x1e8c2bc84ed0fde 0x15642ae855f032e))) (q (q (w 0x1cc0ed82ab10be 0x47c120872e884f 0x112e36a8a3b0f32 0xf0a2a9c4a1128d) (w 0x460328011047a 0xe44054831b0311 0x94c06182350732 0x544260849900cb)) (q (w 0x4412989c50732 0x101c104841e8153 0xd541c082c10fb2 0x80411a8065052e) (w 0xe6406187e502a2 0x213c05e80a9138a 0xe02032c01104a6 0xe44054c40706aa)))) (q (q (q (w 0x25c06d80410312 0x1f9410084c1046a 0x51c4e283990186 0x4412980bd00ca) (w 0x9dc25a810c80cb 0x142c2d08895095e 0x19943a481d90766 0x25e43a385fb0e6e)) (q (w 0x142c1d989388413 0x183433b87590672 0x12d41ea423d8f42 0x70611c81c10b42) (w 0x1fbc1eb84af136d 0x43415682770abe 0x7220e0c9790382 0x216429c819702e6))) (q (q (w 0x182a18dc20113a6 0x9dc151831b093a 0x7040ec860f095e 0x70633d89790186) (w 0x47c04483a301f9 0xa442f87a3009a 0xab442382770ab2 0xf6415c84b5021a)) (q (w 0x16042d0832d0656 0x28d419c81d90a16 0x19ec4bc825d0382 0x25e4104823d132e) (w 0x13608286950cf6 0x80418d82391389 0x30c3f040898186 0x13414b881b01fb))))))))) (q (q (q (q (q (q (q (q (w 0x5440328011024a 0x43638287e0809b 0x13600880c3009a 0x1d220e0c52312ad) (w 0x1ce43a3864101ca 0x11ac18940e58b82 0x15642cb8879099a 0x146c3d188311022)) (q (w 0x1d64329828f12ae 0x170439887690f42 0x156407088028413 0x9dc11c82a9053e) (w 0x8f61008089138a 0xa3e257828f1409 0xa3c14fc49d0f3d 0x1cc104823d13fe))) (q (q (w 0x6ec33442098b82 0x3962e080e50412 0x30c0ddca330fc1 0x19433d812501ca) (w 0x43402681470022 0x22ca008c0110186 0x13ac3768361082e 0x211c0ba81790472)) (q (w 0x1ba436f86811096 0xa2c0c6824c809b 0xaac15681c7050e 0x121a032c53f0abe) (w 0x3963d185970146 0x10d451282fd0639 0x1564249410d888e 0x147c3d181758a7a)))) (q (q (q (w 0x1cdc2fd87d103b2 0x109a0c6c9790d8e 0x8263ad875504fe 0x12141128229144d) (w 0x8f6364875b04fe 0x147c3d181750db5 0x76411e89c31276 0x232408d41758672)) (q (w 0x12a40a2838f0237 0xd6c47b423d941e 0x148c36981970afa 0x270c50187cb0a3e) (w 0xce40ba823d0d92 0x7da11ec0c903b2 0x1f5430341f784fe 0x183c1c48a1d03ce))) (q (q (w 0x1294302860b03ee 0x270c28f853d094e 0x17c42fe85f701ea 0x12a44bc818d047a) (w 0xe44ba418d8732 0x130411a820b0702 0x30c12989c50fca 0xe633d8399031a)) (q (w 0x17ec28b87a50fa1 0x25e436387470e6e 0x78e1c281e2831b 0xcac35c87b90622) (w 0x51450d85810b42 0xce43ac86c90e2a 0xfc27b84f8828b 0x71c1eb831900b6))))) (q (q (q (q (w 0x14f42cb807f00fa 0x1e8c0cd819909fe 0x270c3e585bb0a3e 0x5d4263814501ea) (w 0x17c201fc1d90672 0x63401f8145924e 0x8e411a403f92f2 0x71c428817582e6)) (q (w 0x147c3d1853d0ab2 0x17ec3e881d9031b 0x1ee20f3c9790e6e 0xef43f784cb095a) (w 0x157c0cc819d0772 0x25ac4308455095e 0xce43ad820904fe 0x78a0ccc7150e9a))) (q (q (w 0x1ae41eb87b90632 0x13fc2cb81e380fa 0x1c5419c851f0f46 0x14043f781e28413) (w 0x7120f1c7150672 0x157c29f82ab04be 0x131c104811f03c6 0x6660ec87590332)) (q (w 0x7640cc818d1385 0x71c0ba82ac831b 0x200413f8a2a82eb 0x10ec435896683c7) (w 0x23b418286068413 0x1194198831d0656 0x78c307820905fa 0x5d40e981db0aee)))) (q (q (q (w 0x127424f860b0c0a 0x21b429e857d0ab2 0x270c28d851f0f46 0x79c0c685fd0c1a) (w 0x1eec01c803f0186 0x19ec4bc81250192 0x5460a881050022 0x1d8450e84a50ecd)) (q (w 0x1dac3b186cb02f2 0x79c06188c483cf 0x30c0ba41e782e6 0x79c3b484a10d96) (w 0x14f42ac81c712d6 0x76428f87a31406 0x1ce43a585ff1386 0x4944bc81510dce))) (q (q (w 0x1320a8c0110cf6 0xaac0d982150442 0x1360e281c7055a 0x222c0f3c4a70dd9) (w 0x147c29e804d03a6 0x165c1eb83310ab2 0x1bda026c9570f46 0x94c0e98a37144a)) (q (w 0x12a402686bf00ca 0x148437486810192 0x1e8c2cb83d70662 0x8544a4404d92ae) (w 0x71415682ab0366 0x15bc37b8a2503a6 0x13437a8385076e 0xcc419983350de2)))))) (q (q (q (q (q (w 0xf5c1ea82f30dde 0x14f42ac85971122 0x146c28f87a31062 0x18e4039899f12ae) (w 0x1b7c37486e30dca 0x6fc133404d8d02 0x1962af854f0556 0xd7c04383150735)) (q (w 0x42c3d683d707aa 0x145429087ef0212 0x190413e83b500ca 0x1a2c39d8737130e) (w 0x1bc039806b0e22 0xc54236857480cb 0xf5c1ea83570122 0xed442e810b04ca))) (q (q (w 0x1cdc4c3864104fa 0x10406d406b8e76 0x271411a8097123a 0x1d4425386c90186) (w 0x8e43f284c1082e 0x9f421382a90eaa 0xe6403585590c86 0x200441887a30b2e)) (q (w 0x1944f1851b0a26 0x22fc3e480e280df 0x14bc2468a1d0472 0x192c32881f70caa) (w 0x18f431b84a7094a 0x21e25487a30ab2 0x11b410f86cd03f9 0x2440ea81d70422)))) (q (q (q (w 0xaac15482650212 0x21c13e83b510ba 0x146c41888010a26 0xb9a043c7a30ab2) (w 0xe040218041080e 0x130404b820b01b6 0x94c4e282350fca 0x1bc07a80870186)) (q (w 0x2004289839900d6 0x1e8c2cb851b1062 0x10633d806513c6 0x42c0cd833300b1) (w 0x13ec1b0826107ae 0x27144a284eb03ea 0x7540eb8239048a 0x128415582a90d92))) (q (q (w 0x190c35c827d01ce 0x1cdc3a6868f0e2a 0x146c40085130eb2 0x278c3d185970ab2) (w 0x144c035405980ca 0x165c28d88311002 0x1ae03289e30f46 0x1b4a037c3bb0c6d)) (q (w 0x74c10f8331144a 0x9941eb88910896 0xed421382ab0552 0x2004022806f04fa) (w 0x165c2ac851b1062 0x1164f180f50f46 0x21e1ea830308ad 0x159a04bc6b9118e))))) (q (q (q (q (w 0x1ae404b83b1075e 0x91413c82a8812f 0x18cc3298097128a 0x271206dc63d0c8e) (w 0xaa4132823903ea 0x5d406d827d0213 0x3d403580450186 0x15642cb804100b2)) (q (w 0x1e8c40088310a7a 0x1944f1851b0a3e 0x19ec09280c9009a 0x5440a380790022) (w 0x87c4e286ca8083 0x9940fa82a90472 0x146c3d188010ab2 0x191434689c304fa))) (q (q (w 0x10437387390e96 0x19ec0928151028e 0x15640ba40118022 0x10628f87a30a7a) (w 0x464cd8011132d 0x1f7a032c6cd0499 0x111c4c8406b8272 0x147c29e82ea8217)) (q (w 0x23c20a8c7a30ab2 0x2324081419b928a 0x6fe4c2853e8207 0x6a035c07300d5) (w 0x15aa00dc00d002e 0x5c4e5801313ce 0x232450641f7801a 0x88c1128a0a8413)))) (q (q (q (w 0xab451c88468423 0x84603981390422 0xd1210fc67b128e 0x1d5c110c91f058e) (w 0x283c25384a50ea2 0x1b243aa85fd0447 0x1c8c273423d8732 0x236422142458eda)) (q (w 0xcd42b7821b06ae 0x165c1ea83d70666 0x146c3d188311022 0x3cc222424d8766) (w 0x9861268121023e 0x1a84395869709ca 0x76c03981390eea 0xa1e14481d703aa))) (q (q (w 0x10ec3b687230435 0xccc19a84651116 0x165c1ea83d70662 0xa2e28d87a31022) (w 0xcc444586990489 0x72429f87ef07ae 0x3840798271032e 0x47c11480b70172)) (q (w 0x1294143828b0242 0xecc0e98139094e 0x251c144827700e6 0x3942ac80de816f) (w 0x65c4e840b98f46 0xaa42ac87b70392 0x47c112822901c2 0x4e425380b90242))))))) (q (q (q (q (q (q (w 0x251c2638073141e 0x2de1cc83b3016e 0x1e6a05cca0f03ed 0x289441940df9032) (w 0xc14233888b0f0a 0x20c41eb83a90662 0x3963d185970a36 0x129c06f83990171)) (q (w 0x26a43c440b9928e 0x20cc29784d30f2e 0x13044a384a7094a 0x290a06fc3990fca) (w 0x8e415485590f46 0x2dc05c827701be 0xe645078139047a 0x7640ed81d300e6))) (q (q (w 0x2de33d89df043e 0x8041b880a90311 0x130406e80d9005e 0x8d411980bd0fca) (w 0xe6405b80c304a6 0x129413040a98022 0x4e4144869709ca 0x1cc353877d0e62)) (q (w 0x75c0ea81db0e8e 0x8941268120816f 0xaa411d84eb094a 0x4e41d980b705de) (w 0x1cc353877d0e62 0x75c0ea81d30e8e 0xb6a05bc1db0f32 0x238c3ce844d06e6)))) (q (q (q (w 0x1dfc3e984a5142a 0xf0a05cc6d90e66 0xd7426440bd8152 0xcd4232856f0876) (w 0xf5c1ea83310666 0x146c3d188110b2e 0x30c3bf87e081bf 0x2ea054c0a9017a)) (q (w 0x128c3c540bb804e 0x30c39e87e0817b 0x238a0c4c4a10d8e 0x21a10fca150a9a) (w 0x15fc3f7832f0d72 0x8ee2a980a8810f 0x71c07980ef0175 0x15643d187b7023e))) (q (q (w 0x12ba11ec2ab0fd6 0x1dec3f042458766 0x4e4044824d893a 0x19ec03980c304ee) (w 0x1d3c07e823a84c3 0x55c0aa81c881fb 0xa7c40d87e082ab 0x19ec06180730112)) (q (w 0x22609c8261048a 0xa1e06187830fc1 0x22414382970375 0x9840618139048a) (w 0x3f405481890476 0x76c11187548113 0x19ec01c821103a6 0xe6439b86e50272))))) (q (q (q (q (w 0x25d41c040a98d92 0x8d406e820b005e 0x94c3f289c50982 0xe6405480c301bb) (w 0x156447a40a98eb2 0x3f628d87a31002 0xe609c80390be5 0x1bb437982210de1)) (q (w 0x8843cf4189941e 0x62413f879b0f1a 0x74c0ed81d90072 0x19ec10884a7094a) (w 0x1afa0ddc399141e 0x1e1a0ddc1bb111e 0x394435878f143a 0x136c4d383ad0876))) (q (q (w 0x39628d886d098e 0x270c07281f70f2d 0x76401c818901ea 0x129c25281d303b6) (w 0x9dc09c867b0422 0x251c1cc81bb141e 0x4404480a913be 0x74c05c87988073)) (q (w 0x8440a8803f0f42 0x1144e1827d04fe 0x9dc01c86f50db2 0x277c03981390192) (w 0x19ec00880890152 0xfe0c485f28073 0xfc07a80fd1385 0x129c25281d303b2)))) (q (q (q (w 0xfe09c867b0422 0x994154820d00c9 0x146c3d188010ab2 0x3d44e181d503ae) (w 0x19f436186bf047a 0xe6401f406580e6 0xfe09c867b084e 0x219416d83210f25)) (q (w 0x28543d08373032e 0x183402280f50246 0x1e643e980b70f3a 0xfc37a877f0e66) (w 0x84425281d303b2 0x32401c842700ca 0x2a44ef80730272 0xe633d80110112))) (q (q (w 0x167c061839901b9 0x4604480110072 0x66a01cc4a10d7d 0x1b3433e86c3012e) (w 0x20c42ac85970942 0x9ec13c851b0f46 0x4e43e180391386 0x8344a2403f9492)) (q (w 0x165c13282a9012e 0x1e8c40088310ab2 0x8f407a89c30a36 0x1b3433e86c30d7e) (w 0xfc3e180730942 0x87a01fc1391492 0x32401f404586e6 0x42c3aa403f8cf6)))))) (q (q (q (q (q (w 0x8c3dc8753066e 0x15641568249096a 0x71429f87b70fde 0x874020811f04be) (w 0x9dc347874d0e9e 0x9fc3ad827904f6 0x1d5c24f813900e6 0x87c3aa4023893a)) (q (w 0xdcc01181d303b6 0x127c24e87510eae 0x664321875b0bfa 0x4e413b827d04fe) (w 0x1c5c3a780c30952 0x8da011c73700e6 0x8e415381731192 0x196039874f00d6))) (q (q (w 0x8e44e282030411 0x12743ab87170e9e 0x284c2dc854480d7 0x12bc0ce83bd0772) (w 0xaa42ad88110f9a 0x20ec16d40a98272 0x1ae4054875b06e6 0x1ac154855f0fde)) (q (w 0x75c2fe8059142a 0x1940e981d503b2 0x127c24e87510eae 0x1cc01184270eaa) (w 0x1d3434787150e2e 0x4e4372874f0e6e 0x264a011c0c30952 0x1bcc11c89c50406)))) (q (q (q (w 0x2ec0e34059893a 0x16415685590f6e 0x47c09080f301de 0x87409c80c90082) (w 0x1b7c34080230186 0x119202cc6e300e6 0xcbc21d85791156 0x7240d083050852)) (q (w 0x9c043853f0b66 0x25041f080f30052 0x169c08f81210a5a 0x1a5c06f84e5128a) (w 0x1cc09c83b30512 0x9e0eb81d503a6 0x1bdc1b986e1043d 0x127437686f3004e))) (q (q (w 0x76437885f3093e 0x13402c81d303b6 0x1a0436f86e90dc6 0xfc01181390dd6) (w 0x2512013c2770cf6 0x1e0439a8029812e 0x165c28d88310d56 0x16609c89c30f46)) (q (w 0x165c28d88310051 0xa609c89c30f46 0x1dd43bc80450ed9 0x1161f5871f0c02) (w 0x19615c82bb0cb1 0x11403281550051 0x76c06d849f00b2 0x15642cb849d03a6))))) (q (q (q (q (w 0x1e8c02088310a7a 0x270c0c6851b0a3e 0x9e413f89df00e6 0x9dc01380f504fa) (w 0x8c06184a90272 0x19ec0448011007e 0x20ec37082da804f 0x1bb43798a1506e6)) (q (w 0x7642f9849f093a 0x8f437886f703a6 0x1340398427048a 0x1bac34086df0dc6) (w 0x8c10e81390192 0x422014c67b007e 0x146c3d188010ab2 0xa407a89df1386))) (q (q (w 0x4e433d8023004e 0x460448011007e 0x8e131892f0391 0x22f2008c0110d29) (w 0x127c3b0402786ee 0x137201fc7690053 0x27a43b1404191fa 0x1c28780fa808b)) (q (w 0xc143264007811e 0xcdc45c404d8c82 0x26b42408673087a 0x19943f284c10826) (w 0x254429d40598732 0x1ae0b981c307ba 0x232a008c011132d 0x10f43a140878892)))) (q (q (q (w 0x9043a340898e82 0xbcc3cc408f8d8e 0x3400b8594812f 0x276c33b40a98026) (w 0x3400b8570816f 0x288c23d40b98026 0x125426c40bb88f2 0x9b423984d88193)) (q (w 0x10bc21481970876 0x32206dc3dd07d2 0x266a020c71b0082 0x127c38340118022) (w 0x4b431d40c98e1a 0x37e0ce88c281bb 0x231a072c3b51121 0x132207dc19d0b62))) (q (q (w 0x12942b640fd900a 0x3400980170213 0x42e25286cf128e 0x47a0a8c073132d) (w 0xf7a0aac12d01ce 0xa4c34f809f07ee 0xac40e98a00813f 0x48c3cb8277066e)) (q (w 0x1cc07a8305123e 0x19d43ab82550732 0x1bcc0ce84a10f3a 0x1b441f4867b0022) (w 0x42c3c887450dae 0x4b40e085908247 0x636039818981ca 0x27c32886750eae)))))))) (q (q (q (q (q (q (q (w 0x42c3a287910246 0x1b441f4867b0022 0x3a431f409f93ea 0xe7420f410b860a) (w 0x9544f2852f097e 0x199450885fa8247 0x193403981548333 0x55637787410ce2)) (q (w 0x190c039812d13c5 0x66e39b86e50cce 0x48c3e941bb8a46 0xf0a091c011013e) (w 0xefc4dc41c193ca 0x7060e0801083af 0x7cc34f80430845 0x12440eb8027012a))) (q (q (w 0xa6405d83fb091a 0x704091809f0022 0xfec0068186804f 0xacc12a80bb11f2) (w 0x48c04f8011004e 0x1fdc4ab40278382 0x1bc5258043876a 0x204c04ac979103a)) (q (w 0x4940a4814d092e 0x48c4e580268247 0x27c33d80110382 0x4b409b85e8804f) (w 0x706464833e8247 0x44104c2951036 0x7da013c0270423 0x9544278947094e)))) (q (q (q (w 0xfdc464849a83ef 0x87e3e989cb0d3e 0x4404f81f7004e 0x8864ab819a83ef) (w 0x1f543488a290a75 0x2324009899702a2 0x26d43568017001a 0x27c33d87bb13be)) (q (w 0x24140e9884f004e 0x4412a82b304ee 0x183c3e3860882a3 0xf0a111c5f30c0e) (w 0x1f3c33c415182a2 0x278c31c423b8dee 0x66c11d80590086 0xf5c2d0852302aa))) (q (q (w 0x25e424b82550b82 0x5240a68497012a 0x440fb8151024a 0x1a2202cc0270cf6) (w 0xb4c16b83f70692 0x5464648808812b 0x954427818f0205 0x27c0138059043e)) (q (w 0x171c43a40278022 0x9e013869480b3 0x1d4a04fca331191 0x181c32683390086) (w 0x27120aac7410ce2 0x9c12788a7013e 0x25e40aa409f8022 0x66e519883c82ab))))) (q (q (q (q (w 0x158a0fbc7db0fa9 0x4f42f5421f829a 0x25441e41238246 0x9c127821f012b) (w 0x16209ec09f0022 0x6743bb896d066e 0x20f44ef89b50d5a 0x74c15982770f76)) (q (w 0x166127814d056e 0x8ee37180730cb9 0x26244c5833710e9 0x9c02c867a847b) (w 0x16609e809f0022 0x197433c87c70ce5 0x93c0a481f28483 0x20040ce802283e7))) (q (q (w 0x8e28f853d0a36 0x1bc2122c19d0a95 0x7d40b9824512c6 0x25e40618233046a) (w 0x1bdc4ec86f08493 0x5cc0e382450f6e 0x30c119823503ea 0x9164bc84970492)) (q (w 0x1952124c0c3004d 0x1f408f823d020e 0x1edc28085210b7a 0x8d40b981c70a7e) (w 0x74c11182410492 0x55412282770562 0x125c0f989790246 0x19ec04f813d00b2)))) (q (q (q (w 0x1660088027049e 0x93c10f82090129 0x1f602c8011004e 0x16b204ac21100b1) (w 0x19243bb83c1066e 0x20f435689b513be 0xacc15b827703a6 0x27e12788a5029a)) (q (w 0x38c0ee860313a9 0x7742fd40e38246 0x38e07181078e86 0x14fc3f785c107ad) (w 0x8d40b980e3038e 0x48c4bc84970186 0x25412788a5013e 0x9c33d805900fa))) (q (q (w 0x24d43ea40278022 0x147c011853d04ee 0x19143e086688047 0x1a5202cc1250292) (w 0xfe40d54027804e 0x111c4e581aa80fb 0x4c34f856a812b 0x117c253800d002e)) (q (w 0x251c4e581ab07f2 0x27e0088027056e 0x129c3a280570e7d 0x1994320802103f6) (w 0x1a2c39d86c70e92 0x422010c6e30e22 0x3400b80130176 0x272c0d583f909a6)))))) (q (q (q (q (q (w 0x9c00882b3128e 0x38e1fc83de80af 0x9c4e581ab08a6 0x119202bc057013e) (w 0x52414e409f8aa2 0xa1405181448213 0xf5c4dd89b70672 0x28e4f187a30b2e)) (q (w 0x18e437283390085 0x17044cb80a30be6 0x49408482b10042 0x53404a867b12f2) (w 0x4401380570292 0x165c4f983d68043 0x18e204aca330f46 0x4264f180a38442))) (q (q (w 0x5240928997012a 0x53424b867b12f2 0x256010801100ae 0x265c2d085230211) (w 0x125c4bc85c107ae 0x5240928021012a 0x4433d8057029a 0xac40cb89588043)) (q (w 0x1044b74095821a 0x2540e982af038e 0x1b9c36589e5088e 0x74c14e82b08083) (w 0x99c1328177038e 0x1d74020876b050a 0x1b9c36587190d26 0x104c22c40418c8a)))) (q (q (q (w 0x10d43b0843b081e 0x65c0b9817905ba 0x7140e388d30602 0x1d9435b833b0c7e) (w 0x2004276853d0082 0x164073851b0a3e 0x1b9c32285ff0cd2 0x25e401087390d96)) (q (w 0x15c0928149029a 0x86008867b004e 0x1bd2020c25503ad 0x8202bc6bf0942) (w 0x40a010c0110082 0x229402cc9cb137e 0x254c4df83de812b 0x4360d480e79396))) (q (q (w 0x84086829300b1 0x9c02c8011004e 0x1f446440218042 0x4a432240599396) (w 0x93c02c89c480fb 0x25400880270042 0x44010824f004e 0x4e4099861a8023)) (q (w 0x4e40a186128043 0x18644e18612804f 0x277a02cc61f0c42 0x111c4da87bb10d6) (w 0x1e6204ac4dd0876 0x189a09ec6d50942 0x1a420a4c617094e 0x53600b8013001a))))) (q (q (q (q (w 0x8ca0aac1330c29 0x232413788210132 0x4cc09686108133 0x184c09d863082ef) (w 0x7c40a7413b82ee 0x20f20bbc2b30562 0x1ddc05c41799036 0x187c1c687468173)) (q (w 0x75e51981028353 0x1e8c2cb89f307a9 0x28cc4ef80730212 0x18a435d85e683bb) (w 0xce43d5859f071a 0x39402182f30662 0x20c42cb899d076a 0x1cc084851b0f46))) (q (q (w 0x75c0ee86350352 0x66a084c1bd0022 0x4ec4cb810904a2 0x2062084c1bd0022) (w 0x1d3c0a6419b8532 0x168429189c3029b 0x1eec05c833707b2 0xeb404a41dd93be)) (q (w 0x1e8c436859707aa 0x1eec0a687cf0a36 0xa644ef807303ba 0x7761c686f4812b) (w 0x26740d480591386 0x18a41c6879283e7 0x18541c6859e83f7 0x9440cd80950413)))) (q (q (q (w 0x25608481bd0022 0x15042918a2f038d 0x5e614c81788337 0xce4306838d0bcd) (w 0x8461ea83d70352 0x554084809502f1 0x2564cb81bd0022 0x32e29185030195)) (q (w 0x6a04ac0951335 0x270c3dd401b8c06 0x4262d08523132e 0x5e61ea83b30d59) (w 0x1e82084c9df0212 0x82210fc62f071a 0x44084820984a2 0x270c4cb4109837a))) (q (q (w 0x28a110c5a10a46 0x148c051c65d0476 0x265a110c5a10442 0x133c2f1852303e6) (w 0x18620f9c635050a 0x173c3d541dd83ba 0xf5c179843b0662 0x6a411081f30422)) (q (w 0x87c0de801103ba 0x7ce2e081bd0022 0x1682084c1090299 0x5544cb41bb8376) (w 0x6f4008810902ab 0x8860cd89968213 0x1b8a111c5a1086e 0x168429182230332))))))) (q (q (q (q (q (q (w 0xf541d989b68333 0x8ce0cc822387b2 0x87c0cc83b30421 0x6660de80110466) (w 0x664119c84f1079 0x66c333419983a6 0x8f60e985a112f2 0x90639b83390bf9)) (q (w 0x26741ec82b30296 0xacc09281bd0022 0x52c0cc823d0466 0x42415882b3024a) (w 0x1cdc17980b88333 0x20f20ddc1bb0b82 0xf541c181f3141e 0x1a2c02341f38b7e))) (q (q (w 0x148c4e186410e92 0xe9c15e89970b42 0x16fc02c80a313ee 0x165c3fd85a10a46) (w 0x53c03c81bb03e6 0xacc092819902ee 0x11e0de80110212 0x9041ec82331339)) (q (w 0xf5202cc1bd0022 0x28e159814b0b82 0xe0c4ce8a0f0131 0x4402c814b0146) (w 0x1661598047037a 0x8cc10883b3043d 0x28e0de80110446 0x26439e82f30eed)))) (q (q (q (w 0x28c0a581f10b7e 0xac4159804700b2 0x28e0f880b880b3 0x440a6820902f1) (w 0x26202cc059037a 0x66a04cc2b30296 0x264336873d00e6 0x88204cc2b103a6)) (q (w 0xac404c897903a6 0x271c057824c8133 0x265c4e5859f0242 0x148c4cb89df00e6) (w 0x1642d0809904a2 0x6f40088155008e 0x8c3e7814c808f 0xfe403981ab136a))) (q (q (w 0x265c4e587bb13be 0x1dea011c1bd107a 0x17141e0838d0906 0x272c1fd864912ca) (w 0xa4c41e86ad0c2a 0x9dc0de80110046 0x21fc4e14023808e 0x277c1c6814d0766)) (q (w 0x1ab430a87bb0b3e 0x11e0de8011132e 0x167c4e3849d0bad 0x8c12880471396) (w 0x8e0de801102aa 0x6a4023c3370f55 0x184a02cc3d507ae 0x179a04cc1370282))))) (q (q (q (q (w 0x26604c85eb0266 0x4263a3849f0e7d 0x5063a48089099d 0x8e04a80231335) (w 0x47c04ac58b1355 0x4641b780aa829f 0x259446440ab822e 0x46622381aa822f)) (q (w 0x5de2cf849f0edd 0xc8c1e441799192 0x1bb424f86f48333 0x31406381628337) (w 0x127424f878882c7 0x7ce24f860c8377 0x1e72104c2a10045 0x268205ec1bb017a))) (q (q (w 0x27320ddc5970672 0x87e0098171001a 0x1cc11d80f50e6d 0x26ca110c121023a) (w 0x6a0aec01702ba 0x1274316401b826e 0x88e3ed81c4826f 0x189a054c6490151)) (q (w 0x21cc3aa42338946 0x90624f8784847b 0x9163a8849f0eb1 0x164a124c4631099) (w 0xfc418b424d87de 0x42e094810a84ab 0x36a065c12f0195 0x118c50c40db884a)))) (q (q (q (w 0x10e09680428253 0xb52097c3390655 0x13c4132425f85a2 0x34009815c84c3) (w 0x213c2548171022e 0x60447c411784a2 0x604422803082bb 0x98e4e5815c82e3)) (q (w 0x48c2ff807d0cd1 0x48e0c081ae80fb 0x9e610083e50935 0x248213dc49f0f0d) (w 0x15243fd82650d52 0xa1e29188a8850b 0x5f2145c49f13f9 0x13d40fe85310006))) (q (q (w 0xfc4215400382b2 0x83c0c5800307da 0x37c13381c9036a 0x14f4001c19d0faa) (w 0x146c28f880110da 0x7d406f415981ea 0x62e13d879882fb 0xed417987fd1355)) (q (w 0x8bc341420f81d6 0x26aa062c0c7018a 0x5644e140eb81d6 0x5644f1422f80e6) (w 0x84013865e82b3 0x1b740a1861884f7 0xa561b6847c851f 0xa761d985ab03f1)))))) (q (q (q (q (q (w 0x217a14fc3370651 0x9d4137819704ee 0xa8e3d482aa84df 0x117206ec0dd0cbd) (w 0x11f2153c2ad0966 0x4e431842af86a2 0x199206ec0dd027e 0x19ba158c6fd0272)) (q (w 0x15a2159c7070272 0x141a15bc6870272 0xa142ac42d584fa 0xbbe2e1832885d7) (w 0x12ba188c49f0ea1 0x272189c3b304fe 0x26ac332409d8142 0x4e44cd40a18ce2))) (q (q (w 0x17e41e44315932e 0x19b409c8704862f 0x10d418086588633 0x7140e381970806) (w 0x1cb4132431b80e6 0xc762af854f0552 0xd4a157c491055d 0xfe423043218406)) (q (w 0x1144232433f87ee 0xbe617c82e6868b 0x213a1a8c19709c1 0x644ae425784ae) (w 0x26aa1a9c2c7058a 0x26ac3ad42ef85de 0x1d4a1adc7950e92 0xd6c1d3823d847a)))) (q (q (q (w 0x14921adc8111062 0x6c41f985850322 0xd641a7890b042e 0x2440d8c2a9099a) (w 0x151c4f686908123 0x2bc06385690b46 0x1cc49f867a869f 0x12843c9435f80c2)) (q (w 0xdbe07a83a686c3 0x1b4a12fc25f0331 0x7c41a2436186c2 0x27a44998668868b) (w 0xdc636587630c46 0xdce18288c71359 0xdcc33888550c0d 0x16842cb85230ff6))) (q (q (w 0x84652583710422 0x1d0439b8a070bf5 0x19a21b9c7390cca 0x26604c862313f6) (w 0x1e121c2c0b513d9 0x1ce21c4c6d3094e 0x4e441242b18562 0x1d8c09c8708871f)) (q (w 0xe6e09c86fe8723 0x188a177c0f505dd 0x22c0fe439d8262 0x6440f0820d044a) (w 0x242c15487ad04ca 0x178c2b0852309e2 0x1bf407a827f0282 0x199439d87430e6e))))) (q (q (w 0x231c40288728283 0x1d8c4f4866904fe 0x7f638087650e96 0x2bc106c58f0639) (w 0xe6e1cd8666844b 0x1bd21dbc3910ce1 0x129c25086ed0e4a 0x1fec4d543b98dd6)) (q (w 0x1764439813c8777 0x27dc3ff43bd8ff6 0xcdc1ed43bf860a 0x2b21e0c8070e16) (w 0x1a843ba83590882 0x21cc0fc84cf0322 0x7e613f82171212 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,1683603422718953213516427619811334),(6,1867911),(8,1425561),(9,1867915),(11,1867923),(13,79171347030047),(16,864774697848676383),(17,100611824025647),(19,83569393803297),(20,15436030048),(22,128450951049373550557331463),(24,8523269561548874842287),(28,102266796187706),(31,16644882528),(32,12953526425),(33,3579078221848289452046),(34,15704260683),(35,74962255937862865064173647),(38,1053928080819183644),(40,7158129430352400441490),(41,96768768655499),(43,136351925583930),(44,106394622792095407274688544),(47,16711876787),(50,2914887322415409610766),(53,68612701957576669935296554),(55,136351656935452),(62,10470162465),(67,1085496716571312273),(68,1080992561818869838),(71,1116992768381034553),(72,34714232176000836032636528504545024316930510831648),(73,127242468005662085500534803),(74,10588913034053053702170),(75,871584749912701461206173081632),(76,10201727009),(78,116010826260627),(79,126039408962314107372666940),(80,12766200791903456444442),(81,106114751537264),(84,1277980),(85,56825417187140972361957516),(86,2434178864865468816020628893401122),(91,16644882462),(92,1966192),(93,1099011914909302966),(94,16644980966),(96,828762948495417479),(98,56221876731643029735268410),(100,136354878455872),(101,1072082975572320985181528924174),(109,109417121750045719400374346),(110,105563586043937),(111,94904624852840169098043423),(113,1941675),(114,104576031436796394391986205),(115,1925258),(117,104576031414278396255363101),(125,264948790484262715057731133471),(126,1562817797959811164),(129,15302353052),(131,1080943080641011759),(132,16644882510),(133,34156102417216046910119953),(134,129205234262173),(139,16711688375),(140,9335137998015013798062),(141,139104933011684),(145,8634116660276856488111),(148,8892326058356624605360),(151,12322861933837510909966),(154,12886081569),(155,136349643333656),(157,85772108308513),(158,136355549462640),(160,41875550224943697834470619959993524256),(162,136351656837136),(164,126456052252696),(166,90),(167,264946977058585738679398121486),(168,138555110088932),(170,10201341985),(172,212355140628075931116316942480199668457486),(173,194620672491619),(174,9150666051479267631279),(175,873792345753075846),(176,76473265980763713637466300),(177,124806851911818),(183,14905419600110310195234),(184,1040432681274704047),(186,6491118844266153468700924303376398),(187,16644882661),(188,16644882611),(189,10847144912193109426215),(190,94907281256061970101428255),(191,100617260753031),(195,100067236438150),(196,32342344752912628957028366),(197,136355549855856),(198,32342344752912630030786589),(199,1121502422637977753),(204,138553297895633),(205,136354878406714),(207,10994520702001000833034),(208,10994736881380184383498),(212,1116976276981882958),(213,1062978719843827886),(214,128654538793098),(215,1053944579198673062),(216,34714232176000836032636528504545024312531860324370),(221,13023838208638473871374),(223,1364644019581943840),(224,1053967669748261038),(230,96216797290539),(232,7158124910807975280774),(235,16980074652),(238,9150422813660022513722),(241,1032515439619671655611617468447),(243,126456319918135),(245,869298093920878737),(249,136349106364432),(251,264937001834009812461609500686),(252,2329632696468329879731737701441493948657032057077398642720),(253,9150638986442740342873),(254,72544183117864100927602747),(255,132505715417264),(258,1094478076094660755),(259,102266796662930),(260,106115153797167),(261,134704335896755),(262,859185701154617269142688104474),(263,279806791223248854758038175773),(264,337600155725604758670869955404729135095840),(265,11419319741546961422224856298497859665496098856992),(267,114859759342597481028821024),(269,517249969341432039186687935647780430217282),(271,1867943),(272,10552375305533225426966),(273,14508844018487257410519054),(274,859185698018648258062359674903),(279,18943669410329915909079727572120764447),(281,126454038683672),(285,102258474082319),(286,114856808354456190638047292),(288,128658296479850),(290,16644882522),(292,1117025214578606256),(294,297137347494716228791800496162),(298,307042076882487431396084695084),(299,1121522214183026840),(300,9150454358654328242328),(303,138553297870992),(304,1950091627960090650),(305,1117024664486863023),(309,9335174031210683580598),(311,463043377573595008880301309966),(316,76171477315285565692141751),(317,105563317608481),(322,8377239354492949303023205873852442),(323,15975560461407943393311),(325,1884281),(327,7084387477404552478753),(330,1094496219781808306),(334,37783211944481459865616416),(335,100949475383920686996774982),(337,19647258394225192691089440),(339,911220587444230069240163860512),(343,139104530112690),(344,12885540897),(345,1035933474257379361),(347,7084207325725359611937),(356,14794739153262386675778),(362,36573585126059735993524249),(368,1468229558448218118),(371,126457260597382),(373,6511257670956995624020058755538970),(375,264946977058590268120166260767),(377,12987016787981905813536),(378,132506990485703),(380,128108541304966),(381,76473450479740094625972418),(382,132506990485680),(388,20771479611373918284407259527203119136),(389,76473524271223836979593404),(391,1032515441575152628765896966170),(392,15436030042),(393,37783396411922195417620512),(394,12885696545),(395,1135040711928553676),(396,125906967076897),(397,50183144071409987215124336249617506330),(398,1059731987518848873676346228762),(400,133605830877331),(404,12322906976431257542726),(413,79172421288017),(415,16175112400),(416,98833855168052293745909794),(417,106390084321065885076029457),(418,76171219020328988810158225),(423,579411252313379649615890440224),(424,1860080661596823626),(425,133603750527158),(426,133055135768722),(429,1032518163946133919180303859738),(431,7121190889709925294095),(432,136355146809450),(433,133055471313042),(437,136905574211810),(439,12765561280206010277919),(440,579410950118593028835812794400),(441,8633724787727324807215),(450,2170445636063934492872013892542489),(452,128658296979562),(455,9150449851750460694559),(456,1053947873034772511),(457,977381181140508729),(459,1026940025743884441),(461,105559626563617),(462,684599924280795167),(475,128655746220065),(476,623994626214535076332345704503),(477,15237492540627860709402),(478,859205349520126897028248338492),(479,386269634417324117662334672938),(480,2676350781452827949879303580192350069936488480),(486,16913244316),(487,34156139337730741036646417),(493,2535581007247682056356713288040480),(495,1867947),(496,194621209362531),(498,15705358563),(499,16242229475),(500,16242262243),(522,13282196222757367775272),(525,1121530463137759433),(528,74962293209726508034818248),(551,131957302051020),(552,138554371817693),(561,16175112368),(568,5050916748228279694518374927663136),(580,73450729886136376067539078),(581,13724936103172250435636),(583,9187573055923462799573),(587,131951059804241),(589,1135043461848514738),(599,37783396411922745173442592),(605,75264598406563314047271062),(623,14351864145614343323654),(625,14499438098204019736582),(628,15089733908562725388294),(630,3481969),(631,15828423408012115968032),(632,3547451),(633,309519165923766794971811274812),(638,3350797),(639,3481873),(642,7708108003858232444792497196466208),(643,4464548965583463874585),(644,3350805),(646,3449113),(648,1121502422705299632),(652,3023135),(656,3514655),(657,3547423),(659,14499591248083033849922),(660,3187043),(661,3187015),(662,3186987),(663,1139547611231617208),(665,3350823),(666,3219811),(667,3350827),(670,3481903),(672,3547439),(673,3350833),(676,3383611),(682,3350845),(683,80273610948709),(688,3547457),(691,14942313105852063088706),(695,15052993570294320398402),(700,3383631),(702,3481935),(703,3514703),(705,34458075586179676921987090),(708,34155733486843123370377230),(711,3514715),(718,279807093454708262015361998880),(719,2031736),(722,16980123835),(727,267427390867211961919565250574),(731,132506655146185),(733,3579064710499651502097),(738,1099011914909311159),(740,3416435),(742,297140974714950986839901093940),(744,837771247530205330),(745,125357346152594),(746,1085489020191482032),(747,1982578),(749,1878069771338743868),(750,8633918497494601515146),(754,3383659),(758,109411771653769707727052827),(759,12322934001327489499206),(764,133605831188693),(778,1245208),(782,9298280542513307254996),(829,1425454),(831,819735405792378934),(842,96),(843,123617277192009961460531234),(845,1630433372470599754),(847,1044962122311057582),(849,133597307232307),(850,2170445636063934371261629612638225),(854,2064508),(856,1026942225639678146),(859,783705507583754289),(866,1040432131183337622),(903,846779546028187787),(914,623997044324487282064988283088),(977,3383583),(979,1117019161626460249),(981,1117024659184681049),(982,10551947470165694996502),(983,1589806406348177440),(984,1292568830941724704),(985,10551974489564368805902),(986,1094503917638443206),(987,3383599),(988,12986944725439260139551),(989,1523770),(990,279803768724178316658479456278),(999,10551947470165694996494),(1000,86441775180659589822799886),(1001,16644882614),(1002,11142315338119512449038),(1003,8965991420966902775942),(1006,2629947),(1008,15302320278),(1009,1044962122311065775),(1010,136904768422041),(1011,1139547611231568050),(1012,1139543212648317130),(1013,19647258394216945615552526),(1014,3121505),(1015,3514721),(1016,13023910258534722691104),(1018,2744623),(1019,1292586425543950368),(1020,111225787599529900205940815),(1021,3383643),(1022,2892123),(1023,27808651491857247890653210),(1024,3416379),(1029,1414228693312036890),(1030,1139536614034866332),(1031,16644489294),(1032,3416445),(1034,9298276039463033012434),(1035,14315123807345938333762),(1037,16980418748),(1038,16644489246),(1039,16309330098),(1042,136352328237120),(1043,16643784759),(1044,16644489312),(1045,1139547611231699122),(1046,15302254734),(1047,240188175867049786649616834577),(1048,3416411),(1050,1139547611231748312),(1051,2744607),(1052,24181431293125797785845774),(1054,15302328503),(1055,1044962120432017583),(1056,1040432130981970062),(1057,8486340029205837258813),(1060,16309330130),(1063,16711983288),(1065,37783211921949166198521888),(1067,1855518784631537696),(1068,1094477526070509718),(1069,1562766114872803342),(1073,1116992773347090489),(1075,995398333932773533),(1076,3481963),(1077,109411771653779054783848495),(1078,3416427),(1079,12987016787981637378080),(1080,1085497268072218825),(1081,14020088508102268911676),(1082,13577366650333239574576),(1083,1026942225639629000),(1085,874060931337305936670510252112),(1086,75264635363109006095352008),(1088,1094498968359362743),(1089,27808651491856696322809878),(1090,2028466290842674116885172300431366),(1092,13356005721448725102666),(1094,869298094524833945),(1096,104576031414278396255133725),(1097,76171219020335037466517712),(1099,129758144512204),(1100,9335174030111171993776),(1101,1562802403186245664),(1102,29319845736440270149648410),(1103,102815746965565),(1104,13577312604388730871887),(1105,1873550777474809888),(1111,309519165923820841466545766479),(1114,1035929081647349934),(1115,1562802403186180128),(1117,37783396483989137116569680),(1120,76473745663678468708729019),(1123,12765561280205473407007),(1124,1867955),(1126,3579082724901046706193),(1127,10551893412126692425745),(1128,96718234826095207838384153),(1130,1121530462130938039),(1131,869298094457725081),(1132,12765628834750780817487),(1133,100957333674368742474727496),(1134,1932097572630626384),(1135,98832305488410670100766730),(1136,9335079443521531822237),(1138,98832748210268439733944326),(1139,15975317252734481530905),(1140,1094507216374653129),(1141,1441253597462929440),(1143,139104530219221),(1145,1445708812874612768),(1149,1139516821147566234),(1150,8966180598543021744322),(1151,29319845686869884500394006),(1152,10551893420373096783894),(1153,1121521666105114818),(1155,1121523865061171353),(1156,11806479192865622130720),(1157,11806479192865622065184),(1158,127006881423459),(1160,5050854819189338533401534304747552),(1161,240188176272918691969226989599),(1162,138553901629564),(1163,5050916748228279694518374927654944),(1164,1094478076094898330),(1165,8966153550553824026798),(1169,121509726724252),(1170,123616834470152191827386402),(1172,34156139369260888915304480),(1173,34155991763780352463994912),(1174,73449401725068866288173190),(1176,1860037229746405402),(1181,309514329630138468605683433504),(1184,122407096840658888262115334),(1185,11806208973589042167833),(1186,122105197422654854925770786),(1187,1490998),(1189,792729752825897095),(1190,1085463728873414798),(1191,106115488948257),(1194,614091105752709613889171071176),(1197,11585037196439035723823),(1198,8966135548799832473746),(1199,1040432681274695830),(1200,1139544860371943580),(1202,15369437304),(1204,127008760782983),(1208,1121528813870399654),(1211,9335174031210079281335),(1212,9664061455),(1213,105565330923584),(1214,126456723587136),(1215,15436529742),(1216,15436529760),(1217,131956831862896),(1222,15436529694),(1223,12322934001327489499150),(1224,15839617252),(1226,15302262959),(1227,30),(1228,100617260679321),(1229,1572928),(1230,1116976276981891161),(1233,12322906976431257542670),(1234,1053911039865626654),(1236,1121528814205984944),(1237,12765628834750780792858),(1238,132506789003294),(1239,614091105974070521880817033386),(1240,1094503917571219657),(1242,1917034),(1246,129207986045132),(1248,1925349),(1249,86441553765684210439553055),(1250,101167352135833),(1251,9298276039463032807607),(1252,15237492540077366697998),(1253,227),(1255,1012654900665982928595003260938),(1257,1094478076094898346),(1258,125356675096726),(1259,1040432681274720431),(1262,9187577545776577298584),(1263,78),(1264,85765866643483),(1265,10552240204141474078734),(1266,139104932995265),(1268,7181434955),(1269,1491059),(1270,264946977058585753522872246294),(1271,16174817455),(1272,16174817326),(1275,85768014356507),(1276,100953939833753197487767566),(1278,1884262),(1280,24181431311148993462222862),(1284,11806425149670160719904),(1287,16711983320),(1290,1085494517279621265),(1291,195614173465484308626752667679),(1294,9335174031210683621558),(1295,1634859997224173600),(1296,1360184397399375886),(1297,116010960470195),(1301,8458542304514273450104985848602655),(1302,104576031414278396255363103),(1304,15369650290),(1305,16980418716),(1310,279803768724178326555694850080),(1311,125356876382362),(1312,15302353050),(1314,8486475166888049688710),(1317,16644489306),(1319,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c439843d0bd9 0xc141d283c103f2 0x1fec2d085611356 0x166440885970bca) (w 0x9fc11e41f987aa 0x23742f043598dfe 0x1d541ac83370783 0x1d2415881408787)) (q (w 0x231c189865e8283 0x165c3fd830503f2 0x2340d843d987aa 0x1eb41b7827f04ce) (w 0x19c434e870901ea 0x13c43fd881107b2 0x165c2cc85610a46 0x21ca0d8c3d50b42))) (q (q (w 0x4e433983370782 0xcdc48943c184fe 0xc141e0870b0cbe 0x6c61e181b1076e) (w 0x19ca1dbc0691401 0x26aa1e0c755145a 0x17943fd83050bda 0x1b2403387b287b3)) (q (w 0x21d40e985110bfa 0x148c089814b092e 0xfb62cd84ed0b42 0x1e4a1f7c4a10cfd) (w 0xfd44de42418482 0xc3e405830e87e3 0xf22201c3130425 0xe92168c2cf05a2)))) (q (q (q (w 0x6744ad842f0d46 0x17943fd8549060a 0x1d8c3938402880f 0x204426683f3080e) (w 0x11a448585590ab6 0x6ec1eb43f384fe 0x1d1a034c33900d2 0x231a0ddc739095e)) (q (w 0x26b43fd81e3008a 0x11648585590ab6 0x100e19f872502a1 0x265c34a81e30ab5) (w 0xc9423281d31216 0x100c1f285f90792 0x233a201c25f026a 0x17d407a8407812a))) (q (q (w 0x100c37e865f0e12 0x1412201c135075a 0x16842cc85611022 0x17f413f833907ae) (w 0x107e39b874b0dfe 0x23c0f1855b1211 0x100c20f408f8e72 0x100e1d6825f026a)) (q (w 0x12bc2ec83bb0f25 0x3d421d84cf1052 0x207404781d308ca 0xcfc4498725008a) (w 0x153a047c27f075a 0x7d407a826509de 0xdb4247847d103a 0xcc419183c906ca))))) (q (q (q (q (w 0x23e13f83ad011e 0x224c23281d30089 0xf2416b8323064a 0xeb404783e50bf2) (w 0x19a41898676808b 0x1d8c0f1851a811f 0x23c0dd822f1386 0x48a047c27f08d2)) (q (w 0x23c33d812383de 0x9741d6833f0e4a 0x57a189c3fd043a 0x72c0298381006a) (w 0xc40c0822d039e 0x23c101867b03de 0xd941b6848f08fa 0xff418983230792))) (q (q (w 0x277a01ac21d075a 0x74c0f7867b07e6 0xf24191832508ca 0x11401a83e50bf2) (w 0xd62018455075a 0x7bc33d819d142d 0xc8c192846503a6 0x245c1f285f90792)) (q (w 0x1d4c39b84af0eb2 0x9fc01a874b0cce 0x86a01ac403075a 0x119421d84c9095a) (w 0xcc4199833503de 0x270c1eb83d50cf6 0x1fec29185970bb2 0x1c2407a89ab0b22)))) (q (q (q (w 0x1bf437c87010cbe 0xeb401a87030dfe 0x224a01ac40308d2 0x2072022c66d135a) (w 0x11419183c9091e 0x1d4101815e808b 0x72c0298075846e 0x1140618181039e)) (q (w 0x19a413d801103de 0xf22022c0350806 0x119423e832306ca 0x7bc0fa84810876) (w 0x19ec13284cd099e 0x1fec0ce84f10bb2 0xc144d587ff0b22 0x23e1d6839101ea))) (q (q (w 0xc9423281ef0021 0xf942fc83c90646 0x23c334804504f6 0x9fc01a82b10806) (w 0x23e1138002808b 0xd402283150e01 0x1141cd874a808b 0xc9418b4035806a)) (q (w 0x1662022c8fd07c6 0x24ec1eb81d3013e 0x19a433285eb0672 0x202c23e409f84fe) (w 0x178c1b2836d09e2 0x10ec19284cf0792 0x15241874203875a 0x242c113c5590ab6)))))) (q (q (q (q (q (w 0x3d4101846503a6 0x9fc1d6825f013e 0xdb4464847c813f 0x7bc04383c906ca) (w 0x15643d189c2810f 0x74c0f7890b0cf6 0x9260848249061f 0x1ce439d87110425)) (q (w 0x74c0f7830f0cf6 0x1f74484421388aa 0x13040fa823904ca 0xf241b2836d08fa) (w 0x12a410984650646 0x265c07a82030492 0xd40228469013e 0x21c008409f84fe))) (q (q (w 0x4c43af86230407 0x27c09a89970272 0x1fdc467409f806a 0x8c33d42138672) (w 0x17d425386c1010e 0x1bf438283ad0426 0xd402287070e02 0x21e04f865f01ea)) (q (w 0x21c09a820304f5 0xd404f87050e02 0x21e19185d4806b 0x26aa01ac0350299) (w 0x1d8c41489ed044a 0x123c0cc409f81ea 0x1dfc0a841998e4a 0x89610489f08407)))) (q (q (q (w 0x1a5410184a1128e 0xc3e19189548493 0x17fa189c3c905ae 0x164429188cf068a) (w 0xeb439c87631356 0xdcc33d431581ea 0xc5e0e981f103da 0x1cc0fb4345810e)) (q (w 0x7c40f686070cf6 0xd14109808703a6 0xc8c07a83ad062a 0x21c0f8801a83ef) (w 0x1a541f285f90792 0xf942fc83c903ee 0x265c1248a0f0332 0x129c4fe401b806a))) (q (q (w 0x1a5411281f7928e 0x6e00d8045006a 0x291201ac9cb0861 0x1b22112c00b0136) (w 0x6c0a64249894e 0x894103401b8d5a 0xdb423e88d5062b 0x11a40a0434586ca)) (q (w 0xd841de8a2c86e7 0xcdc45d4391903a 0x19c43398677087a 0x12bc2cc8096877b) (w 0x6c41de81e30272 0x11a413f837303fa 0x22ec0d84097875a 0x1c343848337087a))))) (q (q (q (q (w 0x25c37e87010e16 0x1fe204bc469075a 0xf0c2ef84ed0962 0x1d541ac87590ea6) (w 0xeb404b874b0e6e 0x98c33d40978036 0x203c1b9c20906b3 0x21d21e1c7390212)) (q (w 0x165c2de83d7129e 0xcdc21e827707b2 0x20a409e83610722 0x1d941b987868723) (w 0x19ec434886a86e7 0x1d8446382630b1a 0xf4a1f9c3050cd2 0x1fec3f788c7077a))) (q (q (w 0x22ba1dec5d90bc2 0xef426484ab095a 0xdcc21e83f3066e 0xf0c1828391093e) (w 0x64c176824c86e7 0xa0c3fc887507fe 0x163443984ed0502 0xcdc46382ef077a)) (q (w 0x1da433b86a70f32 0xbb61e1830506e6 0x127c33d82630f09 0xbb43b187930412) (w 0x6c1d683c30722 0xd643a842ed812e 0x1d2c525849f0412 0x6c04b82ed0eb2)))) (q (q (q (w 0xbb61fa849a812f 0x1144fe849f0405 0xbc41264097812e 0x99c04882648407) (w 0x16842cc84f106b6 0x24617987ed05e6 0xf5c19ac3350b05 0x157c3fd87ef074a)) (q (w 0x64405643598ab2 0xd64484890b042e 0x110418281f906ba 0x2b626784cd087e) (w 0x6461ab83330669 0x1fec3f783a507ae 0x7e405685d90bc2 0x64c10140ad860a))) (q (q (w 0x16f443a83d30ff2 0x10f41ec83370b2e 0x1bf438587090e02 0x9fc14082830d0a) (w 0x13c404582648327 0x164428d87ad015a 0xf0407a81e30272 0x11a435087750ce6)) (q (w 0x242056c70b0117 0x19c407a8139044e 0x11a434e878f0e12 0x1fe416e890c8123) (w 0x179427683290852 0xcdc2ec85df0af2 0x7e61828873087a 0x7f40a08091015a))))))) (q (q (q (q (q (q (w 0xeb41fe80450326 0x25c254801b08d2 0x50604d85d0815b 0x3f621e80fd1355) (w 0x51c06c81150109 0x3342fd83310c3e 0x8e40e98061015e 0x1eb41ea834307ae)) (q (w 0x1664484890b0fa2 0x3d40f182270a36 0x1bf433282b104fe 0x2161d687390e86) (w 0xca421484010565 0x21ec2bc85e505e6 0x21cc21e83370bb2 0x7f404883050116))) (q (q (w 0x94c4e2408b8952 0x265a08ac27b0123 0x10d40cb826701ea 0x178c192831f09e2) (w 0x12041b684cd0792 0x2b41e680850116 0x22e1d6801b012e 0x22c0c9ca0f10f9)) (q (w 0x6c16880ad012e 0xbcc0fa81148117 0x178427887ef04ca 0xeb424084cd0bc6) (w 0x3d425386c10326 0x1c2c32f87070e02 0xb4405680970116 0x22e00d83cd010a)))) (q (q (q (w 0xf2416f830d0b99 0x17e417780fd06ba 0xeb41f287090362 0xcdc38386f908d2) (w 0x197c07a87010e16 0x24401082f2822b 0x82c1b787fb0b2e 0x8612e83ad0696)) (q (w 0x69c17381630701 0x10c433d847302fe 0xc7c0108023086a 0xb441b683c9064a) (w 0x64c380801b0e16 0x1c1c25386c1022a 0x22c13f82810cbe 0x2b41e682d1010a))) (q (q (w 0x8604b84a90036 0x11ea042c8011455 0x16441ee84f102fa 0x3d418289ab01f6) (w 0x4cc05a87bc8117 0x23544e580ba8123 0x19ca07dc25d015b 0x3f405c4115934a)) (q (w 0x277c4cb80f5136a 0x11407d817d8902 0x25c010801b075a 0x125c43d8342808b) (w 0x1ce43a180890bf6 0x26440be819281f7 0xb441a282db064a 0x6c12e83ad008a))))) (q (q (q (q (w 0x53404b8021141e 0x4e445b88c68037 0x1ab2022c3050043 0x6c40fe401b8036) (w 0xac40f188a2812f 0x1ce439b86fd0cca 0x6c646c867082fb 0x165c2cc83d90bb5)) (q (w 0x260c19b843d07a6 0x272c40a41e38712 0x7f600d836906ea 0xf94101c4b708f1) (w 0x89e424872508c2 0x25e234809702f9 0x12040bec9cb08f1 0x19a43b280f501fa))) (q (q (w 0xf043c742658ec6 0x1b54099838484cf 0xa06315878f0ce6 0x19c408a83d903f1) (w 0x3d44d589b4822b 0xf4c2cb87fb022a 0x4561328281066e 0x944011895f0cf5)) (q (w 0x4561508265022a 0x204415a82770479 0xf6c2cc83ed03a6 0x1d54099833707aa) (w 0x18843a587530cce 0xc842e9423d875a 0x4541f281e30976 0xf341bc823d04ca)))) (q (q (q (w 0xc94113809713be 0x212435883690792 0xe641d6838306ea 0x21dc01a801b03fa) (w 0xc9416883751092 0x6e00d83690792 0x25e09c889b118d 0x194a00dc01b0d59)) (q (w 0x456421827d093e 0x78e3e9825d063a 0x27b42c781fd815e 0x3ac1b042279356) (w 0x3ae3fd8a4b00de 0x8f61fa83f70d3d 0x1bc1b0820f1051 0x83c3854265827a))) (q (q (w 0x215a107c7090c76 0x2094075886304fa 0x9f404f428180de 0x27e38086450cd2) (w 0x19343c982d50c51 0x1642cb87fb1356 0x191409586688507 0x19a206ec0dd0e02)) (q (w 0x4ae3b189e9118e 0x20720d8c36f0361 0x27c39c42d5871e 0x184c061831c813f) (w 0x9f44d585070b1e 0x197c33b8671103a 0xaaa16fc9f70c62 0x441df8061039a)))))) (q (q (q (q (q (w 0xa0413e81890ab2 0x1bc412836101d6 0x18a4091801081d7 0x1e4c303827d0a0e) (w 0x6ba091c25d0c9a 0x257c2b0818111d6 0x8bc05785910cf6 0x11a409189ed1356)) (q (w 0x27dc10983fd04ba 0x7bc0e74123843a 0x19ec0308181039b 0x18ec2fa80230312) (w 0x84c07581230e12 0xeb404f89df05be 0xbac15440eb93ee 0x57411b823908e6))) (q (q (w 0x44061818112be 0x203c13e85070c3e 0x27dc37e87470c82 0x98e13180108247) (w 0x9941318283041d 0xeb4075809f0246 0x89c084409f93ee 0x27c05b80c90482)) (q (w 0x285204fc3ad13ee 0xa1c1c040eb83de 0x22741ea834b0b42 0x106441f412381ea) (w 0x48c0d4801104c6 0x42440788e105c6 0xeb439c873d0cca 0x8dc23b84108353)))) (q (q (q (w 0x19ec17183810302 0x27b41178761015e 0x19a447084a1093e 0x1d7c3b488290ec6) (w 0x287a107c469075a 0x674309842f071a 0x20fc1ee867b0022 0xc1417184190b6e)) (q (w 0x19dc338881d11c2 0x21c2113c3ad0cda 0xcfc47085b70d36 0x842c6833110d2) (w 0x20941b083051356 0x7ea13ec0f5075a 0x20fc33d8011045e 0x11a417184190246))) (q (q (w 0x102a0fdc21d07fa 0xfd41fb884906f6 0x89c0fd827c8503 0x236a0fdc20f075a) (w 0x13b44a182a70682 0x166c30985610af2 0xbcc13185a10b2e 0x19cc40e8305066e)) (q (w 0x19dc33586570ce2 0x112113c3fd0cbe 0x4f44128361066e 0x1a743b88884808b) (w 0x231c0388357011a 0x23fc3e7836f1356 0x165c19b85230ff6 0x98c02c87ab0b42))))) (q (q (q (q (w 0x89c07a8123008a 0x238417482e303f6 0x6a410783ad0502 0x4c00681d0811b) (w 0x19ec030818b067e 0xcdc29189c30f9e 0x26ac01085910662 0x90419080f5060a)) (q (w 0xf943e980b70192 0x27c0d4820f011a 0xbf2010c01b075a 0x3ac008408d83de) (w 0x4c43b0862304c6 0x1c0433488e1093e 0x4d43af87691052 0x11440e41fb81ba))) (q (q (w 0x11600880eb04c6 0x3ae05b81390191 0xc6413d88e1008a 0xac409a80dd03f6) (w 0x8600d83ad0042 0x1cc4ce81bf0391 0x19ec0088173033a 0xc2022c83f081e)) (q (w 0x840a641bf84b6 0x45612e81148043 0xf2a0fdc44705f9 0x23f41f1832511de) (w 0x9f61678922844f 0x9dc0fa82610b41 0xcc40b082af07ae 0x111c18784210796)))) (q (q (q (w 0x78a0b0c27d075a 0x189c17980c30fde 0x1f4c24f85070f0e 0x1fbc0fe4115822a) (w 0x1e6419b82f311fe 0x2dc4f08161022a 0x28cc11380c90212 0x11ea08ac01b075a)) (q (w 0x23f41f184d11192 0x1a5408a83c707e2 0x19ea0b0c01b0042 0x14f421a831b034e) (w 0x220c3d3851f0602 0x2bc06181630f5a 0x8320b1c0f50fa6 0xd2c185836f04ee))) (q (q (w 0x74c09181630702 0x111c0fd82f5112e 0x48a0b1c0f50fa6 0xdfc06188ff008e) (w 0x225a023c0f5015e 0x13440be41239396 0xd2c0d3c12302fb 0xbcc2cb87fb06de)) (q (w 0x32405b81630316 0xf1416d83ad0352 0x1a5408a83c707e2 0x9140b0801b0042) (w 0x111c04640c982c2 0x58626880ba811b 0x3ac47e83e304c6 0x1a5413d8011011a)))))))) (q (q (q (q (q (q (q (w 0xf1c1e283f105b6 0x84064813501ba 0x1f9a010c01b04ba 0x2582046c37d0282) (w 0x10141c083650536 0x22c33440c98176 0x22e3b1874b0e72 0x6c0108a0f0235)) (q (w 0x26d40c486948043 0x265c4bc80a9029a 0x2a604381f1062e 0x3ae0d880f510b5) (w 0x6ba0a0c2270fa5 0x81c04d83810812 0x21c1e585f9055e 0x63440e416383da))) (q (q (w 0x20a41b0806f101e 0x124405483ca8317 0x19ec0c58a4a8153 0x11fa0b1c25d02c6) (w 0x58c1f2895d044a 0x8420b1c27d04ba 0xc5c0f6807d0022 0xc94043846103e2)) (q (w 0x58c1b283cb0646 0x1f600d8021075a 0xf2c1b28315055d 0x97403e8227061e) (w 0x1f613e801b1466 0x203c40e812d04c9 0x58e525882900de 0x1f40a0c01b0282)))) (q (q (q (w 0x6364f7802080fb 0xe042078037030d 0xe020c3c41905c6 0x11fc268809b05ea) (w 0x61c1f2847912ba 0x3aa04dc84911c2 0x37c07a8073011e 0x1f4c1b0881d07fa)) (q (w 0x16342a084f110d2 0xd2c40781b10b22 0xeb40c6867b0136 0x97403e801b08d2) (w 0x7ac04c408f9496 0x37e02c809b824a 0x165c06f80411119 0x207418288c70ff6))) (q (q (w 0xa644148361101e 0x203c4e485968083 0x1641b0849712f2 0x964092814b06e2) (w 0xa64020867b0022 0x1f41d6808f1496 0x48a020c01b0042 0x104c450407d888e)) (q (w 0x23f41f18160811f 0x3ae00d825d0fa6 0x232415740418082 0x28cc0f680870796) (w 0x2a4104808a8247 0x6c1d681230cf6 0x89c187807c8117 0x9f400d8a330116))))) (q (q (q (q (w 0x6041af89e28117 0x1d842ff80a98a46 0x4ac24f810b0b22 0x1ce432287650cd2) (w 0x20b2085c7690ec6 0x1fec05089e300c2 0x1642d085970a46 0x27dc519809b0216)) (q (w 0x188c093810a8247 0xea2085c6450cd2 0x165c3fd8285009a 0x1354085813b00b2) (w 0xeb44fb812304ee 0x30c12789d4809b 0x1d4405485fc8217 0x278424f85bb0b42))) (q (q (w 0x199c4ce813b00b2 0x13439b87590e96 0x13651983ad0216 0x1cc093849f02b1) (w 0x1ce432286690c46 0x8c3b487630e96 0x11a4026867b0022 0x5fa026c21d0542)) (q (w 0xe04173800b0ba6 0x165c3fd83a70696 0x16408480b7008e 0xeb4085803f0276) (w 0x134113827d1466 0x6c01080410116 0x8c01f400b93ee 0x89c150800b0cf6)))) (q (q (q (w 0x84020808b009a 0x13411382450036 0x104010801b0116 0x13601186948017) (w 0x27bc045c67b0542 0x1f2054c0210082 0x237c46d407d878e 0xca407c80f7131e)) (q (w 0x19c4050849f060a 0x6c415e86770cae 0xb8c1204123866e 0x3d402389ab0702) (w 0x212447082e90246 0x1fec0d882670696 0x83c06f85970af2 0x235c1d6809b0352))) (q (q (w 0x8400582990082 0xa023c01b0152 0x16342a084f110d2 0x127c07a80730b22) (w 0x1d8c39c86690256 0x11c33d80230ed2 0x841508469075a 0x7aa001c041043a)) (q (w 0xf8c0ae40478296 0x27f410981f2824f 0x49c08480b701ea 0xeb404d80470d2a) (w 0x26e00d829911ae 0xc04d804d0cf5 0x84020800b0542 0x127c17040038152)))))) (q (q (q (q (q (w 0x3b405984e30ae6 0x233c090832d01e2 0x148c2bc85fd00ce 0x19ec2d08597008e) (w 0xcdc1e9813305d2 0x267431088e10412 0x1d643a587550cce 0x1c54347874f0e6e)) (q (w 0xa6446b80a90006 0x841d680410016 0x123405640038036 0x6c12e80210006) (w 0x9f4113830e8007 0x74c035840e8017 0x4a417f82f70b6e 0xc1411e86b111c2))) (q (q (w 0x1f4c1b0880f033a 0xfc417d40218cf6 0xa64d880288083 0x138c1f08157085d) (w 0x15cc07c80f70a6a 0x236c4d582b9004a 0x15e43fd85e50bde 0xcdc2c483d30b2e)) (q (w 0x203c09e83fd060a 0x19ea012c7d306c2 0x92c41f83d50fe2 0x1d0c30f81090286) (w 0x292a026c6fd0e8e 0x28f43a8867b107e 0x45401f406b893e 0x37400d809f044e)))) (q (q (q (w 0x20fc33d403f829a 0x87424f8761045e 0x1ce43b487631052 0x188c09880290cd2) (w 0x11a43b487010cd2 0x218c156402985fe 0x1ac40be8460813f 0x20fc12040a99092)) (q (w 0x3d44e189ab0cf6 0x9402682670246 0xbfc17484690152 0x1fec2bc85a10a46) (w 0xe0c13d83d50b2e 0x23841e383970052 0xddc1ba8849007e 0x69c1d6801b0006))) (q (q (w 0xdd400d803f078e 0x1ac3aa40298006 0x158415681d30252 0x18841ea824b0b42) (w 0x1d6437f874b0736 0xe5c17f80290e6e 0x1ac401f83c711c2 0xeb41ba83771092)) (q (w 0xa600183830036 0xe7c04381ed0021 0xc1b4827d0796 0x42c0b1403f8052) (w 0xf2c1cf82d7007e 0xa4001836904fa 0x19ec0118020807f 0x1a5415081ff03da))))) (q (q (q (q (w 0xa414c881b11c2 0x86001803f0036 0x24c2012c4690049 0x2dc2cb830501ea) (w 0x37c41f82410212 0x8401280230cf6 0xe5c17482ff05ee 0xf1c14c881b11c2)) (q (w 0xc1c183ad007e 0x1a5400d80290542 0x2c08581408043 0x9f41e5839f05ae) (w 0xa400183690036 0x26c33d400b8042 0xf1c02080eb0046 0x6c34a80210016))) (q (q (w 0x2e01482a10006 0x9f41cf810b1495 0xc3a7802906d2 0x1143a840218016) (w 0x199c0998a4b093e 0xe5c17f82f70c42 0x1d4c01083c711c2 0x1d3c3a58737075a)) (q (w 0x2c3ac801b0006 0x9611383108043 0x9447089b10621 0x2c3a787590042) (w 0x1f9a005c0030036 0xf2c16b83751192 0xc005801b06d2 0x1c1447385908043)))) (q (q (q (w 0xc1413b8299074a 0x189440d834b0472 0x1cf4424884f0ee6 0x84470875f0e9e) (w 0xe541cc801b075a 0xd2012c0030016 0x2382014c325063e 0x9401083c707e2)) (q (w 0x6c001800b072a 0xb2c16683ca8007 0xb2c16683c88017 0xe041c180968037) (w 0x3c37d82b7069e 0x6400a82c1058a 0x1ca4182871b0cc6 0x26ba010c7130e2e))) (q (q (w 0x19ec0cb80df03da 0x165c10488d704d2 0x16443fd802109e2 0x1c6c21887291356) (w 0x6c26884d5091a 0x7d433180f50016 0x1c4c1a9847f08f2 0xb1439082c30e2e)) (q (w 0xeb412e8003058e 0x17cc07486a48007 0x1b8c37786390cba 0x860cb82228017) (w 0x1a2012c2790fa5 0x17cc3738035860a 0xfe37186ef0cf6 0xe7c1e482d70e49))))))) (q (q (q (q (q (q (w 0x219a020c2d106d2 0xce441740459192 0x17cc3738305009b 0x11437186ef0cba) (w 0x4941d6825f067e 0x1140df805680d3 0x1a40a381ef08c6 0x1a6387892c808b)) (q (w 0x1161e680030089 0x1a2035ca0f0331 0x1d3c3728097801a 0x43c0898003008a) (w 0x54a022c3cd00d6 0x2cc4a0409b8022 0xab4110811f128a 0xf542d085610a46))) (q (q (w 0x12bc0ee824b0512 0x8ec37386190dea 0x1ba436f86dd0cba 0x1cc4d640a98d02) (w 0x15643db81c5101e 0x74c040809f1126 0xd9414a4081824a 0x65c040808705b6)) (q (w 0x8f441288c904e6 0x51c33d810f0226 0x26c0a380a91232 0x44c0928003075a) (w 0xf3403582d1021e 0x292a022c0450cf6 0x114040c6e51232 0x43c089800300d6)))) (q (q (q (w 0x25c02b4045879a 0x1c9408781130006 0x35406b895f05ae 0xda41e483230082) (w 0x20a204bc045079a 0x26e29f87ef07aa 0x65c0e281d90289 0x2464412809b04e2)) (q (w 0x1c941c183ad007e 0x19ec4bc80810cf6 0x1c940208147012e 0xda41e482d70646) (w 0x44c0928003008a 0x11635683cd021e 0x26ac0248063000d 0x15e43fd832b074a))) (q (q (w 0xc1419c83d70b2e 0x14c0628074800f 0x60401881cb039e 0x21c481403183de) (w 0x1afc25086f50332 0x1342f981ef0062 0x1b9c37583ad0cba 0x1972024c6ef060a)) (q (w 0x1b9c02480638272 0x12600186e30dba 0x198432b80070bd5 0xc141b040078ce2) (w 0x203c0038145009a 0x4141d6804d9052 0x271a03ac003079a 0x12403a80819396))))) (q (q (q (q (w 0x25e19f872480eb 0x252a03ac25f00ea 0x57c028409b8306 0x1a52028c10101fe) (w 0x1ab42cf899b095e 0x1440348277075a 0x26c22889a9013f 0xf34024807503de)) (q (w 0x1d618c86948093 0x12409a81ef132a 0x1c940408a4a8093 0xc372874f04be) (w 0x1a413b84708103 0x7bc04d8051013e 0x1d2c37f839b0102 0xeb4024875b0dca))) (q (q (w 0xfa024c3cd0006 0x384203403f875a 0x1340ec820104de 0x1d8c38085ff0cd2) (w 0x82028c9790e72 0x9dc13789d301c2 0x19942fd81bb03b2 0x181a010c20112f2)) (q (w 0x206109811f012a 0x9dc0ec84af0c19 0x204070891904de 0x8044bc8021000e) (w 0x1c2401a85f48043 0xd430740818dfa 0x20401087490f2a 0x41433d8051009a)))) (q (q (q (w 0xeb401f825f012e 0x8602483cd0006 0x19ec1d680110151 0xd600186f70092) (w 0xfe39286b100d5 0xd600186eb006a 0x6b2026c7d70bb9 0x44055405180ba)) (q (w 0x9dc102827100a2 0xd840a780e1095e 0x1461d6867b00e6 0xe94195819107a9) (w 0x1e8c418857d0b2e 0x18b202ec51b0a3e 0x1b6402e87b30022 0x53c07780510efa))) (q (q (w 0x20740398361060a 0x19ec4148469101e 0x12401a80450042 0x293c41283ad079a) (w 0x61406388588043 0x15407f815e808b 0x28fa024c9d31232 0xbb402280490222)) (q (w 0xf3401080518402 0xc8c0204021806a 0x1ac1b483990792 0x12ba010c021006b) (w 0x292c022804904ee 0x1d2c01f86e50eb2 0x843a7875b0dfe 0x861e68003075a)))))) (q (q (q (q (q (w 0xfe36e80630dcd 0x14401082d51051 0xc1e68021007e 0xb441894021806a) (w 0xfe01083e50bf2 0x5c009807703a1 0xb5c04381ef001a 0x841f285f90792)) (q (w 0x14600187ba8083 0x53c07088c904dd 0x25fc1c489ad00e6 0x1194449897d03a6) (w 0xc9419182d7075a 0xf942fc80510792 0x176020867b0042 0xacc4c6813912f5))) (q (q (w 0x176010805d1302 0x171448d84b91125 0xf2416b832300ba 0x17e401f804100a2) (w 0x860a6802107ca 0xda41f2848f02a1 0x118c04383c90bf2 0x82401c403f83da)) (q (w 0x8401f867b0dce 0xe600186f50006 0x94020c28102a1 0xee435f40258072) (w 0x1b9c1e482090646 0xb5c0e040398cf6 0x17e401c82930792 0xfc012803507ca)))) (q (q (q (w 0x8601083cd0006 0x21d2012c37d10b1 0x1fbc2de82f3054a 0xd619b85b30bca) (w 0x21d402583bb0b79 0x169c29b8925033e 0xd4444842d07c2 0x10f419b828d0512)) (q (w 0x1bc4373830503f2 0x1bbc37486f70dba 0x6f41fe86810dc6 0xb940c18410806b) (w 0x3fc0af826c8073 0x1c3c034803f8fae 0x12c0888a408097 0x17e41e482d70072))) (q (q (w 0x11a41d680351396 0xd61e680210006 0x187c0a188f311a1 0x1ce437e87430d8e) (w 0x1e3c048862880a3 0x204410d405d8da6 0xac4468838b0ab6 0x1d0c363861f00a2)) (q (w 0x1c443a486fd0112 0x19a2028c7390e76 0x25e4291811f000e 0xe9c0418591026a) (w 0x4141d680e1021e 0x14419e891080c7 0x1d2404487430562 0x282028c4a90e72))))) (q (q (q (q (w 0xa3a02ec9ab00ba 0x19ec21e859d0022 0x1bdc36e86f10dce 0x122034c6e30dde) (w 0xcec1db406b808a 0x1d8c3b285ff060a 0xfe080803e8103 0x18c2ee4095809a)) (q (w 0xbc1c0834b08ea 0x104402889dd006e 0x11a4172804512d2 0xde33d83ad00d2) (w 0xdc02681110129 0xc8c16b80110026 0xde1d68069064e 0x19cc31580b51201))) (q (q (w 0x8a44fc40458daa 0xddc101840a809b 0x17e41e4803706ea 0xc02080351396) (w 0x167201ac021079a 0xd40a640378736 0x1460d68270806b 0x197402388cd0be5)) (q (w 0x1a618281f904ee 0xe0c48385bd011d 0x263c2c486190af2 0x1b8c32e823b0122) (w 0x1a433d82090d7e 0x1bc43738305087a 0x1a637186ef0dee 0xa4c02582810019)))) (q (q (q (w 0x41c1c183ce811f 0x2243a185fb01f6 0x202044c7390e92 0x2402040c7650d6e) (w 0x148c2bc81c9009a 0xf5c2d085970a82 0x125c026c979000e 0x4940a580890102)) (q (w 0x8140cb804f0156 0x41401f809504e2 0xfe33d818f0526 0x32027c73d0019) (w 0x65c02640818ebe 0x43c0a58271092e 0xa4c08283ad024a 0x26408f8006809b))) (q (q (w 0x21d4356400792f2 0x1c0518337136a 0x16442c6852309da 0x142003c1d300ba) (w 0x13415a800701c2 0xfc004804f0102 0x63c1498105075a 0x23c03580078cf6)) (q (w 0xfe1d680690526 0x1ad436480910ccd 0x63c047806b0c42 0x1b943aa874b0526) (w 0xd4020803f0e6e 0x841e68003075a 0x66c4e387d2806b 0xfe001803507ca))))))))) (q (q (q (q (q (q (q (q (w 0x9c2020c1a302bd 0x132407085d906a2 0x13621e830501fa 0xd2c027c8c908fd) (w 0x260c026827709e6 0x64c240838907ca 0x19a4098885280a3 0xa7202ec7010726)) (q (w 0x13413b805d04f6 0x11e44c181490902 0xe0c1cc83750712 0xb5c168891500a2) (w 0xf942fc83c912fe 0xd401f80030f76 0x9d2026c3ad0042 0x5fc02481110082))) (q (q (w 0x4d404440418402 0xcc2ee808300c6 0x122442c8009005e 0x10433d886706fa) (w 0x80419088810696 0xfc3dd83ad009a 0xc8c00183cd0042 0xf942fc83c9064e)) (q (w 0x340254009806a 0x22d2019c293005f 0xcc003820104a2 0x1eec1e482d70012) (w 0x17e401083cd0006 0x1e01f803507ca 0xf3412483210081 0xc00386e50ea2)))) (q (q (q (w 0x1d2a004c03507ca 0x1cdc1d686ff006e 0x1b22019c75b087a 0x18843a582090122) (w 0x1ad4019818f0cce 0x1b943a987550012 0x8401f80070e6e 0x1e1e68003075a)) (q (w 0xa41e489cb0bf1 0x8ec0c44007800e 0x239a004c6e30cba 0x18642d08277047e) (w 0xda41cc83d512c2 0x18e409f83ad0706 0x23406440218dce 0x1afc010852f097a))) (q (q (w 0x106a010c48d0dba 0x841e388e11206 0x1c02b848d03ce 0x8600186bf0dd6) (w 0x22da014c00300ad 0x18e432e80e5025a 0xcdc37786e5075a 0x1b8c00389e50de2)) (q (w 0x106c0f340338006 0xcc1e388e11206 0x1c0108029091a 0xc37386bf0dd6) (w 0xa450e81e68043 0x1c00186bf0042 0x1f5c15783ca8043 0x7bc04d81a3010e))))) (q (q (q (q (w 0x1843068029929a 0xc1435e8189119a 0x62c03784a1103a 0x1c1d6882906c2) (w 0xce525880f0042 0x39201ac4a10eb1 0x1bc40e82f30ffa 0xd44148361027a)) (q (w 0xeb401980dd101e 0x17c401486ae8067 0x624466806100e6 0x1b2c31b83ad0cb6) (w 0x196a014c6c9060a 0xbcc2cb87fb1122 0x1b0409f80290daa 0x1b1c31b86cb0da6))) (q (q (w 0x1c1d680330d92 0x1a014c7d30042 0xa601487d3044e 0xce3b481390ced) (w 0xbe14b881b005d 0x36c3d985230b69 0x2074182862d00e6 0x20a452583610942)) (q (w 0x148c02240358b6e 0x209c02c8a3d0b42 0x36a01ac863006a 0xf542db85970bca) (w 0x28f4182838d0daa 0x1b6436586d30c2e 0x218c40780350d92 0xa5c017867b0022)))) (q (q (q (w 0xa5c40d88e10fa6 0xeb400380210052 0x9c1ce8668806b 0x8401a802f0022) (w 0xa5c08680070052 0x209400380290042 0xa42d280208053 0x75c0104029800e)) (q (w 0x1074227402f800e 0xa5c40d8903097a 0x272c1354035891a 0x206c47083c7006a) (w 0xf1c1e288c1052e 0x1c0108029005e 0x66c01886f08043 0x19ec3fd859705e6))) (q (q (w 0x197400580091122 0x18e409f86e30dde 0x841d686e70dba 0x16ba004c0030dca) (w 0x10ec0b981d300e6 0x103c50a83dd0cf6 0x16dc20c803110e2 0x17cc0cd834705c6)) (q (w 0x1b9c377865d119a 0x1b403888e48017 0x263c46d89ab074a 0x165c24f85790ff6) (w 0x2c378833705e6 0x1b7c340865d0272 0x1bbc18286dd0dea 0x2447082e90dce)))))) (q (q (q (q (q (w 0xeb437586e50dc6 0x2601080070006 0x2e48c805513a5 0x24014c1d7000d) (w 0x2c0bf81ac805f 0xbc14b804913a6 0x8400380090402 0x2e113819a8013)) (q (w 0xbe0018009000e 0x1bc40ee84131251 0x23a413187b50876 0x1b8c01082e311fa) (w 0x23840cd80030dce 0x1b9c32e8139005e 0x1c00186eb0dba 0x31c3f0402f8012))) (q (q (w 0xf1c14b83f10092 0x1c004802f0052 0xa6402340098042 0x165c3fd80e50c72) (w 0x18640ee813307aa 0x233433d85f30216 0xc14373865d0046 0x1b8c37582a1075a)) (q (w 0xa400586ee8053 0x8400480070dca 0x49c0cd400b8006 0x8c33d800b00fa) (w 0x1b9401486ef0dce 0x2400382a10006 0x1694004400b8042 0x46c004c00b000e)))) (q (q (q (w 0x2e00186eb000e 0x2400589cb12ed 0xfba003c0070042 0x3c00a80191102) (w 0x123439982c7058a 0xb14370801b08f2 0xe0018007058e 0x117422d81b90499)) (q (w 0xe1c1c5856e800f 0xccc1d883d68013 0x3e05884e88017 0x5d200ac1950499) (w 0xe9200cc5610a82 0x128c4fe401b8766 0x8e14b826c8043 0x70a014c3b307a9))) (q (q (w 0x10a4393402f83b6 0x2802018c2bb057e 0xe0c2624035832e 0xfe039832e806f) (w 0x106116884f1191 0xd52022c1db10e9 0x11e1b184c106ce 0x1264808837007d)) (q (w 0xa2a025c1a50865 0x19ec4f889cb02ba 0x22c0de81170b3e 0x8c40208234809b) (w 0x1dec00184d68083 0x4a001c3fb07f2 0x1042028c0e71382 0x2142ad40558302))))) (q (q (q (q (w 0x232202bc27f1216 0x87c20840598502 0xa0402c847f06f6 0x96012888080b3) (w 0x8dc02ec8491191 0x18c1ba805e80c7 0x6bc008405f846e 0x134028805f04b6)) (q (w 0x15a02fc235004a 0x1a544cb899b0632 0x232435687bb029a 0x13411b805f03a6) (w 0x21240274025804a 0x87a012c02506fa 0x5e2027c025103e 0x8ac1ba820b0982))) (q (q (w 0x9402c804f00ba 0x17141fd821e809f 0x7da012c025009e 0x1f4a012c02500b2) (w 0x16401280bb091a 0x13412d883c809f 0xc10f88c91332 0x13e0278469004a)) (q (w 0xc02788c91055 0x1c32027c469004a 0x8c08140338066 0xc02788c907be) (w 0x8e4e58469004a 0x9621880e30871 0x175a027c0230179 0x15e25280238046)))) (q (q (q (w 0x16610f89cb12e1 0x205a007c00f0011 0xd202ec3af0762 0xd621884330602) (w 0xf9a02fc46907d1 0x11a430e406388d2 0x1ae1b585d680d3 0x175a037c5c50bad)) (q (w 0x11a4023407d906a 0x20640f85d6808f 0x20e13b881b0f05 0x19ec01a80730cd9) (w 0xd61fc83f50096 0x9c0e987af0051 0x1a412989a90706 0x1b3c3bf89650ede))) (q (q (w 0xb64252849d0946 0x1d7c4cd83f907ee 0x2592013c74f0d5a 0x8c0138239093a) (w 0x2045118a30804f 0x118c0f783488053 0x50c151404b88c2 0x94c206862502e6)) (q (w 0x1b3c3bf89650ede 0x74c252849d0946 0x4643b9819d08c6 0x266c1fb83f50cf6) (w 0x12c12e80270ebe 0xfe41fb82d705a6 0x12c13b881a8097 0xe0138003004e))))))) (q (q (q (q (q (q (w 0x1bac40d82971019 0x9c16c82d70006 0x1cf414f874e8007 0xb74017853f0afe) (w 0xfd4206840b02e6 0x1ddc4cd875f07ee 0xdd403e40278006 0x5dc025ca3107ee)) (q (w 0x6ac3b9819d004e 0x19ec37583f907ea 0xfdc3f1828a804f 0x12c3bf802907ea) (w 0xe6412b4027804e 0x1f8c0104029941e 0xfdc1fa84a50d9e 0xca2034c0270097))) (q (q (w 0xb7419b802f0fea 0x1034205873d02e6 0xfd43a784a30ede 0x1ddc3af899b07ee) (w 0x1dcc33d819d0006 0xfe41fa80690356 0xda013c0270dd6 0x1fbc48483d50472)) (q (w 0x21cc2f185e10ac2 0x5dc3a783b300ea 0x1ddc3af83f707f6 0x9c356827f0006) (w 0x27043b986eb1336 0x1284014877e805f 0xbc3f180298d9e 0xc22017c3f707ea)))) (q (q (q (w 0x1dcc017867b00ea 0x1bac01386ad1382 0x1d7c4cd871d07d6 0x20a013c0030eee) (w 0x15842768a09008a 0xe0c43785a10b36 0xd43b98075141e 0x12743bf873d066e)) (q (w 0x1d7c1fd83f500de 0x1ddc4cd81db004e 0xe33d80290006 0xc025806f0051) (w 0xe01383fb07ea 0x1294250806b0efd 0x13436783fb07ea 0x4e00980038006))) (q (q (w 0x3200bc003002d 0xc464400d8006 0xa600187e0804f 0x20b2017c00307bd) (w 0xc02c40358006 0x1be444f8a088007 0x65c0ce86df11f6 0x47c39a80e1085e)) (q (w 0x21b429085591112 0xaec29d853f0f6e 0x9c13a4037857e 0x3840328710808b) (w 0x65c3ea86df008a 0x6a01bc037038a 0x1c8a00dc2bd0576 0x1cd2022c0230946))))) (q (q (q (q (w 0x76c00d872b1132 0x1cc400c883103a6 0x1cc24e85810af6 0x8c15d82b9007e) (w 0x13437c86610272 0x15c36180450e32 0x12200cc7110e2a 0x198409c82bb0572)) (q (w 0x15c361804d0df2 0x6405787110e32 0x4e40ed80368033 0x1b0c02686f90cc2) (w 0x26a200dc71900ae 0x25c421d81731442 0x1504436872b0062 0x16042bd801b0e62))) (q (q (w 0x1c4401f8073093a 0xae400c872700be 0x11433080230576 0x1cac0e685f68033) (w 0xcbc2f7806700c2 0xaec15c85810e22 0x1b0c0c086610e32 0x11400c86b300ae)) (q (w 0x18401788408037 0x1b0c00c86b3008a 0x9c362402f80ae 0xbc09080af004f) (w 0x13437c86610272 0x1acc02b86c30e32 0x6c29180450032 0x1b4079811e8033)))) (q (q (q (w 0x6405889ce8037 0xc60308034805f 0x19ea01ac7b1023d 0xba018c0730062) (w 0x13a201bc11d0036 0x64164403f8032 0x12600c8566808b 0x149a025c019102d)) (q (w 0x6426f40578032 0x19600c825480b3 0x172004c0190011 0x64007405d8032) (w 0xf5c1d88008801f 0x127401140198f72 0x964e5802480d3 0x21bc10a82f10029))) (q (q (w 0x15642cb82ab055a 0x1ae0778058802b 0x128c2cf800313f9 0x2e4037c023093a) (w 0xc04012879280eb 0xc018832b1346 0x128c4fe899713be 0xa203ec023093a)) (q (w 0x16842918121015e 0xc44cb89df10de 0xa603a89df132e 0x14c03b89cb0071) (w 0x27f433d8181039e 0x128c06581d303b2 0x1e4026899b0046 0xc64cb89df00ce)))))) (q (q (q (q (q (w 0x1fc03d81df00b5 0xb8428f803b09fe 0xe8c27e852b119e 0xf5c00c83070096) (w 0x1684097832d0016 0xce403380430b02 0x277c4cb83390062 0x1344cd80230946)) (q (w 0x66014838b070e 0x3c2aa81670521 0x2cc1d983b10012 0xc0c295804a8063) (w 0x15e4196832b05c2 0x78401883d70b2e 0x2cc06682ad0552 0x148c00d87cf0242))) (q (q (w 0x10c1c583870ac2 0x194450401b866e 0xc60f281e1082a 0x117422d81b90029) (w 0x142ac80310556 0x16a408f82e10f46 0x15c1d983a30a56 0x268c00583d70096)) (q (w 0x16842e3832d0656 0xe2c1c3801b0b02 0x19422d4005866e 0x2e2c085c70652) (w 0x90c06687ad0521 0x158429182ab055a 0x146408e400b8016 0xfc20a80ef08ba)))) (q (q (q (w 0x2c0b28169005e 0x14ac2aa85a905c2 0xec402e800900ae 0xe2c1c383b3076a) (w 0x14038806d066e 0x130c35380068017 0xab411c8243048e 0x104c2b084ed0556)) (q (w 0xf5c49585a10b36 0xcdc1c583830016 0x73c0c089fc800f 0x1cc33d800703a6) (w 0x1274251800500c2 0x1e343f48784800b 0x24a003c0630f0e 0x8e406789d703ea))) (q (q (w 0x6040e781d3055a 0xeac1948301000e 0x1e8c418857d0ab2 0xd3428d851d0a3e) (w 0x19ec0078059023a 0xecc030807300da 0x20e41c5805d0762 0x2c079806a8017)) (q (w 0xe2c02e852b05c2 0x122c0fa846e8017 0x19ec11c824313ae 0x17a007c1c7006a) (w 0x560118055004a 0x7244a289430341 0x3c00a867b03aa 0xe841d1815b000e))))) (q (q (q (q (w 0x268c16e802b0602 0x15f42ac832d0656 0x147c3d185c90a7a 0x1c405981210a36) (w 0x1274251800b0002 0x277c026899b000a 0x1241d98023132e 0x172c02e852d0a52)) (q (w 0xe1c1c583b1008a 0xc35340018052 0x4001c6a10d32 0xa4002849d0946) (w 0x265c4ef804d1336 0x1f405c40018046 0x1344cd8029000a 0x15e4011899713be))) (q (q (w 0x600083d70b2e 0x26ac03780510f1d 0x2401b851b1062 0x1400083d10666) (w 0x277c014804d1336 0x7a2003c023132e 0x90c0d082ad0392 0x1832005c16d02d6)) (q (w 0x5c405c841703de 0x6dc267400f907e 0x85c34b816f0fd6 0x146c40887a30ab2) (w 0xf406940158242 0x85c0528015048e 0x143428d88110a12 0x4843d185590a3a)))) (q (q (q (w 0xcbc182800a802b 0x864069801f003a 0xab415481b50522 0x25140b8867a8017) (w 0xb74016401b83a6 0x71433d817b001e 0x5bc00d82ab0366 0x8e4121824701a2)) (q (w 0x15f42ac80150016 0x147c3d1850d0a7a 0xfc03881210a3a 0x3cc07780e9005e) (w 0x128c010800701ea 0x1400c849d094a 0x8c4cb804d1336 0xe2c1c3804907a2))) (q (q (w 0x15542a185370a66 0x277c00083330012 0xa400280030052 0x277c4cb804d1336) (w 0x27ac011849d0946 0x102000c14d0046 0x342ab40038302 0x600080170026)) (q (w 0xe00882530005 0xe00180010c29 0xbe41c0809d008d 0x94c06087e50732) (w 0xc11980110186 0x13c001c0010046 0x440618026800b 0x8c0018137000a)))))))) (q (q (w 0x27ac01140018002 0x27aa000c6950002 0x3415b4003809a 0xe6424e8032800b) (w 0x1405f80a701b2 0xc06e8013024a 0x1600080230d2a 0x1a4019825313d5)) (q (w 0x40118003000a 0x1a540aa80008007 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h84 h86 h90 h95 h107 h111 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,(R u59 Z2608 59),Z3910⟩,⟨Z399,Z1507,Z2965,Z3985⟩,⟨Z652,Z1852,Z3397,(R Z4070 u112 112)⟩,⟨Z961,(R (R u107 Z2220 107) u123 123),Z3688,Z4151⟩⟩,⟨⟨(R u1 Z99 1),Z1349,(R Z2697 u84 84),(R Z3930 u109 109)⟩,⟨(R u65 Z452 65),Z1606,(R u63 (R u59 Z3025 59) 63),Z4009⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),Z3465,Z4090⟩,⟨Z1048,Z2281,Z3764,Z4167⟩⟩,⟨⟨Z172,Z1401,Z2762,(R Z3949 u103 103)⟩,⟨Z546,(R u98 (R u65 Z1689 65) 98),(R (R Z3120 u123 123) u128 128),Z4035⟩,⟨Z795,Z2028,Z3543,(R Z4109 u103 103)⟩,⟨(R Z1150 u31 31),Z2345,Z3829,(R Z1150 u31 31)⟩⟩,⟨⟨Z300,(R Z1468 u31 31),(R (R Z2906 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z618,(R Z1770 u43 43),Z3318,Z4052⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2137 34),Z3619,(R Z4135 u112 112)⟩,⟨Z1197,Z2512,Z3878,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1285 u90 90),Z2636,Z3914⟩,⟨(R u1 Z417 1),Z1513,Z2989,Z3992⟩,⟨Z694,Z1874,Z3420,Z4074⟩,⟨(R Z966 u84 84),Z2240,Z3733,Z4155⟩⟩,⟨⟨(R u1 Z103 1),(R u59 Z1361 59),(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨Z498,(R (R Z1629 u31 31) u64 64),Z3071,Z4014⟩,⟨Z779,(R (R Z1979 u47 47) u55 55),Z3491,Z4094⟩,⟨Z1069,(R (R Z2300 u47 47) u61 61),Z3794,Z1069⟩⟩,⟨⟨(R u1 Z205 1),Z1412,Z2782,Z3954⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨Z815,(R (R Z2059 u103 103) u112 112),Z3589,(R Z4113 u103 103)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2376 u109 109) u112 112),Z3835,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R (R Z1473 u31 31) u61 61),Z2912,(R (R Z3972 u79 79) u112 112)⟩,⟨Z622,Z1799,Z3327,Z4057⟩,⟨(R u18 Z890 18),(R u98 Z2154 98),Z3635,(R Z4139 u112 112)⟩,⟨Z1205,Z2539,Z3896,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1296 18),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u1 Z426 1),Z1525,Z2997,(R Z3998 u109 109)⟩,⟨Z707,(R u34 Z1910 34),Z3451,(R Z4079 u103 103)⟩,⟨(R u18 Z981 18),(R u107 Z2252 107),Z3741,Z4159⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z513,(R (R Z1654 u95 95) u128 128),(R u59 Z3079 59),Z4019⟩,⟨Z783,Z2011,Z3500,Z4099⟩,⟨(R u18 Z1077 18),Z2331,Z3806,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1427,(R Z2804 u86 86),Z3958⟩,⟨Z585,(R u98 Z1736 98),Z3220,Z4044⟩,⟨(R (R Z827 u79 79) u112 112),(R u107 Z2093 107),Z3596,(R Z4127 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2446,Z3854,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R (R Z1497 u95 95) u125 125),Z2946,(R Z3976 u79 79)⟩,⟨Z632,(R u34 Z1813 34),Z3339,Z4061⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u98 Z2163 98),Z3642,Z4143⟩,⟨Z1228,(R u34 (R u18 Z2560 18) 34),Z3901,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1305 18),Z2679,Z3924⟩,⟨(R u65 Z443 65),Z1542,(R Z3016 u90 90),Z4005⟩,⟨Z721,(R u34 Z1923 34),Z3460,(R Z4085 u112 112)⟩,⟨Z1025,(R u107 Z2259 107),Z3759,Z4163⟩⟩,⟨⟨(R u65 Z130 65),Z1394,(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨Z529,(R u34 (R u1 Z1663 1) 34),Z3112,Z4027⟩,⟨Z787,Z2020,Z3536,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u18 Z1094 18),Z2341,Z3816,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1444 u84 84) u90 90),(R Z2882 u55 55),(R Z3962 u79 79)⟩,⟨Z614,(R u98 Z1742 98),(R (R Z3225 u125 125) u128 128),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3614,(R Z4131 u109 109)⟩,⟨Z1190,(R (R Z2460 u47 47) u64 64),Z3873,Z1190⟩⟩,⟨⟨Z353,Z1501,(R (R Z2959 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨Z638,(R u98 Z1828 98),Z3375,Z4065⟩,⟨Z935,(R u111 (R u107 Z2203 107) 111),Z3680,Z4147⟩,⟨Z1247,(R u98 (R u82 Z2586 82) 98),Z3905,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1277,(R u59 Z2614 59),Z3911⟩,⟨Z401,Z1509,Z2966,Z3986⟩,⟨(R (R Z666 u79 79) u109 109),Z1854,Z3399,Z4071⟩,⟨Z962,Z2223,Z3697,Z4152⟩⟩,⟨⟨(R u1 Z100 1),(R u59 Z1350 59),(R Z2699 u84 84),(R Z3931 u112 112)⟩,⟨(R Z483 u2 2),Z1617,(R u63 (R u59 Z3029 59) 63),Z4010⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1942 98),Z3467,Z4091⟩,⟨Z1063,Z2285,Z3765,Z1063⟩⟩,⟨⟨Z185,Z1406,Z2776,(R Z3951 u109 109)⟩,⟨(R u107 Z548 107),(R u98 (R u65 Z1692 65) 98),(R (R Z3122 u123 123) u128 128),Z4036⟩,⟨Z796,Z2031,Z3551,(R Z4110 u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2354,Z3830,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z307,(R (R Z1469 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),(R Z3968 u79 79)⟩,⟨Z619,(R u107 Z1780 107),Z3319,(R Z4053 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),Z3620,(R Z4136 u112 112)⟩,⟨Z1199,Z2525,Z3879,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1286 u90 90),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R u1 Z420 1),Z1514,Z2991,(R Z3993 u103 103)⟩,⟨Z695,(R (R Z1900 u103 103) u109 109),Z3424,Z4075⟩,⟨(R u18 Z971 18),Z2241,Z3735,Z4156⟩⟩,⟨⟨(R u1 Z104 1),Z1369,(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1630 u31 31) u64 64),(R u59 Z3073 59),Z4015⟩,⟨Z780,(R (R Z1982 u47 47) u55 55),Z3493,Z4095⟩,⟨(R Z1070 u86 86),(R (R Z2302 u47 47) u61 61),Z3800,(R Z1070 u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z1413,Z2787,Z3955⟩,⟨Z574,(R u98 Z1731 98),(R (R Z3199 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨Z817,Z2064,Z3591,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3847,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z314,Z1478,(R u59 Z2915 59),(R Z3973 u79 79)⟩,⟨Z628,(R u34 Z1801 34),Z3328,Z4058⟩,⟨(R u18 Z891 18),(R u98 Z2157 98),Z3637,(R Z4140 u112 112)⟩,⟨Z1216,Z2541,(R Z3897 u79 79),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1297 18),Z2647,(R Z3919 u79 79)⟩,⟨Z429,Z1529,Z3003,(R Z3999 u112 112)⟩,⟨Z713,(R u34 Z1917 34),Z3452,(R Z4080 u103 103)⟩,⟨(R u18 Z983 18),(R u107 Z2253 107),Z3745,Z4160⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨Z517,(R (R Z1655 u95 95) u128 128),(R u59 Z3080 59),Z4020⟩,⟨Z784,Z2013,Z3506,Z4100⟩,⟨(R u18 Z1081 18),Z2332,Z3808,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R Z2805 u86 86),Z3959⟩,⟨Z586,(R u98 Z1737 98),Z3221,Z4045⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2106 107),Z3602,(R Z4128 u109 109)⟩,⟨Z1182,(R (R Z2456 u47 47) u64 64),Z3861,Z1182⟩⟩,⟨⟨Z320,(R Z1498 u125 125),Z2947,(R Z3977 u79 79)⟩,⟨Z633,(R u34 Z1814 34),Z3341,Z4062⟩,⟨Z917,Z2166,Z3644,Z4144⟩,⟨(R (R Z1231 u84 84) u86 86),(R u34 (R u18 Z2561 18) 34),Z3902,(R (R Z1231 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1306 18),Z2681,Z3925⟩,⟨(R u65 Z446 65),(R (R Z1547 u86 86) u90 90),(R Z3017 u90 90),Z4006⟩,⟨Z722,(R u34 Z1924 34),Z3462,(R Z4086 u112 112)⟩,⟨Z1037,Z2265,Z3761,Z4164⟩⟩,⟨⟨Z146,Z1395,Z2753,Z3946⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1666 1) 34),Z3113,Z4030⟩,⟨Z790,Z2021,Z3538,(R Z4106 u103 103)⟩,⟨(R u18 Z1095 18),Z2342,Z3823,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1446 u84 84) u90 90),(R (R Z2883 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z615,(R u98 (R Z1745 u66 66) 98),(R (R Z3226 u125 125) u128 128),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2128 34),Z3615,(R Z4132 u109 109)⟩,⟨Z1191,(R Z2461 u64 64),Z3874,Z1191⟩⟩,⟨⟨Z375,Z1502,(R (R Z2960 u123 123) u125 125),Z3982⟩,⟨Z639,(R u98 Z1836 98),Z3378,Z4066⟩,⟨Z939,(R u111 (R u107 Z2207 107) 111),Z3682,Z4148⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),(R Z3906 u103 103),Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1280,Z2623,Z3912⟩,⟨Z403,Z1510,Z2977,Z3987⟩,⟨Z671,Z1866,Z3405,Z4072⟩,⟨Z963,Z2235,Z3703,Z4153⟩⟩,⟨⟨(R u1 Z101 1),(R u59 Z1351 59),Z2700,Z3933⟩,⟨(R Z484 u2 2),Z1620,(R u63 (R u59 Z3031 59) 63),Z4012⟩,⟨Z777,(R u98 Z1948 98),Z3488,Z4092⟩,⟨Z1064,(R (R Z2297 u47 47) u61 61),Z3767,Z1064⟩⟩,⟨⟨(R u1 Z195 1),Z1407,Z2778,(R Z3952 u112 112)⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1694 65) 98),(R Z3123 u128 128),Z4037⟩,⟨Z797,Z2053,Z3553,(R Z4111 u103 103)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2374,Z3831,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R (R Z1470 u31 31) u61 61),(R (R Z2909 u119 119) u128 128),(R (R Z3969 u79 79) u103 103)⟩,⟨Z620,(R u107 Z1792 107),Z3321,(R Z4055 u109 109)⟩,⟨(R u18 Z886 18),(R u98 Z2148 98),Z3632,(R Z4137 u112 112)⟩,⟨Z1200,Z2537,Z3881,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1290 18),(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨(R u1 Z421 1),Z1515,Z2992,(R Z3994 u103 103)⟩,⟨Z700,Z1905,Z3434,Z4077⟩,⟨(R u18 Z972 18),Z2242,Z3738,Z4157⟩⟩,⟨⟨Z113,Z1370,(R (R Z2724 u55 55) u61 61),Z3938⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1631 u31 31) u64 64),(R u59 Z3074 59),Z4016⟩,⟨Z781,(R (R Z1983 u47 47) u55 55),Z3495,Z4096⟩,⟨(R Z1072 u86 86),Z2329,Z3801,(R Z1072 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z1418,Z2793,Z3956⟩,⟨Z575,(R u98 Z1732 98),(R (R Z3200 u61 61) u64 64),Z4042⟩,⟨Z820,Z2083,Z3594,(R Z4125 u109 109)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2378 u109 109) u112 112),Z3848,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R (R Z1495 u95 95) u125 125),(R u59 Z2928 59),(R Z3974 u79 79)⟩,⟨Z630,(R u34 Z1802 34),Z3335,Z4059⟩,⟨(R u18 Z894 18),(R u98 Z2160 98),Z3639,Z4141⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3899,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1299 18),Z2671,Z3921⟩,⟨(R u65 Z434 65),Z1530,(R Z3013 u90 90),(R Z4000 u112 112)⟩,⟨Z715,(R u34 Z1918 34),Z3456,(R Z4083 u109 109)⟩,⟨(R u18 Z985 18),(R u107 Z2257 107),Z3756,Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨Z518,(R (R Z1656 u95 95) u128 128),(R u59 Z3081 59),(R Z4024 u109 109)⟩,⟨Z785,Z2016,Z3517,Z4101⟩,⟨(R u18 Z1087 18),Z2333,Z3809,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1439,Z2859,Z3960⟩,⟨Z598,(R u98 Z1739 98),Z3222,Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2115 u109 109),Z3604,(R Z4129 u109 109)⟩,⟨Z1184,(R (R Z2458 u47 47) u64 64),Z3866,Z1184⟩⟩,⟨⟨Z332,(R (R Z1499 u95 95) u125 125),Z2948,(R Z3978 u79 79)⟩,⟨Z634,(R u98 Z1826 98),Z3345,Z4063⟩,⟨Z922,(R u111 (R u107 Z2197 107) 111),Z3651,Z4145⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z3903,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1341,Z2690,Z3927⟩,⟨(R u65 Z447 65),(R (R Z1551 u86 86) u90 90),(R u63 (R u59 Z3019 59) 63),Z4007⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),Z3463,Z4088⟩,⟨Z1038,Z2269,Z3762,Z4165⟩⟩,⟨⟨Z149,Z1399,Z2755,Z3947⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z792,Z2025,Z3540,(R Z4107 u103 103)⟩,⟨Z1129,Z2343,Z3826,Z1129⟩⟩,⟨⟨Z275,Z1447,(R (R Z2884 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z616,Z1746,(R (R Z3227 u125 125) u128 128),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2131 34),Z3617,(R Z4133 u112 112)⟩,⟨Z1192,Z2488,Z3875,Z1192⟩⟩,⟨⟨Z377,Z1503,(R (R Z2961 u123 123) u125 125),Z3983⟩,⟨Z643,(R u98 Z1837 98),Z3380,(R Z4067 u103 103)⟩,⟨Z941,(R u111 (R u107 Z2209 107) 111),Z3684,Z4149⟩,⟨Z1259,Z2594,(R Z3908 u109 109),Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1282 u90 90),Z2630,Z3913⟩,⟨(R u1 Z408 1),Z1512,Z2978,Z3988⟩,⟨Z679,Z1867,Z3412,Z4073⟩,⟨(R Z964 u84 84),Z2236,Z3729,Z4154⟩⟩,⟨⟨(R u1 Z102 1),(R u59 Z1357 59),Z2710,Z3934⟩,⟨Z486,(R (R Z1628 u31 31) u64 64),(R u63 (R u59 Z3036 59) 63),Z4013⟩,⟨Z778,(R u98 Z1949 98),Z3489,Z4093⟩,⟨Z1065,(R (R Z2299 u47 47) u61 61),Z3774,Z1065⟩⟩,⟨⟨(R u1 Z200 1),Z1411,Z2781,Z3953⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1695 65) 98),Z3177,(R Z4038 u103 103)⟩,⟨Z814,Z2056,Z3582,(R Z4112 u103 103)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2375,Z3832,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z309,(R (R Z1471 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),(R (R Z3971 u79 79) u109 109)⟩,⟨Z621,(R Z1795 u103 103),Z3325,(R Z4056 u112 112)⟩,⟨(R u18 Z887 18),(R u98 Z2151 98),Z3633,(R Z4138 u112 112)⟩,⟨Z1202,Z2538,Z3895,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1293 18),(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨(R u1 Z424 1),Z1516,Z2994,(R Z3997 u109 109)⟩,⟨Z701,(R u34 Z1906 34),Z3445,Z4078⟩,⟨(R u18 Z973 18),(R Z2247 u43 43),Z3739,Z4158⟩⟩,⟨⟨(R u65 Z117 65),Z1375,(R (R Z2726 u55 55) u61 61),Z3939⟩,⟨Z512,Z1646,(R u59 Z3075 59),Z4017⟩,⟨Z782,(R (R Z1984 u47 47) u55 55),Z3496,Z4098⟩,⟨(R Z1074 u86 86),Z2330,Z3803,(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z1426,(R Z2802 u86 86),Z3957⟩,⟨Z581,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z4043⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2088 u43 43),Z3595,(R Z4126 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2379 u109 109) u112 112),Z3849,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z317,(R (R Z1496 u95 95) u125 125),(R Z2937 u61 61),(R Z3975 u79 79)⟩,⟨Z631,(R u34 Z1810 34),Z3337,Z4060⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2161 98),Z3641,Z4142⟩,⟨Z1218,(R u34 (R u18 Z2557 18) 34),Z3900,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),Z2678,Z3923⟩,⟨(R u65 Z440 65),Z1536,(R Z3015 u90 90),Z4003⟩,⟨Z718,(R u34 Z1922 34),Z3458,(R Z4084 u109 109)⟩,⟨Z1023,(R u107 Z2258 107),Z3758,Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R Z2751 u125 125),Z3944⟩,⟨Z524,(R (R Z1657 u95 95) u128 128),Z3111,(R Z4025 u112 112)⟩,⟨Z786,Z2019,Z3525,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u18 Z1089 18),Z2339,Z3813,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1441 u84 84) u90 90),(R (R Z2880 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨Z610,(R u98 Z1740 98),(R (R Z3224 u125 125) u128 128),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2119 34),Z3613,(R Z4130 u109 109)⟩,⟨Z1187,(R (R Z2459 u47 47) u64 64),Z3868,Z1187⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1500,Z2958,(R Z3979 u79 79)⟩,⟨Z637,(R u98 Z1827 98),Z3353,Z4064⟩,⟨Z934,(R u111 (R u107 Z2201 107) 111),Z3661,Z4146⟩,⟨Z1236,(R u98 (R u82 Z2583 82) 98),Z3904,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u59 Z1345 59),(R Z2696 u84 84),(R Z3928 u103 103)⟩,⟨(R u65 Z449 65),(R (R Z1552 u86 86) u90 90),(R u63 (R u59 Z3023 59) 63),Z4008⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),Z3464,Z4089⟩,⟨Z1044,(R Z2275 u112 112),Z3763,Z4166⟩⟩,⟨⟨(R Z165 u2 2),Z1400,Z2761,Z3948⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128),Z4034⟩,⟨Z793,Z2026,Z3542,(R Z4108 u103 103)⟩,⟨Z1132,Z2344,Z3827,Z1132⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1455,Z2898,(R Z3966 u79 79)⟩,⟨Z617,Z1752,Z3317,Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2132 34),Z3618,(R Z4134 u112 112)⟩,⟨Z1196,Z2511,Z3877,Z1196⟩⟩,⟨⟨Z378,Z1504,(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨Z650,(R u98 Z1839 98),Z3395,(R Z4069 u109 109)⟩,⟨Z960,(R u111 (R u107 Z2214 107) 111),Z3686,Z4150⟩,⟨Z1273,(R u59 Z2602 59),(R Z3909 u112 112),Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
