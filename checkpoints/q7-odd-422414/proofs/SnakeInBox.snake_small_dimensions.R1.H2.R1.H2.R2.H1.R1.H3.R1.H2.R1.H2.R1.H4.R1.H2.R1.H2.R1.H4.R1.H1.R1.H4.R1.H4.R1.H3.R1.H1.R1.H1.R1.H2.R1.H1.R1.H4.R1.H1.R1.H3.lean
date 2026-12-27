import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2456483 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 9150593986187843240136) (lf 131951059927056)) (node (lf 97316511015049) (lf 103916399583387) (lf 128108608643239) (lf 117660227125306)) (node (lf 10537361547) (lf 127008023109831) (lf 132506722107568) (lf 138555109113976)) (node (lf 11342766217) (lf 132505178595473) (lf 4722929499900524331068) (lf 11342766217))) (node (node (lf 13355901063) (lf 1499191) (lf 15101305045) (lf 133051108442136)) (node (lf 14161207443) (lf 139100906021045) (lf 132506789404841) (lf 138551351017536)) (node (lf 990895282651873428) (lf 15638012041) (lf 68727597867123) (lf 990895282651873428)) (node (lf 1400971) (lf 14430150867) (lf 1007679) (lf 1400971))) (node (node (lf 9597722763) (lf 35737953558581) (lf 6510338135) (lf 12214255651)) (node (lf 10268893331) (lf 4362592311) (lf 15839346858) (lf 136353267253326)) (node (lf 35736342700049) (lf 15906513101) (lf 2039991) (lf 35736342700049)) (node (lf 11812552870) (lf 14832803989) (lf 3187075) (lf 11812552870))) (node (node (lf 9731956875) (lf 136901614280857) (lf 16309346531) (lf 102266795671606)) (node (lf 119307280507029) (lf 680003) (lf 7449927759) (lf 15436914790)) (node (lf 1876137) (lf 113813011087502) (lf 16712016089) (lf 1876137)) (node (lf 16174817457) (lf 53332287348761) (lf 3342691) (lf 16174817457)))) (node (node (node (lf 1204363) (lf 8929061900174174208146) (lf 14832787611) (lf 85772107743256)) (node (lf 792713258540826760) (lf 103366643761306) (lf 15504007367) (lf 131953878499386)) (node (lf 12550627467) (lf 963883583378350214) (lf 549502933931933778) (lf 12550627467)) (node (lf 15637815465) (lf 132506252353737) (lf 139104127525053) (lf 15637815465))) (node (node (lf 84122371432583) (lf 279253416822489110) (lf 16980353237) (lf 100066027552796)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 132506789159081) (lf 15435874371)) (node (lf 10335993998) (lf 13893214411) (lf 139104664576213) (lf 10335993998)) (node (lf 12684992683) (lf 14430134419) (lf 576527829895462974) (lf 12684992683))) (node (node (lf 11476787339) (lf 66524279136281) (lf 4722803383716721393744) (lf 1335363)) (node (lf 12282175639) (lf 2398355985748246003744) (lf 68727060930605) (lf 126458199326806)) (node (lf 352291) (lf 1695823) (lf 1892567) (lf 352291)) (node (lf 1450033) (lf 423386749323591702) (lf 3178789) (lf 1450033))) (node (node (lf 1187983) (lf 136901614182553) (lf 893029) (lf 117659958689846)) (node (lf 972878684850667668) (lf 1745097) (lf 62129856716849) (lf 16643981413)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 136905641107641) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 119311441764505) (lf 3219847) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 14765670554) (lf 105563317338136)) (node (lf 936845489248239752) (lf 68723839311931) (lf 1044962122311188646) (lf 113262583201856)) (node (lf 12550627467) (lf 14027399367) (lf 16443662563) (lf 12550627467)) (node (lf 1342096881098178570) (lf 8855446076609906966728) (lf 139104060407996) (lf 1342096881098178570))) (node (node (lf 110512261177481) (lf 101717107859607) (lf 16980353181) (lf 117658213859356)) (node (lf 117108525670547) (lf 139101174472861) (lf 9150666052578913616040) (lf 16912449603)) (node (lf 1228942) (lf 13893197963) (lf 139104664330421) (lf 1228942)) (node (lf 15906250925) (lf 14564368595) (lf 8658067521) (lf 15906250925))) (node (node (lf 13624500363) (lf 106115288719541) (lf 4722803382616941264928) (lf 15033720928)) (node (lf 14429642899) (lf 4722659250934043246624) (lf 16980484301) (lf 138552827412566)) (node (lf 1466531) (lf 4058707078016750108686) (lf 2039929) (lf 1466531)) (node (lf 62126769446929) (lf 14564384967) (lf 3244331) (lf 62126769446929))) (node (node (lf 13892706443) (lf 1531963) (lf 2007269) (lf 126456051843126)) (node (lf 1269787) (lf 1876181) (lf 4722875450107657584688) (lf 133056342933606)) (node (lf 15503532199) (lf 123709085573325) (lf 8389615675) (lf 15503532199)) (node (lf 132504104607889) (lf 119311441666201) (lf 100065222246416) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 16443187381) (lf 68725987057749) (lf 123155503644696)) (node (lf 10403094675) (lf 106115557187757) (lf 66528037642281) (lf 126456722931776)) (node (lf 103914386186381) (lf 15638077641) (lf 16309313747) (lf 103914386186381)) (node (lf 102815948431499) (lf 8855446076609906933904) (lf 1056863) (lf 102815948431499))) (node (node (lf 900812294652502150) (lf 12282388647) (lf 123709890863261) (lf 131951865233436)) (node (lf 954862087519248530) (lf 9298023808194401697964) (lf 15235375275) (lf 15369617486)) (node (lf 53328528777241) (lf 14832738507) (lf 9298276040562678857908) (lf 53328528777241)) (node (lf 11879669903) (lf 14832836821) (lf 8657969249) (lf 11879669903))) (node (node (lf 918828892453707914) (lf 136902151184567) (lf 15101296848) (lf 16241279011)) (node (lf 7896026202252887867526) (lf 12953551024) (lf 132507057627309) (lf 133055940280416)) (node (lf 1417379) (lf 114363102478534) (lf 576527279736946744) (lf 1417379)) (node (lf 12953460905) (lf 14430036119) (lf 3195205) (lf 12953460905))) (node (node (lf 13892706439) (lf 4501284810151336230938) (lf 495453140528185382) (lf 138550679928886)) (node (lf 1286299) (lf 118211393167559) (lf 132506789224625) (lf 136355548954736)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 68727732084797) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 136904298930377) (lf 117657408552976) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 8265118743802991411352) (lf 133050571571216)) (node (lf 114908697059465) (lf 846779546229620890) (lf 15638257863) (lf 123157785346106)) (node (lf 12550643867) (lf 118211393151111) (lf 1990771) (lf 12550643867)) (node (lf 15637749927) (lf 132506252353741) (lf 139104664527069) (lf 15637749927))) (node (node (lf 13356032135) (lf 279253966913945638) (lf 15101305037) (lf 136349643374616)) (node (lf 12013756563) (lf 103916399599773) (lf 136904835915977) (lf 13825065027)) (node (lf 990895282651873420) (lf 8560262142083443769480) (lf 68727597867093) (lf 990895282651873420)) (node (lf 12550758539) (lf 16309199059) (lf 909407) (lf 12550758539))) (node (node (lf 10403029131) (lf 35737953558569) (lf 6510338127) (lf 12215148598)) (node (lf 100615582834835) (lf 4228341815) (lf 15168258218) (lf 138552290541646)) (node (lf 53328528744465) (lf 14027432077) (lf 1990887) (lf 53328528744465)) (node (lf 11812552846) (lf 1761367) (lf 3293443) (lf 11812552846))) (node (node (lf 9731956875) (lf 106115288604825) (lf 1089997568963535010) (lf 105565330604086)) (node (lf 119309428007061) (lf 811075) (lf 1648379043718676558) (lf 16108003440)) (node (lf 1482925) (lf 1712209) (lf 16712016057) (lf 1482925)) (node (lf 16174686353) (lf 66526426882073) (lf 3211625) (lf 16174686353)))) (node (node (node (lf 1335435) (lf 1482805) (lf 14832722075) (lf 10939990040)) (node (lf 936828446616682632) (lf 102816283967642) (lf 15504007335) (lf 133053390143546)) (node (lf 1269899) (lf 1035941177416278150) (lf 549502933931933746) (lf 1269899)) (node (lf 12416524425) (lf 123709085524113) (lf 139104597410012) (lf 12416524425))) (node (node (lf 92919001325703) (lf 101717107957927) (lf 14832803997) (lf 102265050841116)) (node (lf 15944596496403) (lf 139101174472885) (lf 136904835670185) (lf 16107044931)) (node (lf 10335993998) (lf 1679563) (lf 139104664576181) (lf 10335993998)) (node (lf 11611234445) (lf 16309182611) (lf 8658067577) (lf 11611234445))) (node (node (lf 13624270987) (lf 66524816023577) (lf 4722803383716721393696) (lf 13825064995)) (node (lf 14429659287) (lf 4722659250934311747632) (lf 16980517101) (lf 131955757547606)) (node (lf 811043) (lf 4058707078566841499718) (lf 1892535) (lf 811043)) (node (lf 35737416605713) (lf 423386749323493398) (lf 3195173) (lf 35737416605713))) (node (node (lf 13892722831) (lf 9150449853405433594024) (lf 1876195) (lf 123157516910646)) (node (lf 7969822186296669536392) (lf 1876169) (lf 4722875450107926216784) (lf 16644874360)) (node (lf 1368103) (lf 53331750395921) (lf 136904835801273) (lf 1368103)) (node (lf 106114751733905) (lf 123709622509769) (lf 83572547584016) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 16443154611) (lf 14765605018) (lf 10201096216)) (node (lf 1812127763) (lf 68723570860061) (lf 1908841) (lf 117660629778496)) (node (lf 86322065875085) (lf 14564270279) (lf 16443662547) (lf 86322065875085)) (node (lf 12550774955) (lf 8265082710607389065360) (lf 1139544861982818492) (lf 12550774955))) (node (node (lf 110512261243017) (lf 12416639143) (lf 139103322218709) (lf 123155772080156)) (node (lf 99516339658901) (lf 139100905971869) (lf 15906660555) (lf 117661569302606)) (node (lf 10335993998) (lf 13893197963) (lf 9298276040563618513076) (lf 10335993998)) (node (lf 12684992653) (lf 14832804051) (lf 8658034801) (lf 12684992653))) (node (node (lf 86321394720907) (lf 101717107974297) (lf 123709890961617) (lf 1876131)) (node (lf 12282159239) (lf 106115557171377) (lf 16980484269) (lf 15369764960)) (node (lf 1859747) (lf 114912858300615) (lf 576527280542384216) (lf 1859747)) (node (lf 12953460909) (lf 14564384919) (lf 3309867) (lf 12953460909))) (node (node (lf 13892706443) (lf 67624059232299) (lf 1892455) (lf 131953610063926)) (node (lf 10537361555) (lf 125358554317000) (lf 132507057856721) (lf 136354877866086)) (node (lf 12282290311) (lf 132505178595533) (lf 8255332411) (lf 12282290311)) (node (lf 8855301943827363070096) (lf 136904298930389) (lf 102264245534736) (lf 8855301943827363070096)))) (node (node (node (lf 11208351879) (lf 12685058197) (lf 68725987057741) (lf 15369175064)) (node (lf 14161191059) (lf 106115557187741) (lf 108807456308923179341512744) (lf 131954281152576)) (node (lf 121508719730837) (lf 14027399305) (lf 16309313715) (lf 121508719730837)) (node (lf 12550774955) (lf 8855446076609772716176) (lf 1056831) (lf 12550774955))) (node (node (lf 900812294652559497) (lf 12282290327) (lf 139103322218653) (lf 133051376877596)) (node (lf 1237015) (lf 9298010295745849426076) (lf 15839543498) (lf 126457662455886)) (node (lf 35736342732817) (lf 15906480331) (lf 2040051) (lf 35736342732817)) (node (lf 11879637135) (lf 16443449557) (lf 8657969217) (lf 11879637135))) (node (node (lf 1171471) (lf 136901614297241) (lf 15101264080) (lf 16241680498)) (node (lf 1253401) (lf 12953518256) (lf 9298240007367613317292) (lf 136354475212896)) (node (lf 1482915) (lf 936862535504150670) (lf 16712114409) (lf 1482915)) (node (lf 11879653521) (lf 972895731106496662) (lf 3342661) (lf 11879653521))) (node (node (lf 1695887) (lf 4501284810151336165402) (lf 495452590436827174) (lf 105565599039546)) (node (lf 102814874558611) (lf 127007486189767) (lf 132506990739664) (lf 138554572243056)) (node (lf 7046897705) (lf 114912858284177) (lf 4722929499901061333084) (lf 7046897705)) (node (lf 100617462112403) (lf 123709622395033) (lf 123154966773776) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 136349106503696)) (node (lf 114910844559503) (lf 103366643826858) (lf 15638257831) (lf 15369453626)) (node (lf 12550627475) (lf 127007486173319) (lf 67627817787443) (lf 12550627475)) (node (lf 12416589993) (lf 123709085556881) (lf 139104664527037) (lf 12416589993))) (node (node (lf 7305658333200028598407) (lf 279253966913945622) (lf 16980386013) (lf 138548666662936)) (node (lf 14161240211) (lf 139100906021037) (lf 136905372803273) (lf 14362001475)) (node (lf 990895282651824268) (lf 1663051) (lf 68727597867061) (lf 990895282651824268)) (node (lf 7315234859) (lf 14295916691) (lf 909375) (lf 7315234859))) (node (node (lf 13624254603) (lf 35737953558553) (lf 6376054863) (lf 12483584058)) (node (lf 118207768879251) (lf 1581121) (lf 1941613) (lf 123159664394326)) (node (lf 53330676293657) (lf 15906611405) (lf 1990871) (lf 53330676293657)) (node (lf 11812520078) (lf 52232641470487) (lf 3326211) (lf 11812520078))) (node (node (lf 9731956871) (lf 136902151184553) (lf 827491) (lf 12214362166)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 1974385) (lf 16241279077)) (node (lf 1876141) (lf 62128917192783) (lf 16711884985) (lf 1876141)) (node (lf 106114751766673) (lf 66526963769369) (lf 3211631) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 12416622771) (lf 14765670602) (lf 100065759117336)) (node (lf 936845489248256140) (lf 1548349) (lf 127008828350631) (lf 136351925076026)) (node (lf 1532059) (lf 1035945575462789254) (lf 549502933931802674) (lf 1532059)) (node (lf 15637881001) (lf 132505178546321) (lf 139104597409980) (lf 15637881001))) (node (node (lf 110511187370119) (lf 101717107957911) (lf 16980353229) (lf 105563585773596)) (node (lf 86321931657363) (lf 106115557073053) (lf 8855486620552901755048) (lf 16241279043)) (node (lf 1261718) (lf 13758980235) (lf 139104933028053) (lf 1261718)) (node (lf 15906218155) (lf 1089988771796639890) (lf 8658067569) (lf 15906218155))) (node (node (lf 11476885643) (lf 66524279021593) (lf 4722803383716721328160) (lf 13825761358)) (node (lf 100615582834823) (lf 4722659250934311747616) (lf 16175177933) (lf 133055269191766)) (node (lf 1368227) (lf 4058707078566841499662) (lf 1761463) (lf 1368227)) (node (lf 62126769446957) (lf 423386199232135190) (lf 3227941) (lf 62126769446957))) (node (node (lf 13892722831) (lf 9150449853405433594008) (lf 1908965) (lf 12214640694)) (node (lf 972878684850667656) (lf 1745101) (lf 4722875450107926216752) (lf 16913309820)) (node (lf 12282306727) (lf 53331750363153) (lf 1121530463204868280) (lf 12282306727)) (node (lf 132504104607913) (lf 136904298930391) (lf 85771570872336) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 12685090997) (lf 14094516378) (lf 113259898847256)) (node (lf 5570224147) (lf 68723839311901) (lf 66528037642343) (lf 123158187999296)) (node (lf 103914386186389) (lf 15638012103) (lf 16443662515) (lf 103914386186389)) (node (lf 11611234443) (lf 8855378520966094717072) (lf 1056891) (lf 11611234443))) (node (node (lf 756688309946753158) (lf 12416639127) (lf 123709890928797) (lf 15369207836)) (node (lf 117108525703317) (lf 139100905906333) (lf 15906660523) (lf 123159127523406)) (node (lf 18143888220177) (lf 1663115) (lf 9150688575524852891828) (lf 18143888220177)) (node (lf 15906349229) (lf 16443416787) (lf 8658034785) (lf 15906349229))) (node (node (lf 95118293082253) (lf 106115288719529) (lf 123709823844560) (lf 15436374118)) (node (lf 14429642887) (lf 106115490054320) (lf 139104396091597) (lf 126458870415456)) (node (lf 10773348927599370633250) (lf 114912858300559) (lf 576527280542384184) (lf 10773348927599370633250)) (node (lf 11879686289) (lf 14430134471) (lf 3211577) (lf 11879686289))) (node (node (lf 1171591) (lf 67624059232283) (lf 495453140528414790) (lf 133053121708086)) (node (lf 10537361547) (lf 1630279) (lf 132507057856689) (lf 138553901154406)) (node (lf 15503646887) (lf 114912858316945) (lf 2072701) (lf 15503646887)) (node (lf 1466419) (lf 123709622493337) (lf 105562780467216) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 68725987057693) (lf 126454038577176)) (node (lf 10403111059) (lf 139101174472891) (lf 136905372803303) (lf 133053792796736)) (node (lf 846763051944411276) (lf 15638143177) (lf 1099011914909499570) (lf 846763051944411276)) (node (lf 12550758539) (lf 1728595) (lf 1007727) (lf 12550758539))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 139103053717661) (lf 136349911810076)) (node (lf 47832447000599) (lf 9298023808193998979228) (lf 15839543466) (lf 131955220676686)) (node (lf 53328528777233) (lf 13758980237) (lf 2040039) (lf 53328528777233)) (node (lf 11476983951) (lf 14564368533) (lf 8657838145) (lf 11476983951))) (node (node (lf 43431850270731) (lf 106115288703129) (lf 1859683) (lf 16644333688)) (node (lf 3246771085906328846344) (lf 581699) (lf 7584211047) (lf 138553498501216)) (node (lf 1417385) (lf 114363102478478) (lf 16712114393) (lf 1417385)) (node (lf 16174686377) (lf 1777753) (lf 3342675) (lf 16174686377))) (node (node (lf 1187857) (lf 4501275802401721630746) (lf 15638257891) (lf 12482797626)) (node (lf 10537361555) (lf 113812943986823) (lf 132506990739632) (lf 136355683172466)) (node (lf 11879653543) (lf 132506252353743) (lf 4722929499901061333052) (lf 11879653543)) (node (lf 133603213615283) (lf 136904298930329) (lf 15369109520) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 8929043885775664726162) (lf 14832787659) (lf 138548129792016)) (node (lf 114910844559501) (lf 103366643826842) (lf 128108608413863) (lf 126456320278586)) (node (lf 1269907) (lf 1035945575865450695) (lf 67627683438675) (lf 1269907)) (node (lf 11879653513) (lf 132505178579089) (lf 139104664395965) (lf 11879653513))) (node (node (lf 40133852274697) (lf 279253966913847318) (lf 15101304989) (lf 10940022812)) (node (lf 14161436819) (lf 139100906021021) (lf 136905372803241) (lf 15033172035)) (node (lf 10403111055) (lf 13893214411) (lf 139104933028083) (lf 10403111055)) (node (lf 11879686315) (lf 16309215443) (lf 778303) (lf 11879686315))) (node (node (lf 10403045515) (lf 66524816023607) (lf 1843297) (lf 12886237248)) (node (lf 10268893319) (lf 35738356260921) (lf 68727060930637) (lf 15369683030)) (node (lf 53330676293649) (lf 14832738445) (lf 1990839) (lf 53330676293649)) (node (lf 11409866894) (lf 423386749323591750) (lf 3350935) (lf 11409866894))) (node (node (lf 9731956871) (lf 136902151184537) (lf 860261) (lf 113261912113206)) (node (lf 972861642219094152) (lf 1679561) (lf 62129856946257) (lf 16242221170)) (node (lf 1876149) (lf 53331750412305) (lf 136905641238745) (lf 1876149)) (node (lf 132504104607917) (lf 123709622509781) (lf 3252619) (lf 132504104607917)))) (node (node (node (lf 89070240874630) (lf 12685058227) (lf 120960373571738) (lf 102264782405656)) (node (lf 936845489248256136) (lf 35738222026781) (lf 15503777959) (lf 138550948364346)) (node (lf 12550627475) (lf 1646665) (lf 549502383035138098) (lf 12550627475)) (node (lf 1400875) (lf 132506252353681) (lf 139104597278908) (lf 1400875))) (node (node (lf 92919001391241) (lf 12416639155) (lf 14832738461) (lf 113260167282716)) (node (lf 99516339626131) (lf 139101174472877) (lf 9150634525732254580904) (lf 16643981379)) (node (lf 1261710) (lf 1695947) (lf 139104933028021) (lf 1261710)) (node (lf 12685025453) (lf 1744981) (lf 8658067553) (lf 12685025453))) (node (node (lf 13624369291) (lf 94300641436780481776877608) (lf 4722803383716452892704) (lf 14362632278)) (node (lf 12282159251) (lf 4722659250934311682080) (lf 16175177901) (lf 136353804124246)) (node (lf 1400995) (lf 4058707078566841466894) (lf 1117025763931635894) (lf 1400995)) (node (lf 62126769446953) (lf 14564384979) (lf 3326245) (lf 62126769446953))) (node (node (lf 1171595) (lf 9150418326558640242840) (lf 1941733) (lf 15369420854)) (node (lf 972878684850651272) (lf 1876173) (lf 4722875450107926020144) (lf 131956831289446)) (node (lf 11342766215) (lf 62128917192721) (lf 8389615731) (lf 11342766215)) (node (lf 132503030800529) (lf 123709622509721) (lf 10939924496) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 12416622741) (lf 1810525) (lf 117657945423896)) (node (lf 10134659219) (lf 106115557187765) (lf 62129454243881) (lf 15369502784)) (node (lf 121506572230805) (lf 14564335817) (lf 134706483716307) (lf 121506572230805)) (node (lf 1417387) (lf 8855446076609906966672) (lf 1056879) (lf 1417387))) (node (node (lf 900812294115631238) (lf 100617327796375) (lf 139103322218701) (lf 126454307012636)) (node (lf 954862087250813074) (lf 7084401006900703232156) (lf 15906463915) (lf 13825253454)) (node (lf 35736342732825) (lf 14027432139) (lf 9298262528114529304756) (lf 35736342732825)) (node (lf 11879669927) (lf 14295916693) (lf 8658034753) (lf 11879669927))) (node (node (lf 918828891648401546) (lf 106115288719513) (lf 15101296856) (lf 16107462768)) (node (lf 14429905047) (lf 12953551032) (lf 139104396091565) (lf 131956428636256)) (node (lf 1384611) (lf 113813078204559) (lf 576527280542253112) (lf 1384611)) (node (lf 16174686381) (lf 14430134423) (lf 3350935) (lf 16174686381))) (node (node (lf 13892706439) (lf 4501284810151336230954) (lf 495453140528414758) (lf 136351656640566)) (node (lf 12550643867) (lf 56630687948871) (lf 132507057660081) (lf 133057014022256)) (node (lf 15503515783) (lf 123709085573321) (lf 68727732084829) (lf 15503515783)) (node (lf 63225878470707) (lf 136903762026649) (lf 113259361976336) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 16443154581) (lf 68725718556701) (lf 131951596797976)) (node (lf 12013723795) (lf 103916399665309) (lf 132506789404873) (lf 136352327729216)) (node (lf 990878240020267148) (lf 14564270217) (lf 2007157) (lf 990878240020267148)) (node (lf 1532075) (lf 12470512450370236071954) (lf 1007711) (lf 1532075))) (node (node (lf 2885902347) (lf 1515577) (lf 139103053652125) (lf 138548935098396)) (node (lf 47832446984199) (lf 4362592315) (lf 129757540335786) (lf 133054732320846)) (node (lf 53330676293661) (lf 14832771277) (lf 2040023) (lf 53330676293661)) (node (lf 96768433111182) (lf 16443482325) (lf 3162371) (lf 96768433111182))) (node (node (lf 43431850270727) (lf 136902151184565) (lf 13060808269526108487714) (lf 16912769148)) (node (lf 3246879176145877778452) (lf 614467) (lf 7584211023) (lf 15435874405)) (node (lf 1482921) (lf 114363102445710) (lf 16712114361) (lf 1482921)) (node (lf 12953460881) (lf 66526963769431) (lf 3318163) (lf 12953460881))) (node (node (lf 114908697059469) (lf 103916399648939) (lf 128108608643271) (lf 113262180548666)) (node (lf 102814874558603) (lf 118210990497927) (lf 132506990543024) (lf 138554706460786)) (node (lf 12416524455) (lf 123709085573265) (lf 4722929499901061201980) (lf 12416524455)) (node (lf 102816619585683) (lf 136903761928345) (lf 126453501706256) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd9426f84430695 0x137426f86ba8e07 0x1c1e18b82f28e0b 0x1c261b0831106b9) (w 0xbca385c1d105a1 0x12542a943f187e2 0x1c3e12582d08e1b 0x88a388c4dd0b51)) (q (w 0x1032389c2c1048e 0xcdc3834715865e 0xbca38cc35f0e2f 0x71a1bac37506f6) (w 0x145c25d471b833e 0xa3c31c471d881a 0x4c404e812e8e3f 0x1c8e06381308e43))) (q (q (w 0x1c961b78143089d 0x1c9e15f82c10cc1 0x3a38cc71906c1 0x4ca394c1510406) (w 0xa44165472b81ae 0x1cb600a80388597 0x16ac397c4950ab1 0x6a40d6858c8e63)) (q (w 0x1cd614882cc8e67 0x1cde34a84250d41 0x18ba39cc4cb09f5 0xdf427d473b865e) (w 0x1cfe15881228e7b 0x115c22c83b10e2d 0x12ea3a0c4130822 0xa6c34747438996)))) (q (q (q (w 0x9740b447458d42 0x1d261fd845a8e8f 0x1d1415882a70cf5 0x1d2e1be845a8e8b) (w 0x4b23a6c0cb0261 0x32c334474f8196 0x4ba3a8c12d0192 0x193c007475380f6)) (q (w 0x39a3abc06f0eab 0x199a3acc3ef0196 0x1bc007475b80f6 0xafc167475d8c86) (w 0x1d860f682da8ebf 0x3a3b1c38908b5 0x1a0a3b2c0fd0202 0x1b723b3c67b0b7a))) (q (q (w 0x19143b247698b62 0x1db632f800e8ed7 0x3a3b7c647001d 0x191400747718ca2) (w 0xb6c0d782ba8ee7 0x171c2ed477585ae 0xbca2edc5cf05ca 0x10dc219877786ee)) (q (w 0xd623bcc45708b6 0x108c3bb477b8602 0x10dc21982f28eef 0x1dfe0d882d88efb) (w 0x1d1a3c0c2af0b22 0xcc4348474784c6 0xfa61f483f08f07 0x1ad21f8c4250e81))))) (q (q (q (q (w 0x3a3c2c77100e2 0x110432786b300e2 0x111436247858f0a 0x1e163c287878886) (w 0x1e2634a84410d25 0x1a443c5c37105e5 0x194c007478d8d2e 0x1e3e085800e8ca7)) (q (w 0x11143278791820e 0x11bc238858a8f27 0x116420687170f2b 0xd042c54797884a) (w 0x3a3ccc2f30a6a 0x32407246438c86 0x6540e1479b84ae 0x1e760e982d8832b))) (q (q (w 0x91c367479f855e 0xbca3d0c6930cd2 0xf7c33b47a3885a 0x4ca3d2c66b0cd2) (w 0x7640b447a780f6 0x108417947a9852e 0x1b1c32787a88f57 0x4ba3d4c1af0d02)) (q (w 0x74c0b447ad80e2 0x1ec6376865f0f5f 0x1d1a3d9c07b0385 0x1916322868503a6) (w 0x1ec23a3c56f0afd 0x193c0b447b183b2 0x11c42c6464f8d8e 0x197c0b447b588de)))) (q (q (q (w 0xabc16c465f8dda 0x5542e385ce8f6f 0x173e05084108b8f 0x4b23dcc06f025d) (w 0x1ef608287bb8182 0x1eba3dfc1110511 0x43409947af83b2 0x1f0e038876e8f83)) (q (w 0x7023e2c6910752 0x1bc09947c7833e 0x1a423e5c1090f93 0x67c26047c38f86) (w 0x1f3e0f082d48f9b 0x18523e8c4610979 0x41c09647d380f6 0x1f5e083800e8fab))) (q (q (w 0x1f662d885ab0d3d 0x1f6e361837d0df5 0x1f762d985bb0d3d 0x1f7e2d785ab0db5) (w 0x1f862d985b90db5 0x1f8e34a85b50d3d 0x1f8c2de85b70db5 0x19ac2da86768fc7)) (q (w 0x5a43d787b68fcb 0x1ebe32886d30dba 0xabc3dbc1e705b1 0xf0408d80b88fcf) (w 0x115c08dc0970436 0x2e23f4c0ef01da 0x86c3f5c099022a 0x1e6c3f4812d077a)))))) (q (q (q (q (q (w 0x1fa612b82d70192 0x18fa3f6c175038d 0x18da3f7c291051e 0x1a2a3f8c687051e) (w 0x7023f9c63b051e 0xdf40eb84ff035a 0xf0408b80b88feb 0x138436441178132)) (q (w 0x193400743c18d66 0x13f418c84ae8fef 0x16d437c47f989fe 0xa123f0c7e10dae) (w 0x14023fdc29703f2 0x136a3fec317063a 0xb623ffc46f0682 0x157c136826f030a))) (q (q (w 0x14842ab426d8432 0x200e182835e9003 0x9ba402c2950599 0x9e2403c15d02c6) (w 0x4fc166480983ee 0x20361f285569017 0xd82407c1f70a15 0x85415d48118606)) (q (w 0x354068800e9027 0x15242a286f0902b 0x1b242a186cc902f 0x3543c74817902e) (w 0x1e3e098812f013a 0x140240cc10d025d 0x167c285481b86aa 0x14341e28224903b)))) (q (q (q (w 0x1b3a1e2c5a70b3e 0x1b4436485210a7a 0xef405c4817902e 0x208618f8036903f) (w 0x1b3a411c1070ea9 0x1b22412c6f30a92 0x2096412853d0a7e 0x209e29d853f0d99)) (q (w 0x209c37e85450d9d 0x19a42a386cc9053 0x15342a286749057 0x16fc000482b9056) (w 0xc4418645bf8b82 0x20b607c812e8b83 0x2032228c3e508a1 0x14842bf480d8492))) (q (q (w 0x20c6010835e905f 0x173e08385cf0265 0x1dc2419c5210a19 0x9241134835820e) (w 0xd842e0835c906f 0x9ea41cc3310b83 0x1e84166483b831e 0x169c2cc8734907b)) (q (w 0x89e0b582268e6b 0x20fe0a6814f038d 0x210612282470c45 0x155a421c10d0821) (w 0x10742bf48458492 0x1d9603c8764908f 0x136c424c37905e5 0xf541d0834506b2))))) (q (q (q (q (w 0x15ea425c4150826 0xa4c2bf484d882e 0x4b405083ac909f 0x214e050812c90a3) (w 0x3a42ac0d10259 0x1dc408485780ea 0x11ac2314811865e 0x1dc098485982a6)) (q (w 0x13402784c290b7 0x217e26284bc90bb 0x1602430c32f06c1 0x6b44254863898a) (w 0x216419784c30976 0xe4a425c5490a8a 0x219627e84ff0632 0x1944433c8150259))) (q (q (w 0x12402584c290d3 0xf1629083c490d7 0x1aca429c8530829 0xcbc436c6b50882) (w 0x91c168486f8f0e 0x110c326886690e3 0x219e437832f066a 0x21a2439c4cb0979)) (q (w 0x219e437833510ce 0x13c08380750ee1 0x8c0e2486990ce 0x1944434878e90eb) (w 0xa3c166465190de 0x70a434c5a70b32 0xcbc3264877833e 0x215e08388568c9b)))) (q (q (q (w 0x110c32688150262 0x21bc433804f0ca2 0x12541b784f08c9b 0x219e265858a8ca3) (w 0x19a2437c3210ad9 0x4b243cc5410a7e 0x1e3c024881510ae 0x152442c84c3029e)) (q (w 0x7dc28748578a8a 0x14f429d846290f7 0x151c2a5846290fb 0x1e8e21487a290ff) (w 0x1e4420a4881881a 0x21b217fc3d505fe 0xea420a47878f0e 0x11043b8486d821e))) (q (q (w 0x220e1ec80210eaa 0xd843c3c8570f0d 0x4c408581071106 0x1e1a441c64d025e) (w 0x41c42947878c9a 0x1e1c03b88570f0a 0xf6a326c8830c9a 0x892062c3e9018a)) (q (w 0x43c20843e983ee 0x103417c87a28f0b 0x8742c5478786c2 0x6bc0e148538b22) (w 0x5f40e148578352 0x5f400f81789107 0x71a442c1c3038e 0xe8c2064887809a))))))) (q (q (q (q (q (q (w 0xde41af48898852 0xa3426285909117 0x223e24f84fa911b 0xa2a448c28d059d) (w 0xefc2c84893821a 0x225e29086c2912b 0x116c3bbc4210eed 0xdf422a489988ae)) (q (w 0x1ec03a87f69137 0x4c40968047020e 0x227e1978414913b 0x1dca391c0770e45) (w 0xc7c04848a1820e 0x169c2cc870a9147 0x22960e484ee8e17 0x1dba453c5990e5d))) (q (q (w 0x103420980a50216 0x22ae124869e9153 0xf9c1f5832705e5 0x22be3c8812c915b) (w 0x1052458c01f0261 0x1f1420a48b3874e 0xd823e2c7910266 0xddc3c648b58602)) (q (w 0x108c179478d8d22 0x22e6211840c916f 0xd7245dc2930c59 0xbe41ac48bd80f6) (w 0x1a4403b87c2917f 0x230608381328f87 0x1e3a461c16303e5 0x1484427478f8c8e)))) (q (q (q (w 0x13fc0c484ae909f 0xcbc34848c589f6 0x1e3c463c693088a 0x23261dd82f28f1f) (w 0x232e1f383eb05e5 0xbca466c1af056d 0xc4c17948cf87f2 0x234e290850891a3)) (q (w 0x15ea46ac8cb07b5 0x7445748d7898a 0x23523c7c78f0c8e 0x1162457c339080e) (w 0x236645788d5066e 0x22bc46c83cf08ad 0x111434a86930f1e 0x1a5c19786910886))) (q (q (w 0x1a5c46584568f1f 0x23661a084ba915f 0x15241e7845510b2 0x10343c788af074e) (w 0x216c45448af8f1e 0x22bc34984450d22 0x236e32688af8f1e 0x1a5c3c683b311a9)) (q (w 0xd6446d864d067e 0x130a46ec78f0d22 0x7dc33d88df833e 0x198c34f85210a1a) (w 0x14fc2a4869d10b2 0x23541ce83a70a9a 0x110c34a87370846 0x1e3c34b859f11ba))))) (q (q (q (q (w 0x1e341ac450d91b6 0x1e2422286910842 0x1e3c46d850d0d26 0x236e21088b68a1b) (w 0x1a5c222869305fe 0xbfe286878f0c8e 0x1a4246ec2870cf5 0xbfe3c782ff117a)) (q (w 0x1a441ae801d1151 0x11541e88693088a 0xbfe286878f05fe 0xc44457833f0f55) (w 0xbfe286869705fe 0x1e3c32383030f89 0x143434a84430d22 0x1eb217fc2ff0f12))) (q (q (w 0x68c14443038216 0x143619a841487a3 0xcd4209478f8216 0x1f1624a84ec8f57) (w 0x1432457c1a1038d 0x191c40a80d50f22 0xd6240ac2ff07ae 0x205446348e1865e)) (q (w 0x115c1d8878c918f 0x1034010801906b6 0x111446386911152 0xbfc40a87890d26) (w 0x2843e1835c9153 0x22a4210878d05fe 0x1a4c22286910f12 0xd6a471c8c7102a)))) (q (q (q (w 0x1e463c881270042 0x1e343c888e30829 0xbfc32388a90842 0x1a4c22286910f12) (w 0x1e2a17fc8c7102a 0x6d43bf464786ee 0x1ec1b0477f8ffe 0x182e305800e8f13)) (q (w 0x1e2e16d821505b1 0x14e62c3821d0a71 0x9ba0abc157001d 0x1e3616c82d7030a) (w 0x4ba3c8c38905e5 0xcfc22b481580c2 0xb9c176840508b6 0x231e24a84f09153))) (q (q (w 0x1ae2471c09d0261 0x1d52472c6c7088a 0xa2a473c7f7088a 0x176c0aa48e98402) (w 0xb6c0d782d68bb7 0x116418b845691d7 0x162a477c42511db 0x11142fb48f18776)) (q (w 0x111435e48f38bf2 0x149c2c548f58d96 0x58401882f291ef 0x23e605080d88063) (w 0x23ee2d785bd0d41 0x104a47ec36f089d 0x1d7a47fc42d0656 0x16541664901851e)))))) (q (q (q (q (q (w 0xf8422549038b42 0x163a482c59f0b2a 0x123442c4907884a 0x242e1c284589213) (w 0x118e2a2854908c5 0xb32402c5b11009 0x12e4145490d8b6e 0x24460868415121f)) (q (w 0xd32489c1ed09f9 0xbca48ac4df06ca 0x233a48bc3fb07ea 0xe0c3c848cf87e6) (w 0x84c10e82848f23 0x12541f285589233 0x23400980389237 0x220c0e3491d8122))) (q (q (w 0x13c023835c9107 0x248626884ba923f 0x1ac1af49238652 0x249e0358130924b) (w 0x130a494c36509d5 0x2f41e5492b866a 0x24be0308128925b 0x23a2498c0bb0795)) (q (w 0xd9c22749338346 0x24de20b844a926b 0xf2a49cc2b105ad 0x1074225493b85ee) (w 0x24fe2b885a8927b 0xd624a0c49508e9 0x21124a1c35d003a 0x63416d494587c6)))) (q (q (q (w 0x250a4a3c1ed0a02 0xf7422b494986fa 0xd644a1830c9297 0x24a62dc8928929b) (w 0x25324a7c1390895 0xbcc32389518652 0x22e619588b892a7 0x255624a85b30aa5)) (q (w 0x1c0a4abc1110829 0x10a42c5470385ee 0x14a4219858a92b3 0x11641dc845a92b7) (w 0x257e210871492bb 0x258607b829b050d 0x28c4b1c09f0259 0x259e3be858a92cb))) (q (q (w 0x4c24b4c5ad0b51 0x24324b5c12d008e 0x914168496d8496 0x1cb60c0872c92df) (w 0x14d2104c1510411 0x11c429b453588e2 0x81e0a882068a6f 0x14ca0bcc14d02f1)) (q (w 0x544102453388e2 0x12b623684ac840b 0x136a258c46d0961 0x11b425744db88de) (w 0x21f60a9887c895f 0x14e243fc15310fd 0x54c2314539877e 0x6460a4819088c7))))) (q (q (q (q (w 0xe7a233c4670935 0x52c22f439f85c2 0x117e2da880c8297 0x1c9224dc06f115d) (w 0xafc16547258b72 0x203641f88848597 0x23f23ebc65d0fad 0x16dc386483f8b72)) (q (w 0x1d960a787648e1b 0x8a2442c43508ad 0x11041e548fd8586 0x25ce2de844a92e3) (w 0x13aa4bac443089d 0x137427549778b72 0x246e2da891a92f3 0x1e62496c3e11259))) (q (q (w 0x170c00047998f2a 0x62e280008b87 0x5522e2c5c902a9 0x17340aa45c98b96) (w 0xb962ec82e482ab 0x1722271c5e509c5 0x17a417245c98bd2 0x5562f3815485cb)) (q (w 0x22e1c5df0b85 0x53400740018bae 0x56e0ad800e829b 0x3a0a9c153001d) (w 0x544007414f829e 0x5660ac800e82a3 0x3a2e5c649001d 0x196c00745cd8caa)))) (q (q (q (w 0x176632b800e8baf 0x3a2efc627001d 0x17bc00745e58cba 0x1e0038168801f) (w 0x5a2005c00b02d1 0xb8c0a5400d801a 0x11c429c414b88ca 0xb2e2d882ca82d3)) (q (w 0x12ea232c4431229 0x12bc28045398656 0x2c00381508bcf 0x17be148875e8bd3) (w 0x2312313c0bd0791 0x92c166464989aa 0x4bc020811e8cab 0xab416c465781ea))) (q (q (w 0x25c10d80b68cb7 0x1976096811f0246 0x155a48ac4391215 0x137c275497b8496) (w 0x25fe26284ea92fb 0x163a4bec4c512f9 0x6b426d4981876a 0x12ec4c2c4c31307)) (q (w 0x262626f85a8930f 0x1cba4c5c01b0299 0x194098472f8496 0x263e2908954931b) (w 0x16a24c8c39d078d 0x34c09849938ae6 0x132426385da932b 0x79c14c82d8898f)))))))) (q (q (q (q (q (q (q (w 0x265e296858a8bb7 0x13f24c3c32f130d 0x8742c84999899e 0x267610e85349337) (w 0x47a4cfc25705ad 0x16424d0c12d01c2 0x119a4cec58b133a 0x10fc179417b82f6)) (q (w 0xee4478443d887a 0xb62233c99d087f 0xc4427d48f183e2 0xc6427e49a3862a) (w 0x118425d49a589fe 0x1d7e0e4875e934f 0xd2c01e80110001 0x2541cf85dd069e))) (q (q (w 0x1042000c3c70796 0x5ec2ab401181f2 0xf617285e30aa6 0x143204ac4cd0a71) (w 0x434096417b8222 0x143608887aa873f 0xa2229cc365089d 0x83c10345dd853a)) (q (w 0x1eae14582890bc7 0x26a618b831d0e71 0x246a4d5c31d09f5 0x2941d649ad8492) (w 0xcac45c89af8826 0x11624d8c2ed0846 0x46c07749b38f22 0xa2208dc2d701da)))) (q (q (q (w 0x115a4dac2990336 0x1d8a4dbc9b307ce 0x13444ce49b99352 0x26f611f85589377) (w 0x9e24dfc41d0899 0x10ac17949c181e2 0x7c416d442b885e 0x130c1a28982885f)) (q (w 0x17440c849838976 0xd94226415582aa 0x270e25287388ba3 0xbca4e2c4cd0975) (w 0xfdc17949c7894a 0x99c16d43f787fe 0xee419f870687ff 0x272626684fa8e0f))) (q (q (w 0x24824d7c9af0819 0xa842c749cb8656 0x28c10349cd8a5e 0x115a4e7c2850512) (w 0x87429b49d1884a 0x134c15a85908a6f 0x27563c8873893a7 0x163a4e4c7911391)) (q (w 0xcfc17949d7836a 0x276e081812e93b3 0x23da4eec4d70b19 0x1e8c4efc2f309aa) (w 0xfe422d49e18746 0x2796035812e93c7 0x261c4c182ed135d 0x1c541d889ae93cf))))) (q (q (q (q (w 0x279607c89e493d3 0x27ae1ac83131299 0x26ba4f6c3b10e29 0x216425d49ef864e) (w 0x27ce269858c93e3 0x27d61df83b50e29 0x27ba313c3e10c4d 0x265c17949f785da)) (q (w 0x4f422649978f46 0x279a4fdc36f13f3 0x147c2b649e7865e 0x8400b80ea93fb) (w 0x10ac2094017861a 0x26ee4dd82f293ff 0x132c4d4843f0801 0x27b61dc89ec8803))) (q (q (w 0x2712500c2fb06b1 0x14843a349c58652 0x7340e785c68e8f 0x73e19784ba839b) (w 0x15ea2e3c29d0509 0x139e290844909ce 0xd622bdc25905ad 0xccc1ae4a03862a)) (q (w 0x281e19d84fa940b 0x2122504c32906b1 0xde445f484986e6 0x25461738950917f) (w 0x132c4d4843f05e5 0x2836027812e9417 0x83c1024a0f86c2 0x284e25089129423)))) (q (q (q (w 0xda101c2030515 0xc141b04a158102 0x154e2908552942f 0x267250cc3a50821) (w 0xbca50dc2ed09aa 0x1ec4164a1d8682 0x2886079812a943f 0x4b2511c42708b1)) (q (w 0xc4c4704a25819e 0x27be21189ee944f 0x233c1f68423135d 0x26ee3be89ba9453) (w 0x1632515c52f0b1d 0xfe43be4a2d8a5e 0x162a517c45b08b2 0x14ac2c74a318aba))) (q (q (w 0x28d6295858c9467 0x233c1f984231365 0x28e61b888ce946f 0x219a51dc42108ad) (w 0x109444d4a3d8a5a 0x162c2b384fa947f 0x86416b4a4189aa 0x291610c858c9487)) (q (w 0x184523c10b025d 0x292e06481309493 0x1d1a23bc45d08ed 0x148c2634a4d8b36) (w 0xcf402b45238a4a 0x12641268558867b 0x24dc208424d8b36 0x149649b84128933)))))) (q (q (q (q (q (w 0x190a527c1a10981 0x4343304a5181e6 0x198252ac57114a7 0x25ca52bc6291202) (w 0x1c943064a59883a 0x296e12586768e4b 0xa2a52ec0cb0c19 0x1340a74a5f833e)) (q (w 0x1e941f28a5c94c3 0x130a3d2c4470cee 0x77c0e24a5d88c2 0x29961f2883e94c7) (w 0xbca528c0f514a1 0x1052533c439086a 0x83c1454a69821a 0x190a536c28914d7))) (q (q (w 0x29be337800d0016 0x13ec46bc52111ad 0x165c33788cf0cee 0x150c33a82e70b3a) (w 0x1ce433c84e10ce2 0xc7418b84df0ce6 0x11241b385f094e3 0x165c1ee87fd03c6)) (q (w 0x19cc538866b0b46 0x40c1444a7189be 0x17c40a2893494e7 0x1ff40f081e30cc6) (w 0xfdc1fc860d0cd6 0x168c2cb83dd0cde 0x29d626f867305ce 0xf620d84190079)))) (q (q (q (w 0x106626f84e10b2e 0x19ac1fd897b0c19 0x19940f086630832 0xc3c2cb83dd0cda) (w 0x29d433b852114e2 0x137c33987390cf2 0x19c42a18675062e 0x19cc280831d09c2)) (q (w 0x106618b831d09be 0x106420dc8e10ccd 0x70220cc313062e 0x1c537497b83c2) (w 0x165c1ee855294e3 0x29d627086668aa7 0x286a2a9c4930aa5 0x190a53bca0b0f46))) (q (q (w 0x12440dd81770b9e 0xec420683350966 0x13ec26682f30772 0x138433885530a02) (w 0x154453b86790cea 0x14f433b866f0832 0x238433384e10ce2 0x19c4270841a8aa7)) (q (w 0x199a20dc5530a86 0xbca2a9c4df1412 0x199c2a985cf93da 0x106420d867309be) (w 0x19c0e2441b8cde 0x10341e789ae8aa7 0xbb427086710a86 0x106c19b866f0e0e))))) (q (q (q (q (w 0x106c383840c9413 0x106450482f30762 0x13e42484a778cde 0x1d40e381c50972) (w 0x1044083864302ee 0x19c420d8707066a 0xec426f867309c2 0x19bc20c8a0905e6)) (q (w 0x78c0e14a0994ee 0x29e60cf828894ef 0x190a53dc4f70385 0x1c6402380a500f2) (w 0x27b419787150826 0x199c337841b0e0e 0x13e40e2441b9412 0x28260eb81c28e33))) (q (q (w 0x29f608380c10265 0xd8238cc4850e31 0x5e40e34a7f80e6 0x21f44624a819106) (w 0x19cc4e28373099a 0x2a0e337867109ba 0xdcc266847f09f5 0x122425d4373938a)) (q (w 0xc0423089f688ff 0x150c4f349c5868a 0xca423f84d1138a 0x106454183730602) (w 0x8c0e343738836 0x19bc1b985ce88ff 0xcbc4f443738832 0x22de1dc88b68b9f)))) (q (q (q (w 0x271620980a50819 0x27a61f989c9119d 0x4c2541c1e30389 0x15241848021003a) (w 0x199c27086710832 0x29c21b9c41b06e6 0xdfc22c44198cde 0x29c613182da8837)) (q (w 0x29be15682a914dd 0xaa4542c25d05ad 0x196e0f2865a950f 0xd741af833911a1) (w 0x234615482d68673 0x19da544c5bd0b51 0x2a2e1f283e110f2 0x1062546c06d0389))) (q (q (w 0x362547c2ad0552 0x5e21ecc02107b2 0x11844c24a918306 0x5c40e04985934e) (w 0xa240518284934f 0x2a560d784fe9527 0x47c09081b300ad 0x19cc1b485f0952f)) (q (w 0x27448f86429533 0x97413184189537 0x144c1da8534953b 0x2a863d18410953f) (w 0x1fe2551c37906b1 0x2072552c15d03ae 0x41c20a481d8a42 0x2aa619b8392954f))))))) (q (q (q (q (q (q (w 0x1664555c2450599 0x83c15e4aad8b4e 0x2ab61478aac955f 0x1dc2558c2370515) (w 0x27c0a84ab381aa 0x104c1d989d8956b 0x2ade18889d9882a 0x1eaa55cc0d10fa9)) (q (w 0x5340e34abb833a 0x1c45074abd829e 0x2afe06a8130941f 0x2402556c1371559) (w 0x42c41a4ac18276 0x2b0e03b8994906b 0x2b1630b80d10c15 0xd72563c7a105a1))) (q (q (w 0x130a55bc361156e 0x7242f74ac9865e 0x14de2c385369597 0x3aa566c1b509b5) (w 0x2840994acf830e 0x10c42094ad1820e 0x33c3aa4ad381f2 0xecc2094ad581a6)) (q (w 0x3624abc957075a 0x18c256bc0030012 0x7dc1e249019202 0x2b661d983ac878b) (w 0x222a56dc0c70ee1 0x260455042fd85fa 0xc32445c2e90852 0x2f441b498186f2)))) (q (q (q (w 0x200e03b8802906f 0xc3251cca39145d 0x83c1044aa1862a 0x2b7e07a812e95bb) (w 0x1c3e2d385990e1d 0x130a570c4a509f5 0x24fa19dc4bd0676 0xbdc1a74ae38b5a)) (q (w 0x2b9e1b484f095cb 0x104a29cc5b90a71 0x4b2574c32b0846 0x137c4944aeb81ee) (w 0x2bb626784bc9253 0xa22577c5bb0df5 0x2b341444af1821a 0x1a32566c33b097a))) (q (q (w 0x1a72579c6610a82 0x175a57ac60303be 0x2bde373800b000e 0x2be60ec81d3000d) (w 0x1a1400580070ee5 0x2bf6161877295f7 0x31c57fc06f0eba 0x4c2580c12d025e)) (q (w 0x2c160638b0380ea 0x42c57ecafd0c85 0x2c265808b05160f 0x702585c1070f75) (w 0x2c003814f029a 0x67403781c2961b 0x2c460a88892961f 0x1ef45828b0f029e))))) (q (q (q (q (w 0x704023898a961f 0x1eec580498b8386 0x95c5878b089603 0x95c5878b01020e) (w 0x2c3e0068afa9603 0x95c16181d31539 0x4a40dc8a929627 0xa0a58ac0c1020a)) (q (w 0x4bc0dc806f02a2 0xb4c0868b15160a 0xa0e5808b130c8a 0x2c32322ca931315) (w 0x19141444b01801a 0x16341df85348c8b 0x43c1454b0d8b22 0x2c006876e9627))) (q (q (w 0x262a58ac697000e 0x1d43b74b17821e 0x30408281329633 0x1bc03a815a9637) (w 0x2c660378b18963b 0x1dba58fc3df0d25 0x2372590c1050212 0x9ac161820d042a)) (q (w 0x8ac13548dd8cc6 0x19ea115c17f041a 0x198c0bb82c31642 0xd9c2264b2382ea) (w 0x1a6417b8692964b 0x215c144867a964f 0x198c58a82c3032e 0xa0c12d826104d2)))) (q (q (q (w 0xb0c12986629653 0x614595c67b162a 0x71c0e2819f032e 0x125423b4b2d8506) (w 0x6c434d84bd08ef 0x16941298b1503ae 0x2c8c34c817f02d6 0x2c8e0db8283025a)) (q (w 0xb0c10a82850cf5 0x6dc591866304d6 0xa0c115869f02fe 0x67c0cb8b2a8457) (w 0x43433d4b238506 0x8ac12d86630586 0x5fc59181c3025a 0x2c62115c283165a))) (q (q (w 0x4b4115825b820e 0x2ca446e422b8506 0x2cb433d817f1642 0x3043318b190586) (w 0xa0c11580c9018e 0xa0e10a82848457 0x23760c2817f0381 0x162a44ac8950a69)) (q (w 0x65c0e349d793ae 0x2ca626b8aa49647 0x2cae0cb84d30979 0xa22596c0750265) (w 0x4ba597c19310ae 0x32406380c10eba 0x2cc611582c1025a 0x294a141c20d0505)))))) (q (q (q (q (q (w 0x2cc411582c1057e 0x14ce44a853294a7 0x22561b3836f0d79 0x42c083810d0ee5) (w 0x1a1c32885f29667 0x16942cd868d0d12 0x2c145994651857e 0x8ae598822b057e)) (q (w 0x24d2598c7910a01 0x1a2249ac5a70b36 0x221c0994b339236 0xb0c3314b3580de) (w 0x2bfa393c7270cf6 0xb0c20c4aff80ea 0xb0c3424afb95f6 0x2c1a59bc00d0832))) (q (q (w 0x132c27e4b0781aa 0x2cee20e87469673 0x70403a817f02f1 0x1344064b3d8386) (w 0x4bc06880d515fa 0x2ae457f4b3f8262 0x241a59fc549167e 0x153459f4b41842a)) (q (w 0x2d1607988549687 0x4925a3c10b0ee5 0x2d2621c84590686 0x3a42ac10510a9) (w 0x2d2e03a806900de 0x1a5a6c0d51659 0x1d725a7c25f04ca 0x2d4603a8b190582)))) (q (q (q (w 0x2d0a5a9c19f1685 0x4345a14b559032 0x4b455a828a96af 0x2d5403a806f16ae) (w 0x2d325a1cb4316a6 0x1440a74b4d821a 0x225e44b86be96a7 0x2d5630385210c05)) (q (w 0xf425abc59b0aad 0xd0c02c4b598212 0x13c25adc089011e 0x3925aec5a50b36) (w 0x31c01580ed103e 0x207e03a88188057 0xa0a5afc29705ad 0x61c0724b61833e))) (q (q (w 0x2d96084812e96c7 0x6e45b3c1510515 0x2d4408682db00de 0x206640c87bd14a6) (w 0x4b2529c10514bd 0x2d460828a53156a 0x207c40c806f0c16 0x2dae082812e96d3)) (q (w 0x207c40c8b650c15 0x20665b48b6b16d2 0x474090834700ad 0x4b45a180d8823b) (w 0x4bc40c80db00ea 0x7c38d4347821a 0x2f44b848198262 0x163c13682d6903f))))) (q (q (q (q (w 0xa5c46e8b0096cb 0x294c1a34b698532 0xd1e1a3810512c6 0x252a5b5c26505b5) (w 0x2d8416b494b882e 0x5dc0e24b61852e 0x5bc03381be96db 0xff422b41bf83b6)) (q (w 0xe141c582f296df 0x6400f81c496e3 0x2dd63d1859096e7 0x104a5bbc19715d9) (w 0xe625bcc3350202 0xe4a1cbc39705ce 0x61427e439985da 0x2df61538a7296f7))) (q (q (w 0x266e265899b10cd 0x11525bfc49d09f9 0x132c2c64b818f22 0x2e16279858a9707) (w 0x162a5c3c5bd12dd 0xe341794b898a5e 0x2e3608184109717 0x6345c7c31d0961)) (q (w 0xcbc1ae4b918ad6 0xdfc036835c9727 0x1b742da8700972b 0x1da434a47df8fbe) (w 0x5145c3476991f6 0x2e1e11580e891f7 0x2e5e34683e30c1d 0xd8c3798ae50d81)))) (q (q (q (w 0x116c2a5805b00f6 0xf8c36d86770262 0xd3a5ccc3dd07c2 0x185422d82f706c6) (w 0x16c03d861d0c32 0x188c098854b07be 0xb0c1ee8b990c1a 0x1d403788229733)) (q (w 0x208e2a68131025a 0x208c11d849b15a9 0x2cfc33448238a9a 0xf8c30648239046) (w 0x126c2f24b3f8cee 0x2e6406780d30476 0x2cfc2d385a507c6 0x2e6e16182711046))) (q (q (w 0x34c11d849b0c15 0x2cfc5cd8b99019e 0x169c2d282711046 0x102c4c148238586) (w 0x2be40f082d70556 0x7c59181c5169e 0x4bc56b809d157a 0x14f442c853f0262)) (q (w 0x2cfe2a0866f0a76 0x2cfc02d8ae50eb5 0x19ac22d845706c6 0x19c4331860d1516) (w 0x208c29e854110f2 0xafc2d385a507ba 0x1a41ca48238586 0xc642584b3f80f6))))))))) (q (q (q (q (q (q (q (q (w 0x2d3e0838a248963 0x2e661ef83e30c31 0x2e6431183e10db5 0x1b141f286169733) (w 0x2e7612a82da9737 0xe5223cc2f708f1 0x1a425cfc2e905da 0x42c0a64ba18f12)) (q (w 0x2e6c3674ba3820e 0x15343aa4b9b9732 0x108c196840e974b 0x18841f086d8865b) (w 0x74c15782d4974f 0x2eae0da8b009753 0x1a7a5d6c0490381 0x1a542a0854d163e))) (q (q (w 0x21bc01b4b1f8e4e 0x8745c380ef0f4a 0xf7433584190436 0xba405c421d8456) (w 0x86c01b8099022a 0x3245c380ed025a 0x74c0ef8b05043a 0x2c7c16b82db03b2)) (q (w 0xb0c15f827107ba 0xda10ec8230456 0x7640ef87a58636 0x2c62437c2db0236) (w 0x4c45c3812d0132 0x115a58fc7270192 0x2c1458f845b10de 0xf7410e886f8456)))) (q (q (q (w 0x87641182bf04e2 0x1d8a411cbad0389 0x71258fc2e7122e 0x13ba5c3c1890306) (w 0x99c16b4bad83a2 0x4cc0de828a975f 0x25c20dec0cf03fe 0x67455a4bb185ee)) (q (w 0x1a4a5d9c2870512 0x10425dac6690582 0x67c48c4bb7882e 0x7b40f384189773) (w 0x7940f584189777 0x2efe2138740977b 0xb3a5e0c8cb08b5 0x22da5e1c28f027e))) (q (q (w 0x11143348bc587d6 0x190a5e3c64d0cde 0x21f25e4c0c1018e 0x11ac43f487d88d6) (w 0x118e235846290ff 0xcf21dfc3bf0a6d 0x35c56a4045808a 0x14de12b8a9c867b)) (q (w 0x256254ec0c91791 0x16c42f749598a52 0x17a600685e895ab 0x1d1a5e4c37915c1) (w 0x31c4c647478b56 0x2ca60b28b289797 0x2bea504c1971411 0x16d42284afb966e))))) (q (q (q (q (w 0x17462dc85d088a3 0x24b2573c4df15cd 0x16ac400492d8882 0xce61dc83389003) (w 0x2962445c2f11115 0x57c0154a59827e 0x2cde2d585a88057 0x15fa4c4c5b91311)) (q (w 0x11a42634bcd8b62 0x19562da8654898f 0x25ba234c4690a45 0xafc49f45238582) (w 0x25be2da844e927f 0x28a247dc2c111f5 0x168c2734a2987e6 0x1106220862689cf))) (q (q (w 0x14e22e8c4430ba1 0x1c1c19c45398886 0x2a960b28aa48c4f 0xaa55dc0091575) (w 0x15bc59b402b800a 0x110e2218988966f 0x17ba4c4c5af137d 0x51432a45ef8b7a)) (q (w 0x24fe2d8893e8cab 0x2162273c59709cd 0x2c3a4dfc48b0a36 0xcbc5ca4b0f8d0a) (w 0x2f3e14a8bcc972b 0x13744a04bd18d1e 0x2f4e21289c49283 0x169c1e4839d154d)))) (q (q (q (w 0xb5c0ec8a6e954f 0x1834314822b05b6 0x166c2278143027a 0x1d4393821d0b4e) (w 0xb0c13880690be2 0x15ae2b584fc94df 0x714115801f01b1 0x4bc04e8b4305b6)) (q (w 0x26225eac7270262 0xaac3148679027a 0x169c11582d7151e 0x76457d81df0be2) (w 0x9c439382c303a6 0x7842f886730e4a 0x1c9c10e85a703be 0x70a392c2c304e2))) (q (q (w 0x2f5e57d8a8f8352 0x8545eb817f0389 0x1c9c39282db05b2 0xb0c3358a6f04e2) (w 0x2bc079811c8e4b 0x2a9a057c0090552 0x169c1a68325043a 0x34433480bb0b4a)) (q (w 0x16c3ea811d8586 0x291416b4a6f8e42 0x131426486790556 0x16942cd85c509de) (w 0x19cc0e4866d0c82 0x76457d820b03c2 0x9c4161872703a6 0x291629e86708b8b)))))) (q (q (q (q (q (w 0x13c412684970cee 0x72410e85a50b36 0x1c9c16181e10ce6 0x16fc2e2824d84e2) (w 0x17402f86410cca 0x9c439381df0be2 0x11a4127405d8586 0x172420f85d50afe)) (q (w 0xaac33c84c9098e 0x166c11f82d7051a 0x190433282bf0b42 0x82c0f086730cda) (w 0xb0c0e981d915f6 0x9c06f82710e4e 0xb0c0ef85f1026a 0x37410e82710e4e))) (q (q (w 0x174055824d09de 0x8742d2859b026a 0x19cc0ef85f10392 0x1c9c09880bb03c2) (w 0x9c41618a6f15fe 0x19d41498a4c804f 0x10344c28679082e 0xbdc1ce8671120e)) (q (w 0x19a433b88a90792 0xb5c5a1821904be 0x2bec0f0821d0b4e 0x4c405d81d303b2) (w 0x2bfc41686290e4e 0x293202ec2c304e2 0x26142068675082e 0xbdc454839d0ce2)))) (q (q (q (w 0x2ec10e83c30792 0x19e414681e10262 0xd34192805d0556 0x20b43148027069e) (w 0x29bc2d285a715fe 0x76457d87250c1a 0x19dc138872703a6 0x2c1c334405d8586)) (q (w 0x2bfc097813100ba 0x176161827114de 0x17443c82f71489 0x20b43148027069e) (w 0x169c2d28a6f15fe 0x9e161860d04e2 0xf2c17a832f0f11 0x4c405d821d0b4e))) (q (q (w 0x1341808a8080bb 0x19a406a8afd141e 0x4c4097872100ba 0xb0c01386670eb6) (w 0x304584402784e2 0xfec01b821b01ca 0x8ac4378b0505ae 0x74c0ec8afb004e)) (q (w 0x1c9439382bf03be 0x47457f402784e2 0x9c5ea875b00b6 0x2bfc3ea82c304e2) (w 0x9e138802717aa 0x116202ec32f156d 0xdbc335845b0c4e 0x77c0f085f10ce6))))) (q (q (q (q (w 0x17e1b1866f038a 0x2ae0ef81e11531 0x17c33380dd97aa 0x9c16182710e4e) (w 0x1c9c06e802680bf 0x2a4206ec2c304e2 0x4ba06fc023090e 0xd7c01181311536)) (q (w 0xb0c02f80dd0cce 0x2eaa02fc02706c6 0x1e2c27f8501031a 0xda433982db05b2) (w 0x1d6c03480ab0be2 0x19bc013836300be 0x9e16182710e4e 0x17e12a82511601))) (q (q (w 0x9a055c2930e8d 0x24c409940dd969e 0x1a6410e85a705ee 0x134395869302ea) (w 0x70c0e281730ede 0xafc06e8b19004e 0x22f44c08788823b 0x93408e8690849b)) (q (w 0x1dbc02680510e56 0x7140e1817502e6 0x9c15f80dd1632 0x4762d383ca81bb) (w 0x93e236846f09f9 0xb6a161c78b01b9 0x26940ba84af04b2 0x6a40da81c109fa)))) (q (q (q (w 0x93c1618b01004e 0x152c552430181ba 0x1b0c17b86f48793 0x96426783c8883f) (w 0xb0c580830105aa 0x2e7406e824f004e 0x1fe206ec0dd004e 0x2b72161c17502da)) (q (w 0x1400c823d0a8e 0xf262a080268603 0x2892234cae50d25 0x2ec4b8448781e6) (w 0x9f62d0827c892f 0x542263c36512e9 0x7140e18173009a 0x2e8a264c0a31632))) (q (q (w 0x8f22dfc02702e6 0x1a6424a85bf137a 0x1a7c10e859b0a96 0xf2406e869b0992) (w 0x18b21e4c2bf004e 0x1344c544c98272 0x34c067876f0b7f 0xf2615f80270792)) (q (w 0x47417a82f71741 0x70c0ba80510d32 0x1a4c58c876f038a 0x2ec06980d7019e) (w 0xbd615f8027043a 0x11e22e2c3c90266 0x152c0134479892a 0x1a642a684688b93))))))) (q (q (q (q (q (q (w 0xda401385a70b4a 0x172415f87a70d22 0x171402d80690bea 0xafc34d83c905ea) (w 0x33c0a740dd81ba 0x17c03a865285eb 0xf2c17b87f68793 0x11a605d80cf067a)) (q (w 0x18122e2c2db01b9 0x41c1e445d5926a 0x8d416c812d0352 0x7140e088230b8a) (w 0x24ea06ec0dd004e 0x1bc56f43c98b4e 0x4c4023814c8c83 0x8c40b987d5025a))) (q (q (w 0x37601380dd0b8a 0x4b2118c1070f4d 0xb4c2c645c58192 0x3740e48b5c85a7) (w 0x33c0698abc8cdb 0x1ec3adc1310e4b 0x1c84069800e90df 0x34c3fb49318262)) (q (w 0x24d643781310e42 0x24ee2fd83690d69 0x4c4097823b110d 0x24d211dc02700de) (w 0x3a443c93106d2 0x8f2498c369169e 0x289400680a304a2 0x1fdc4bac0cf126b)))) (q (q (q (w 0x1d40dd89310d72 0x8ec013886f110e 0x3740ec81d303be 0x2c644ca876e90df) (w 0x24c60348130910f 0x17d41b482310d21 0x21bc44380cf1262 0x8ee01382bf0476)) (q (w 0xb5a418c0791061 0x6843ad486f8556 0xcec26d475b8372 0x21fc3ad8887897a) (w 0x1bc424a86fc9303 0x13944c080dc932b 0x11a411e4981804e 0x1bc03a807b0376))) (q (q (w 0x374013821d0b4e 0xb5c155898088d3 0x21743b7498182c6 0x4c409780cf01a6) (w 0x231c34f49bd90fe 0x16942cd89810d32 0x8ec06e81c9057e 0x260601385410a96)) (q (w 0x2af2522c2b70b1d 0x2be40058a4d801a 0x1732537c1d303b2 0x17a40068a6f08d2) (w 0x9c2a58af90016 0x3740ec81d31302 0x1b8446386ea88d3 0x7242d2859b08d2))))) (q (q (q (q (w 0x15042a5823b01ba 0x28c11e4469804e 0x2c640dd80cf144a 0x9c15f8469137a) (w 0x8ec33640a381ba 0x2c00685cc88d3 0x19b60ec81d315f2 0x17924c0c83f0da9)) (q (w 0x16942cd85cd118e 0x152c11d80dd0392 0x8cc11a8b350a82 0x8d458180270146) (w 0x19b211ac0270146 0x8ee370869904a2 0x28c11d849508d1 0xafc01380dd0a96))) (q (q (w 0x74c128800c88d3 0x8d423486eb0d3e 0xafc2a080a3030a 0x1792051c0dd004e) (w 0x1bac003800b001a 0x74c1288259046b 0xc41c4469830a 0x26064c085fe918f)) (q (w 0x1b424dec3350981 0x47254cc6cd0a42 0x1cac34982f7043a 0xafc2e48699004e) (w 0x47405d8132823b 0x1a6c1268691023b 0x9c39585c90146 0x4743c1472b857e)))) (q (q (q (w 0x9c39581330e4a 0x41c55e411d857e 0x47608e810b023a 0xbdc08389910151) (w 0x1a4411e8693042e 0x6ec06781fb0a9a 0x169c08e8b1900f6 0x172434c8027043a)) (q (w 0x1a6c0ee81d7162a 0x2a615f80dd0146 0x8fc11e81f504f9 0x874149852116ae) (w 0x3c434e81c7031e 0xafc2a0869f0c5a 0x5cc2a380d30266 0x4760548075004e))) (q (q (w 0x266c265840b0975 0x75c58a811d0d42 0x374051869b03ba 0x1d4099887f057e) (w 0x47601380a901a6 0x4720fdc4f70975 0x1d4069813301f2 0x1762054c0270152)) (q (w 0x4bc03a81bb12ea 0x7640e980270f72 0x37405481e10dc6 0x24d42ec411d8146) (w 0x74c03a81bb024e 0x6ee0f086e303b2 0x78408e81070bb1 0x87605480dd0146)))))) (q (q (q (q (q (w 0x8740b9875b038d 0x37405480270376 0x474085811d0146 0x28e218858e804f) (w 0x702054c219120d 0x27452f40dd832e 0x6ee3d1858e823b 0x87614c82971601)) (q (w 0x9f626b853313b9 0x2b9a15fc4250b21 0xf8c1e445c9892a 0x17e235805e8e57) (w 0x1bac37385210dd9 0x1db42908af68eb7 0x1c005800d0bca 0x2a4c2f247838eb6))) (q (q (w 0x2c0068152926b 0x17a24bac46b000e 0x340a6499183f2 0x180c1b486be93bb) (w 0x1bec29086f69537 0x2b760818a78954f 0x21d603c887506c1 0x2b9613281d905a9)) (q (w 0x15b422a83190959 0x12b418c8a0295fb 0x285e03c8a169407 0xd6a57fc19f0c89) (w 0x27ea1adc7ff091a 0x1132246c5a70b36 0xa8c14449fb827e 0x71a583c28b1322)))) (q (q (q (w 0x67c1424b0980ce 0xa2c0238856966b 0x2e860b981c696bb 0xa2a5aecb5d0509) (w 0x7fc5894bab813a 0x2f56435871a9627 0x12f2276c4c509d9 0x20025ebc8870362)) (q (w 0xf8c4aa480187c6 0x2f6e0ec89a697b3 0x2532000c2f70001 0x61c08d4bdd865e) (w 0x2f6a5efc2db08ae 0xa841434bdb833e 0x9c1a3860e97c3 0x1114470861497c7))) (q (q (w 0xbec4704be58c2e 0x116c3264be785e6 0x2fa41898be497d3 0x108c30d842105e6) (w 0xbe44704be58c9a 0x108421182f317ca 0x186c3bb864d0c36 0x1e3c56242f98c9a)) (q (w 0x185c30d88d501aa 0x10241eb812c91ab 0x1084179831111aa 0x185c326861b0846) (w 0x2fa417c8615088a 0x193430d84231196 0xbe430a84450c2e 0xf0c06a8ac485f3))))) (q (q (q (q (w 0x33c069860a87af 0x1f4e26f87d291ab 0x186c005800d0c15 0x53a562c61b000e) (w 0x1fda5f2c00d000e 0x1ae4006800b000e 0x9ee013827a97d7 0xabc4ba814f10e5)) (q (w 0x1c8c2014bed8556 0x13ec0f884530726 0x11bc12787950ada 0x11c417782f108da) (w 0xaac29f800705d6 0xe4a5f7c2d7055e 0x13ec0f88453141e 0x93c3ca830d0ada))) (q (q (w 0x11c4177846d08de 0x14f45f6800b05d6 0xb5c15782ab0a7e 0x2c2c201430d97de) (w 0x1e542b684fb08a6 0x11c4178846d08de 0x14fc186800d05d6 0xc3616b82ab055e)) (q (w 0x2022201c717135d 0x7b459c48098ae6 0x13f2186c30d094e 0x158c2af84cb05a6) (w 0xa742c642d3861a 0x2fb61278b00861b 0x1dc25f7c5b50b51 0x2fc6005800d000e)))) (q (q (q (w 0x2fce2ef813d001d 0x2fd609e81390bd5 0x494090804300ad 0x2fde005800e8087) (w 0x17325f8c6d317e1 0x1b84005800d000e 0x2bde0068af697f3 0x9e2571c02715c5)) (q (w 0x640964bfb804e 0x9e401f819097fb 0x1f8a0c8c02704ee 0xda13cc7690a5e) (w 0x1be2041c31b0106 0x245a5ffc5bb0b6e 0xfbc36386310872 0x30060ef82d88873))) (q (q (w 0x300e01383470cfd 0x29da602c3bb0809 0x79416c4a7780d2 0xbdc270834e83cb) (w 0x30260b781c4980f 0x2c14605c0f50ea9 0x302e605812e981b 0x2d72607c06913b5)) (q (w 0x3ec3aa4b5d833a 0x304607987ba81f7 0x15c43668a99101d 0x1a40974c138da2) (w 0x305e0d081c2982b 0x271260cc0730385 0x3d440a4c1b865e 0x307e1978942983b)))))))) (q (q (q (q (q (q (q (w 0x1052610c0750ea9 0x308e1d5851d0972 0x252241ec53b1079 0x9c1664c25865e) (w 0x30a614885b1184f 0x30ae0ee81d70c9d 0x116a616c0270b51 0x10d45b84c2f86fe)) (q (w 0x30c622d843588ae 0xdf430b81450d89 0x2743aa88310e46 0x231c6148131025e) (w 0xf0426e807b0d96 0x1e82619c5430d92 0x1a4c6198c358a76 0x12ec27b88749867))) (q (q (w 0xcbc126cb93049a 0x13743658c3780f6 0x30e636488590782 0x15f40c7845d10bd) (w 0x209440b82771826 0x16c42b88575004e 0x11cc36681f70522 0x19a46198c39102f)) (q (w 0x3c441d485f8d26 0x9c098812f101a 0x1a0461486929077 0x185c60886309827) (w 0x17e43aa81410276 0x30ce034807500de 0x185a61cc04d0ea9 0x18c43aa8137160a)))) (q (q (q (w 0x4bc04e882d0216 0x1a4c6098c330262 0x3045104c13986a 0x216461b89e69443) (w 0x1bc5858754986f 0x1e4c0974c3b80ea 0x1acc61d893f160a 0x91430b8575186e)) (q (w 0x1a4c33486811852 0x4bc0788bfa8f27 0x1a0433481f71866 0x1e4c34082910ae2) (w 0x30a23c9c6cd0d26 0x205c3c9493f848e 0x1a4c334885f1826 0x2dcc61c47938d02))) (q (q (w 0x18c240bc09d0386 0x50409d8617181a 0x30cc098812f013a 0x27064e0812e90bf) (w 0x193a606c2ad0c9d 0xb6416d82ad04c6 0xdc44a84c13950e 0x30de0b581c09867)) (q (w 0x2a1c0ec81d30c9d 0xbb44f74c399826 0x30361548c0c93df 0x204c11181a9186d) (w 0x88e16c82db047e 0x4ba61bc18f04f5 0x25ba61dc0f11876 0x1b1432686cf1736))))) (q (q (q (q (w 0x1ec57386b2987b 0x1b2436584950392 0x140c2d688291076 0x1b2c0ef85f90a86) (w 0x1a043c9857103c2 0x2bc58e882c9077 0x20ec1498631187f 0x74c32781df0d02)) (q (w 0x126a41dc79303b2 0x30447e875502d6 0x1ec39181310176 0x12e424848fd8d66) (w 0x200c50b81c70962 0x4c406c83d9003e 0x19a429e88fd0e42 0x1acc03d84dd0d92))) (q (q (w 0x7640f086cb09be 0x20ec36681f70f26 0x2fea47ec6810cd2 0x30fc3274a179876) (w 0x21f440e86ce9877 0x15d40dc888708ba 0x2b8c4e081d303c2 0x9c61d86310526)) (q (w 0x7640e981df0ae2 0x7dc3c981e10d96 0x1a04334883b0d9a 0x304c111481d91fa) (w 0x7dc41dc575004e 0xc2247ec6810d9a 0x150c59e49c18622 0xb6c61dc2bb0352)))) (q (q (q (w 0x15d4609cc1305b2 0x30fe3c9881d0f16 0x30f636283671879 0x15c04b8427023d) (w 0x30f4620c8a9025a 0x17e4359875501e6 0x714034807b00ea 0xab40bf82651046)) (q (w 0x310e16c82db181a 0xb643c585751876 0x1e4c40e8c3f05b6 0x9c62182229877) (w 0x1a0436681f70aea 0x1e4c40e8c3b11fa 0x1e2c60942238cd2 0x3cc62086c491fb))) (q (q (w 0x1d42fc87550286 0x99441181c500d2 0xb6c60682ad02fe 0x17e2609c61705b2) (w 0xaec09a885700d2 0x304e30b8c130c62 0x1e2c16c857511fa 0x23f63c98223103a)) (q (w 0x15d4609883b0d01 0x88c40e878b05b2 0x23f436681f70f26 0x185a111c6810cd2) (w 0x1a441647939556 0x193a41dc5f9103b 0xb5c0ec81d3041a 0x30f42fc420d85b2)))))) (q (q (q (q (q (w 0x128459c48fd8d66 0x39400a88209557 0x208610a821b01d2 0x2a42609c9a50f45) (w 0x132c27f4c3b8036 0x245a61fc37d187b 0x16ec1684c418682 0x311632384549887)) (q (w 0x30b2623c5bd1785 0x12c3aa4c498ae6 0x2b4c585882d160a 0x4bc06087569897) (w 0x312c3684757825a 0x1a0401387930446 0x115a3c9c6930cd2 0x31364d98c4b87e6))) (q (q (w 0x16ec36286cf0d96 0x313e36385bd0b6e 0x31465108b051815 0x313c3c9885f1075) (w 0x3cc3aa47938d26 0x2c14628875700de 0x4c440b812e8eaf 0x4c40798c20902f)) (q (w 0x25c090483b825a 0x1bc3aa883b01e6 0x1e4c146882d00ea 0x21c1de8124812f) (w 0x21e22b845916e2 0x2402092c0271011 0x7243498681012e 0x1b145b786ce8f27)))) (q (q (q (w 0x1a4c3c985bd0b6e 0x11641fa8b708f27 0x20ee362880988ae 0x1e4c42f813f0bf2) (w 0x25c31886930d8e 0x104400c88f88f27 0x23e6078812d025e 0x185c12281370591)) (q (w 0x19a401381c90f26 0x1a0404b8631051e 0x9c41e42c98d26 0x1a0404b8631051e) (w 0x23e45fd47938d26 0x1b342b981f7142e 0x18c414786690f26 0x1e4e3498681012e))) (q (q (w 0x219c2c2855b09f9 0x14b42ae8b8091f3 0x1b3c36588f90b1e 0x16f42db85bb0d8a) (w 0x1a4c11186d10d8e 0x20ec30b42c98592 0x217c09b813f0bf2 0x1a4c36382c90f26)) (q (w 0x1b4204bc0970c62 0xb2604b8223084a 0x1df432689fb0d89 0x1b1c27f89a506c6) (w 0x1c423c9c631082e 0x209c412883b8ae6 0x1b4242fc551004e 0x23e604b82230862))))) (q (q (q (q (w 0x18c40138bc30d89 0x724349868111f2 0x202c36249018592 0x23e4318828f004e) (w 0xb243d086930d02 0x1b2c26587928593 0x25c11186d110be 0x193416489010d02)) (q (w 0x1b4421288f90d26 0x1d8a164c0970446 0x1b3c365877d07f2 0x16f42db85bb0d8a) (w 0x88c36886c70592 0x163a04bc0970d26 0x1142164c2ab1486 0xdbc61c86170286))) (q (q (w 0x18c2228c4170bf2 0xb2420b845113f2 0x193c32686c506de 0x77c2fc81d303b2) (w 0x1b3c0f086cb0b66 0x114626f84ee8593 0xaac16480a905ad 0x1b440ec81d30c9e)) (q (w 0x163a054c0970446 0x63459c42c98432 0xaac16482d48f27 0x217e3c982da9017) (w 0x98c034807b11f9 0xabc32782db102e 0x193c53886170272 0x18c4054880b055e)))) (q (q (q (w 0x25c11186d10562 0x2a404b82d90d8a 0x22a459f81c49017 0x193c538817f0f26) (w 0xb644768459055e 0x1b44405878b05b6 0x202e05480970446 0x29c430b8b9b129d)) (q (w 0xabc158864f0c62 0x16d432684170556 0x1b3247cc6cf0d8a 0x23e416c48fd8ae6) (w 0x2a404b82230da2 0x1b4440584251016 0xaac51540a98446 0x7640e9864f1017))) (q (q (w 0x240626e882491f3 0x253e16986cb0aa2 0x253c6168573104d 0x253e16986cb0b72) (w 0x2dac4fcc2af0c9d 0x1b4447c878b05b2 0x23e605480970446 0x193c13284ab0ad9)) (q (w 0xfe415582af0b0e 0x253a2c3c6c70efa 0x193a4a7c6c50c9a 0xb6416b81d304be) (w 0x23e44a7858715ca 0x88c36880970152 0x21ac55b40978d02 0xd1417940a98216))))))) (q (q (q (q (q (q (w 0x1e42111c4ff0ffa 0x116c36385878842 0x9c13b48f988ae 0x9ea4a7c1f704ef) (w 0x108c46749fb8ae2 0x28ae1498124942f 0x1d8a5b7c25f05ad 0x233c22d4bc3919e)) (q (w 0x313e07c812c9843 0x27e2628c52d1091 0xe3c22c49f98556 0x88e1dc822298a7) (w 0x119a1dcc1e70d95 0x109422c84571882 0x31561be85009883 0x259a62bc77d08ad))) (q (q (w 0xa34092496789a2 0x18c409f880498b3 0x9c32a86170eae 0x1b3c34082910d8a) (w 0x1d5e2b88a888cab 0x1d5a32ac6550da1 0x151c04b4757804e 0x1a04148874698b7)) (q (w 0x5c4304c5d8d9e 0x1d9417489ed016a 0xcbc26189af0826 0x18c42a588590782) (w 0x1b3462e8417083a 0x19343ab80970d8a 0x185c62d86810d8a 0x1b3c32a823f0496)))) (q (q (q (w 0x13644e340178da2 0x2e2a05ac4ff0a02 0x2d605a84d9870e 0x19560f781e90c9d) (w 0x1a4c04b8541002d 0xf0426581ce802f 0x73e04b854b10fe 0x1e4a3abc2150b19)) (q (w 0xb0c0e0476583ba 0x1d5e10c87568587 0x9c0e789931055 0x16f432682210d02) (w 0x1a4c36580970d8a 0x2544cb4017802e 0x20ac41d86c8839f 0x88434080270a96))) (q (q (w 0x25c36285bd0c9a 0x140200bc0170d26 0x1c4241dc49f071a 0x252c4aa4993804e) (w 0x245c47c494b8e8e 0xb3412586171362 0x16c400b80270d8e 0x1b3c34986810522)) (q (w 0x24c247cc0970a8e 0x92c2fc86170192 0x1b2c56a82cd03a2 0xa442d8802711f2) (w 0x1b3c34986810da2 0xa444fd48f9812e 0x25c2a088f8938f 0xf0461f86ca91f3))))) (q (q (q (q (w 0x30aa5c5c6c909ba 0x13745c586cb1336 0x152c21285a90d92 0x1a4c2db8017004e) (w 0x151c36685730d9e 0x2e2e340809711f2 0x2e2a254c4a905e5 0x115a5c5c0970a82)) (q (w 0x25c2a3842508ce 0x132c61fc8f9002e 0x1a440b48f991f2 0x1f140e481d10bf2) (w 0x152c36488f90d96 0x168c2cc8693012e 0x30fc26286cf1716 0x115a2d1c0970a82))) (q (q (w 0x23e61c28817919e 0x285e22c8a1708b5 0x1df247cc8f908b1 0x2e2e51788f90716) (w 0x185a61fc0f90e81 0x23e41fe85f90282 0x1d2262dc4570d8e 0x4ec30b85f916e2)) (q (w 0x108c31882f3026e 0x317636384270842 0x17e409d80f90c61 0x1d4636388090ea2) (w 0x18c432b833d189d 0x185c2028137077a 0x318609d863098bf 0x5c2d182210ea1)))) (q (q (q (w 0x316c62f80970d26 0x5c04b88ed08ae 0x5c62e85a30d26 0x8f200bc5a30d26) (w 0x168e107815f1042 0x95432789f903c9 0x1d4604b801704a2 0xb5c16d81eb13f1)) (q (w 0x18fa3a8c0170ea2 0xb32410c63b0a42 0x7d43894c5b848e 0x2c1e0818b068e27) (w 0x71262ec7470ce9 0xb841e64c5f80f2 0x1cc4414c6385ba 0xa24557828a98cb))) (q (q (w 0x67c5844aaf833e 0x6d40d78b7e9613 0x31a603c81c698cf 0x22542fb83650c01) (w 0x123620e848c912b 0x1402635c5ad0dad 0x7be1c084a703de 0x1832636c1d50385)) (q (w 0x184252dc84114b6 0x2bb2455c8411156 0x2c5f24c6f8336 0xbcc26a859097cb) (w 0x1b9c57b44d5887a 0x31c62b786cc95ef 0x3ea554c9a51551 0x15409140fb81fe)))))) (q (q (q (q (q (w 0x2c4c88be080ab 0x44408787f681ff 0x1c0068bf697c3 0x1bec2b8868897ef) (w 0x31d62b986be98e7 0x48202ac2b500a9 0x17b2059c0b30566 0x51c2f64c77851e)) (q (w 0xf7c2ac4c79827e 0x47a2acc5bd048e 0x91c11a4c7b8e0e 0x342ef4c7d8832) (w 0x2c3a63fc00b000e 0x24ba640c2b50566 0x342ec492f81ea 0x18ba641c00b000e))) (q (q (w 0x11744074c85827e 0x321e0da84fc901f 0x2f92644c5730cf5 0xabc13e4c8b834e) (w 0x16e42d786fa991b 0x32461558a84991f 0x324e58785710cbd 0x32562b985710dfd)) (q (w 0x3254347856f0d15 0x325e42c8094992b 0x79264cc29304f5 0x51434d4c9b8532) (w 0x1b8c6414c9d8c3e 0x327e17b86ee9907 0x17e2650c3e50d19 0x2fda651c6170286)))) (q (q (q (w 0x50c2f64bf78bfa 0x31fa5facbf50c12 0x792652cac50272 0x328430741e5855e) (w 0x329e20e863c9943 0x32a631283e10da1 0x2daa653cca70e01 0x9543b04cab83d6)) (q (w 0x185409c862e8ec3 0x187c09c8638995b 0x2b1409c8634995f 0x246c35d4ca5994a) (w 0x32c630a86c10d7a 0x180a646c1631919 0x2772659c6bf06ce 0x27ca4eec00b000e))) (q (q (w 0x2ccc34349f3855e 0x14cc4f94b338d1a 0x320a299c2af09a6 0x16a24f9ca87055a) (w 0x23f43404cb5992a 0x143456c817a996f 0x32e60a784c282f7 0x31fa65dc56f0cbd)) (q (w 0x260c4d74c7f8c6a 0x2c3a65ec2ed0656 0x3d43d64cbf985a 0x183c1f086808f5b) (w 0x28360308a0c87c3 0x32b2660c0d31319 0x183a221ccaf0886 0x321c16c4b339666))))) (q (q (q (q (w 0xc6c01c4c8783ce 0x2cda01cc089011a 0x17943b9876d004e 0xab43db4cc38bae) (w 0x20e00980828f6f 0x23521ebc0cb07ad 0xa9c64048d58192 0x19b6370866c9903)) (q (w 0x3232603c445180d 0x58c2994cc585a6 0x272617789c88a67 0x2ba180c01b0601) (w 0x98c5ef40af82c6 0x1f162d987c497bf 0x1fe20bdc00902f5 0x58c13e47f9849e))) (q (q (w 0x6f608281bc84fb 0x155a2d1c2150b45 0x16ac2aa4cc78b6a 0x332e16088709993) (w 0xa2205ac1650169 0x15bc4b44ccd8816 0x6222800092d3 0xfa258fc2eb163d)) (q (w 0x13743e243e9804e 0x5ee0bd8c948f8b 0x311a273c59d09cd 0x16dc6654c47804e) (w 0x88e12782229997 0x32f205ac1e90169 0x12c4ab41e9812a 0xa1423785e8997b)))) (q (q (q (w 0xe623fdc7fb097a 0x34c17a439985d2 0x6465e8b6705eb 0x434097812d144a) (w 0x333e0d68be496cf 0x33462f981430c1d 0x21ba5cec1eb1739 0xbdc33f486f84a2)) (q (w 0x15cc2f94cd38d0e 0x183a66bc60319ab 0x336e3108cd98ae6 0xa1266ec25116bd) (w 0x2574202422f845e 0x22a41ca895d88b6 0x33865cb868099bf 0x1fa4098808105b5))) (q (q (w 0x32fa040c0c904ae 0x20401b4cbf992a 0x2c7c3f481310026 0x4c201bc7610192) (w 0x103a040c0d30602 0x338e085812f0096 0x2bda672c255197d 0x1162673c299052e)) (q (w 0x245c22d44038806 0x115c1fa89b299d3 0x333c4c885c699d7 0x2c363da8b0d09a6) (w 0x2472676cc630d49 0x221a451c45b1146 0x10943c04cef836a 0x33ce212845899e3)))))))))) (q (q (q (q (q (w 0x54267ac4250f29 0x67c3fd4cf783fe 0x17cc41f86828ff7 0x1a0a67cc0270d12) (w 0x1af267dc68107be 0x1c1638286ef09c2 0x1bca67ec9e70b52 0x1a3437c8cff9326)) (q (w 0x325442c8cfc9a03 0x34162908bd89a07 0x263a683c5210c49 0x1a2c3448687172e) (w 0x342601386810d1e 0x1a2c3448d050d0d 0x1a3430786810d1e 0x17cc246862a8d03))) (q (q (w 0x9c34786890d06 0xa640cf8886891b 0x1a040138d029a0b 0x1b5427086b48d03) (w 0x342e27086c29a07 0x1484686c9c50bad 0x16062c0857d082e 0x74c0ec88590ff5)) (q (w 0xb623fdc8591a0a 0x152c42c87fb1a0a 0x32fc26e8c828ff7 0x76416282510476) (w 0x123467e4cbf83a6 0x152c0ef8859192a 0x343e42c84bc891b 0x702688c1a9036a)))) (q (q (q (w 0xaec0d48d1102ea 0x1236246878b05b2 0x8d43c189550cd9 0x32fc16b82a91906) (w 0x74c0ec848d1736 0xf7c4aa4d118a96 0x2fc411a87830cda 0x267c61c8a8713e6)) (q (w 0x7640e9854b1a22 0x1b845804c39891a 0x3394641854b09ba 0xb6416d82ad04aa) (w 0x1fec2468c390f16 0x193c1f18730891b 0x8ec3d88ac51906 0xb5c11f825108d2))) (q (q (w 0x34140e981d9058a 0x341211dc54b10b2 0x95c16b854b10b2 0x17c682423b8476) (w 0x8ec16c82db0532 0x152c6848cb480bf 0x231c55e423b80be 0x8ec382807b0e42)) (q (w 0x152c65f82d70102 0x2c74523423b80be 0x8ec5a780810bca 0x32fc16b81d30576) (w 0x2f62040c05f0a96 0x2b1464182350f06 0x2041548c0d0cda 0x74c0ec8cbf05ae))))) (q (q (q (q (w 0x1a22040c05f0a96 0x8ee347868b131e 0x1c14234c073118d 0x9c38885d90b52) (w 0x3ba11dcc950476 0x1c12077c45b0f4a 0x1a1c01385a912a6 0xf741fa83fb0476)) (q (w 0x168c06180cd01de 0x325415d81670436 0xb5c0e981df03b2 0x252c57b40c384ae) (w 0x27cc3d8866d0f06 0x76424680c30552 0xa3402f854b03a6 0x206040825705ae))) (q (q (w 0x1be4379899315e5 0x3254110854b0102 0x17c340408180be 0x152c04082db04ae) (w 0x7843c58bec80bf 0x6a416140818ec2 0x5940f382d9036a 0x1b4202fc05f0102)) (q (w 0x1e72061c6dd07be 0x151c02f40cd855a 0x1bf42b7870080bf 0x95e0868a788477) (w 0x183c3418a650be5 0x17e2a6805e855b 0x1bd2161c25111a1 0x954586448d9a16)))) (q (q (q (w 0x17c14e8cdd05ae 0x137434345a38a8e 0x15cc4c946818d12 0x76457b8b0f1906) (w 0x168c43782db0cda 0x19b62a3805f1752 0x1c442b9854715ed 0x2c3c6418bf9004e)) (q (w 0x19b412882550f3e 0x2fc22d1c5a300be 0x19b6327823507be 0x1cc6587857315ed) (w 0x1bc43c1c5730d0d 0x1a0c2b986d88f3b 0x1ec620b87148f4b 0x1bdc3fdc5730d11))) (w 0x234626e8980918f 0x1be436583df0dad 0x26062b9868c9297 0x9938dfa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943730260033700543557558457627852834),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,14765670557),(11,117660630597718),(19,516155),(21,828755250638954631),(24,954875282531164297),(27,1085491218207924377),(28,53198934853679317580349574),(30,1427417853996346823380293926303540348698820674),(33,66498447197157976588845200),(34,111611974123661),(42,9335043388333347782801),(46,125358218363022),(47,9298276011972355948638),(64,132504104657068),(65,114910240563337),(67,68917073743762316250554513),(74,16175087821),(75,117660227911766),(81,139104597016733),(84,1026944973747601547),(85,4612231017210392829981),(87,869294244422115472),(89,9335043392731394293913),(90,1121528812594897041),(97,9298167937122211668057),(98,68916704763853643288092819),(102,12953428125),(110,11812577446),(111,128106460790951),(119,557138306461838821665126088838),(125,7896048723000072126550),(127,626466575550026989830371754123),(139,121508115734677),(141,8154433764214355206280),(142,102816283811987),(146,517946946456313882),(165,23757471843),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,30225064149931420949954570),(171,92918531571846),(172,95117554827398),(173,99515601338502),(180,136355885326525),(188,1035927981128999046),(189,1135040161366761595),(200,10994808940074740629548),(202,96768634241163),(221,1139544861445783740),(222,102816619487379),(223,93469830946951),(230,123616834470152191827386402),(231,76473745654671270527910088),(242,139101174341777),(244,1135040162172682445),(247,1121528812259319953),(253,1085491769037635761),(257,1094477525197996179),(258,837769598330101906),(259,1089971177462849682),(260,1089973376486105234),(262,963876435747299414),(270,8412584596256037666984),(273,1085489020795486384),(275,752135226389880854),(277,12416393279),(279,846779546699489450),(280,13892763795),(282,1116991675178483832),(285,1135043461780562040),(294,72846267151986491592884366),(295,16175112368),(299,1540283),(301,105563519311936),(310,1103485275215413400),(315,549472143847866410),(316,1103505066894467201),(317,549472143847800858),(318,9335169527061702738093),(321,102816753819818),(342,4543720310857082689073267379486752),(351,139104060448956),(353,106115154485405),(356,1139531664621772981),(357,562985691509096496),(361,139104932995265),(370,14499591248083033849922),(378,100616790794378),(380,121506236194840),(382,1085481323139809415),(383,12885680192),(384,6973707030560253272199),(385,1695883),(390,1139544861982597307),(406,1013425378637856907),(412,8412710712440176369806),(413,15168282794),(414,100615448510550),(419,12550848575),(429,41875550232383128860478830525384286350),(441,119309226336310),(442,1026937277300465809),(459,1080987069898670224),(460,1008923428546789520),(463,1532054),(476,7896075755594160406614),(479,134706416558269),(480,1035945575864721494),(482,309521584070567438007828676663),(484,3800425643785434161174),(488,103366643630219),(491,118207634554904),(492,896316391606640786),(496,7896044216647773003834),(500,517946396499173398),(504,139103523578010),(507,1121521666105114777),(511,136902151110809),(512,9335169526510806311126),(513,73148424815413553627054292),(524,819754099772031030),(525,123709823770769),(527,9298194954321929101383),(533,125359158263965),(535,132504104665233),(538,8412728726288996737169),(540,8302030247994227081244),(542,1139536064882999453),(543,139104060383445),(544,436896998114123801),(545,594273484292761450571536777249),(552,4722875449006535335984),(559,544999333096251417),(561,1859799),(562,508960089509019662),(563,9335169527061367455961),(564,126458200187019),(571,8375366807148838051878),(572,36574175502955780592230438),(575,109412816633991),(579,12282208403),(582,1135033563760001135),(587,680096875953184838),(588,63474287703456819140296736),(589,1360011),(596,8892380107599735521449),(598,1080992019110232232),(599,1117020816129196200),(600,1117024664621293736),(611,4722875442959758254112),(612,7084252339176946802713),(618,76473450448206100000374941),(620,1085492868750647441),(621,1135039063399170220),(625,1765472634030309454),(627,309521584070648515997811310680),(630,8744333213820420685872),(646,14765482123),(657,4722659247085215547417),(658,61056436064227560790884384),(665,1139547061408506029),(666,1117027414004367540),(667,869296444452053046),(668,508960090113040416),(681,96768164503687),(684,4464580493531110973495),(693,9187564045974489211056),(701,136902151209143),(704,40213244260945597373417346769148018748),(707,1085492869623161041),(721,74962256289196418865823838),(735,96767426314379),(736,8486466158039661658246),(737,14942159955973048975366),(738,12282183833),(739,1139516821147631786),(740,38690090848697359345778705),(741,80273610948675),(742,1035908187906162790),(743,1089992070667092175),(744,508960090381475872),(746,614061785242710218238216101920),(747,1089951383434608754),(748,1080944184179867760),(749,132504104689837),(750,1139516821147566234),(751,702641815480746012),(753,1089975025887764626),(754,1116972981198831736),(755,74962293182692813763379368),(756,1026919683100868776),(759,4612122903329330561056),(773,684627416971264024),(787,1026942225639661710),(800,1286283),(801,819735405792378934),(802,103366643810474),(803,1026944424327389391),(804,626472622171585122908373622984),(806,1835103),(807,963869287847886934),(808,5030631862444568712879144415256624),(809,125903880405126),(810,8892294512816187121750),(811,120956816359563),(813,106114483200145),(814,8117522241875204046988),(815,1135006073687965820),(822,74961665921321318558793817),(832,1080990366889271354),(897,4169428084752130891850),(898,131956832059503),(899,125359158403281),(900,113813011112078),(901,4169392038360845123601),(902,4464634545523806371905),(903,4464539943539661078553),(904,4722915984153504366654),(905,806210858115325990),(906,14765670607),(907,1026940026280878283),(908,1085495618804785294),(909,12550717582),(910,1103515515208040650),(911,8855139778499468304443),(912,1204366),(913,13892788359),(914,100615448543370),(915,105565600006207),(916,1094477525801844870),(917,36573806464478319221088278),(918,109962371203209),(919,38690090848697359949897753),(920,8929061900173704495227),(921,139104596893867),(922,4612113896130075885600),(923,995401079087431744),(924,139104396050640),(925,111610899841052),(926,1085497268139466959),(927,9335043399328464060556),(928,125359426863258),(929,139104396001482),(930,851266649557827642),(931,563016481593065532),(932,123709018415257),(933,132506252411087),(934,14429659278),(935,14429667481),(936,1139528365952344150),(937,1695898),(938,963850593868234838),(939,139104060121269),(940,1013428123927216264),(941,1135043461781430389),(942,819735406127923254),(943,6530723898583639613472),(944,132504104657065),(945,132506252411081),(946,139104395665577),(947,1008911882130563130),(948,138553499058305),(949,837755852756664378),(950,1134987379708313724),(951,864771402066083904),(952,1008886590141939808),(953,837749804301860922),(954,9298028310144627409052),(955,1026944424931369167),(956,1139536065151566031),(957,1040449725382910154),(958,1139536065151606984),(959,1135039063399211201),(960,139102986444973),(961,1035930177131929702),(962,120960373448851),(963,76472970774312289354465422),(964,13893189830),(965,12953493680),(966,9150454358654328406168),(967,1720459),(968,1085492869623087313),(969,1139543209292464297),(970,16980418780),(971,1139534415347220690),(972,626472622208433566263493066932),(973,869295343665315976),(974,1089997566144110694),(975,16980123821),(976,9150548936445525671993),(977,139103523545288),(978,1089994267609227360),(979,13892796566),(980,7896075762191498395706),(981,8929066404872709161106),(982,13892821131),(983,8265010638717283434592),(984,14094557277),(985,13892976810),(986,16980418748),(987,132504104575133),(988,1261707),(989,10336018579),(990,12550611091),(991,103366643761291),(992,12550586510),(993,864771402401169472),(994,544997684567400496),(995,12550799526),(996,10335993995),(997,12550586507),(998,15839346875),(999,132504104698040),(1000,133606502359210),(1001,684625766025912344),(1002,1228947),(1003,1116977929001156728),(1004,136352327803005),(1005,9298172437973059895374),(1006,136352327802993),(1007,138555109933185),(1008,136355549806721),(1009,136354475802753),(1010,1117015865105063990),(1011,139104395731117),(1012,1013416031312617608),(1013,954867036932235413),(1014,127005875323022),(1015,1134992872366907451),(1016,8486340029205837258813),(1017,8929061886975671803965),(1018,1085491219147366566),(1019,927821796849270862),(1020,9150670557827942449320),(1021,1080966173405634672),(1022,132505715417264),(1023,1135039063399211180),(1024,4612231017210057261081),(1025,127007553347719),(1026,4611978786491785805853),(1027,1116994424628682904),(1028,1026944424863801489),(1029,1139547609687924917),(1030,1035927981263085710),(1031,8375371312398068047927),(1032,14430101639),(1033,9298010295746184970396),(1034,10335953035),(1035,1121521666642116812),(1036,12550520967),(1037,8892375592454631850127),(1038,1286289),(1039,3579064714900315496473),(1040,9298248970029465772060),(1041,11812520075),(1042,8053899350),(1043,16711041110),(1044,8053997654),(1045,7651115062),(1046,1286286),(1047,38690238463192243689455676),(1048,114363102060679),(1049,4612235524110098776114),(1050,123155705282656),(1051,4464503913093844484121),(1052,8486466158035635101830),(1053,1085494517279621265),(1054,40379641283045987030056183532391727136),(1055,4169401061505165950993),(1056,1116976274834137143),(1057,14765670587),(1058,4722911482202137485337),(1059,38690238463189493702164509),(1060,1085492868750647503),(1061,1135032464853033114),(1062,8154037410059590205548),(1063,316950433490470860304020889629),(1064,1089988771796639898),(1065,139104060407989),(1066,14429937811),(1067,12684992654),(1068,16242229475),(1069,13892763783),(1070,15167873163),(1071,1139543209829335209),(1072,13893157006),(1073,8744333220418295660604),(1074,72846488503903778604712080),(1075,139104597450972),(1076,3505174140419945267229),(1077,15167774859),(1078,118211057508499),(1079,139101174423733),(1080,38690090632502035633012768),(1081,139104396001450),(1082,113813010907271),(1083,12550799502),(1084,16710811702),(1085,4501523521823851372599),(1086,2040035),(1087,1859767),(1088,1139536064144818376),(1089,11409891470),(1090,123709555384477),(1091,1135039062660710570),(1092,139104530112714),(1093,139102516641946),(1094,139102985756733),(1095,1085497268072218825),(1096,6973445756352802979872),(1097,12550815914),(1098,1080977169931051089),(1099,9298248997517256466510),(1100,125359426830543),(1101,1085491220020134095),(1102,1228878),(1103,14094557338),(1104,837754752104185914),(1105,68009751991583457846370444),(1106,6530723924975274524752),(1107,4464621029226829250616),(1108,1117016417008984216),(1109,1116998270905163831),(1110,8412728726839155613899),(1111,11141234827),(1112,11208343687),(1113,133605092835482),(1114,1040449725315760270),(1115,1026944424931434696),(1116,15101214925),(1117,7084252354570109820987),(1118,13960339658),(1119,1085485721589465289),(1120,10067533966),(1121,8855301946026721869968),(1122,74962293209726508034818248),(1123,1090003063702249584),(1124,1103507267595632840),(1125,1026944424662982860),(1126,7084401006900703273116),(1127,1121521666642092236),(1128,569520123230344606702828716064),(1129,4612235524110098907218),(1130,100615448510488),(1131,71633577741666679998275676),(1132,124258841370826),(1133,125359426871496),(1134,12416532649),(1135,15168258235),(1136,13960339654),(1137,10403078286),(1138,125908444364895),(1139,7896134285344537362527),(1140,1094477526070542490),(1141,12953518253),(1142,15101296841),(1143,16980385993),(1144,132504104698001),(1145,963883579619401744),(1146,1080981572138434655),(1147,1139547611231781084),(1148,1121521666642116753),(1149,436884901674221593),(1150,1089988765822926907),(1151,16980222106),(1152,65978281877590),(1153,553978492321464352),(1154,4538335941879778246681),(1155,139104597319868),(1156,133056142303399),(1157,123709823754385),(1158,4464404833902378024992),(1159,1022428728394137754),(1160,124808664146098),(1161,1085497268139204777),(1162,123708816728209),(1163,1026944424662892697),(1164,134702725243050),(1165,4464621029226963206169),(1166,62871522110316104501043340),(1167,114363102093451),(1168,139103389196490),(1169,139103389212877),(1170,114363102445713),(1171,13892763793),(1172,508966138500882511),(1173,15167996043),(1174,436896997308817433),(1175,86321730297995),(1176,1228945),(1177,1094477526070411403),(1178,74960337634145321691955320),(1179,8154037394664548139040),(1180,139101174431901),(1181,8265069165717538734161),(1182,38690238350587407785787421),(1183,4612230989720387510304),(1184,544997684231815238),(1185,114363102478471),(1186,4722911482202070376473),(1187,132505111371945),(1188,1085491219147604103),(1189,9150666047630171045977),(1190,8486466158589753508040),(1191,4501523500931586908202),(1192,1035945575999725773),(1193,69521647356566367232450760),(1194,544999334170386520),(1195,73147908202978552159813771),(1196,139104530301141),(1197,1139544312227045589),(1198,9150598488137800417432),(1199,123709354033359),(1200,106115422896285),(1201,12013748371),(1202,1466515),(1203,9335151504965538259144),(1204,4612203994514325225534),(1205,1228939),(1206,4464404833902377828377),(1207,4464548966684519170080),(1208,436897548205604886),(1209,3579091739248066830368),(1210,124806650757288),(1211,4169459615997977436240),(1212,4722875449008146145360),(1213,132504104550566),(1214,8744333213820017836111),(1215,8744333213820420685904),(1216,1116994970424639603),(1217,1135039062661112010),(1218,9298253519815964197066),(1219,1135039062660997324),(1220,4612122919273658318877),(1221,96768433021074),(1222,10067517575),(1223,4612231017211802476632),(1224,8412557571359201657000),(1225,1117025760978100344),(1226,9150675058121249792105),(1227,9335174027361922941128),(1228,132506721845421),(1229,139104395952309),(1230,9335169527061367455956),(1231,106115490046105),(1232,8117544759873340907660),(1233,132506990485703),(1234,132506990485680),(1235,127005405561001),(1236,139104395927753),(1237,1085497267132694729),(1238,4464621029226963197977),(1239,1089992070465749194),(1240,133056008208589),(1241,1085492869623152852),(1242,106115422855322),(1243,1085492869623152855),(1244,139104395993289),(1245,76473708765682324488224968),(1246,15839084683),(1247,15235178663),(1248,963885233048445062),(1249,1139547611097333961),(1250,14765605011),(1251,562985691508981786),(1252,1085495068646342861),(1253,16980394189),(1254,1139547609687875765),(1255,8929070911221921120426),(1256,16980386008),(1257,139102986281117),(1258,9335137996365880893652),(1259,139104597278893),(1260,1026935627563204762),(1261,12550643854),(1262,1026919682631073959),(1263,626472924476876542457211945160),(1264,76473745663681218561597640),(1265,136904298856649),(1266,13892821137),(1267,9298249016216001364175),(1268,9187564043776204480729),(1269,8486479672687237652682),(1270,14564368591),(1271,1089994819244777677),(1272,133056746537162),(1274,16443416783),(1275,1089992070465708237),(1276,9335016377732847435862),(1277,562982942729912346),(1278,1121523865061097589),(1279,1026931779137937562),(1280,1040445877025063113),(1281,8855486620551492485288),(1282,114363101986955),(1283,1085495067505434827),(1284,16174653582),(1285,1139543212178481356),(1286,13624287371),(1287,13893157003),(1288,851282596369686674),(1289,1085497268072095913),(1290,7379494858986439647366),(1291,136904500322512),(1292,120960574505107),(1293,9335169527061703000269),(1294,1067478470241165512),(1295,1695901),(1296,86321931640974),(1297,15101198493),(1298,12282183827),(1299,119310971953353),(1300,9187568545176607203530),(1301,4612203964823819755546),(1302,1139547610761625781),(1303,1139547610225058000),(1304,1139547610761887961),(1305,1139544311153000629),(1306,1139544312226742453),(1307,1121528813669064921),(1308,9335174022963675209935),(1309,15101264085),(1310,1139547611097432277),(1311,1139543211977146575),(1312,76473745654662473696542925),(1313,134703127953589),(1314,626471412470831097305934168220),(1315,1163403),(1316,1187979),(1317,12282175630),(1318,68915413320611902811881606),(1319,15839346827),(1320,819741454247182390),(1321,12550815891),(1322,819740352722198582),(1323,460568706494914575377359044640),(1324,4612122919274195460125),(1325,1116992773347090489),(1326,133606166577322),(1327,12550815898),(1328,94018647244934),(1329,106114013339790),(1331,1026944424931295389),(1332,14094516411),(1333,851283146058317978),(1334,102816485294234),(1335,1026926829993599118),(1336,106114684625049),(1337,103366643761309),(1338,927841586246377526),(1339,16174629009),(1340,12617998490),(1341,1085497816351326350),(1342,10268860558),(1343,113813011087499),(1344,1035927981263011974),(1345,132502292406414),(1346,106115490029721),(1347,106115020071065),(1348,4501501003276764061758),(1349,819708464468508697),(1350,113811265994897),(1351,103915661402254),(1352,1049465169229701254),(1353,103366643761299),(1354,1085497266528559277),(1355,66498447057536491931697290),(1356,9298249001915302977622),(1357,8929151952371149840465),(1358,84122774093878),(1359,136355885244596),(1360,1049465171377447046),(1361,1085481323207401670),(1362,1117025214578606253),(1363,9298249016208954138736),(1364,596758433823993266230007300240),(1365,1139543212379472041),(1366,3505174140419878133785),(1367,9298023807093950349466),(1368,6899906535768877908119),(1369,8265109701964690702432),(1370,98416425255046),(1371,1026934528051200142),(1372,1761427),(1373,1089973926375932043),(1374,80273879416966),(1375,14429569159),(1376,4722659249284238778385),(1377,13893034119),(1378,810742502202212376),(1379,41210408780411559450621062945066844192),(1380,15168299178),(1381,6530723931569323991072),(1382,9298240001317547622554),(1383,65288783458239153595138196),(1384,14161174670),(1385,16980197533),(1386,562985691509030944),(1387,963870386017198219),(1388,1089992620221554834),(1389,8264830478787793731680),(1390,12617998493),(1391,10537255051),(1392,1121528814205796553),(1393,563012083211026491),(1394,136902151209129),(1395,4722875446807444717585),(1396,15101173914),(1397,12550643862),(1398,132506319167658),(1399,1135039056150757441),(1400,12617998506),(1402,1089968424253653008),(1403,1089970077414260850),(1404,1026926829993599111),(1405,6863008549519725232191),(1406,5050924178592472893719550153392296),(1407,12617998512),(1408,1026919682899542184),(1409,1228935),(1410,1253511),(1411,8412557571358597644445),(1412,102815478456455),(1413,1253523),(1415,837768498281513018),(1416,842266598605668486),(1417,102816619511955),(1418,864790096045736000),(1419,102816149749915),(1420,105562915332160),(1421,102814606057614),(1422,12147900559),(1423,132506252288153),(1424,864793943195304000),(1425,11611193486),(1426,38689205319407381053177873),(1427,8486466149785069477952),(1428,1139547061341700269),(1429,16980394157),(1430,10335993991),(1431,102815948292238),(1432,8892375604000980631728),(1433,614090803521065521106926387256),(1434,12617998514),(1435,4612231017211601076286),(1436,139104396050608),(1437,38690238458685344318980125),(1438,1035929631336038570),(1439,1080978823225868431),(1440,1139544861244334261),(1441,1761343),(1442,14429692051),(1443,837754752641056826),(1444,1013422628717961364),(1445,9799065616),(1446,14429937799),(1447,1499283),(1448,102814203330694),(1449,111611907031174),(1450,9298248963432396005392),(1451,544999332492337208),(1452,12617998475),(1453,53199082445646305766228104),(1454,102816283992203),(1455,106115422945461),(1456,12953542837),(1457,6789199049178161004692),(1458,9335043399330544664728),(1459,133055269789879),(1460,68915893012529461171978410),(1461,136902151110825),(1462,127005405331591),(1463,136902151209141),(1464,1026944424327389329),(1465,11812397191),(1466,1139540463399272636),(1467,16175087789),(1468,14765236363),(1469,1085497268139139241),(1470,139100771664029),(1471,1121528814205984944),(1472,8892357587952868196564),(1473,139104597450940),(1474,9335151512112900833489),(1475,15637749902),(1476,1139547610761887925),(1477,1139547610225057937),(1478,120960373448861),(1479,1117024664621359272),(1480,131957033476281),(1481,13960339598),(1482,15101190289),(1483,9150422813659485626426),(1484,1117015863091470423),(1485,1117015867252736089),(1486,106115154387089),(1487,1080981022584717456),(1488,100616723611783),(1489,11208450182),(1490,824239005419749462),(1491,8929233021562488823895),(1492,139101174431917),(1493,842270998262898835),(1494,38689795687284129957158929),(1495,136902151209113),(1496,3800466176732373311510),(1497,846779544618852486),(1498,963875885588070463),(1499,14094123101),(1500,16443203765),(1501,8892199938323725557814),(1502,7121262966551994310710),(1503,125359426347162),(1504,1026944424528707788),(1505,9187564041576979726537),(1506,1026944424931434711),(1507,8154438261760695328822),(1508,1121528814205788361),(1509,10268844167),(1510,4612235521359776063548),(1511,4612235521359776063517),(1512,623977999351971760929585446941),(1513,139103322062995),(1514,124257364656267),(1515,1135039062660751530),(1517,127006546550953),(1518,1035945575999725768),(1519,1013428676367556761),(1520,927844337978490958),(1521,100065759191064),(1522,1026919682631098536),(1523,8523422699331046203596),(1524,14497218655),(1525,927840490828922958),(1527,4501550550019692281918),(1528,1008905284121591904),(1529,47153494062834282639663137),(1530,702645114417979425),(1531,810742502202146832),(1532,1035926881885814886),(1533,549472143847866394),(1534,10335936647),(1535,136355549028417),(1536,12953550993),(1537,113261912113215),(1538,9150688561780017922200),(1539,463918595744325646),(1540,96768365805703),(1541,7895913608963064643670),(1542,7896075762190894997590),(1543,12550643857),(1544,10537345171),(1545,9335137998564904116400),(1546,1261713),(1547,11812323467),(1548,113811266027659),(1549,14765645971),(1550,10537279627),(1551,13960339591),(1552,1121521666642018508),(1553,9003105580547723968659),(1554,132506252337287),(1555,4722659249834733010976),(1556,562985691509096480),(1557,1085485170021507158),(1558,576527829895462971),(1559,123709555335313),(1560,1026944424595398801),(1561,1035951623716331725),(1562,8966081495708430155833),(1563,770182610516664346),(1565,1049465169229701263),(1566,139104395854000),(1567,125359426863261),(1568,9335169527060830625945),(1569,4169256928722756698144),(1570,8412728728488490205391),(1571,436884901942657053),(1572,576523981604765755),(1573,136904298954965),(1574,1121528813669064924),(1575,1286294),(1576,76473745672688417816322255),(1577,132506252443793),(1578,1085495068646301872),(1579,1139536065151566024),(1580,851243555451494426),(1581,38690090632502035968614432),(1582,73146727264544375395811382),(1583,113811265994887),(1584,7895909072372920229905),(1585,51682885525526),(1586,113810863366283),(1587,1121528813870096557),(1588,113810863341703),(1589,1080987064529297504),(1590,95119165497486),(1591,132506319282349),(1592,1089988765957447766),(1593,1135039059975954544),(1594,1089984367776350267),(1595,5756032705081943482384),(1596,702640713217089569),(1597,68916778546300497022845068),(1598,74960116241692341310070841),(1599,810742502202245148),(1600,1139514620849135674),(1601,1080962878159519856),(1602,7600761173241754034209),(1603,132506721984685),(1604,864793391291850816),(1605,1026919682966642856),(1606,9335169527061702779053),(1607,138554572284001),(1608,139101174407321),(1609,9297996781647895527547),(1610,138554706968699),(1611,133057082081485),(1612,4612235490020338933786),(1613,106115422855313),(1614,8855301930079440609313),(1615,8855473044873370263623),(1616,9150422813660022513722),(1617,7895891089862395871265),(1618,54408008319310178454085665),(1619,9298275991627162722397),(1620,9298122867041077305433),(1621,136902151053457),(1622,7600761203479598972961),(1623,8855139800492855271457),(1624,614090803521155593099473961016),(1625,8929151952371149709393),(1626,76171255697593220247306302),(1627,1089988770051088470),(1628,1017924576259162246),(1629,9297969755651815989363),(1630,73147908135406415270502539),(1632,12282110087),(1633,5111781311526581428532963204513886),(1634,1139543762806513837),(1635,544999333096521784),(1636,563016481660272696),(1637,544971292731113504),(1638,995407130697097386),(1639,1067478468093370536),(1640,6862873421734660751393),(1641,8486430117690052501562),(1642,837748703783444496),(1643,1089973374069727248),(1644,837753101829955608),(1645,1089973374606598168),(1647,614090803336724210853124178064),(1648,9150548933144977547322),(1649,14765670539),(1651,8929093430319905046642),(1652,1026944424058912921),(1653,1085492869623152793),(1654,117654052954134),(1655,9298240007367478976682),(1656,139103321989293),(1657,16980386000),(1658,16980418785),(1659,842273747645841542),(1660,594278925565718316634610327584),(1661,8265105217604838694970),(1662,41875590804629674131215052776674148414),(1663,614087777443092445529977372731),(1664,614090803521065507914465083486),(1665,1035951073422860384),(1667,9297843626821280489496),(1670,8929215034653381017714),(1671,133056746537130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456483,get4 s2456483 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456483 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c1ef88fd19f5 0x76416d48fd8f4a 0x168c594808093e7 0x2f922d1c54b00be) (w 0x13743794a658326 0xab43444af38df2 0x18c60b42ad8d1a 0x2c360a7888680c7)) (q (w 0x6ae0e181ab0071 0x2f663b7824b0c15 0x2fb6350898f0d39 0x289260bc1430be9) (w 0x42c2094c39820a 0x2fb434d4cbf8662 0x20fc0074bed8d32 0x33c0de823c99bb))) (q (q (w 0x51c5a541bd83fe 0x5143054ce59632 0x4bc0848b211a0b 0x2b32684cc3919ca) (w 0x344642c8d0b833e 0x34440cf8bd71315 0x6d45494d1190b2 0x344661c8d109a27)) (q (w 0x18ac60e84871985 0x169434782ad127a 0x34442238b9b004e 0x344464a885919fa) (w 0x19ec0a2860e855b 0x16a426e861c9987 0x330c0138bed028a 0x344464a82ad193a)))) (q (q (q (w 0xab62238b9b0b46 0x291a5f6c3350a49 0x151c1564cfd80de 0xd740d887fe855b) (w 0xccc03981c30982 0x13742e641b18342 0x15341564d118bb2 0x1db4290870c855b)) (q (w 0x1f2c3b785d70b9a 0x1c3611580c9037a 0x3240de87cb0bb1 0x168c156870d0456) (w 0x32467281308e1b 0x6f43e58ba49a2b 0x8ac38683df0192 0x263c3b6470d855a))) (q (q (w 0x2b324c7c5d70b9a 0x21645d2c19d10ba 0x34660cf8ac89a2f 0x345c4c7810f1a15) (w 0x1ef468a4d0b90b2 0x221c68985d89a2f 0x2e965d2819f097a 0x30a685c8591a16)) (q (w 0x8842a6882b0ade 0x13742a686c89a27 0x111c1ef8d130b52 0x21643868d0b174a) (w 0x744328470d8a8e 0x194606489310be6 0x2e96013867b0d12 0x263c27384171835))))) (q (q (q (q (w 0x13740d886f50de2 0x121c68a498f8e0a 0x32544c785a89a17 0x168c156870d174a) (w 0xcbc4c189c4931f 0x16a438281b10bb2 0x2e9464a8859131e 0x6c62d182ad0e1a)) (q (w 0xab61ef854d002d 0x6c638685a30362 0x1c3638a841712e5 0x3fa0d8c5470361) (w 0x1ee24b9c289054a 0x246c2e6498f8212 0x4b25d2c60b17b2 0x30e45d24bd9820a))) (q (q (w 0x24c466e4ba5931e 0x8ac06481bd0f96 0x1f2c3aa4ba5974a 0x2e6c11580c9037a) (w 0x33762a6844707be 0x2e94684cd171a11 0x2cca5d2c5a319ba 0x2cce013860f0496)) (q (w 0x2ccc064893119f1 0x9c5d2867b088e 0x19446504b338b46 0x3cc3154651804e) (w 0x330c09f85c51a2a 0x2e9433d86511666 0x1762328c0270b46 0x17624c7c0cf131e)))) (q (q (q (w 0x1a244c787cb17b2 0x3fa328c0270ca2 0x255a07fc9730332 0x24cc0048199866a) (w 0xa1c0ff814e92e7 0x43c2ec498f8512 0x19fa5d2c1111667 0x305c3084bd998ea)) (q (w 0x31d61978524982f 0x184266ec5c50c15 0x4c431680c90272 0x1dba67cc04701ea) (w 0x151c37b4d13820e 0x20e43824d178ae6 0x5b423780fe9073 0x21640ce8bd5097a))) (q (q (w 0x3fe0ce828b0402 0x2fb25eac1a11255 0x6c42d180ff055a 0x20e62a6883897db) (w 0x13b42604d1b808e 0x2424a898b0392 0x2fb468d804d009e 0x262c3f8875e89db)) (q (w 0x13b434386990202 0x245f6804d0222 0x19442d441018b46 0x67c0ff828a89db) (w 0x2adc03688d08ebf 0x1b843828447065e 0x13a416848d189ba 0xab446844e9889e)))))) (q (q (q (q (q (w 0x168c2768d110ebe 0x53c14544ed8202 0x151c2eb48d182a2 0x23445f6c7730ae6) (w 0x335c1b789769a37 0x170425d806d098a 0x1b642c859d065e 0x2f624bbc5730cfd)) (q (w 0x151c036c06d098e 0x12543af801707be 0x15cc2a386f09a3b 0x34743af8d1f8d0e) (w 0x168c2768d1b0a9a 0x34442d444ed8202 0x1944080810f1a37 0x1c343824d1d89da))) (q (q (w 0x346c05282ad1512 0x404388869909da 0x1c3668e85a30ca2 0x2f82274c4e90b51) (w 0x67c26384c3065e 0x2fb40a9875507be 0x15340364a898a9a 0x347c15684950a8e)) (q (w 0x13b43868a89021e 0x1042036c5a30202 0x51466e41018862 0x13b651287b90ede) (w 0x1822386c06d0b46 0x33e407a813f028a 0x1c42544c0091a2a 0x121c31b4be18ca2)))) (q (q (q (w 0x2f8434c85cd027e 0x168c036870d1512 0x28943dc8bec8e1b 0x1dbc68a8d0497c3) (w 0x34245f08a89020e 0x1b62d1806d0e1a 0x19442d48c750e09 0x252e2a6894a8e1b)) (q (w 0x1c3603684470e1a 0x3fc5f0cd170d11 0x2f843af85d881ff 0x1b40d8870d01fe) (w 0x11c41c85a881ff 0x1c520d8c0ff0ca2 0x16a4382870d926e 0x6c42ec80a51296))) (q (q (w 0x3fc0368651088e 0x6c45d28be08363 0x18e207fc06d01fe 0x3fc64e813f1a16) (w 0x1b62d1806d0d36 0xcc45cd8bb10d81 0x1b3c4ab80bb0192 0x24223854d0f96)) (q (w 0x1bcc0ce828b0402 0x1a42ea40ff80da 0x1e9c0998b9b0d82 0x15340de80cf0456) (w 0x3fc2f285a9088e 0x1b437c86f309ba 0xc2a07fc06d1a02 0x18c30241b18622))))) (q (q (q (q (w 0x18f462381c903a2 0xcd438084130862 0x1a7c4b9868d0ae2 0x8043af85e48403) (w 0x1b437c85a301fe 0xcbc2e886c08617 0xeac2088415082e 0x8042f2830b1326)) (q (w 0x3fc2d1806d0df2 0x80608880ff8a9a 0x311a185ccff0d19 0x80418545d58392) (w 0x1792100c06d0df2 0x3fc0368201020a 0x8040368d008403 0x41408485e48403))) (q (q (w 0x3fe07f806d0617 0x80407f85471325 0x30742f240ff80da 0x51c31e8605090e) (w 0x1b434f80ff027e 0x1d7c468406d8b46 0xd7453d84be81ff 0x8060d0833300e6)) (q (w 0x2d5a25fc64905e5 0x5b40e042c7858e 0x133c552464983ba 0x14400489568ca3) (w 0x263a41ccaf1131e 0x66407f43d187a2 0x15345b341998ebe 0x3fc0cf892a91a3)))) (q (q (q (w 0x252e2c48c129257 0x12ec20984c51099 0x1384348832f109b 0x19ec01386990b52) (w 0x216434e86a10a42 0x1484163882e931f 0xcd45128772858f 0x1a3c16384170826)) (q (w 0x19fa163c0270d16 0x3a253dc68709c2 0xbcc56a81c90ffa 0x1fdc05083a50136) (w 0x1ff627086b90c2a 0xe94179830f0079 0x1aa436f86e10b9a 0x20bc29084e50ffa))) (q (q (w 0x92c5db8a7b0522 0xa44417890d047e 0x213419a832f14f6 0xf604a85210b52) (w 0x80425d84c50b01 0x16a427086bf065e 0xf434586f10522 0xf64c782c710b2)) (q (w 0x21241ac8aa10a01 0x1db40dc83b30752 0x2adc20a84c30826 0x1384361832f0402) (w 0xf437a86ed0b52 0x23444c78859058e 0x168c15685a300da 0xf7c24c403d91a2))))))) (q (q (q (q (q (q (w 0x219c4cd8a9e8403 0xf7c1008937058f 0x1b401e854d002e 0x104201ec8d10b46) (w 0x2c9c3484201858e 0xf62a3803c858f 0x3252187cc710da1 0xece42c803d1256)) (q (w 0x66447e89370401 0x1b422383b30a9a 0x15c4669403d807a 0x151c01e4199883e) (w 0x1a8420e862c807b 0xece01388a08403 0x2cea20fc41d1799 0x175c3b6876f052a))) (q (q (w 0x2174081810f0bbe 0x126642c803d0b46 0x13843fb832f1971 0x21643b985cd185a) (w 0x8044274581992a 0x19ec34e86a10c5a 0xa544234201992a 0x18bc3d8857e8dbf)) (q (w 0x18dc31584e10fde 0x24f4410457f8dbe 0x1b0a2bfcc950afe 0x15fc37a84e10e1a) (w 0x29407e8cb50402 0x216442e83b30b02 0xf42d18499055a 0x21cc42e814e8403)))) (q (q (q (w 0x80442c803d021e 0x3f415b42ad80da 0x102c0a7899b0b22 0x21cc42e84bb154a) (w 0x216410082ad0996 0xf601e806d0b46 0xf207ec5710d85 0x5142f5403d8a8e)) (q (w 0x4fc2ef4201828e 0x2a243b780f9055b 0xf42d18b4f09da 0x18b409e85f4807b) (w 0x275c52243b398f2 0x13b644c864c8933 0x30ba2bfc0d31605 0x299220dc41b0c4e))) (q (q (w 0x16060e281c7030a 0x189e34788690c7d 0x18aa36fc2e712cd 0x194a386c59f17a2) (w 0x1ec55e47b18606 0x1c343f78bcc8ffb 0x29bc0ca800a8e1b 0x1c2c63b85f2832b)) (q (w 0x4444ab470b859a 0x10841d648218012 0x20be32684150826 0x173a386c59f0e19) (w 0x28622e7c64d084a 0x173c2764847820e 0x193421287950a8e 0x42c47344ed8a9a))))) (q (q (q (q (w 0x18522e7c9c5105e 0x2d3c473470f8e1e 0x109427685cf066a 0x13b62bf85470c9a) (w 0x173e36784450d81 0x21644f3854d09d9 0x1b02276c54d0a8e 0x239a387c4450e1e)) (q (w 0x13b42bf8b4f148e 0x2134025882e909b 0x15fc5a788e70216 0x13b62a684ed0a8e) (w 0x1c2e2d385990e15 0xfb41f383eb097d 0xcbc4f5482f86fa 0x13b4326837d0e96))) (q (q (w 0x11bc27d484d8a9a 0x1164326484f88da 0x239c1d6878e90d3 0x15fc4348421169e) (w 0x2286426864d0a8e 0xec45a78ce311cd 0x115c32684210afe 0x239445087910842)) (q (w 0x1534426864d09da 0xcc448f841289db 0x22860388a04909b 0x1e12276c54b09d9) (w 0xd0423348d18752 0x115c48fc3ed1196 0x232c1e788b89257 0x24f61988820926f)))) (q (q (q (w 0x1dec46284cd1195 0x1dee44d83eb115a 0xfb41f586eb05e5 0x245c42282f8915b) (w 0x2116326859907ba 0x1a3a4abc1371219 0xa343f7829504ae 0x17ae09d85ea92cf)) (q (w 0x19724c6c0d51319 0xa544ab498f81e6 0x232c1d388b892af 0x275e1f387951376) (w 0x9242d381371009 0x13b45e38666900b 0x1bb44ab8634940b 0x109445b89578b4e))) (q (q (w 0x179a50cc64d084e 0x260c26189470372 0x4c409682ff0816 0x118c2a483d31432) (w 0x109421188ad0492 0x19341f782f907ce 0x2fa44348a050bcf 0x22b6204812c90d3)) (q (w 0x1162387c1d10e1d 0x29164728a1991b6 0x19fa434c8690c9a 0x11143614a65955a) (w 0x4dc0a085ec9513 0x17ae2f586088bdb 0x116254fc1591619 0x2a965f4864d116e)))))) (q (q (q (q (q (w 0x2a9433785e708b1 0x179e276864d17d2 0x101458587230f61 0x21a45f48aa505e2) (w 0x54c54f45e78bce 0x19341f5845a8f63 0x61c01a48698bce 0x105201ac5010646)) (q (w 0x146619a886b0a32 0x18ba544ca890da1 0x1afa54fc631088a 0x2812552c6cd088a) (w 0x211617582e7108a 0x36455a8c230405 0x5a456b80190407 0x43453c812f025a))) (q (q (w 0x218c27d4aad89da 0x166620b859f0b32 0xa4c2cc88a711e9 0x25c22286bb0cfe) (w 0xf742768543155a 0x1d2417c8249063a 0x2a7c2e78be9140a 0x19342f388ed084e)) (q (w 0x1484422431d90d2 0x2fa4476831d154a 0x2a242e785e70c9a 0x179c32688ef10d2) (w 0x179c5138be8863b 0x5fc16d431d863a 0x19a422286668b33 0x111430b45e789da)))) (q (q (q (w 0x111453248458c2a 0x218e2f384ed012e 0x116c1fc83ed1489 0x2f72434c64d063a) (w 0xfb41fc88690a7a 0xc76326831d08b6 0x20a2cfc59f179d 0x1d343ac80e90316)) (q (w 0xc7432684530196 0x114c45683da8eb3 0x115a434c31d0c9a 0x1932456c64d07de) (w 0x4242ec48ef88ae 0x1c8406c8130940b 0x109c2cf8638948b 0x204a2cfc64d082e))) (q (q (w 0x201e16d82d9100e 0x19fa532c6e305e5 0x2f41f443c5878a 0x25a586c249155b) (w 0x23d447985ed0e1e 0x13b43c88b710a8a 0x109c21082f9063a 0x1514472470f8c9a)) (q (w 0x2a9c2cf470f8e1e 0x10843c886f90df6 0x2d4a2cfc31d0c9a 0x218c54f48f381aa) (w 0x167c2f6870a90c7 0x296c17c831d16e2 0x1934210842709da 0x1bb43ad870c8b3f))))) (q (q (q (q (w 0x109c20b870f0b3e 0x229c35d459f8c9a 0x111412483e311ea 0x239404b85cf0f22) (w 0x19342a285430bce 0x260a385c31d09da 0x118c43484bd11e6 0x9241e2470d9572)) (q (w 0x25c2e78aa5088a 0xf1627685e71512 0x1e44188877f0e19 0x1934210831d11b6) (w 0x58413787748e1b 0xf14386870f82ce 0x109c2cf82ff0e16 0xbe432684ed0842))) (q (q (w 0x1e2c5b58b008b3f 0x4bc25e81b9032e 0x260c17f840b0efe 0x23943c8887d10c6) (w 0x167c21084270a7e 0xbe618e864d05f2 0x167e2e788050bcd 0x1c2e4728c3f0c99)) (q (w 0x23b40f081df0729 0x167c17f88071152 0x1c2c54f831d0c9a 0x13b417c85451512) (w 0x24322cfc545108a 0x1cd4346862b12ce 0x2dc42f686270b4e 0x1d0422b80f907ce)))) (q (q (q (w 0xf1417c831d0c9a 0x169e2768a5b0b3e 0x104405bc09b016d 0xae44ab80f90242) (w 0x59c0b282f10dd6 0x13b41628a5b0b4e 0x4438742b985f2 0xbfc4778937079e)) (q (w 0x13b432683c50572 0x23ba15cc59f05f2 0xae4422861b126e 0x115a15cc2f90c9a) (w 0xae217fc64d07da 0x26c440b43c58a76 0xbfe32682ff079f 0xf1417f853f11c9))) (q (q (w 0x205215cc2f90572 0x2b5c10142f98212 0x4bc0b480190a8a 0x4342768257025a) (w 0xe8c38b88ee8407 0x1514208841311ca 0xae418e810d0406 0xa2c0d1814e8407)) (q (w 0x297a17fc4ed0bc6 0x4bc00c82ff013e 0xf160868257025a 0xf1429d82b90406) (w 0xe8c4af42038572 0x261c4c2846b12a6 0xdf41b88545065e 0xc74326820306ee)))))))) (q (q (q (q (q (q (q (w 0x1dc18288608573 0x32fc4e287b100ef 0x261c235885911b6 0xdf41b882b9065e) (w 0xc74326820306ee 0x56a15cc8ad0407 0x1d641ed8117003a 0x4c409680470812)) (q (w 0x19341f780cb1616 0x4ba15cc2030572 0x22721e2c10b0a32 0x2c2c1e287f7018e) (w 0x3b410b81168813 0x1fdc063812d01ce 0x236c1d6831b0f1e 0x26c448b84570842))) (q (q (w 0x80c18e8b0b0812 0x25c22288e50c9a 0x2e218dc4ed0572 0x2e607380ed042e) (w 0x31c17f83c511cd 0x43412b87bd025a 0x3b610182b90636 0x32fc4e287230f61)) (q (w 0xcbc4c3846b0eee 0x80c076837106fa 0xc72076c31d0c9a 0x80e076864d1256) (w 0xc7443385290f21 0x193407684250f2a 0x241c508851c8573 0x14a41d188890966)))) (q (q (q (w 0x41c29d840512b6 0x23b422b8741021a 0x10943ca84ed0a8a 0x80a17fc64d01da) (w 0x193407684250f2a 0xfa433f420385fe 0x25c1248445017a 0x1d04467810d0b9e)) (q (w 0x211455289b108ae 0x1e5427682030bce 0xbfc32680ed084a 0x1b7c28b89208407) (w 0x2e7c1ca87970e2e 0xbfc40488ed08ae 0x10943ca831d0572 0x310215cc64d01da))) (q (q (w 0xae410188ad079e 0x3b432684250f2a 0x191c4f684568407 0x3b410184250f2a) (w 0x17aa076c64d063a 0x4dc31542038bda 0x3b42d442b98c1e 0xc6e455866285ff)) (q (w 0xc762d985ab0df5 0xf162d585ad0df1 0x1ad434881470bed 0x10261548b6e879f) (w 0x2b8a222c1e30be9 0x3b422544ed81da 0x14660f580908897 0x2c92294c76314cd))))) (q (q (q (q (w 0x5042fd459f81da 0x2daa100c2010c32 0x3b461645a783da 0x1a4427086988b53) (w 0xcfc1a288c48b9f 0xd161c5845a867f 0x179e2d685b10d35 0x2daa18ec31d0e01)) (q (w 0x98c4f945eb83b2 0x1f745ff869a8bdb 0x19360f1883a8c4f 0x309a385c4cb1349) (w 0x16f434d470d851e 0x305c34a470f8b72 0x16cc35e47358402 0x16d411a47598d82))) (q (q (w 0xfac3be475b97e2 0x1dfe64286908eeb 0x1a8238fc71f0d35 0x1e3e3ec87010b6e) (w 0x154a18ec3c50639 0x62c04443c582ee 0x1e5e0ee8c088aa7 0x11323eccc1d0c15)) (q (w 0x2bbc350444d81da 0xa3432245e78bce 0x1b723eec2cd0392 0x2fba402cc8f18d6) (w 0x1f74168481781da 0x1dfe3bf86b48fbb 0x20ee31c813f0dad 0x2dd2422ccb10d69)))) (q (q (q (w 0x21a63da88638996 0x19140fe81d90bd1 0xa743da819f0b8e 0x222644b86c08b8f) (w 0x113a1e3c0ed078d 0x3b4224444f81da 0xf2e07683ca8893 0xd321e6c0ed0799)) (q (w 0x3b41a7434d81da 0xd2e076834a869f 0x20fa1a8c0ed06a1 0x3b459b483f81da) (w 0x229e0768988912f 0x2962455c0ed1891 0x3b44b748ad81da 0x239e076896891cb))) (q (q (w 0x1c42477c0ed18c5 0x3b4676471181da 0x168e07685a291e7 0xf202fc0ed00bd) (w 0x3b4036403d81da 0x13a607684e880db 0x71a076c0ed0a49 0x7fc11b81510032)) (q (w 0x23d600c8ba08a4b 0x16bc37b82d30dfd 0xdf44f1492b8b72 0x255e37388da92a7) (w 0xdf44678561140d 0x259c4ab889a92cf 0x14fc29e8953129a 0x285a4a9c37d0dce)))))) (q (q (q (q (q (w 0x102457b49578dce 0x1e424b3c5a70f6e 0xe243738a671896 0x301c02d858092d3) (w 0x85457b82b702fe 0x163c27984d70ada 0x1b9c2a888290b16 0x1bc416983630d7e)) (q (w 0x254c3be852d0a7a 0x1b9c3c883f30712 0x1bc2279c95712d2 0x1544414853d180e) (w 0x255c1b189530d7e 0xb6442b8af68b03 0x16c0f0878b0b4e 0x1bfc2d8869d0b02))) (q (q (w 0x1e544ef44f389e6 0x254e0f0824e8b03 0x16c637685b10d2d 0x13ca4abc0bd0795) (w 0xc941a544f38a76 0x74009832292d3 0x25be192834c8647 0x116c1df84f90ad9)) (q (w 0x140c16b82db189a 0x5e24c2ca3709e6 0x1d8c46d49898036 0x254c4c28565189a) (w 0x261602d8c068acb 0x2c024efc9e90ad9 0x70a4f1c26504be 0x197a4f4c1c11876)))) (q (q (q (w 0x97c4f9cc830b5a 0x10742264a0784ca 0x105c2264a118c76 0x35406885d6942f) (w 0x1b6251bcadf0262 0x109c22b4a598ba2 0x2a7e213863a9513 0x2bda552cad50dfd)) (q (w 0x2e742bd82db035e 0xcc445a4aa784b2 0x2b8e111845a916b 0x18ea577c5390d7d) (w 0x6843f64b25988e 0x2a5626b8a94966f 0x175a59dccb3089d 0x175a5a9c12d01e6))) (q (q (w 0x11225abc06500c2 0xcd45694b6786c6 0x3042eb4ba1992a 0x2d5c4164bb7818e) (w 0x2edc31081430c06 0x27460a4bc78c82 0x18840a18603178e 0x2eda5e3c641176e)) (q (w 0x4f431086031492 0x2f1e5e3863b0272 0x98c5e6c25d15ed 0x4b25e8c2db179f) (w 0x41c5ab4be1978e 0x3e431d813d0c06 0x2f1e5e38be10262 0x288e5e38a230db1))))) (q (q (q (q (w 0x1a2a5f0cb8d1929 0xaa45374be98b52 0xef406c804316e6 0x1c840988adf0e4a) (w 0x1c1c03d83710c8e 0x17ac57b4371819a 0x337a2f5c0cd0812 0x175a1b8c31706e2)) (q (w 0x1bc03a8343131e 0xdc451b88cb07ce 0x20745e386d90bd6 0x1b9c511870709ca) (w 0x195c07c8a9686e3 0x26dc4d988a9077a 0xdc437b89670dce 0xdc640e8bc70db2))) (q (q (w 0xdc22f5c1ed0445 0xdc65e386d9084e 0x115c5e384270db1 0xdc65e386d906e2) (w 0x259e01383470d15 0x28ec5b8498f85fe 0xdc431d81350c06 0x1b9c5e386d90c42)) (q (w 0x28de2d1898e9447 0xec451b88431929 0x2dc4511870707e6 0x180c5e386d90dce) (w 0x18841b8863b026a 0x288e2ba86bf09be 0x29e402c851919cd 0x4345248423063e)))) (q (q (q (w 0x1b9c64a8c9b116e 0x188431d81350c06 0x1b6422c845b06e2 0x137c51b4519978e) (w 0xb5c14b8be8916f 0x263a51dc4df04be 0x146445b8a3b154e 0x4d430185751446)) (q (w 0x137c1b886210c76 0x28bc51b45198d7e 0x22de5e386d90dce 0x10cc22b83f3146d) (w 0x1b6437388b716e2 0x18ec09a8603178e 0x1bfc26f862106e2 0x1645ab8552916f))) (q (q (w 0x7ac524884705b6 0x163c155829d0e62 0xe1421984570776 0x2f1c36c86e716e2) (w 0x18ec09a860303ca 0x22dc67983710c42 0x2f1c36c85190dfe 0x2e2c37f43858d7e)) (q (w 0x1b9c2d985ad0dfa 0x106a28ccbc70db2 0x1b9c28c838500d6 0x4d43018bc70db2) (w 0xe1631083710c76 0x17ac57b81b31145 0x314c478878b08b6 0xe1437b81f1071e))))))) (q (q (q (q (q (q (w 0xdc431d81350c06 0x6ce5e386d90c42 0x3a607480c701dd 0x1afc077c4df05fd) (w 0x115c08b80e686e3 0xfbc4d88916870b 0x58c3738083070a 0x4c40d9812d02ba)) (q (w 0x28621c2cbc70db2 0x1b6437383850e92 0x6521c2c1b3178e 0x2edc0ae816300de) (w 0x6560d986e7070a 0xe160d98cfd176d 0x116c5ef80830235 0x4c50a408388ae))) (q (q (w 0xfbe57b821b01ca 0x57c0c387eb01c9 0x20c1fd83f507de 0xb5c1c28131025a) (w 0x1b640ca8bcf05b6 0x1bfa041c1b3178e 0x2a7a0cac68b09da 0x1a745e386d90276)) (q (w 0x29240d9c6030106 0x2edc3ea85d6870b 0x6ce0d98bcb070a 0x20221c2c0090b7d) (w 0x6cc5e386d90dce 0x18ec1a189a087df 0x245c1f786030276 0x1b640d984570dce)))) (q (q (q (w 0x1164041869d178e 0x3e40d98bc70db2 0xfbc301813b0c76 0x2d5a0d9c0830d3a) (w 0x2dcc2eb43ef8142 0x180c4988c15013a 0x7240d986210282 0x21a20dc0830d3a)) (q (w 0x1bfa043c43b0566 0x76c57b80870596 0x7c5b982451646 0x1c9434585d70cea) (w 0x24c46078c15013a 0x18ec373841b00d2 0x18840a08603026e 0x1b64041869d0366))) (q (q (w 0x4dc54f4087978e 0x20c34e81b30c42 0x47a20dcbc70db2 0x40228cc05301ea) (w 0x21a2a9cbe101f2 0x11645b883bd0a32 0x180c31d8c310836 0x6cc3108141026e)) (q (w 0x2f1c36c80830d3a 0x14e436c40838dce 0x6ce1d88552810f 0x3dc57583ef025d) (w 0x106e2ca8b3a87df 0x106c36c89170cb9 0xcbc19583ef008a 0x2b741538be10826))))) (q (q (q (q (w 0x3dc1ee80830dce 0xa8c56e40458366 0x11640434045808a 0x1c5c35f8a0b0dee) (w 0x3254569832f0656 0xf7404186e7008a 0x248417940458366 0x1b9c3d1840d0742)) (q (w 0xd9422a86d8810f 0x150402f41b386c6 0x106e18b8a268547 0x14662da892b0df9) (w 0xd2a2a9c05b06a1 0x25cc3b745bf86c6 0x35c06780d31642 0x1fae0ff8baa8e93))) (q (q (w 0x532451c0190e35 0x220c00548b7821e 0x19ea490c19d165e 0x2082495c027068e) (w 0x1d2449548218096 0x43409680270cf6 0x2b323a4c0270cf6 0x12fa495c4bd099e)) (q (w 0xbb41c189c90942 0x12a44ea497385ce 0x263e10a858e8953 0x268600b89cd0c9d) (w 0x13cc50ac5031361 0x16c43c788cf07da 0xeb23c7c7690bce 0x116c3b44a1995a2)))) (q (q (q (w 0x16c42f385870f1e 0x25a420645b18ed2 0x1e3c2d884568bcf 0x1c52645b18ed2) (w 0x1da6504800b8016 0x1e3e58a85bd17e1 0x1c3c36b85bb0d29 0x5840b2878e8e1f)) (q (w 0x20bc51f4a0982ce 0x1f8c313837d109e 0x20be2d885490a7e 0x16c43f18a3f0c4d) (w 0x213c1be8a089447 0x129c0c28500944f 0x19ac2de8662945f 0x214c54a878e946f))) (q (q (w 0x1c3a51dc5b10b22 0x288a526c5b113a2 0x28f62d88a4d147a 0x2a7e13c82610ad9) (w 0x2a7c3c78a2f159d 0xd5c50c4a2f8a02 0x140508a2f006a 0x212420883ad0136)) (q (w 0xbcc5e484d7094a 0x20bc29d89af064e 0x288c51f8a3d144e 0x1a7201aca4d0b62) (w 0xbf21abc6d90b7a 0x55c3c742fd8646 0xd408382fd02b6 0xbcc5e484a509ae)))))) (q (q (q (q (q (w 0x26bc42483270662 0x289c511853b147a 0x20bc2d88a4d147e 0x1e8c2658bc8806b) (w 0x288c5268a27006a 0xfe438740358b62 0x16dc58a42fd8c4e 0x106c01a4323846a)) (q (w 0xbcc29386de864f 0x10941f98795135e 0xd441786270e1e 0x149e19785b1064e) (w 0x27141d889e10759 0xd441787a31102 0x289c19785b1064e 0x56c19140358a4e))) (q (q (w 0x21344e2815902ae 0x1f8c1be84251292 0x16c41978527006a 0x16ec34b82f2806b) (w 0xbb4505432794ca 0x16c42658a3a8a4f 0x1f8c01a870f03de 0xdfc38741ef88b2)) (q (w 0x1e8a01ac0350702 0x1f8c01a85b11386 0xd40f7870f1412 0xd42d881ef084a) (w 0x16c42b08738806b 0x28c20f7c70f0fc6 0x16c4504870709ee 0xdfe0f787e30e1e)))) (q (q (q (w 0x1c3c2d883871415 0xe4a1c3ca0903de 0x21643878035012a 0xe4c2c0834116fe) (w 0x16c41bf83870732 0x1c1c38787e3006a 0x7be0f783171412 0x75c0ee8b890f1d)) (q (w 0xc5e38787e30b62 0xe0c2d882f11415 0x1e440f7437f83de 0x15863ca85b0870f) (w 0x114c2b0837f070d 0xbc4293437f83de 0x296c18d43878b62 0x149e14781248637))) (q (q (w 0x59c0b081650645 0x158621b8a1a8647 0x7bc2d883231416 0x159c3be88668b03) (w 0xdfc2d8873908da 0x159e0f7858107f2 0x12842c881af17c9 0x1ce461e87d11336)) (q (w 0xdfc4d484bf0996 0x13cc19185b1070e 0x10940f785670a06 0x1162191c1ef0b62) (w 0x23dc4d8437f96e2 0xc9c21b83ed09a2 0x7bc17e862707e6 0x115a0f7c3230b62))))) (q (q (q (q (w 0x27442d842fd8876 0xc9e387832383de 0x2d021c3c34518ad 0x1d8c62b43f38a5e) (w 0x6bc05a8aa8886f 0x164429682b7152a 0xd42d8858b10a6 0x104442180f90996)) (q (w 0x15b201ac5b1081a 0x7bc2d882790eae 0x7be0ee8326816b 0x66e152819b15e1) (w 0x1d9c439851f101d 0x6bc0cd81a70b1a 0x150451b81ef0f1e 0x1654265870b016a))) (q (q (w 0x1e8c252853b06ae 0x1f8c1938a09006a 0x132c19340358b62 0x278464b40b58b62) (w 0x1f8c252849d132e 0x12ea0cdc5b11412 0xc5c27e41a790fa 0xc9c01a819b064e)) (q (w 0x101c0d3419b816a 0x1f8c01a80b50336 0x2d6212858a806b 0x2e0201ac3230069) (w 0x132c0e7419b884a 0x8545c2856c834f 0x73e29784550b1e 0x211a0f7c03505fd)))) (q (q (q (w 0x265a13cc2f30f46 0x14fc4a884cb1792 0x314218bc53d109e 0x51c226432388e2) (w 0x1e5436985fd082e 0x15b2193c0350d2e 0x1e8a1abc4a716f6 0xe041be832706f2)) (q (w 0xc8c433432786c6 0x15b218bc317064e 0x2fac0d38757094a 0xc8e26586b906ae) (w 0x2fac25381dd1671 0x21f45bb83230a5e 0x65c6364317862e 0x19145b482da8647))) (q (q (w 0x236a193c19f03c2 0x30d21abc6c70716 0x12040e0438b8a8e 0x2664327440789f2) (w 0x30ac0e089a70902 0x31843494481833e 0x185a253c297053e 0x4ec09a8693150a)) (q (w 0x1b3c2d5805e897f 0x7c436882db04b2 0x17e00b80970ea2 0xe3c62985eb08b5) (w 0x98c30b81390d8a 0xb6c14d864f0c62 0x7c464d88f10f16 0x2b8c629456780be))))))))) (q (q (q (q (q (q (q (q (w 0x5143628581871e 0x1d522d8c5670d26 0xbe63de8bcb05f2 0x16c42dbc61700be) (w 0xa7e14f8adc8b63 0x17e02f85b10caa 0x17c31881370b6d 0x168a02fc5670d26)) (q (w 0x88436885ad10f2 0x1b2c04b87510acf 0x16c65b0805f80be 0x24405083570f09) (w 0x205403280590eaa 0x22a40c5812f025a 0x18c409c86c516d6 0x98c30b82d90536))) (q (q (w 0x16c432781eb05b6 0x2221abc05f1936 0x41402c875500ca 0x1b1445483570212) (w 0x62c31886170272 0xb6416d829b04c6 0x16c432781eb16d6 0x185a02fc05f1936)) (q (w 0x1a4c00b813705f2 0x303c00b42f980be 0x17e17c863100be 0x4f43188a211815) (w 0x17c3628ca30bf2 0xd5e14d828885f3 0x11c02485c5012e 0x18c460882f90eaa)))) (q (q (q (w 0x17e40a38693027a 0xbe602f86c51946 0x25c3cd8115133d 0x4b409880f70026) (w 0x1a4c31882f9018e 0x1b140a3813d1946 0x25a08ac05f0bf2 0x4c07b80170fd2)) (q (w 0x4540638131025a 0x1fa4086809685f3 0x31c098812d0026 0xbe4318813b0d26) (w 0x4e08a805f0bf2 0xbe607b8bfd13b5 0x168c32785b30771 0x15ec12a83b98d9e))) (q (q (w 0x25c16182d905ae 0x18c40a0869305f2 0x17e40098617026a 0x95418042c380be) (w 0xcf409882c3181a 0x1a4c31882f9012e 0x4c30b8141026a 0x4e02f85f90006)) (q (w 0x159a161c5410b45 0x185c09a86310562 0x45402f85f90fd2 0xb6c0c387610d96) (w 0xc7415142f984aa 0x4d430b80370a82 0xbe460689f90c62 0xde08a805f0bf2))))) (q (q (q (q (w 0x15ec12a82510771 0xde01b82d905ae 0x322c09a8a730c61 0x1b1c133825f0c2e) (w 0xdc04b805f0bf2 0xa8e16c82d7030a 0x4c3de87bf0ea9 0x1b1c3c68c8b012e)) (q (w 0xb6416b8185006e 0x2bc06c42a38546 0x12fc31880fb025a 0x17e416b82a304ba) (w 0xdc04b801300be 0x245c0848ae88547 0x185c3de8bdf0eaa 0xa64318864f026a))) (q (q (w 0x25c151829b094e 0x17c2fc86c7006e 0x33aa01bc013022a 0x195a151cb1f14ce) (w 0x1d54544843901c2 0x18c407d87bd025a 0x1a4c0a0813b0c2e 0x4540098037002e)) (q (w 0x9aa009c05f0bf2 0x31ea01bc5690432 0x1284280405f80fe 0x2b6056811e81c3) (w 0x113207dc0131121 0x74c322411586de 0xc220c9c1930532 0xa64327426b803a)))) (q (q (q (w 0x26240e04299852e 0x2c5c52f42f98386 0xee605382068603 0xc3a21cc8fb0c2d) (w 0xfec1a244a7884a 0x159e404877d097f 0x1f7212bc29d04ad 0x16c6009857b833e)) (q (w 0xd404b86cd0716 0x1f321c5c693176a 0x12f2268c4d10656 0xa8466645b790fa) (w 0x70c0be864f1342 0x67c43e84c30e36 0x129c22a45eb812e 0x11941a686c506c6))) (q (q (w 0x130c19285eb00b6 0xfdc2db84d310fa 0x137c17f819f09a2 0x140c5da80350d8e) (w 0x19a412286170f42 0x2b22232c0970d26 0x1acc04b819f10fa 0xbfa232c7a108ca)) (q (w 0xd4232830f1202 0x19a41238503176a 0x31a2187c38b0d26 0xc3c2d8438b82ee) (w 0x25c01a8bb50d26 0x20a426e8476861f 0x150c2e386c9110e 0x64c0cf84e50a06)))))) (q (q (q (q (q (w 0x2162232c097061e 0xa7414c888717b6 0xa1223bc193033e 0x119423b819f041a) (w 0x83604b84e5061e 0x1ea43278a931639 0x1c6c0c981c103b2 0x5ac04b8271033e)) (q (w 0x22444e74193841a 0xd400989cd0a76 0x7240c98693176a 0x5ac04b819f0382) (w 0x21f45eb430f841a 0x25c0cf81c109ca 0x29e2106c20d02d6 0x12f426185890816))) (q (q (w 0x834187887d033e 0x1e842bd420d812e 0xd45da8693041a 0x64e00980970326) (w 0x2cc2106c19f10e5 0xc3e3be8433093e 0x714248831104d5 0x10ce250817101c2)) (q (w 0x64c365820d012d 0x11de239882488cb 0x7845da8ac70d25 0x1e84664449f8392) (w 0x124c27a86450532 0x15440c986cb012e 0x29420587848533 0x21ac107875514be)))) (q (q (q (w 0x21dc3e386450036 0x67c25e84c309ee 0x1544009849e814b 0x127e0c986cb0b56) (w 0x193c14c80a50a01 0x67c25e849f134e 0x64c365809716ee 0x7846658692814b)) (q (w 0x1b2c33480130392 0x2a6405242998326 0x29623286d108ee 0x119605285510a9d) (w 0x15b436283f70871 0xa0c48c84f513be 0x724363833b097a 0x1b3c365819f1856))) (q (q (w 0x1acc1e0834c8873 0x130c1b18355064a 0x27a40e1850100b6 0x67c0c986cb069b) (w 0x25c33486930872 0xd5623280a50326 0xd540f0819f0699 0x2940c986cb012e)) (q (w 0xa6614c86ce814b 0xa64322820f0601 0x1b2c42c84810a7a 0x25c052819f0326) (w 0xa661248cc6814b 0x1b12180c2471219 0x16ac2d786cf0aca 0x1e4c16a434d806a))))) (q (q (q (q (w 0x1b2c0f68097053a 0x25a1aac64f0326 0xf060c986cb0bb6 0xd5429584cb0619) (w 0x2940c986cb0782 0x30ac57f430d812e 0x25c0528b830a56 0x20f21aac1930d96)) (q (w 0x2ed401a80a50026 0xd54146830d0d26 0x30ac0fe8b34861b 0x1b441a680fa83fb) (w 0x1a4c5da81c9061a 0x7f40c986cb03c2 0x25c05281930d96 0x1ca428d886a81f7))) (q (q (w 0x70c00d8b1714be 0x3ec052819f0382 0x132c15f4097812e 0x16cc2d586790ce6) (w 0x19e2052c7e50cee 0x2eec20c867310be 0x19e405282ab055e 0xd42d985ab0ce6)) (q (w 0xd1c33040a58cee 0x12dc43240fb804e 0xb5c0c28c8a8327 0xb4c33c41fd85b2) (w 0xafe2d780a50ce6 0x2182186c29104f5 0x2e1c258434d8042 0xd5629e849109f2)))) (q (q (q (w 0x1ec098807b0699 0x2a0424781c68783 0x1ec430843980f6 0x41c32144658782) (w 0xf0423281a108ef 0xf0603d866f00ba 0x190a232c4831541 0x120e3908481948e)) (q (w 0x198c09b810d14ad 0x31c306812f006a 0x18a42418b730392 0x29542d685a8891f) (w 0xaac2128b64893f 0x1c6c330849f0cf2 0x2be40f0867309be 0x31c00f8b73091e))) (q (q (w 0x120c1e086670cde 0x7ba241c131025e 0x1bc23b448f858a 0xbfa23bc48300ea) (w 0x150c62e449f89c2 0xa4c2b8849f0ce2 0x1d0420b84250cf2 0x19dc07d86670cde)) (q (w 0x297c33040a5814a 0x2ad431483c1014a 0x1d40378477025a 0xd8c1a740a58906) (w 0xbdc1e583dd08b6 0x29429e867109c2 0x4b405d80d1012e 0x190c02d83c10cce))))))) (q (q (q (q (q (q (w 0x11dc241807500de 0x11641a1811e814b 0x19bc5df434f952e 0x29605280f9014a) (w 0xafe01a85b9057d 0x132c4ce4477889e 0x78c26386728907 0x183409c8b731516)) (q (w 0x27454e86290c86 0x30545248131105a 0xafc1e0866700d2 0x11da15fc0a50cd6) (w 0x19ac15f85f106ce 0xf061e08667014a 0x2c2c582875d1059 0x50c09e860d0c52))) (q (q (w 0x120223bc0a50cd6 0x18345858b050eba 0x17c423b83c11516 0x296052866b057e) (w 0x2afa15fca510259 0x23ac01a43c180ea 0x12061f589d688ef 0x2812253c28d04f5)) (q (w 0x131e0b983d11526 0x131e263819d1665 0x320a268c17307a2 0x5b426882a1054a) (w 0x297c140888689a3 0x5b4371899110fe 0x5cc5d2416d89a2 0x8e611c828a89a3)))) (q (q (q (w 0x6a426888e91a1d 0x5b60ba816d036a 0xf460b6817307a1 0x5cc1e8816d098d) (w 0x71c0238cbc82db 0x240b685470a9a 0x6bc64143d1833a 0x131e10a81c111ba)) (q (w 0x1c6a117c22f0479 0x7fc2ec816d00ea 0x131c11743d187a2 0x67c0b683d1047a) (w 0x23d402385d882db 0x2812117c16d038e 0x1fac145822f02e6 0x1bc292422f82da))) (q (q (w 0x5b41178237038e 0x91c33d416d833e 0x5a4208422f8d1a 0x14ec28a8513050e) (w 0x8de58b823882d3 0x8e60ae84d70ff1 0x255a143c1dd134d 0x282c18b43d187c6)) (q (w 0x120e2188482898f 0x3252268c3df0895 0x2c9436c4513884a 0x14f437e45158862) (w 0x684261451b848e 0x146c16645258666 0x146e28d82d08a57 0x16ac37b84f30df9))))) (q (q (q (q (w 0x27d443344f38b5a 0x16c61bc88490f46 0x23c048804100b1 0x744e281568083) (w 0x23845c9832f109a 0x24619780a8803b 0x1bda054c7f3059d 0x1bc442c84dd10e6)) (q (w 0x1b9c47f82f282af 0x5ec1f78a968b8f 0x27fc19582f3076e 0x1b9c2158c95171a) (w 0xf7c29c417b8b8e 0x1b9c21e841087df 0xa9e15381208857 0x12dc03a816f038d))) (q (q (w 0x265c47e85388b8f 0xacc15a87310b8e 0xcbc37b86bf0242 0x20c2eb82a710ce) (w 0x11444286d9076e 0xed456982ed04f2 0x1b9c21e842b02f6 0x1445be8ba082f7)) (q (w 0x3aa028cad302f6 0x2654275417b805a 0x120c26286f70366 0x16542a4853f133a) (w 0x1afc21880450b3a 0x3e408083a1065e 0x23f4227404595a6 0x14417488508367)))) (q (q (q (w 0x179a022c0450202 0x3e4022405185ee 0x272c23189ae808b 0x1ce2153c2ed0656) (w 0x1dca15acc3d0312 0xe9425b8a97037e 0x3e40808413076e 0x1142b98c810862)) (q (w 0x162c1da8010837f 0x1a1415382f3037e 0x4621880450ae6 0xbcc00880f91115) (w 0x15cc3428431054e 0x26c0754011808a 0x9a429f83ad0142 0xba4173803307ee))) (q (q (w 0xba4342899d0067 0xba429f83ac8137 0x1e9417b892c837f 0x150417e86870cc2) (w 0xea465b855d0a7a 0xba42c5899d037e 0x336c209832f0cfe 0x320407c81010136)) (q (w 0x10c402285730022 0x48607c81208137 0x26e218809b0b21 0x26c2c284310241) (w 0x441748535043e 0x87e1978708837f 0x26ba1d2c43111d9 0xed6174832f0a7e)))))) (q (q (q (q (q (w 0x3e409080b70201 0x1614218801105d2 0x2de0df852f0136 0x14fc3438051196d) (w 0xd9405b80330a7a 0xe943d283b50cfe 0x16740df852f0e62 0x10c400889d30d0a)) (q (w 0x15cc04d84cb0d12 0x335a019c0a3008a 0x16544418069175a 0x23b43d283650b3a) (w 0x19fc01987451902 0x1a24569832f096e 0x4404d84c50996 0x15d421880450ae6))) (q (q (w 0x70c0be871a8023 0x1c4c33a4033833e 0xfd41fd89ba808b 0x1654282894480a3) (w 0x28e38382228137 0x70405bc1d70bd1 0x1882090c1f90c92 0x1de20bec6250ade)) (q (w 0x24ec36b41bf9472 0x67c25e4223912a 0x1a1c2b886f4874b 0xede0ef82da876b) (w 0x12844d384b50921 0x216a1fdca1302e2 0x41c215c7730042 0x9c20a8a690216)))) (q (q (q (w 0x42c21544838f12 0xd1c0138685156e 0x1e24110848315a2 0x238c3a9442b80f6) (w 0xcbc215448380f6 0x10ae05282211806 0x35c3928b3708d1 0x1ec098446980f6)) (q (w 0x10ac234c46909d7 0x77c1c287528a0b 0x9c3e0867e8a6b 0x30e43fb455d8a0a) (w 0x141433f855d00ea 0x19fc3e5842b004e 0x1fda2aec0270a0a 0x157406980cf0936))) (q (q (w 0x67455885050856 0x34c06787f70212 0x10ac282867f0aba 0x16cc11a442b804e) (w 0x21bc0f285059906 0x33ca2aec31d173a 0x1f843bc89ed0c8e 0x15043ac8161063a)) (q (w 0x10943f045858586 0x171e18e8781063a 0x16cc2e3886f0469 0x21bc64145c7863a) (w 0xc742e38cf1063a 0x15042c282c30fc2 0x8d42d5865e8587 0x13ce27986fe8b0b))))) (q (q (q (q (w 0x1d6a2e3c7df0b45 0xb4c3b087e710de 0x168c2d586c08bcf 0x17ae0f082da8bd3) (w 0x151c29945f98586 0x9542f48b010d86 0x93c2fc825104b2 0x1fd22f4c2c303c2)) (q (w 0x94412a8b010466 0x3232119c1e1049e 0x2c0411987df0a8e 0x94412c82550b46) (w 0x17a416d81e1049e 0x113a119c2c303c2 0x43452f425187be 0x3161d480c484ab))) (q (q (w 0x43c12cc1110bad 0x17a61528af68587 0x1d42fcc0d30265 0xeec48f84028bfb) (w 0x333a1ddc45719e6 0xf7c663440388de 0x146628c80348c2f 0xc5a313c2ed1391)) (q (w 0x159401a431785a6 0x15762ae80348acb 0xd2322c42d1435 0x10ec22c4655940e) (w 0x4562dc81148877 0xf22f3c5e70069 0xbbc36f403d8b6a 0x28e12780a28b6b)))) (q (q (q (w 0x2dd232bc84f1189 0xf2421546698f6a 0x1a4e395842a8793 0x20e20f4c9cb03d1) (w 0xdf43bd46b3821a 0xcfe173833e8d8f 0x25ca254c1610951 0x5240aa46cf85de)) (q (w 0x556013848e8293 0x142247c2d3098d 0x424490405187fa 0x10ce0ee8432898f) (w 0x6aa274c5bd09d1 0x138400041ab82ba 0x195632a831c8003 0x20ca01ec5510079))) (q (q (w 0x16cc38846df8ade 0xcfe177833e8deb 0x131a240c3ed0901 0x7540d544c780de) (w 0x756229891e8357 0x24aa0f7c74903dd 0x9740034453833e 0x5a428e400784c6)) (q (w 0x1c3e0638b2c82d3 0x25d2389c4b70819 0x310a390c2a50542 0x28741ae472b83a2) (w 0x3c413d47098e12 0x168c2f387e08e8b 0x78457145c78b8e 0x16ac37685e78f22)))))))) (q (q (q (q (q (q (q (w 0x168c212831d0842 0x10842f346ed8b8e 0x109418e86ed0dd6 0x2022f3c5c70b46) (w 0x1d8447684af190e 0x171c2d1831d0bce 0xe0c50540818a96 0x1e62376ccf30f2a)) (q (w 0x1bb42ae8b9f0a8e 0x33cc22b886f11da 0x2042d182330692 0x28ca040c5e70b8e) (w 0x215c16c42338556 0x16cc346455d83a6 0x150404045a38d12 0x1b742b886828103))) (q (q (w 0x179e66186828b8f 0x1bb6307824b0d19 0x19823a8c19705f1 0xc441c9422f845e) (w 0x1b6c29c86f88727 0xa5434747558d82 0x2da14ac7ef0c56 0x138437940b783ba)) (q (w 0x2b6420a47598d82 0x100c261475d8826 0xfac22a47618976 0x42c68947678cae) (w 0x4bc098834d0ef3 0x137434c434d80f6 0x12dc27e477b8d36 0x6dc1aa47858f66)))) (q (q (q (w 0x122c25e41b78972 0x1e1427b81b7038e 0x1ec47087190f12 0x7ee1a981fa8973) (w 0x336a1a9cc9f0d79 0xf741fb83cb017a 0x1cc413282b68e33 0x15cc33a4785842a)) (q (w 0x7a438c478f8cc2 0xbdc3c7887d0e33 0x14fc04b832f17b2 0x1e4e29e879d0a82) (w 0x59c0b081650e61 0x1e6438c878e8f33 0x14fc04b82f710fa 0x1c6629e879d0a82))) (q (q (w 0x27b44f58707135d 0x1e643c9853f0a7a 0x1c1c38c8bd88e0f 0x10c45bc80108e0f) (w 0x10b41534719992a 0x324433d42a7992a 0x18ac09c813f19b6 0x1c6464a80830ae6)) (q (w 0x17444708bd88f27 0x336a2e8c319062a 0x17442b68261120a 0x6ec5c18417118e) (w 0x1c1c29787990b1e 0x32543c9853f196e 0xc5c1978a028377 0x57c3838c9517b2))))) (q (q (q (q (w 0x12940d342618a7a 0x17840e682ce834f 0x16842ca84750296 0x1b9434e82f70b3a) (w 0x141c23a414b8cb2 0x336c07580bb079a 0x12b4190814b125a 0x98417b81a7118e)) (q (w 0x86c10a856d0926 0x1e4c0dd828d0556 0x82c0af87990b3a 0x32542a0878f0a5e) (w 0x14f43ce887d0e0e 0x2bf2075c53f196e 0x1e9428983f3039e 0x57c297853d01d6))) (q (q (w 0x265a075c707192a 0x11541b1831912fe 0x32542ce85950a26 0x231c15387070f32) (w 0x2a341cd414b8926 0x24a45ec41a78722 0x60c0c481a7003a 0x265c26284d30e62)) (q (w 0xa9c3cc8c950f46 0x1e9424988c701d6 0x1ccc25e401d8296 0x216439884d30ab6) (w 0x325400e84a30956 0x65c398401d81d6 0x144c22a414b81d6 0x1c0c1a587a506c6)))) (q (q (q (w 0x2f6417b83250b3a 0x15cc34e4189865e 0x52c2db41a78cf6 0x3ac64a873109a6) (w 0x20c2b982b88297 0x157c2c741bb8e32 0x325438c815d0f0a 0x241465b41cd8296)) (q (w 0x105c21287a50a7e 0x336c0d381bb039a 0x32540a5826904ca 0x160c0c484ba8297) (w 0x6244d741bb992a 0x14b43ce8cb70376 0x15b429e887d0a7e 0x3254463801d0296))) (q (q (w 0x285c2c8401d8e0e 0x13643d28c79119a 0x2b844d289d506c6 0x69c4cb82e9094a) (w 0x3ac00e82d30996 0x32543cc82a70e32 0x15c4350401d8b2a 0x5c040809681d7)) (q (w 0x52e21882b6802f 0x18cc34a813b0bf5 0x15c430741898766 0x3f433f41a78c4a) (w 0x17cc2b8860681fb 0x39e01480e68377 0x5a00ec53b0039 0x236a0e6c3df0a8a)))))) (q (q (q (q (q (w 0x10d20e7c809097e 0x82e48a8bc11196 0x185210ac4dd0dc1 0x13e4256426189c2) (w 0xc402042698632 0x7b4070403183d6 0x204158878c8083 0x132c4ad84a881c3)) (q (w 0xc660ee8aaa862f 0xc865c784b108b5 0x18a21a5c081068d 0xe4636f81f70a96) (w 0x1b6a1cdc219131d 0x4fc31186050ace 0xece37581370276 0xf3636d81470c09))) (q (q (w 0x27421f9c25f16bd 0x4fc3084435922e 0x18ca23ac6090c32 0x106c17944a3826e) (w 0x299c22c441b93da 0x2c140608a60894b 0x12a64988c1514ee 0x227a255c0d70259)) (q (w 0x1f0c256c3ab020e 0x24440b444b18d22 0x2c9c1a844bf8e52 0xc94258805b0a86) (w 0xd442a185ce86a3 0x2c621a8c4b10692 0xd461a884150756 0xd42258c5cf03dd)))) (q (q (q (w 0x19ea12dc54504b6 0x282c66f40eb81d6 0xd4621a88ed08ae 0x622269c72914bd) (w 0x3cc3b744f9905a 0x1d45b64507825a 0x3e45fe882c8a5b 0x157e1ef88e48ab7)) (q (w 0x1b522c1c0f100b9 0x94636486f304a2 0x82611e85470411 0x53a2dbc54d1279) (w 0x54a2e8c4150142 0x16dc0cf84c31626 0x16de2a38ac3065e 0xbec47e8b6711c1))) (q (q (w 0x1e8c3d2803d0a92 0x53c4e284170a26 0x32543cc8993065e 0x745618081006a) (w 0x2b0c0a784ad0b6e 0x130c2a58858895b 0x12b62568547065e 0x87c02385490eb9)) (q (w 0x1fb22f0c3310012 0x1e8c209804d008e 0x1e6404888590bc2 0x12b419885b7192a) (w 0xccc52743318a8e 0x12b652485de8827 0x5e22dbc15f1185 0x60600a8181007a))))) (q (q (q (q (w 0x178626e85490c6d 0x14340cf838b0bbd 0x13741c886368c13 0xe744e286090c56) (w 0x18bc39d86370e2a 0x105c47384df09ba 0x178417f43918c7a 0x18f42d983df0c62)) (q (w 0xbfa304c6330ade 0x18cc1c8860909ce 0xe4631e856f0b66 0xe744af864717cd) (w 0x27bc4f3845d0a12 0x15bc2ba86350a06 0x139426f862f0a42 0x12f2273c4dd0c6e))) (q (q (w 0x1784273450999de 0xe4631e839111ce 0x139e07a80f30bc9 0x2ecc263819d14d5) (w 0x1c6c03a8150833b 0x54652f875f0936 0x4bc3dc80750ee5 0x5e2304ca250bc3)) (q (w 0x77c03481c50b32 0x1a220bcc0050102 0x17260e481e10b92 0x27a2318c0bd0791) (w 0x112a364c1a918ce 0x20c28c86ff0aee 0x180c2ca859e8aef 0x26dc2c38bc08dbf)))) (q (q (q (w 0xa6c08181228dc3 0x1074286863b00ae 0x40e04186df082e 0x5f422f83e50aed) (w 0x7c467382db04c6 0x1b8436c810311e2 0x20433a86ff0dce 0x1d943fc4103992a)) (q (w 0x48e26581e105b6 0xa044a184f705b1 0x212c56484bb0586 0x31bc08186bf065e) (w 0x14fc3738123192a 0x2541e188290a92 0x2d142eb410388c6 0x1bda091c98d183a))) (q (q (w 0x2f5c57f428181de 0x71a14dc19f0a12 0x54a161c17700ea 0x2a4c14482c30212) (w 0x21640cf8bdb19ce 0x4142eb445f8536 0x17e42a686b28a13 0x143634e82c10cea)) (q (w 0x15de0138a5f0d15 0x17e6013819f0d15 0x1ace03a806f0bad 0x32437e86930c41) (w 0x1acc3e085410176 0x7fc366854b0de2 0x1a7416086750a9a 0x1a2c2fc85dd0dbf))))))) (q (q (q (q (w 0x1a2a2eec577004e 0x117c2bb80270dbe 0x9c34584e50bba 0x9c086868a8aef) (w 0x1a2a2bbc5770bbb 0x70a2fcc02704aa 0x1acc05b850d04fe 0x1b9c04081ff03f2)) (q (w 0x17742fc80270d16 0x7e64b385770dee 0x9fe0fc851905fd 0x4ba286c1f905fd) (w 0x1ef45ab8bcb04b2 0x7f65b781fc84b3 0x18845d383e51051 0xf9404185388aef))) (q (q (w 0x2c7c46d8cea87cb 0x12441358b5a8bbb 0x153c5c8818b02fe 0x1cc425981eb05b6) (w 0xec4155840d19c6 0x219c2c583951196 0x23b44dd8457120e 0xa9c3c083bb19e6)) (q (w 0x325400e85130e32 0x2f0c46d418b8102 0x34320f5cc4d0846 0x1432135c32f183e) (w 0x22fc46d43bb806a 0x2b8c22c4423865e 0x1b7e4b784148bf3 0x1fca370cbb716a5)))) (q (q (q (w 0x105c44646e58e32 0x7441b7851909de 0xdbc28c8083089a 0x2c6c51087f28de7) (w 0x1ec45088030bae 0x137c26e86bf0de2 0x1e7c5e646f38de6 0x116a381c5ed05ae)) (q (w 0x1b9c37986d900a2 0x1bce14687030d3a 0x1fcc3de8b590bad 0x1a74373805105fa) (w 0x283a028c28d0e06 0x175c292849b1212 0x2c1402883970906 0x14637b86030de6))) (q (q (w 0x2edc12c8c1d0fe5 0x1c0c34e80511262 0x2d643f94051851a 0x1e2212cc28d183a) (w 0x1bc447081b7836e 0xbfc26f84dd0d7e 0x2c240e387f30022 0x175c5b98021003e)) (w 0x1a74098809d04b2 0x30040348c15006a 0x96637b828d03f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312449737063961360003637638086690),(3,8412584594056007590023),(5,1026919682631073934),(6,1026919682631073939),(7,657604719695413264),(8,9335142474671975383163),(9,14362001441),(11,14362820694),(14,16711630971),(19,516155),(21,828755250638954631),(24,524949448326762068645235622033),(25,12550742158),(26,1572993),(27,9039881982802352586920),(28,53198934853679317580349574),(30,1035928528602734689),(32,1085494517749522601),(33,66498447197157976588845200),(34,73146727507738756750254118),(40,9335142504358520700989),(42,9335043388333347782801),(46,125358218363022),(47,564566249851293671611146838159),(49,11812348043),(54,74962256289190918019350625),(59,15503843463),(64,1581239),(65,16241279009),(67,76473487332688697566494834),(72,125359493865611),(74,16175087821),(75,14362787926),(77,37178933583177474428526617),(81,132505983983792),(82,1490998),(84,4908803684931148248957000553463840),(85,4612231017210392829981),(86,8117274542246364078220),(87,869294244422115472),(89,9335043392731394293913),(90,139104597410017),(91,1085492866602918065),(92,65289816381322892860866696),(97,9298167937122211668057),(98,8412683683694915035283),(102,12953428125),(110,11812577446),(111,128106460790951),(112,9335169500119573962904),(115,7969682573058819367047),(116,68010047175517434285293712),(117,1135012671696887872),(118,7453178230496528367648),(119,576527830096666686),(125,12214329398),(126,1135020368278282318),(127,842273745968119942),(128,139102315061402),(129,8929309617396072276082),(138,508960090381090833),(139,121508115734677),(141,8154433764214355206280),(142,102816283811987),(144,72846193189352766977687718),(145,1089989317860925554),(146,517946946456313882),(164,3689583026114675408906),(165,76472712416300919709663404),(166,91819019944070),(167,94018043199622),(168,102816619479194),(169,124804368777350),(170,67077591801915),(171,9335142498862103412847),(172,95117554827398),(173,99515601338502),(180,8966135548799899549850),(182,131953946189936),(188,126456790409361),(189,65289410679054060817121415),(190,1135040157205880856),(192,1035919732711039073),(196,1008911880117420065),(197,73148424815405855434817659),(200,10994808940074740629548),(201,596754806382429116039723049104),(202,9298248986521670393966),(204,76170813065839330475040839),(205,9335137994166656237780),(206,8412557555414403735686),(211,1135009370880303128),(213,779206308150755462),(216,1035942827086372998),(217,41210976767118297758225683717888278560),(219,69823177754121631828369550),(221,1135009370343432208),(222,102816686727315),(223,1139547610225057999),(230,1094476972153380953),(231,125359426314385),(234,76473487341701395386130641),(242,139101174341777),(244,133056075317453),(245,136905372762337),(247,105561304449088),(252,16241279039),(253,8892348571956647878833),(254,1121521664494370987),(256,1008889889078911009),(257,702645114417717281),(258,837769598330101906),(259,1089971177462849682),(260,56221839838157080735432850),(261,1026944424528289937),(262,139104396001467),(266,126459206049903),(270,8412584596256037666984),(271,13893181582),(273,1080987069696835665),(275,752135226389880854),(277,12416393279),(279,9150449853955188408377),(280,13892763795),(281,1139544311153041589),(282,1116991675178483832),(283,842273747444777127),(284,9335169526511208628397),(285,1135043461780562040),(294,72846267151986491592884366),(295,16175112368),(296,614087780985281643245237567520),(298,1532082),(299,16980123835),(300,9335142504357983830077),(301,133603548848192),(304,927825093571960856),(308,1049465171041722536),(309,8929215037956546445426),(310,1103485275215413400),(315,549472143847866410),(316,1139536063742148755),(317,549472143847800858),(318,9335169527061702738093),(319,1089938187684266081),(320,73148867100368275818274878),(321,102816753819818),(323,132506654687401),(330,1135009371148263485),(332,4464634536726706446361),(333,138554573078715),(335,12550840477),(337,1085492869622636697),(339,133054665801851),(342,47153494035810483368894497),(346,139104395853993),(348,6862891440529069260833),(351,819741453911638070),(353,15503540359),(355,8486466157489234174016),(356,1139531664621772981),(357,562985691509096496),(361,139104932995265),(370,14499591248083033849922),(378,100616790794378),(380,1035927981665894568),(382,139103322177693),(383,70376932360254),(384,4464404833902378016800),(385,1695883),(389,1116995522328051832),(390,4612235493320014774298),(391,76473450461725696653500592),(395,9335147008512736460969),(396,139104396042409),(397,1116998272919207993),(398,138555110064257),(400,1117024664621424808),(401,11611021454),(403,132506453549243),(406,1013425378637856907),(408,13893034107),(412,8412710712440176369806),(413,15168282794),(414,100615448510550),(415,1117025214175879373),(418,123709555286161),(419,12550848575),(421,12953542719),(422,13893107776),(423,68010194627865137105731722),(424,5132063716900431909651616389234832),(425,8855473096552094556231),(426,69823804952427337207824526),(427,869297543829495962),(429,41875550232383128860478830525384286350),(440,73147612721771263569043518),(441,119309226336310),(442,1026937277300465809),(447,1026944424864284817),(450,11812429963),(451,1139536065151565969),(453,127007485935751),(456,74959156763271189135605788),(457,8265082710607389057168),(460,1008923428546789520),(461,139102986379445),(463,1532054),(466,15839543483),(473,9335169459979681013789),(474,1135033562417815654),(475,12953518225),(476,1089987120515678387),(477,1089976671128141934),(479,134706416558269),(480,1761415),(482,127005405356167),(483,48384350765126),(484,463919145969770518),(485,48384350666774),(486,9150593946049359388705),(487,8265069192107898028065),(488,544983388365709337),(491,118207634554904),(492,896316391606640786),(496,7896044216647773003834),(498,73144476712223389218627609),(500,517946396499173398),(503,4464621025927757422624),(504,139103523578010),(505,136902151200949),(507,1121521666105114777),(509,8892371083906531066025),(511,136902151110809),(512,9335169526510806311126),(513,130304208887976),(515,8892380109250009637034),(516,136902151151773),(521,15839387787),(524,819754099772031030),(525,125358889885900),(527,37783433390982034291654685),(529,8892357587952935297231),(533,639039),(535,132504104665233),(537,8892371099301103386793),(538,1139536065151467673),(539,1139543212178546904),(540,932354536487862406),(541,139103322112157),(542,1139536064882999453),(543,139104060383445),(544,436896998114123801),(545,594273484292761450571536777249),(546,1085473075191349264),(548,576514084792107088),(549,576514084792107040),(550,576514084792041504),(551,576514084523606048),(552,4722875449006535335984),(553,1135031363462078618),(559,9298249016213786550386),(561,1859799),(562,128107467563142),(563,9335169527061367455961),(564,1695927),(570,8265006121922442043416),(571,12349448321),(572,36574175502955780592230438),(575,109412816633991),(576,1139534415548588247),(577,1695891),(579,12282208403),(582,1135033563760001135),(583,9335174030110702010446),(587,680096875953184838),(588,76473561092630749182853276),(589,1360011),(591,576527829425578046),(593,8264843959344669401113),(594,1026944424058880157),(595,851247403742085146),(596,16174489745),(597,14429905050),(598,702641815950508060),(599,1117020816129196200),(600,1035941176878776384),(604,132506654990534),(607,8966063478559262982278),(611,125356876398731),(612,7084252339176946802713),(616,4722911471757045719072),(617,1094477524124123270),(618,76473450448206100000374941),(620,1085492868750647441),(621,1135039063399170220),(625,1765472634030309454),(627,1116979029653635192),(628,302091525319101603154722488352),(629,1695894),(630,68727060938811),(633,1135040162104877170),(636,1008911879312097313),(642,9150666023438097121409),(643,7084256871918599192640),(644,8929066390027154538610),(646,1089941486756053102),(649,1089994819714367611),(650,626470808155625807380079927344),(652,133049564938337),(653,4908915091071686466367241905897504),(657,4722659247085215547417),(658,15168299147),(659,4243043903368260198426),(660,8892357587952935305373),(661,4908915091071686466367242241499168),(662,15503589511),(665,1139547061408506029),(666,113812406673547),(667,869296444452053046),(668,508960090113040416),(681,644075225155715142),(684,4464580493531110973495),(685,1286279),(686,12953428110),(687,544988887064903712),(688,9335169527061703041229),(690,136905372737665),(691,1139536065151049873),(693,9187564045974489211056),(699,8929233021562488889433),(701,6899658780057964838944),(703,1499271),(704,132506252083345),(705,125358218264603),(706,9298276004824792498305),(707,1085492869623161041),(716,106114684625063),(719,4722803382616336891921),(721,1117024661466521658),(723,136905372475561),(724,70376932360251),(728,1139543212178415823),(730,139104597319885),(731,1080969475833340048),(735,941312800562167878),(736,8486466158039661658246),(737,14942159955973048975366),(738,12282183833),(739,1135030263882932320),(740,3914965620699076982706477661110289),(741,80273610948675),(742,1035908187906162790),(743,1035941176878686272),(744,7453254805987469115526),(746,797190464721084445),(747,1089951383434608754),(748,1080944184179867760),(749,132504104689837),(750,132506453811353),(751,702641815480746012),(752,102264917344314),(753,1089975025887764626),(754,1116972981198831736),(755,8265006138415116664865),(756,76473487166040116714340466),(757,16174817464),(758,12953395353),(759,4612122903329330561056),(764,132506252345520),(766,12282183815),(772,102266863566906),(773,684627416971264024),(779,544999333096513592),(787,132506722246861),(792,3800425643784360353817),(800,1286283),(801,819735405792378934),(802,1139547061408899277),(803,1026944424327389391),(804,132503433461929),(806,132506654941329),(807,963869287847886934),(808,136355616964781),(809,125903880405126),(810,1135039059909247105),(811,9150670557827942711496),(813,106114483200145),(814,8117522241875204046988),(815,1135006073687965820),(820,139104060244156),(822,74961665921321318558793817),(832,1080990366889271354),(841,4464575984432314523670),(857,133050706026610),(867,74962293173694961699971279),(868,75264524651096823370743981),(871,9335169526510873321641),(879,7748326125779135619086),(880,8928931280938821795954),(882,8929061868833729945661),(886,9150422813657874776121),(890,549505682576826430),(897,9335142478522346578034),(898,131956832059503),(900,8744783628215493673102),(901,139104395796656),(902,4722659249284775673885),(903,10336018567),(904,576527830096863294),(905,130306893562027),(907,1026940026280878283),(908,133053390495867),(909,12550717582),(910,1103515515208040650),(911,8855301932278463569979),(912,1139535512979595432),(913,13892788359),(914,100615448543370),(915,105565600006207),(916,1094477525801844870),(917,4169256928722756567057),(918,109962371203209),(919,38690090848697359949897753),(920,8929061900173704495227),(922,1008911879848984609),(923,995401079087431744),(924,139104396050640),(926,1085497268139466959),(927,9335043399328464060556),(928,125359426863258),(929,139104396001482),(930,698125016478736426),(931,563016481593065532),(932,12885426239),(933,132506252411087),(934,14429659278),(935,14429667481),(936,1035927981665919144),(937,1695898),(938,74962256262181963698995232),(939,139104060121269),(940,1117019165250486383),(941,9150593965844059193473),(942,1089988771125084306),(944,124258371403944),(945,132506252411081),(946,139104395665577),(947,614091105974079552172769075408),(948,1085492866602827918),(949,837755852756664378),(950,1134987379708313724),(951,864771402066083904),(952,1008886590141939808),(953,837749804301860922),(954,9335079445721964552407),(955,1026944424931369167),(956,105563519238208),(957,1080990367291924544),(958,1139536065151606984),(959,8265069192108703334433),(960,139102986444973),(961,1035930177131929702),(963,76472970774312289354465422),(964,13893189830),(965,12953493680),(966,9150454358654328406168),(967,1089973376619864118),(968,1085492869623087313),(970,16980418780),(971,132502493708423),(975,16980123821),(977,139103523545288),(978,1089994267609227360),(979,13892796566),(981,8929066404872709161106),(982,13892821131),(983,8265010638717283434592),(984,1135039057291722886),(985,13892976810),(987,132504104575133),(988,1261707),(989,10336018579),(990,12550611091),(994,544997684567400496),(995,12550799526),(996,10335993995),(997,12550586507),(999,132504104698040),(1000,133606502359210),(1001,684625766025912344),(1002,1228947),(1003,1116977929001156728),(1004,5792962266562240233496),(1005,9298172437973059895374),(1007,138555109933185),(1008,136355549806721),(1011,139104395731117),(1014,127005875323022),(1016,8486340029205837258813),(1017,8929061886975671803965),(1019,927821796849270862),(1020,9150670557827942449320),(1021,1080966173405634672),(1022,113809252499590),(1023,1135039063399211180),(1024,4612231017210057261081),(1026,138554573062273),(1027,623996740321928747607938793624),(1029,1139547609687924917),(1030,1035927981263085710),(1032,14430101639),(1033,9298010295746184970396),(1035,549505682375450686),(1036,12550520967),(1037,8892375592454631850127),(1038,1286289),(1039,3579064714900315496473),(1040,1089988770118361227),(1041,11812520075),(1043,16711041110),(1044,8053997654),(1045,7651115062),(1046,1286286),(1048,114363102060679),(1050,123155705282656),(1051,4464503913093844484121),(1053,8855446047466539458593),(1055,508960090112655377),(1056,1116976274834137143),(1057,14765670587),(1058,614090803521236687583271567416),(1060,1085492868750647503),(1061,1135032464853033114),(1063,16175112400),(1065,139104060407989),(1066,14429937811),(1067,12684992654),(1068,16242229475),(1070,15167873163),(1071,1139543209829335209),(1072,13893157006),(1073,1139543212178342076),(1074,72846488503903778604712080),(1075,139104597450972),(1076,139104395788476),(1077,15167774859),(1078,118211057508499),(1080,38690090632502035633012768),(1081,139104396001450),(1082,113813010907271),(1083,12550799502),(1085,4501523521823851372599),(1087,1859767),(1088,1139536064144818376),(1089,11409891470),(1092,9298276038911934242894),(1095,1085497268072218825),(1097,12550815914),(1099,563016481593212990),(1100,125359426830543),(1101,1085491220020134095),(1102,1228878),(1103,14094557338),(1105,102815478505607),(1106,6530723924975274524752),(1107,563003285104230429),(1108,1117016417008984216),(1109,70376462598203),(1110,563003285641371677),(1111,11141234827),(1112,11208343687),(1113,133605092835482),(1114,1040449725315268747),(1115,842264949942206598),(1116,15101214925),(1117,7084252354570109820987),(1118,13960339658),(1120,10067533966),(1124,1103507267595632840),(1125,1026944424662982860),(1126,7084401006900703273116),(1127,1121521666642092236),(1128,120960708993171),(1129,4612235524110098907218),(1130,100615448510488),(1131,71633577741666679998275676),(1132,124258841370826),(1133,125359426871496),(1134,12416532649),(1135,15168258235),(1136,13960339654),(1138,544988887132012576),(1140,1094477526070542490),(1142,15101296841),(1143,5839020054),(1144,132504104698001),(1145,14361845782),(1148,1121521666642116753),(1150,74962330049162661013184601),(1153,553978492321464352),(1154,4538335941879778246681),(1155,139104597319868),(1156,133056142303399),(1157,123709823754385),(1158,4464404833902378024992),(1159,1022428728394137754),(1161,1085497268139204777),(1163,1026944424662892697),(1165,4464621029226963206169),(1166,62871522110316104501043340),(1169,139103389212877),(1170,114363102445713),(1171,13892763793),(1175,86321730297995),(1176,1228945),(1177,1094477526070411403),(1178,74960337634145321691955320),(1179,125359426838743),(1180,139101174431901),(1183,4612230989720387510304),(1184,544997684231815238),(1185,114363102478471),(1186,4722911482202070376473),(1187,132505111371945),(1189,9335137994166387581104),(1190,8486466158589753508040),(1191,4501523500931586908202),(1192,1035945575999725773),(1193,16175112385),(1194,544999334170386520),(1196,139104530301141),(1197,1139544312227045589),(1198,9150598488137800417432),(1200,106115422896285),(1201,12013748371),(1202,1466515),(1204,914291202865094726),(1205,1228939),(1206,4464404833902377828377),(1207,914291202865094670),(1208,436897548205604886),(1211,927843786075037774),(1212,4722875449008146145360),(1213,132504104550566),(1214,8744333213820017836111),(1216,1116994970424639603),(1217,1135039062661112010),(1218,644071377401937999),(1219,1135039062660997324),(1221,96768433021074),(1222,14429593735),(1224,8412557571359201657000),(1226,9150675058121249792105),(1227,9335174027361922941128),(1229,139104395952309),(1230,9335169527061367455956),(1233,132506990485703),(1234,132506990485680),(1235,127005405561001),(1236,139104395927753),(1237,1085497267132694729),(1238,4464621029226963197977),(1239,1089992070465749194),(1240,133056008208589),(1241,1085492869623152852),(1242,106115422855322),(1243,1085492869623152855),(1244,139104395993289),(1245,76473708765682324488224968),(1246,15839084683),(1247,15235178663),(1248,963885233048445062),(1250,14765605011),(1251,562985691508981786),(1253,16980394189),(1255,8929070911221921120426),(1258,9335137996365880893652),(1260,1026935627563204762),(1262,1026919682631073959),(1263,75264635367613705234423992),(1265,9187505475537685840044),(1266,13892821137),(1267,9298249016216001364175),(1268,1049465169229775018),(1272,133056746537162),(1273,9298239976027773534337),(1275,1089992070465708237),(1277,562982942729912346),(1278,1121523865061097589),(1280,1040445877025063113),(1285,1139543212178481356),(1286,13624287371),(1287,13893157003),(1288,599210131844018519090729189408),(1289,1085497268072095913),(1290,123709421101171),(1295,1695901),(1296,86321931640974),(1300,9187568545176607203530),(1301,4612203964823819755546),(1302,1139547610761625781),(1306,1139544312226742453),(1312,76473745654662473696542925),(1313,134703127953589),(1314,963870386017124486),(1315,1163403),(1316,1187979),(1317,12282175630),(1320,819741454247182390),(1321,12550815891),(1324,73148276741502573050716192),(1325,1116992773347090489),(1326,133606166577322),(1327,12550815898),(1329,106114013339790),(1330,1080980472493310064),(1331,1026944424931295389),(1334,102816485294234),(1335,1026926829993599118),(1336,106114684625049),(1338,927841586246377526),(1339,16174629009),(1340,12617998490),(1341,1035941176476033082),(1342,10268860558),(1343,113813011087499),(1344,1035927981263011974),(1345,132502292406414),(1347,106115020071065),(1348,15101264029),(1351,103915661402254),(1352,1049465169229701254),(1355,66498447057536491931697290),(1357,8929151952371149840465),(1358,84122774093878),(1360,1049465171377447046),(1361,1085481323207401670),(1362,76171255373299409037426720),(1365,1139543212379472041),(1366,4243142982560129671193),(1367,9298023807093950349466),(1369,8265109701964690702432),(1370,98416425255046),(1372,1761427),(1373,1089973926375932043),(1374,80273879416966),(1376,4722659249284238778385),(1378,810742502202212376),(1380,15168299178),(1381,6530723931569323991072),(1384,14161174670),(1385,16980197533),(1386,562985691509030944),(1387,963870386017198219),(1389,8264830478787793731680),(1394,136902151209129),(1395,4722875446807444717585),(1398,132506319167658),(1399,73147612658715919842476064),(1400,12617998506),(1401,1117024664419237999),(1402,1089968424253653008),(1403,1089970077414260850),(1404,1026926829993599111),(1405,6863008549519725232191),(1407,12617998512),(1408,1026919682899542184),(1409,1228935),(1410,1253511),(1411,8412557571358597644445),(1413,1253523),(1414,4464630027627574779929),(1415,837768498281513018),(1416,842266598605668486),(1418,864790096045736000),(1419,102816149749915),(1422,12147900559),(1425,11611193486),(1428,1139547061341700269),(1429,16980394157),(1430,10335993991),(1431,102815948292238),(1432,8892375604000980631728),(1436,139104396050608),(1438,1035929631336038570),(1439,1080978823225868431),(1441,1761343),(1442,14429692051),(1443,837754752641056826),(1444,1013422628717961364),(1445,9799065616),(1446,14429937799),(1447,1499283),(1448,102814203330694),(1450,9298248963432396005392),(1453,53199082445646305766228104),(1454,102816283992203),(1456,12953542837),(1457,6789199049178161004692),(1461,136902151110825),(1463,136902151209141),(1464,1026944424327389329),(1465,11812397191),(1467,16175087789),(1468,14765236363),(1473,139104597450940),(1475,15637749902),(1477,1139547610225057937),(1481,13960339598),(1482,15101190289),(1483,9150422813659485626426),(1484,1117015863091470423),(1485,1117015867252736089),(1487,1080981022584717456),(1489,11208450182),(1491,8929233021562488823895),(1492,139101174431917),(1495,136902151209113),(1496,3800466176732373311510),(1499,1089955232597753970),(1500,16443203765),(1502,7121262966551994310710),(1503,125359426347162),(1504,1026944424528707788),(1506,1026944424931434711),(1509,10268844167),(1511,8929093428119875035250),(1512,8929093423172072710258),(1513,139103322062995),(1514,1851531),(1517,127006546550953),(1518,1035945575999725768),(1521,100065759191064),(1522,1026919682631098536),(1525,927840490828922958),(1528,1008905284121591904),(1529,47153494062834282639663137),(1530,702645114417979425),(1531,810742502202146832),(1532,1035926881885814886),(1533,549472143847866394),(1536,12953550993),(1538,9150688561780017922200),(1539,463918595744325646),(1544,10537345171),(1546,1261713),(1548,113811266027659),(1549,14765645971),(1550,10537279627),(1551,13960339591),(1552,1121521666642018508),(1554,132506252337287),(1556,562985691509096480),(1561,1035951623716331725),(1563,770182610516664346),(1566,139104395854000),(1568,9335169527060830625945),(1570,8412728728488490205391),(1571,436884901942657053),(1575,1286294),(1577,132506252443793),(1578,1085495068646301872),(1580,851243555451494426),(1581,38690090632502035968614432),(1583,113811265994887),(1586,113810863366283),(1587,1121528813870096557),(1588,113810863341703),(1591,132506319282349),(1593,1135039059975954544),(1596,702640713217089569),(1598,74960116241692341310070841),(1599,810742502202245148),(1601,1080962878159519856),(1603,132506721984685),(1604,864793391291850816),(1605,1026919682966642856),(1608,139101174407321),(1609,9297996781647895527547),(1610,138554706968699),(1612,4612235490020338933786),(1613,106115422855313),(1614,8855301930079440609313),(1616,9150422813660022513722),(1618,54408008319310178454085665),(1619,9298275991627162722397),(1620,9298122867041077305433),(1621,136902151053457),(1622,7600761203479598972961),(1623,8855139800492855271457),(1625,8929151952371149709393),(1628,1017924576259162246),(1629,9297969755651815989363),(1632,12282110087),(1634,1139543762806513837),(1635,544999333096521784),(1640,6862873421734660751393),(1642,837748703783444496),(1644,837753101829955608),(1645,1089973374606598168),(1647,614090803336724210853124178064),(1648,9150548933144977547322),(1650,864771402401325089),(1651,8929093430319905046642),(1652,1026944424058912921),(1657,16980386000),(1658,16980418785),(1659,842273747645841542),(1661,8265105217604838694970),(1662,139),(1665,1035951073422860384),(1667,9297843626821280489496),(1672,8855473063568490938479),(1676,15168299195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456483 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec06985230ce9 0xe5e30186f703a2 0xe5c2eb848306e1 0xe5e37b85bb03f2) (w 0x4c409680f30d65 0x20c3f98011072e 0x1acc40c85d68023 0x1afa082ca79020a)) (q (w 0x124445e832114b2 0x71c25a84b706aa 0xf6406a801f0a9e 0x20c37b86b30bae) (w 0x2a6c22843218102 0xc8424183558d7e 0x16cc26284170392 0xd52190c6f70dfa))) (q (q (w 0x16cc190813100f6 0x163412f84c50dfa 0x9b40e48af70b1e 0xb5c16c879f030a) (w 0x414008869d0102 0x188412c86f7051a 0x122c42c401180a2 0x126c3dc885d00a3)) (q (w 0x21743e440118022 0x2a042a4848b15ae 0x68424d80030102 0xf9437e425980de) (w 0x1524366426d803a 0x1a2a1aac3df0643 0x26b437e439794f2 0x2c1432086e087cb)))) (q (q (q (w 0x1246167869c88a3 0x228a291c1e30ded 0x2ad408e45bb803e 0x67208ec5bb0bae) (w 0x67608e85bb0dce 0x11c42e80510e35 0x1a72028c11d033a 0x1440ca411d98b6)) (q (w 0x67613686d8832b 0x44166818b0d39 0x14404181f90dce 0x1afc26f819509ca) (w 0xdc2301c6fd0b66 0x1b860fc86fd0b66 0x1afc37086030339 0x14437e86210492))) (q (q (w 0x640108861033b 0x126c2eb40198cea 0x22d454040198032 0x36435981a1033a) (w 0x19d400c801f0bae 0x146427986d88033 0x180e56a869c81b3 0x1afa370c5490de1)) (q (w 0x1b8442586f3893e 0x1b3406c81f90dce 0x122c5bb46e1992a 0x7240f084908917) (w 0x160e37385828e0f 0x2184197830513e1 0xa842f4430580f2 0x17a64a588668543))))) (q (q (q (q (w 0x116a00cc0190261 0x1acc09843398672 0x20433a80af033a 0x1cce03d83388e2b) (w 0x2d240218a6706ee 0x2bdc12f82170e2a 0x7840ec8bcf0dee 0xb5c600863b03a6)) (q (w 0x27ec146829305b2 0xc3434e42178dce 0x85e2b88217061b 0xa3416c81e10501) (w 0x1afc4e3869d13f6 0x15d406c857103f2 0x175c3ff83048503 0xcbc5bc89c504d6))) (q (q (w 0x3642268575082e 0x1bdc1b78a110aea 0x3640e981e115ea 0xa0410b86d90aea) (w 0x1ec1404305858a 0x1c563c58af686ef 0xddc0e28171019a 0x326431d4377860a)) (q (w 0xbe21bbc57106ee 0x1e2c15d815d0352 0x1d4239dc08105b2 0x1d7e040875182ba) (w 0xb64154859915ed 0x1cec3af807b038a 0xc14140857504e2 0xa062b8830d06ee)))) (q (q (q (w 0x218a182c1f90e0d 0xa34373830d8e16 0x10f4298859286ef 0x19d22ccc3791092) (w 0x1384378854b0a36 0x1b9c27b85990d7e 0x78434e81c903f2 0x13de0ee81d715ee)) (q (w 0x1bc4447853109a9 0x1afc27084cb1706 0x6e41af44d58dce 0x10f444789a302ae) (w 0x2bdc26a86e71336 0x132c21ec1dd03ae 0x78434e87f309ee 0x9c413d828d06ee))) (q (q (w 0x16a41bbc2810dfe 0xd40f082d889ab 0x2bda253c4d5094e 0x1e8c4cd8cc510be) (w 0x12ea26ac6e70e16 0x128402d885912de 0x101a28dc59d170e 0x1fe457b8b2b0352)) (q (w 0x1e8c35f899b0a36 0x1c2c1b1830d0b62 0x132c3738b39187a 0x109428a4407803a) (w 0x77434e8af71336 0x101c0e481e103ae 0xa0437f8271094e 0x7e400882ce894f)))))) (q (q (q (q (q (w 0x1bfc34e8035094e 0x45228ac1c90502 0x14644524115882e 0x2bd425386f706de) (w 0x2bdc42984c5058a 0x1bfc28a81d903a6 0xd5441f436f8502 0x1bf41b784dd0de2)) (q (w 0x2bdc155858f0a5e 0xa0437f81d903a6 0xb1457a84a70dee 0x137427843558a2a) (w 0xd521b7c6f1132a 0x129c37b86d9022a 0x45628a82c515ea 0x241c20d85311889))) (q (q (w 0x1b9c13d82a70a26 0x16a21aac2ab04e2 0xd5435f84df0316 0x14f400886fd0b66) (w 0x129c37b82710dce 0x4540ec81d315ee 0xd5614086ff0a2a 0x16a41b7c01d06dd)) (q (w 0x1bdc37884dd04e2 0x16cc5b786fc8a37 0x129c37b8a9b0a36 0x2bdc15581df0392) (w 0x1bfc28a81d903a6 0x241a28dc3550502 0xaac2d986fd0a5e 0xd8c13545318dee)))) (q (q (q (w 0x2164292851306de 0x137428d85310b52 0x2bdc08a83550de2 0x72428a81d303b2) (w 0x1bdc14086ff04e2 0x741f24115894e 0xeea135c6750de2 0x9d41cb43558102)) (q (w 0x1a2a13ac28d01e2 0x85e0c7819f042e 0x11445d381230d99 0xdbe22385768247) (w 0x7e42bd8c290d15 0xeee12383978106 0xf60b981750079 0x37e0e280df06bd))) (q (q (w 0xd7e47084650a01 0x32544ec819f162d 0x21d41af85b106f2 0x40e19786e70206) (w 0xd7e22f829d15fd 0x146422380830365 0xc4406241b3803a 0x2f5404386210bae)) (q (w 0x6cc2a4846304d6 0x21d464a86e706c6 0xd7c45e82a7065e 0x20419781030dee) (w 0x31626a8c94810f 0xee428083630dbd 0xa5c02d828b0306 0x67c10e87c7162e))))) (q (q (q (q (w 0x1b9c0628aff10ee 0x9fc04386bf0102 0x9b45e88620818b 0xd7c64a801d0a66) (w 0x21c35f80c50dee 0x91c415408784fe 0xf0c28c80830e1a 0x1c6400e863b0dfa)) (q (w 0x21c34e827f0d16 0xcc41dc889e818b 0x1b7c2a683b88207 0x83c08186bf06ca) (w 0x67c58b805b14be 0x9fc0628aff10ee 0x5ac01e8044818b 0x67c58b81c114be))) (q (q (w 0xf42038c94807b 0x31437b88270dfa 0x21c34e827f0786 0x19d41988aee807b) (w 0x1bdc0418903048e 0x21c34e86e5080e 0x7447e86fd192a 0x11613f8447007a)) (q (w 0x29c36f80691965 0x83c08185d70d7e 0x16c0e0828b0036 0x21dc0cf8821162e) (w 0x9fc01e804515fe 0x32cc1b28522807b 0xb3c57a40458692 0x146404181f900fa)))) (q (q (q (w 0x1f6146803d0392 0x6bc0af829703e5 0x2bdc0ec8490810f 0x20c0fc84e5010e) (w 0x6bc14681c90a32 0x1bda03ec03d00fa 0x1464041807d060a 0x67c578803d051a)) (q (w 0xaac381862080fb 0x74c0ec8af704da 0xb3c182869d0dee 0x72428c808303f2) (w 0x9fc03e8c95007a 0x31613f8275010f 0x31404382730229 0x1a2c01e827f0106))) (q (q (w 0x8c634408780fa 0x41c08a85d7031e 0x1e2402e85830216 0x21c35f832f00f6) (w 0x1b9c01e807d0d16 0x2424261403d8106 0x71c197807d8f12 0x311c34e408780f6)) (q (w 0x1afc26f86f703c2 0x21e0e4803d010e 0x31643984890971 0x14f437b8a5b09d1) (w 0x55c1b787ed018a 0x20c0fc8ad50dfe 0x31603d803d0b3a 0x102437b80af0031))))))) (q (q (q (q (q (q (w 0x2040f081df14de 0x1b9c03d80c50d3a 0x21c31d84510392 0x660418115031e) (w 0x132c15984f70879 0x2bdc01e85190106 0x1a7455281dd03ae 0x137c37b80af83c2)) (q (w 0x21c31d80190d7e 0xf40418115031e 0x1f2c08240198392 0x43455740c580a2) (w 0x2bdc14f80c50542 0x3160f081dd03ae 0x1bc43d3838b0a11 0x1bdc26f84dd0d7e))) (q (q (w 0x1f2c01e819f018a 0x1ec2c140c580a2 0x40e062868b0032 0x40c35f8045089d) (w 0x30406886cd174e 0x11628c84470106 0x21c37b80af0c75 0x4cc35f81b909be)) (q (w 0xf404180450f4e 0x1a2c00c80f10392 0x1acc0974045818a 0x1a2c00c80f1008a) (w 0x4413d4019818a 0x160c14083770dfe 0x1464041819f0d16 0x1ec3d9818f0b3a)))) (q (q (q (w 0x1402022c019007a 0x121459c408781be 0x1bf441b86e0815f 0x3160b581f9093a) (w 0x112c22681231965 0x37e28c84470106 0xe741d484410d99 0x105c5bc84110bae)) (q (w 0x37e022862101be 0x1bc2081c4b50865 0xf435f84e10a96 0x20c122870c820b) (w 0x37c31d86210a32 0x37e02281050cea 0x2e6c076832b0325 0x714034853d0a92))) (q (q (w 0x146422380830382 0x1bdc27086f10032 0xf402286bf09be 0x3146438714822b) (w 0x1a7408a8171015e 0x1bdc310801901be 0x1afc27086f109be 0x41433a8271007a)) (q (w 0x2dcc59640c5808a 0x18ea062c019018a 0x32cc07986ff114e 0x70453b898b015e) (w 0x3140788377031e 0x642ce85190106 0x138437884df0dee 0x11601e80450d7e))))) (q (q (q (q (w 0x1440cf8b170259 0x11600c80450d16 0x4b2057c48b0381 0x13aa028c10d00a2) (w 0x11400c8385176e 0x37e083898a818b 0x137c37b8377031e 0x20c07880c50d7e)) (q (w 0x6401e859d0a32 0x1aca01ec0510d16 0x4b2028c1c30f76 0x6402881a1176e) (w 0x206a00cc03d008a 0x21dc46f801b1522 0x26c436c401b8f8e 0xf619083c30032))) (q (q (w 0x7e4373841b06e1 0x137c27640458b66 0x1b9c02288990d7e 0xf434580190db2) (w 0x1bfc37b853d0dfa 0x24c41a84045992a 0xf0c3738435033a 0x14600c86d9084a)) (q (w 0x175c048848914fd 0x14403b832f17a6 0x14f4022854b0cea 0x6436c86e7007a) (w 0x47201ec6f70642 0x4404181f9053a 0x16cc01e854b0cea 0x4637b853d0dfa)))) (q (q (q (w 0xa144e78213120d 0x1b642a5819f0022 0x1bf2008c03d0032 0x1bfc29e80458776) (w 0x4422f869d01b2 0x462a58675007a 0x78401a88710d39 0x20c0fc8aff0392)) (q (w 0x3641dd869c807b 0xf41508ce70dfe 0x152c14386fd0cea 0xf6008819f0a7a) (w 0x266a028c1d7015d 0x282c21b4091884a 0x7e429540c58ac2 0x1a7401a828d0106))) (q (q (w 0x40a082c54b0cea 0x23742508a1318aa 0x1edc1548af705b6 0x6436c83210786) (w 0x456008810503c2 0xf415d8aab15ed 0x454008810503c2 0x1460cb8050822b)) (q (w 0x4140f0878b022a 0x14ac33a41058022 0x20c0fc81c102ea 0x1a2c37f829301b2) (w 0xc3416c869d0c76 0x414008803d0dce 0x236c051876281b3 0x36410b80f10e82)))))) (q (q (q (q (q (w 0x44373830d0dfe 0x36608280190db2 0x6e425380f1025d 0x4563458083031e) (w 0x1a72062c53d0189 0x7240f080350152 0x4404181f901b2 0x78430140a9807a)) (q (w 0x28c29440d98392 0x2be0cb80ae823b 0xbb41de838f0086 0x4744d9845908ae) (w 0x6436c80110dce 0x1bfc06c80a9020a 0xf43458083018a 0x6436c80110dce))) (q (q (w 0x1bf437a86f68023 0x1e7c57b8b6b0eca 0x1e2c00886f103f2 0x102c096403d85b6) (w 0x1b642128983032a 0x1bdc00888590032 0x6436c88ed0712 0xba44d4819a8087)) (q (w 0x2f041fc854e8153 0x6436c86e70ec6 0x10c17382210022 0x33cc14d8c9481b3) (w 0x308437a86fc820b 0x10c06c86f7020a 0x1b640fc86e705ce 0x4442c86f10032)))) (q (q (q (w 0x153c49b84568087 0x1b6437388db0022 0x10c11085510032 0x115417b85be81b3) (w 0x2b2419288cf0d7e 0x67c46f88290676 0x1bc4373801d11b6 0x1bf4021801110b2)) (q (w 0x41600c86d901b2 0x48e0fc803505fe 0xf40ec880b15ed 0x21643738b2b0efa) (w 0x13cc00c86d90022 0x36437e80430a1a 0x41409180190db2 0xd645e08aa0807b))) (q (q (w 0x1e44f484cd096e 0x7840438c5509fe 0x1afc1be82210dce 0x1bdc00c86d909c2) (w 0x44378803d09ba 0x31544258aa08087 0xd641ae89430372 0x1afc1be86e7096e)) (q (w 0x1bc426e86f709c2 0x6436c821701e2 0x13fa06cc6ff0022 0x1afc1be80d9022a) (w 0x1bdc00c86d909c2 0x36600886f109ba 0x165c041830509fd 0x1b6427086bf06fa))))) (q (q (q (q (w 0xf426e86f70032 0x27a2082c0110de2 0x2b2c280411589ea 0x1afc1be8221022a) (w 0x1bdc00c86d909c2 0x165c00886f109ba 0x1bfc14880d9020a 0x1a2c01e80430d3a)) (q (w 0x277c02240838106 0x77457b8bb90506 0xe9463781150036 0x1b9c37f8083033e) (w 0x1afc2cb822110b2 0xf426e86f709c2 0x6436c80110de2 0x2bda00dc0430d3a))) (q (q (w 0x1094595899b056a 0x1bdc35f837d0036 0x1b6401e84dd09c2 0x4442c86f10032) (w 0x2a42a086568037 0x1b9c1be803d8996 0x19d400c86d90022 0x1c4437b40438036)) (q (w 0x7e41988043008b 0x20401a80110de2 0xd52021c01b0cea 0x1bc402186bf09c2) (w 0x20e00d86750022 0x21a44cd8719056d 0x2ca43be8083041a 0x6436c86e70712)))) (q (q (q (w 0x1504040801110b2 0x2041c01b0cea 0xebc2b3862107c6 0x1ab432c82f3072a) (w 0x1afc00886f10dce 0x1bf441583630086 0x1b644d880830a82 0x6c33a854d0032)) (q (w 0xba44be899c8003 0x20401a84250002 0x1afc1b180190db2 0x20c37b89950086) (w 0x6c33a85410022 0x188439786f68003 0x245c01e86fd07ba 0x10944e5854108aa))) (q (q (w 0x6436c86e70002 0xd400888590de2 0x6c33a80810d3a 0x19244c882548003) (w 0xe940cf829b099e 0x4442c86e7192a 0x10e000801b0cea 0x4437881f90089)) (q (w 0x6c33a8081006a 0x10c1aa40838086 0x36600d86750153 0x1bc427089510d7d) (w 0xfb405481058022 0x6c33a86e7119e 0xe5a054c0190db2 0x41448b86210496)))))))) (q (q (q (q (q (q (q (w 0xbfc27086bf0d8e 0x1b9c04180a90dfa 0x1bc400c86d903f2 0x20434e80350022) (w 0x437f801b0cea 0x1ccc35f40018086 0x4437886e709c2 0xbfc00080190db2)) (q (w 0x19d4040803503f2 0x1bca000c0430036 0x7e4000808306fa 0x4437880190db2) (w 0x6c33a8081006a 0x1d2c35f40018086 0x4437880d909c2 0x11400c86d90002))) (q (q (w 0x20401a80110de2 0x10c0fc801b0cea 0x185426f861e8003 0x26ec68389548023) (w 0x1514311861b0002 0x18741f383eb07ba 0x13343b3401987da 0x6430f8791067e)) (q (w 0xf9c30d88cb07da 0xd2c30840198a92 0x6e013860f0582 0x16ac2a2817d05fd) (w 0x183400d86230c4a 0x235c1d240438a9a 0x151423184170002 0x167427086151136)))) (q (q (q (w 0x16ac30e80190086 0x226a021c6250c46 0x11600c861b0846 0x16ac022849f0c29) (w 0x1894013861d0c46 0x14fc021860f034e 0x186c21b40438a92 0x183200cc0190086)) (q (w 0xe7a00dc01b0a9a 0x22cc3d5404387ae 0x4b4025804901ae 0x424022c009025e) (w 0x152430e40438086 0x336a041c4dd0093 0x12c02382ff1166 0x6430f8083148e))) (q (q (w 0x6e02180350036 0x336a041c3d70259 0xf5c09840a98a8a 0x1f4c0aa401b8036) (w 0x10c30780a90036 0x6e30880190c3e 0x15142a488590535 0x2d843c640438032)) (q (w 0x6c0408043053a 0x22ac000401b8a7e 0x152430e84dd0a8a 0x187c2d9801b0c1e) (w 0x6629f86230032 0x132c4d4843f0809 0x18740db89248037 0x187c26f84dd0c2a))))) (q (q (q (q (w 0x7c01081e3038e 0x4c404e860b16e6 0x10e3208c1500d2 0x53a04ec5430001) (w 0x182a054c0f501e6 0x2d1430540d981e6 0x24ba07acc1d131a 0x121c3ec410595ae)) (q (w 0x14ec00041239982 0xb144f2847482ab 0x5f424f41578402 0x2f8c29e853b0c3a) (w 0x69c24f41758c2a 0x42a184bf0c3a 0x16f40ba8623112e 0x55c30a8be30086))) (q (q (w 0x182c05081010c4a 0x80409181050ab6 0x11d430c80f9025a 0x80423a80f5058a) (w 0x10c439f4043858a 0x4162a2800081eb 0x182a091c2610c39 0x156c55c80f90f72)) (q (w 0x263455c860a82af 0x18640ab8bf51492 0x187c05e867282af 0x59c0b0858482eb) (w 0x15b4134845a82fb 0xd416b82db077e 0x19e42d686728307 0x197a0c9c0350102)))) (q (q (q (w 0x19e20cacbf10b5e 0xd4040866b0b5e 0x67621284108337 0x6ce34185af0d1d) (w 0xd20dbc595129d 0x16e45f841f385b2 0x3c41f841f99906 0x290c28242138fc2)) (q (w 0x5840b28504842f 0xaac282421d82ce 0x27ca12ac035055e 0x9860b3816102ca) (w 0x9820c1c53d0305 0x2d6238846f016a 0x115c5cf87171451 0x10946798b8b037e))) (q (q (w 0x11da05ac0b50a76 0xd4040858504de 0x7c60f8858084d3 0x29c20bec16502f9) (w 0x97c0fc426b83da 0x99412f819484db 0x9941364195806a 0x93c186426d806a)) (q (w 0x1f8413ac1e104e7 0x76410b427b806a 0xd40f981e103a6 0x9b210bc27b120e) (w 0x85c136c2d3016a 0x1e7c01a82d7006a 0xabc1364217806a 0x9b601a82db042e)))))) (q (q (q (q (q (w 0x84e46e8213186d 0xa342ca821d04aa 0xd4136821705b6 0x1d9418787f8843b) (w 0x9ee10b8589049e 0xa7413d821d0b45 0x9b401a82db042e 0x1d6c3b287e0843b)) (q (w 0xabc16d826d043a 0x87601a82170556 0x2c0213dc5110001 0xabc10e879510be) (w 0x9fe01a82170556 0x9fc2d1821305b5 0x2c0414e828d0b2a 0xaac157821d0f2a))) (q (q (w 0x84e1368035042e 0x76412a80b503f1 0xaac157821303c2 0xc7205ac035042e) (w 0x7e605a80350bd6 0x2a408e80b1023d 0x20403a8807029e 0x1f1c0be8b3111ba)) (q (w 0x29c43138057038a 0xe3c0bf882302ba 0x7840fc818d0a02 0x2d43ef831d006a) (w 0x7843c582688163 0x2c401a80b5063a 0x1f7c18e817d0bba 0xd41ff80b1816a)))) (q (q (q (w 0x2ebc10d80e8823f 0x77c40289f307fa 0x47c0f081d903a6 0x2c405a803504ce) (w 0x14ec0c1845681d3 0x284207411f8162 0x41c22c812d066e 0x9844678b1d11b6)) (q (w 0x27cc32a811f07f2 0x78440281d903a6 0x5f605880b5006a 0x4c4522801f038d) (w 0x195408f83ed02fa 0x7840ec81d3100a 0x2c405a80350102 0x89c0c940e981d2))) (q (q (w 0x2ec0e080b50b36 0x1f5401a82db047e 0x70c03a806f02b2 0x2d401a82db0caa) (w 0x319c17c417d81d2 0xb6c16c85a713c6 0x93c05880350102 0x47a074c17d01d2)) (q (w 0x6a432a82db03b2 0x2d440280e9006a 0x2d401a826103fa 0x2c208fc0e90162) (w 0x67c074417d8a76 0x60c0db81b28307 0x63c146817d0002 0x159405a819b01d2))))) (q (q (q (q (w 0x13f20c9c0b1023e 0x2b9412f84030ac6 0x47c0f081930f9e 0x47e07480b1006a) (w 0x6a40d6856b0f9d 0x47c07480b1006a 0x6b616d80348327 0xa340c1894f0365)) (q (w 0x15940ca819b05aa 0x2d401a85950326 0x4074818f0162 0x6a40f9418382fa) (w 0x2d40c181ad0caa 0x5f44d840e981d2 0x20141f68261119e 0x3a40f080b1023e))) (q (q (w 0xbfc01ac0b5006a 0x2d603d88828163 0x43c1458ab50f4d 0x562074c0050012) (w 0x6bc42b8c1900f2 0x2d45368289046a 0x131a03cc10d01d2 0x4ba05aca6d0dd6)) (q (w 0x2d439480e980ea 0x17f42f140b58516 0x47e1448005016a 0x1d6417f4159926a) (w 0x210a0bec03500f2 0x5f411d84bd0b12 0x179405380b510b2 0x7fc1a38159023e)))) (q (q (q (w 0x21645ea811f0bca 0x8d205ac28b016a 0x47e5368289054a 0x1b0414380ef0df1) (w 0xd40cf80b500f2 0x6bc4df81c082b3 0x29b41458289046a 0x152c33b417d833e)) (q (w 0x2f6c0ac869f0582 0x2d4230823b02fa 0x2cbc11a4159833e 0x5f60cf8a6d0066) (w 0x47c11a815908a5 0x1b7a08fc19f14da 0x29b414581510772 0x5c42a1817d00b6))) (q (q (w 0xa1c37c836909be 0x2d44d381db0c0a 0x67c03c86c1023e 0x1e403a830a80f3) (w 0x2d6021861080f3 0x372077c03501dd 0xd42d440dd83ae 0x5463e88000823f)) (q (w 0x331a0acc0351155 0xe9c000417d9112 0x64e2a380008307 0x20cac51d0001) (w 0x1ca4000419b88c2 0x6ce28b8000835b 0x81a0dbc03505a1 0xd422741f38a06))))))) (q (q (q (q (q (q (w 0x7f601a844a83f3 0x15520ffc0350aad 0xe8c0004207806a 0x85e28183ac8427) (w 0x13ba10ec3ab0001 0xd42be4227806a 0x95601a844c8477 0x153a130c0350891)) (q (w 0xd416642698a06 0x9fe01a84f084db 0x2140c50310b1 0xd44bc42879266) (w 0xa5e4ad80008513 0x214ec0351289 0x140c4d7429f92b2 0xa9628184668543))) (q (q (w 0x2aea154c50313cd 0xd456042b58a06 0xb3601a8ae6858b 0x9f2167c50316a9) (w 0x140c620427d8a06 0xb4e52e800085a3 0x325216ac5030a65 0x140c0f442f98a06)) (q (w 0xbfe28187a483d3 0x1cc2036c03500d9 0xd407643058a06 0xc36281864481db) (w 0x23f20eac50303a9 0xd42cf430f8a06 0xc7647480008623 0x127a190c0350e19)))) (q (q (q (w 0x140c4fb4325806a 0xcee01a84d0866f 0x219fc5030f55 0x140c3ae416982d2) (w 0xa9e28182a686a3 0x218bc3170001 0x140c3c742338466 0xd6638e800086ab)) (q (w 0x21aec5030e31 0xd42e441cd839a 0x96e12d800086bf 0x201ac03504a1) (w 0x140c0c5425189a6 0x1f6281807c8317 0x2062c5030189 0x140c0be4001946a))) (q (q (w 0x299410a82f282fb 0x85638287610652 0x1d22079c0f30311 0x1c1405842c18582) (w 0x67c19f825086df 0x81e290820686e3 0x2d3442a854d0c85 0x88442a837086ef)) (q (w 0x1140868b4d06ee 0x6845404045821a 0x7f2001c00300de 0xdcc0584371882e) (w 0xafe54e82be86e7 0x47a1bbc36703f1 0xdca1c2c66106aa 0x1141aa80fb81f6))))) (q (q (q (q (w 0xe5e20e80aa86e7 0xe7622383730801 0x19cc1ce8a411415 0x105c1ee81f906c6) (w 0xcdc20d439d8cde 0x19bc1ce85390cce 0xcde20b837307ba 0x2f2c5858a490c85)) (q (w 0x4e409e860d0be2 0xcde3148337073b 0x18a41ee839d03f9 0x10b41504337866e) (w 0x17c2195c2ed0656 0xec4150439d8ace 0x12dc44942a1881a 0xa941d88217014e))) (q (q (w 0xd5450a88cf1086 0x1094150866f01f6 0x29e1b983370cd6 0x3ee17983430cb9) (w 0xef456b805f152d 0x4b407d82ed07ce 0x109c4768459025e 0x1a40e2405f81f2)) (q (w 0x18a20edc17103b6 0xbb609c82178862 0xbb419bc4250cd5 0xaac5de42ed8c1a) (w 0x79429b82db05ae 0x17c409e83368687 0x19aa19bc2ed0686 0x19bc09f813b073a)))) (q (q (q (w 0xdcc19b866286e7 0x2a7210bc21705da 0xbb6095808b00a6 0x19452880ad0c85) (w 0x1fe097807f00c2 0x1fe03f8bcb14a1 0x3942c78185006d 0x44c08c8a9d01ce)) (q (w 0x22c176805314a2 0xde03f8343011e 0xdc0308065057d 0x1540598418806f) (w 0xdc014802f14a2 0xd0c3314029842e 0xa6014862906e6 0x27433884950511))) (q (q (w 0xd8c0538297098a 0xe1c1bf86730cee 0x19ac6298b8b08b2 0x85c33786290272) (w 0x2ef2017c0290c1a 0xac449c82d90592 0x19ac02f82fc806f 0x19bc01b8663028a)) (q (w 0xbc014860d042e 0x86407180e08053 0x115c2c78b490ad2 0x1e0429b402f8562) (w 0xbc33540378c1a 0x17c410b80370286 0x163a017c9390052 0xac447684571192)))))) (q (q (q (q (q (w 0x19ac0a1803680a7 0x19bc49c802f00a6 0xbe01485f1042e 0xbf41fa871715a5) (w 0x504335860d08b2 0x19bc0178663028e 0xbe01485f1042e 0x32443c085ed0831)) (q (w 0x4d409d860d0cc6 0xa42f8802f0c52 0x3e45df4029842e 0x6bc13d858c805f) (w 0x5943d184d7134a 0x58c6458872806f 0x1e8c385816502ba 0x8e201bc03702ca))) (q (q (w 0x135c01b8591035e 0xdc2c881a902a2 0x269201bc15509ae 0x135c0b287a303ae) (w 0x6a4140887280a7 0x135c029859118ce 0x1565948053806e 0x13f40d4847d0979)) (q (w 0x9f40d7805509ae 0x18f201bc03700a6 0x1a7a029c69f0766 0x4fc3414055879a) (w 0x18ba032c67b0c56 0x95c343407f8642 0x1dc3fe408b804e 0x2b66688682814f)))) (q (q (q (w 0x128a059c0d11565 0x132434a40e3828a 0x1094071c0b501c6 0xaac60040e78862) (w 0xdd426c84428227 0x15cc0898ca50062 0x18d412b862b004e 0x79417482e70272)) (q (w 0x18d43d180e70862 0x1b5a09fc4310272 0xdec1c686b501de 0x44c5f840318062) (w 0x10a43d1842d0062 0x95c34182ff004e 0x4fc36980e703ca 0x1dc2018c431084a))) (q (q (w 0x3be4c68a491572 0x44e0408c590051 0x300408980f11829 0x39c01882570c1e) (w 0x186409a86328063 0xc4073cbf50bf6 0x2b6a018c431084a 0xd44096812f0096)) (q (w 0x44e078804b9616 0xb54146800705ad 0xb405c83f717f6 0x2c2c0258835018e) (w 0x1b4c21487a3085a 0x95c34181f705fe 0x20401480310226 0x97416a8bf0800f))))) (q (q (q (q (w 0x2d8a014c26304ce 0xabc1558bf1022e 0x4b401482d705b6 0x1e01880070196) (w 0xa65fb813d18fd 0x394060810b17e5 0x88c130404b822e 0x4bc0608bf300e2)) (q (w 0x46c1ee804b025a 0xa4015818703da 0xb5c16d82af0556 0x6240038031082e) (w 0x18ac09e85f28057 0x97416a80288097 0x1c015826304ce 0x1e21280310312))) (q (q (w 0x1bc03a8ce50ee1 0x1c626f86888057 0x1b02072c5210539 0x137c339411382fa) (w 0x46e08482b4822f 0x1cb209fc2ad0edd 0xe45ad805905ce 0xe61e281c50356)) (q (w 0xb0c588811b16a1 0x46e2a5811b033e 0x9c34680e50c1d 0x61e58585e082fb) (w 0x105c00383110d05 0x28407a8411033a 0x4b42f085f300ae 0x1a3c1958259182a)))) (q (q (q (w 0x10ac00b818702fa 0x2b41bb4007804e 0x9c2f9842b0d06 0x9c0038660835f) (w 0x1e08d87270a7a 0x6be0138b97035d 0x18c0e180a90071 0x77c03481db078a)) (q (w 0x1094072868e8073 0x10ac1a48cdf11da 0x1984346860f002e 0x3e440341e5804e) (w 0x6bc0f281e1018a 0x9c34280170072 0x41c5a341af8e4e 0x6bc0f6cb0503cb))) (q (q (w 0x46c013853d000e 0xa5445d86a0800f 0x85439e86b8835f 0xbc4175846b09c2) (w 0x5945fc846f08da 0x85e058816702c2 0x14f410b42199976 0x5840b381551976)) (q (w 0xd2c57d421782ca 0x5940b081670582 0x33d410b42598cde 0x2c210bc54104b2) (w 0x261c35c42599976 0x1394177846b09be 0x2c41d28c9284c3 0x58413ec46f08d6))))))))) (q (q (q (q (q (q (q (q (w 0x986130816702ca 0x59c0c9854b0431 0x1a1210cc16502c2 0x2c5463e83a50596) (w 0x85c235821903c2 0x59c0b281610cbe 0x1b8c12781c908de 0xe94342421784c2)) (q (w 0x11bc2358217004e 0x2f2c329421799ea 0x32940148b0b1492 0x1b4c0b2816102ce) (w 0x11bc238858d0562 0x254c10a4219842e 0x58417882eb08d6 0x19b40fe426182ce))) (q (q (w 0x5840b38155020a 0x7f610b86d302ca 0x1524375833b0c9d 0x7f40ac82610a7a) (w 0x5940b081670432 0x1e5420b82170da6 0x5940b3814b0d0a 0x1e5423784710b1a)) (q (w 0x7f623583a48297 0x1a120a5c46f0296 0x93c0e483a50bde 0xbc4175846b042a) (w 0x197c10b86d308de 0x59c0b081650296 0x55465d80b10433 0x5840b2853d0296)))) (q (q (q (w 0x52c12c428982ce 0xa760b2816102ce 0x14f4144869704c2 0x4145ee428982aa) (w 0xd9435c82eb053a 0x1b4c1b1884f0dc6 0x96404e429d842e 0x5940b0814b053a)) (q (w 0x157c327425982ce 0x1bac65d8816853b 0x52c10b86d30512 0xab60b3816102ca) (w 0x96415681050539 0x5940b082170da6 0x96614486eb02ce 0x2742a482a90d71))) (q (q (w 0x11ac371821509be 0x59c0b082f105d6 0x59c33688e4853b 0x13ec1b1816102ca) (w 0x1bac237846d053a 0x2c52154c2170da6 0x5840b382610432 0xaa210cc25902ca)) (q (w 0xa2412c82190a92 0x288432942198296 0x2fdc0428bcb183a 0x5140a386350c36) (w 0x93c4a98b15115a 0x11b414e866d09f6 0x197c10b86d308de 0x59c0b281610296))))) (q (q (q (q (w 0xe045fb40858432 0x2c5427d86b9028e 0x2fe4130821509c2 0x584175846b02ce) (w 0x11bc23682f102ca 0x85610c82170da6 0x85429e85490109 0x59c0a5827c810b)) (q (w 0x216042816502c2 0x9c342846f03f9 0xf7c2744085810a 0x30c380414b848e) (w 0x6bc14a867a8187 0x176042805c82c3 0x49e3a9812710c1 0x42c09380210ff9))) (q (q (w 0x82a050c0a10ea6 0xd740584127810a 0x2140668b0082cb 0x6342668912819b) (w 0x6be04282f282cf 0x1d020fec0850e2d 0x21444c420b810a 0x85e042884a842b)) (q (w 0x1e1a10cc0850f45 0x214323424f810a 0x98604288ca84b3 0x245a13ec0850f21) (w 0x2140064289810a 0xa760428996801b 0x26da154c0851415 0x2144ea42ad810a)))) (q (q (q (w 0xac604283f6855f 0x2be215ac0851101 0x2145b842bf810a 0xb2e04287768593) (w 0x29ba173c0851601 0x2144c842e9810a 0xb4604282d085d7 0x752176c08517c9)) (q (w 0x2143ba41d5810a 0xbc604288da85df 0x1da2179c08514cd 0x21426c4311810a) (w 0x2e042800a866f 0xe1a1a1c08513c5 0x2141bf4373810a 0xdee042843686ef))) (q (q (w 0x9e21bfc085160d 0x2141514279810a 0xe1e0428bbe8547 0x159a193c085064d) (w 0x214645438d810a 0xdd60428374873b 0x161a1d1c0850b61 0x21424743a7810a)) (q (w 0xeb604289dc8757 0x6fa090c0850241 0x21438441bf810a 0xee604284348767) (w 0xce205bc085016d 0x2142524339810a 0xefe04285dc8777 0x62a1e1c0850bd1)))))) (q (q (q (q (q (w 0x2140f5418b810a 0xf36042841a83d7 0xf21f2c08511f1 0x2140e7403d810a) (w 0x31604280c4839f 0x33a208ec0850239 0x21407d43eb810a 0x17e042805e81f7)) (q (w 0x2f12017c085005d 0xb8c4694085810a 0xfd635883f185c2 0x7842f68a870199) (w 0xfc62b783f0819b 0xc040e4828d04e5 0x21ea139c247036e 0xfde17082e30ae6))) (q (q (w 0xf1c1ef80c50d4d 0x14f435782e105ba 0x31604e85490d4a 0x1abc06283f10d61) (w 0x1a9a062c09d0a7a 0x184c1be83e312e2 0x172c05d87231062 0x1ec16e84830262)) (q (w 0x88400181550d5e 0x4c21f8c6a5018a 0xb7427082df0aa6 0xfc435188f30176) (w 0xfc608280c50d52 0xc9435143fd87ee 0x834358856f065e 0x1aa41fe867d11be)))) (q (q (q (w 0x31606283f10502 0x19f21f8c3f70cf9 0x31401382c1064e 0xc9e4a086ae818b) (w 0xb7404e81550d52 0xff606286ab05c6 0x23ba1ffc21f0569 0x41435287a70176)) (q (w 0xc9e00e83268807 0x31435582e305ba 0x1374201810d0162 0x10ac06286ab0d52) (w 0x34641f844038692 0x47a1f8c4030502 0x31435586a909ba 0xb8c16e867d064e))) (q (q (w 0xc9e06286ab0d52 0x1a8c16f85530e35 0x11ec0b5832707e2 0xb8c06286ab09ba) (w 0xd1a16fc6a905ba 0x46c16f43278442 0xb7c04e85730cfa 0x9c193867c87e3)) (q (w 0xfde1fb83fc864f 0x27428781f514a5 0xfc417082e305be 0xd6a1fec3f70cfa) (w 0xccc632871b0e42 0x1cc5ae84130a4a 0x7d414283fd0b96 0x67c04e838b0a1e))))) (q (q (q (q (w 0x137c35183f70cfa 0x1aac17082e30162 0xfc416f8327018a 0xb8416e83c680e7) (w 0x1cc0c98664818b 0xb7e0ee81c483eb 0xb8e03985410cc9 0x3141ef85410d5d)) (q (w 0x1a92062c0730cca 0x1cc33280c50a9a 0x152c33240c58d4e 0xf4332432780e6) (w 0x1384351837d00e6 0x31435484dd0d56 0xf60fa86af07ea 0x1ef458287cb0b95))) (q (q (w 0x1994013867d0192 0xf8c1e340c580e6 0x153435280c50c26 0xb8416e803d0162) (w 0xc9c35780730cca 0x8dc3e3403d85c6 0x131435587c50392 0x21fc35483a5041a)) (q (w 0x67c2a0854b0d5e 0x15cc2b7867d0d62 0x1cc33281f5007a 0x2f5445b80fe807b) (w 0x11e400b407382e6 0x744bb854d1302 0xa042ce816b00e6 0x1b417f40c588e6)))) (q (q (q (w 0x7d600e847309ca 0xbe40fa84250415 0x1945a5882c83eb 0xbfc1878539028e) (w 0x83600e85730cf6 0x335410186ed0e55 0xd7406989310772 0x25dc2d08005041a)) (q (w 0x272c2b980810cf6 0x153400e84730502 0x41c0fa420d85f2 0x2f542b9820d0ee6) (w 0x1e20fac4730502 0x131438d85410f8a 0x7242398281074a 0x3140fa819f0382))) (q (q (w 0xbec19481ae80f3 0x7060b882de818b 0x1a220fac33709fd 0xcc42b9807902da) (w 0x236460f420d8f06 0xbe211bc987065e 0x67c19f42dd821a 0xb8616e84aa85bf)) (q (w 0x28c28081b107b5 0x12f414d8115016e 0x23441d485490502 0xb7c536809f000a) (w 0xcbc17082f914be 0xcfa04fc2f9021a 0x27c43682e105ba 0xe7c17c409f85f2))))))) (q (q (q (q (q (q (w 0x354068876c8147 0xbe404f81a30146 0x102c429409f8ade 0xd841ea824e8147) (w 0x29b400540b7865e 0xce0cf8033165e 0x982068c1a905d9 0x8ac2f541a39216)) (q (w 0xb6c3b28afa8363 0x2040f080370f16 0x7ac0178806849f 0x3b214dc1e10102) (w 0x3e403484b7015a 0x237415d81c509fa 0xf840ae817f031a 0x2b601386831686))) (q (q (w 0x2bec13786c9190d 0xb643c582db015a 0x93c14d808103c2 0x2b604083470362) (w 0x109467981d508ad 0x5760ec8afa81db 0x20416b82db0556 0xb342f941b19752)) (q (w 0x1a2421581c903be 0x9fa0eac0ad004e 0x28b4346424f8392 0x7541138495098a) (w 0x7240ef85f306d2 0x9c344842b0b4a 0x1c04582ab015a 0x2045a1825702c6)))) (q (q (q (w 0x18c20b1c2ab05b2 0x29c430781d599c2 0x1c57d808b03b2 0x95c330809705aa) (w 0x58c04080271686 0x1d445b58afa800f 0x572113c08104ae 0x14f414082271656)) (q (w 0x20412b8163000e 0x2040e9815c800f 0x58e11581b082bb 0xbdc26d89690975) (w 0x14f4140868703d2 0x74c0ef85f306d2 0x1a2421585a505b6 0x2d0c04b8007015a))) (q (q (w 0x1a3a0f4c081004e 0x2d0c04b800702fa 0x5f601380810cc2 0x1a3c0f480e50d19) (w 0x2d0c04b860f000e 0x1e04080270cc2 0x9940ae875115f5 0x1c0be853d04be)) (q (w 0x7b40c340078102 0x2041a38027000e 0x201a0aec09d000f 0x246c341838706be) (w 0x5e430785f30492 0x10ac0f287b1030e 0x1a1c33080ad0d12 0x554346815d0006))))) (q (q (q (q (w 0x9c1a580070102 0x25c67083c8815b 0x2c1409880bb01aa 0x1c0aa815d0d0e) (w 0xd2c0568075004e 0x75404b40ad8102 0x58c30786611686 0x1c04e808b004e)) (q (w 0x1e05680810696 0x1c12f826515f5 0xd2c056879f0362 0x15fc0f240078102) (w 0xb0401386610c12 0x2ec1e54027800e 0x2b61cf80268117 0xcf446a86930b99))) (q (q (w 0x6f42a581090616 0x150405680d30176 0x34c07f40d5804e 0x1ee406a8027015a) (w 0x43401340ad81aa 0x3fe0cf802681ab 0x3fc145822d0259 0x9e056802701aa)) (q (w 0x9c00382c10149 0x2c2013c325000f 0x152c1aa40ad800e 0x3fe003822481ab) (w 0x2c2084c1df0d35 0x1c120aec0070ff6 0x2c444f8163813a 0x1c10e8107003a)))) (q (q (q (w 0x5f620b833a8163 0x1b2c10e81070822 0x2c408286d70df2 0xc9404e86ee8163) (w 0x41c44f80070d7a 0x32bc36b4187843a 0x61c6398101084a 0x87408384111616)) (q (w 0x67463981868363 0x87408381b10162 0x6b448781688163 0x87420a80b1000a) (w 0xdba058c009020e 0x152c3824169800e 0x41c4b28a5e830f 0x576058815d035b))) (q (q (w 0x1c140ba85490d95 0x5720bac48302ba 0xfa20d8c483030e 0x2c430f81750492) (w 0x1be433981ad0d12 0x57438281b10a7a 0x2c608387bb0906 0x6da0bac0070601)) (q (w 0x1c13641ad800e 0x6de00382288363 0x170a0dec0071219 0xf417241d5807a) (w 0x7a60038390807b 0x52a0f6c00712d9 0x1c0b2414b800e 0x1e003827282cb)))))) (q (q (q (q (q (w 0x201a112c0850901 0x137c05642278102 0xc0c60d8cb88453 0x8ae4e2830302a6) (w 0x6c2116c01d0159 0x32a45d841b1851a 0x1b4431280bd0da2 0x304085876c84af)) (q (w 0x16c5828131025e 0x95c3688367180e 0x157c2a0870084af 0x95c33c83670da2) (w 0x97e19c845884af 0x2532132c3490fb6 0x1234056426d9546 0x9fe0e481ac84e7))) (q (q (w 0x2a0a145ca7b0159 0x834056406780ce 0x8240c2800a841b 0x8340c94209838a) (w 0x16dc5ca81870a96 0x1438d8b230412 0x5cc03a81c50102 0xc7c1898024841b)) (q (w 0x123214dc45b12ba 0x195a160ca7b15aa 0x115415084b71356 0x941df803a859b) (w 0x71c1668389060e 0x15042a5806702be 0x2c8c1048c250a9a 0x5cc03a871b000a)))) (q (q (q (w 0x5ea012c20d0326 0x94c144823d0422 0xe9c178829b02e6 0x15042a68a15004a) (w 0x14104820d0326 0x5cc03a871b1646 0xfc5fd400581a6 0x50c30e402584ee)) (q (w 0x92430a403b8bfe 0x1e2c173403f8d82 0x126270804880cf 0x1e2c280818d04dd) (w 0xcbc115415f85b6 0x7840af418d983e 0x1a403d85f682bf 0x1eb445887fc8413))) (q (q (w 0x83610485f70906 0x7843db878b17ed 0x137c01d860102e2 0x1cd45fa820d09c2) (w 0x8360a180db088e 0x173c1e280a9025d 0x1a40e183490f16 0x32740ed83108423)) (q (w 0x1a40a280db0b9e 0x1bba129c4df0692 0xa6e0bf8171085e 0x94c14d819705cd) (w 0x1a40a281c30422 0x84626f84e1041a 0x4ba084c1e30211 0x84431686370072))))) (q (q (q (q (w 0x36c27084df0212 0x83403481450272 0x249c00f87fc8423 0x32b4241853504a7) (w 0x51409c80db0c5a 0x120c3d682528537 0x4a408c88f084a7 0x5400f87050112)) (q (w 0x94c0ef806902ee 0x5fc1a1826e802b 0x540d582db0f16 0x56034808103be) (w 0x5400fc34d0d21 0x36c10682110536 0x137c00f4015828a 0x7140ef8109003f))) (q (q (w 0x1dc01d408980d2 0x7843fe860109ba 0x17dc0e284830f5a 0x2fd439a81430412) (w 0x111c0a280150112 0x2d144e0410981b6 0xb9c03a8b4b07f6 0x7840af878b038a)) (q (w 0xec30080dd0a7a 0x4241a484e109be 0x22439a8bf50102 0x50c06d8447002a) (w 0x1dc30e4015828a 0x2dcc0f0861f09ba 0x120c09887fd018e 0xee00a87ad00f6)))) (q (q (q (w 0x7843db878b1589 0x137c30e861f0382 0xb9a044c61509c2 0x70c0b88197150e) (w 0x2a1c17440dd838a 0x224066870501ba 0x1fdc26f85d88113 0x1bc03a8b0b01bb)) (q (w 0x40c509406f819a 0x1e2c024826f11ba 0x18740f0853d05b6 0x1f4c30a861f09c2) (w 0x5401d808900de 0xb3c285403b8102 0x167422e819b03ee 0x6a43f3860515da))) (q (q (w 0x542024c1e705b2 0x4f431e863f040e 0x6d40d487f90092 0x176c16c84930096) (w 0xa43f381e7190e 0x29411f825d04ce 0xec5fa826b0102 0x1f416940298bd6)) (q (w 0x2fcc027804d115e 0x1c8c024c4830ea6 0x137c2ff85f70412 0xec5fa860109ba) (w 0x1ec024404b8052 0x137c31b862f0e46 0x12c09e863909ba 0xa601d8bf50052)))))))) (q (q (q (q (q (q (w 0x3a00fc01f0d35 0x624320855b1616 0x111c0148015016a 0x12658285068077) (w 0x1dba025cc4f0311 0x12c06380c10c82 0x2d40c4803b028e 0xa600a84470052)) (q (w 0x24c201dc4a9003d 0x12a405a404b8182 0x2260148447002a 0x20b441d84df0efd) (w 0xa401d808900d2 0xee2238015016a 0x126c0d08a0d00f9 0x2c1404e800b02b6))) (q (q (w 0x2d4241832303b6 0xa40358447002a 0x120c053403b8076 0x187c1a983d080d7) (w 0x29e21282328113 0x32ea05ac1a11379 0x26d40cf8bdb14da 0x1ad2066c2f905ba)) (q (w 0x9242a884df0226 0x1b0a066c0cd015a 0x6f2081c6fb09be 0xa6430741098522) (w 0x12b2089c68d1942 0x2fd408cc98d1572 0x24e41cd80e08253 0x2b209ec03101c3)))) (q (q (q (w 0x41400a813d013e 0x329204fc1390252 0x32ac3158c9b07e6 0x2c3c07b83568253) (w 0x4a4204865b05da 0x3de04f8cab0272 0x54082827102c9 0x3de09c811901ee)) (q (w 0x4140f989610459 0x3dc5fa8409168a 0x55c04f80150102 0x6430c4015888e) (w 0x3de2e380ac813f 0x3e409686410165 0x3bc2fd40b3802a 0x27c0598633026a))) (q (q (w 0xbbc0d140b3802a 0x4d431540ef86e6 0x4d431c41198be6 0x20402f41298c02) (w 0x4d431f41399512 0x4d4302413d8c0e 0x2ac0f441518c7a 0x54411381e10252)) (q (w 0x414018813d0a7e 0x27c02281390232 0x2cc22b8417002a 0x540428458802b) (w 0xf4c09840318166 0x6e4260409f802a 0xd0404f8225044e 0xfb4130803103fa))))) (q (q (q (q (w 0x2cc09c801507ce 0x2a3c4094015808a 0x77c034812701de 0x11400a83b71802) (w 0x7a431c40158166 0x98c5b140318c7e 0x26604c800d14e2 0x1be03d806f0159)) (q (w 0x1bc5f980ed1069 0x17b458283050132 0x32c08280450f3e 0x32443a7874d008e) (w 0x540658931002a 0x43451581e480df 0x1db462780f10bbe 0x204052806f020a))) (q (q (w 0x1d3c3a680471572 0x1d32023c0150196 0x5600a804700ea 0x1a642ff81470da9) (w 0x1be1128456808f 0x80c2fa81350c59 0x71c0c2839c8133 0x17c22b409f838a)) (q (w 0x1d1c0a8405f884e 0x414164853f027a 0x115c22d84170842 0x80c3b740ab8032) (w 0x9840428377065a 0x2ae41e080ab07ce 0x32c06b805f033a 0x17c0b08015025a)))) (q (q (q (w 0x67409680cb01ae 0x149c082405f802a 0x1de40f285df014a 0x3c408580f90a9a) (w 0x2ae41e0801500be 0x177c29380a480bf 0x3e42a6877903ca 0xf0400a80f10216)) (q (w 0x21602f81831572 0xf042ef81370105 0x292410140839572 0x17d2041c0830e9e) (w 0x1d3c00c81351492 0x54041862d0ede 0xeea00ccab90782 0x1d3c21388ed01f6))) (q (q (w 0x17c1d080850032 0x3c1eb89308033 0x1dc43b78147028a 0x6455c83c1002a) (w 0x4fc3b8400f8c82 0x624065812b00c2 0xf0400a800f01c6 0x20d2007c0191572)) (q (w 0x3c08580f9027e 0xf0400a8ab90032 0x5626e80ac801f 0x4c2007c045001d) (w 0x185a00cc07b0142 0x2f407f405f8a42 0x20e20b890480c3 0x21604081d30ea1)))))) (q (q (q (q (q (w 0x19c2050c53912ed 0x1a0405640ab94ea 0x32e3bd80ac8167 0x30a206bc1e303e9) (w 0xf4430740ed8496 0x19fc114868881df 0x3161d780c481f7 0xb1207fc1d10359)) (q (w 0xbe4056411983a2 0xe8c10c818c824f 0x4ae0b081748253 0x280208bc1170ccd) (w 0x1b7209ac2f10596 0x1c346413d927e 0x55e4c080ac82a3 0x2b20afc1590d05))) (q (q (w 0xa8c30e417195e6 0x8e415b41838c6e 0x26e40488869119a 0x2ce2b780b28123) (w 0x18ca0c2c6cf062d 0x17ca080c19d0202 0xc5432b418d81fe 0x5d20cdc4cb0e72)) (q (w 0x9b20ceccc70af2 0x132c09483a31346 0x18ba0d1c32f020a 0xe3434741a989c2) (w 0x272a0d5c5f30c1e 0x1c020d9c5b50366 0x22e20dac68d0ae2 0x13b435041b38366)))) (q (q (q (w 0x132c4e588648387 0x115c1a282f0838f 0x1ad426f86d683a7 0x1c6038867e83cf) (w 0xbc20f4c4270559 0x74e0e983e507f2 0x7ce22c88ed0729 0x7d637c84df0d81)) (q (w 0x7f61b0847f1501 0x2faa103c5ed17f1 0x9ec0e342098bda 0x78413a80d70786) (w 0x1a32106c4cb053e 0x652077c01701de 0x30cc1e641958966 0x77c1134211842a))) (q (q (w 0x89a0e9c1cf03a6 0x1ec1ff422583c2 0x1ff200cc32f0032 0x120c3c483d9018e) (w 0x89e1978349113a 0x1ff2114c3030102 0x2382119c4830006 0xe8c09484cb1346)) (q (w 0x1e2c3b282e68253 0x283a11cc1e105b6 0x1ac03b804d0872 0x2dcc098404d8ea6) (w 0x20403d823303c2 0x15740e080668493 0x187a033c07b03c2 0x5760ae85d9160a))))) (q (q (q (w 0xc120e0c22902d1 0x26b466c8c910bda 0x1e0c3fd898105aa 0x1c140af81c1003a) (w 0x8a438281270452 0x8e601b823882bf 0x2cf415d855b029d 0x78416d878b05b2)) (q (w 0x2ae40408bd5010a 0xb6a125c2810472 0x94e04281e10686 0x57c040824b04d2) (w 0x92e0348a6282bf 0x14e212ecb050bc9 0x2b44bb87fb061e 0x372130c5490a7a))) (q (q (w 0x4b44b58b03020e 0xafc00680dc84c7 0xb6c24d82ab03b2 0x6dc11f816b05ae) (w 0x98c05d81f707d2 0x14f416a826100e2 0x49c006c22902be 0x2c43e9812e82d7)) (q (w 0x1d52097cb0b020e 0x2c40978b9b019a 0x23943aa40cd9616 0x2c141258b9b0446) (w 0x33f406680dd02ee 0x8a4006816b0a92 0x6c15f0a7a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139540460714762354),(1,15436529803),(2,15100993671),(3,9335137935332045414432),(5,98967590600846),(6,594278925824161896396369616928),(7,1761313),(8,1080977170468036632),(9,14362001441),(10,8188207207),(11,14362820694),(12,2072783),(13,9335169526510336524440),(14,16711630971),(15,131954281144384),(18,549472143847866379),(19,8188125263),(20,79172287078433),(21,1008911879446323233),(23,1843357),(24,9298276037809067155484),(25,12550619278),(26,74961887327304886346448928),(27,16980517037),(28,1040437627197784209),(29,1040437074488729633),(30,1769969634775760968),(31,9150512885651294593079),(32,1085494517749522601),(33,1008889883777048600),(34,1761467),(35,8486511185785705512993),(36,7084256873568671973440),(37,10268860561),(38,15503843510),(40,16175128749),(41,9335169499568207233057),(42,9150593972439249518625),(46,13892796558),(47,4612231017210728603704),(48,391843957598208025),(49,11812348043),(50,8265006138415385100321),(51,132506654990529),(53,15503843466),(54,9150666050926625734753),(55,139103322210519),(56,1080977172749738042),(57,124257364795559),(59,15503843463),(60,7600882784727827619943),(62,932356184949973107),(63,62265435445620908900155424),(64,1581239),(65,8154014876665941065753),(66,15436619949),(67,8892267506062165672078),(68,594280739692353545168791199799),(69,83019034189894),(72,626472622171585121258032283804),(74,16175087821),(75,14362787926),(76,7084252369418885275673),(77,37178933583177474428526617),(78,1892466),(79,101716906524814),(80,510087515774605771733677572128),(81,1139540461721395355),(82,1490998),(83,1139534413736353906),(84,94018781536390),(85,1035941176207597622),(86,999534),(87,132506654736557),(88,16107331696),(89,8855473085557850923066),(90,1933451),(91,139102651015310),(92,65289816381322892860866696),(97,9298276029016866521177),(98,1040445327000789077),(101,1080990367292014656),(104,103915929821352),(106,1040433776759300150),(107,132506990575761),(108,5792975780659187466264),(110,8855364977177434046575),(111,11812552859),(112,9335169514963853353112),(113,1008911880117485601),(114,4612231017210057252889),(115,1008892088639684641),(116,1261703),(117,1135012671696887872),(118,4612230989720387321881),(119,74961296860323654792593463),(121,8265006121372351594529),(122,1139516819134169228),(123,1135030263882825824),(125,1080977172749828154),(126,1135020368278282318),(127,508942495779127313),(128,1139526164781203484),(129,1135039061318140015),(130,1761394),(132,4612230989720387518496),(137,74960263689513350329745463),(138,8892398124748231852202),(139,1080977172481302582),(140,508942495980429329),(141,15503679603),(142,1085491220086915229),(143,8188182587),(144,8892172917275649982630),(145,1035941174194331672),(146,517946946456313882),(147,138550948290670),(148,16980517071),(149,623979815102064584236183511072),(154,1040455223813464266),(156,123708011421848),(158,623989484110274524922968989728),(159,58034195383254618657792033),(164,3689583026114675408906),(165,302093943761077187263253110816),(166,91819019944070),(167,94018043199622),(168,626472622171386874904504098848),(169,124804368777350),(170,2039922),(171,1116994970223272046),(172,7718420539),(173,99515601338502),(174,1080939784388329496),(175,8486511186338280005687),(176,1135012671697158205),(177,131955220693103),(178,102265118417006),(179,1085480223091663017),(180,131956832059514),(182,131953946189936),(184,1117024664419254392),(186,544971293066715168),(188,126456790409361),(189,65289410679054060817121415),(190,995362044612632608),(192,1035919732711039073),(193,8892366595144202551320),(194,9335169526510873026674),(195,131955221258351),(196,1008911880117420065),(197,8301962680807891886195),(198,56220363783315980888244256),(200,10994808940074740629548),(201,1499250),(202,9003078576544293470322),(204,76170813065839330475040839),(205,9335169526511208890567),(206,2535605770279708114586368878239776),(209,1139543212312617074),(211,1135009370880303128),(212,927827292595216412),(213,8301872570873602572304),(214,35737886392352),(215,14228750536),(216,103908211359776),(217,139103322087538),(218,1135043458022465656),(221,1135009370343432208),(222,544971293066723360),(223,139104932864207),(224,131956831953018),(225,9298023766407858618427),(227,76473450439205498217955472),(230,837736058795597913),(231,15100747921),(233,9298172429181127983249),(234,1823976541990764550),(237,15503532177),(242,102264984354874),(243,1080987069696565344),(244,132506252402845),(245,16712081633),(246,544971293066526745),(247,105561304449088),(248,132506252222609),(249,8855450586256848289936),(250,1117024662808625263),(252,53332220182560),(253,8892348571956647878833),(254,8486434630092149047438),(255,66528238829624),(256,1008889889078911009),(257,702645114417717281),(258,837769598330101906),(259,8486371567602066727014),(260,7600927852064008249422),(261,15101296794),(262,9335137991966357725298),(264,126458938441935),(265,14295916658),(266,15101264079),(267,138552895201434),(268,16980353224),(270,14161174642),(271,13893181582),(273,1080987069696835665),(274,76171477306255823495987352),(275,13893025930),(276,1695937),(277,120960172245126),(278,16711630958),(279,9150449853955188408377),(280,13892763795),(281,126457730220166),(282,1116991675178483832),(283,1135039062660997255),(284,16980517057),(285,563017031416119356),(292,132506587881665),(293,12953370769),(294,72846267151986491592884366),(295,797199263834374224),(296,842257801975742578),(297,136905372778689),(298,53332488618016),(299,623986461906437495583209160721),(300,123709286916303),(301,105562713768000),(302,1116976830026432632),(303,123709018464398),(306,9298172436874756325488),(308,1117019165787865203),(309,132504104542361),(313,1135033563760001146),(315,549472143847866410),(316,139101912760467),(318,132506252378321),(319,97311141593120),(320,15436898419),(321,102816753819818),(323,842273745968128114),(324,123709622419609),(325,1035941176476123194),(330,1135009371148263485),(331,1139540463198052466),(334,1139547610761756872),(335,139104060350578),(336,990911229396074611),(337,132506251927705),(338,9335169523761758806131),(339,112712425103475),(340,139104395927756),(343,1139543212446982356),(344,136903761952921),(346,139102315430088),(348,6862891440529069260833),(352,623991300635355788652988203040),(353,15503540359),(355,8486466157489234174016),(360,1139547060267327603),(371,98967859069096),(373,842273747646120104),(377,123709890822301),(378,100616790794378),(380,138550948356211),(382,139103322177693),(383,1008908579367706720),(385,1695883),(390,1139547061341495411),(391,74961665921324613804908633),(396,139104396042409),(397,1116998272919207993),(398,842273747041992818),(400,292766415130460189),(405,139102583890035),(415,6899902032168378056819),(422,13893107776),(423,68010194627865137105731722),(424,963881381267652723),(428,1103511665843454066),(430,102265118482547),(440,121502545149984),(442,116562259992721),(445,139104395993304),(447,842273747042107549),(450,837769593967460406),(457,8265082710607389057168),(459,4612231017210728374301),(460,1008923428546789520),(462,98967926169768),(469,1139547611097301070),(470,98967590600871),(473,1067469673812541582),(474,1135033562417815654),(476,139103322079385),(479,16175079577),(480,1761415),(482,127005405356167),(487,8265069192107898028065),(488,544983388365709337),(500,517946396499173398),(501,123709018439833),(503,4464621025927757422624),(509,8892371083906531066025),(512,9335169526510806311126),(527,37783433390982034291654685),(541,139103322112157),(543,139104060383445),(546,1085473075191349264),(564,1695927),(579,12282208403),(582,1135033563760001135),(587,680096875953184838),(588,76473561092630749182853276),(589,1360011),(596,16174489745),(599,1117020816129196200),(600,1035941176878776384),(625,1765472634030309454),(627,1116979029653635192),(636,1008911879312097313),(662,15503589511),(684,4464580493531110973495),(685,1286279),(686,12953428110),(687,544988887064903712),(703,1499271),(731,1080969475833340048),(733,12550594695),(736,8486466158039661658246),(738,12282183833),(739,1135030263882932320),(742,1035908187906162790),(743,1035941176878686272),(744,7453254805987469115526),(746,797190464721084445),(748,1080944184179867760),(751,702641815480746012),(752,102264917344314),(754,1116972981198831736),(755,8265006138415116664865),(758,12953395353),(764,132506252345520),(773,684627416971264024),(779,544999333096513592),(800,1286283),(804,132503433461929),(806,132506654941329),(808,136355616964781),(811,9150670557827942711496),(814,8117522241875204046988),(820,139104060244156),(832,1080990366889271354),(879,7748326125779135619086),(886,9150422813657874776121),(898,131956832059503),(901,139104395796656),(903,10336018567),(905,130306893562027),(911,8855301932278463569979),(912,1139535512979595432),(914,100615448543370),(922,1008911879848984609),(923,995401079087431744),(929,139104396001482),(930,698125016478736426),(931,563016481593065532),(935,14429667481),(937,1695898),(939,139104060121269),(940,1117019165250486383),(949,837755852756664378),(950,1134987379708313724),(951,864771402066083904),(952,1008886590141939808),(957,1080990367291924544),(964,13893189830),(965,12953493680),(971,132502493708423),(975,16980123821),(983,8265010638717283434592),(984,1135039057291722886),(989,10336018579),(1003,1116977929001156728),(1016,8486340029205837258813),(1019,927821796849270862),(1021,1080966173405634672),(1024,4612231017210057261081),(1030,1035927981263085710),(1032,14430101639),(1033,9298010295746184970396),(1038,1286289),(1039,3579064714900315496473),(1046,1286286),(1050,123155705282656),(1055,508960090112655377),(1056,1116976274834137143),(1058,614090803521236687583271567416),(1072,13893157006),(1074,72846488503903778604712080),(1077,15167774859),(1081,139104396001450),(1107,563003285104230429),(1108,1117016417008984216),(1110,563003285641371677),(1112,11208343687),(1118,13960339658),(1120,10067533966),(1136,13960339654),(1142,15101296841),(1165,4464621029226963206169),(1166,62871522110316104501043340),(1169,139103389212877),(1170,114363102445713),(1176,1228945),(1183,4612230989720387510304),(1187,132505111371945),(1201,12013748371),(1213,132504104550566),(1216,1116994970424639603),(1217,1135039062661112010),(1218,644071377401937999),(1229,139104395952309),(1238,4464621029226963197977),(1244,139104395993289),(1253,16980394189),(1278,1121523865061097589),(1290,123709421101171),(1295,1695901),(1316,1187979),(1317,12282175630),(1327,12550815898),(1339,16174629009),(1341,1035941176476033082),(1342,10268860558),(1345,132502292406414),(1366,4243142982560129671193),(1372,1761427),(1374,80273879416966),(1380,15168299178),(1384,14161174670),(1385,16980197533),(1409,1228935),(1410,1253511),(1413,1253523),(1414,4464630027627574779929),(1418,864790096045736000),(1428,1139547061341700269),(1438,1035929631336038570),(1439,1080978823225868431),(1445,9799065616),(1447,1499283),(1473,139104597450940),(1481,13960339598),(1482,15101190289),(1484,1117015863091470423),(1485,1117015867252736089),(1487,1080981022584717456),(1489,11208450182),(1509,10268844167),(1529,47153494062834282639663137),(1530,702645114417979425),(1536,12953550993),(1538,9150688561780017922200),(1544,10537345171),(1546,1261713),(1556,562985691509096480),(1566,139104395854000),(1575,1286294),(1577,132506252443793),(1583,113811265994887),(1593,1135039059975954544),(1596,702640713217089569),(1604,864793391291850816),(1608,139101174407321),(1619,9298275991627162722397),(1632,12282110087),(1642,837748703783444496),(1644,837753101829955608),(1647,614090803336724210853124178064),(1657,16980386000),(1659,842273747645841542),(1661,8265105217604838694970),(1662,139),(1665,1035951073422860384),(1672,8855473063568490938479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456483 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x33617f81e70159 0xd42006c229001a 0x26004810b066a 0x4be0a7814d12f5) (w 0x59c1fd81db0725 0xb6c3c582e70082 0x8a4006805103c2 0x784296400d82be)) (q (w 0x17841e081e48083 0x2cf416d414d9572 0xb620afc08103c2 0x7840af878b01a2) (w 0x5ae2f687ae81a3 0x21120bbcc910411 0x3f40428177007e 0x5de6488206807f))) (q (q (w 0x29242ec8bcb0111 0xfbc05881f90446 0xfc082801707be 0x6de114800d015a) (w 0x2c2c0ecc00304b9 0xd9408281f91736 0xfc04081b70df2 0xfe114800d015a)) (q (w 0x18620b5cc9102d5 0xbdc0b581b787a2 0x1b6c2b88105002e 0x1a0c2e386d50d6a) (w 0x3411480ad007e 0xfe006809d045a 0x344135881f034d 0x2b40da819907be)))) (q (q (q (w 0x41400b8155013a 0x8a4006803f041a 0x3401f820d01ee 0x8a40b1403f8452) (w 0x197207bc00d007e 0x2a402b839902fa 0x27c409824b00ea 0x9ac0b3894702fe)) (q (w 0x34416d878b05b2 0xc04281e102be 0x4146818759002e 0x55407b809d041a) (w 0x341148081007e 0x3404080a4801b 0x9a403d80b6801b 0x27e5cd81f8807f))) (q (q (w 0x266a05bc2f707a1 0x53a07bc3df06e2 0x85c5648811020e 0x6a431b41638606) (w 0x1c020bec39702d7 0x1ba0d4c625161a 0x204134806f884a 0xec40ca840c840f)) (q (w 0xa240d78c05087e 0x82c08381b3040a 0x1094053845711da 0x81c03780a78102) (w 0x6fc0b4406f801a 0x6fe006806f003a 0x8161148705024d 0x33f45858b050f61))))) (q (q (q (q (w 0x8241e881a68413 0x7040ccc1b50332 0x8141148105002e 0x12540444017837e) (w 0x8441f682148113 0x3400b801d02d2 0xaa41c18656802f 0x6fe265837b1372)) (q (w 0x115c05483bd069d 0x204c0e282f300ea 0xb641c4827d02fe 0x21400185f905b6) (w 0x2040f0815f01a2 0x5c00681c183e2 0x3400b81eb00de 0x82c01c81f2802f))) (q (q (w 0x2854114842505a2 0x2e201cc09d0a92 0xe542ad80c7005a 0xa241f587b1173e) (w 0x2b2016cb0b039e 0x1d1c0fa406f8316 0x7cc20b81030526 0xc4037807103a6)) (q (w 0x2401c802d0272 0x8a404e8549142a 0x4e0078012805b 0x2e8c0b782ab05cd) (w 0x30541258c0103be 0x125412782e68073 0x7642f68c9102ba 0xc38280db1616)))) (q (q (q (w 0x21401c82230102 0x39c21880e080df 0x2e403781768173 0x8a400680850072) (w 0x41c24b812c80df 0x1a445887b0810b 0x1bc52481790496 0x69c0a181ba8173)) (q (w 0x2e410481690b8e 0x1be0378229001a 0x20413482490419 0x2e6037800d001e) (w 0x156c25b85d10259 0x204c125886501f2 0xb6c16c817f02ce 0x1944001815f01a2))) (q (q (w 0x2e4037808103c2 0x94c0b4406f8452 0x1be0378229003a 0x2e65fa8b0517e5) (w 0x92c3c5855d0759 0x3460ed81df00d2 0x2e2070c0f901e9 0x15c0708bf51616)) (q (w 0x15e3cf800f0656 0x20411c804d03cd 0x3403780d10052 0x8fc5cd81fe809b) (w 0x10409782db1616 0x8a467e81e703c2 0x13436e8521001e 0x2b401486db013a)))))) (q (q (q (q (q (w 0x14f4006806f01a2 0xe402b402980de 0xbe417f879f19fa 0x1bc006809d0052) (w 0x3410380a6801b 0x2b2014c017001e 0x4c11480290332 0x6fc0e04017802e)) (q (w 0x5e00680170053 0xb404e8239024d 0x5e116800d002e 0x3201cc2290e09) (w 0xb600b8039005a 0x5c016853d0071 0x5c014800c802f 0xa8c05788128053))) (q (q (w 0x340f082d905b6 0x7a418483fa805b 0xe24016822504de 0x10416d878b0bf2) (w 0x19c006808103c2 0x7ac00b80290472 0x204052800d002e 0x5e2ac8096801b)) (q (w 0xfa014c02318bd 0x56433d402d8442 0xfe3828039801a 0x2f2c020c1e51829) (w 0x26b407f8cd919aa 0x1a2400a835d00ca 0x91c00686830d0e 0xb43828159007e)))) (q (q (q (w 0x56016870502ae 0x47a01fc00f000d 0x3433d8c890b9e 0x9a40078150809b) (w 0x54016804d0442 0x88401f826880af 0x5600a802d009a 0x15cc00a8759023d)) (q (w 0xd3200ac02d00ae 0xadc2c9402d801a 0xdd41d985b706b2 0x65c0118213038a) (w 0x7f42e08219056a 0x87c5c9886115a6 0x1ec0068105065e 0x17d201fc0150442))) (q (q (w 0x1dbc0e68bcb107e 0x26b4308825b14fa 0x3434c86950d36 0x8840828016809b) (w 0xd202bc495002f 0x1aec1b28015020a 0x540268057007e 0x40201ac2210006)) (q (w 0x2af441a821d0642 0x19e07f85fa80af 0x15a037c1b70d89 0x19c03780691796) (w 0x1ad408286c505ee 0x91c01a86830daa 0xfc1108003009a 0x2f2c0444035802a))))) (q (q (q (q (w 0x41404b81f90446 0x1bbc2ec8017039a 0x13401a86d70162 0x884001803f002a) (w 0x38c063813e802f 0x96c41680850262 0x3434a82c707be 0x2af201ac013001e)) (q (w 0x2c14585804d8056 0x15e00681450086 0x304096893101e5 0xbdc0378b050ee2) (w 0xd402b86d50d6a 0x3400b800f0026 0x884001803f002a 0x29f4082809e802f))) (q (q (w 0x179410e86df00b6 0x1b6c36083650fae 0xfc38280030df2 0xd600b8221002a) (w 0x20b402bc3210c79 0x3434f803500ea 0x1b7a01ac0170d1a 0x179410e8a7d00b6)) (q (w 0x46431e405b8fae 0x1d45e5882d0c0a 0x5401a884100b6 0x1a3411080030e0a) (w 0x1b041b2800d0d3e 0x5c37c86db007e 0x15440e8052806b 0x5e0068017006a)))) (q (q (q (w 0x238201ac71f02e9 0x157c34a403f8336 0x19a41468175001a 0x132c01f836306f2) (w 0x5400b8105012e 0x111461e40538442 0xf7c0fc836306ce 0x1c00686950d22)) (q (w 0x5c082809700a6 0x13e2029c221002a 0x5412d829f01ae 0x3400b84cb00a6) (w 0x31e4608804c80ab 0x51402184a9160a 0x13e4585802a8087 0x15414f80d70402))) (q (q (w 0x5c265800d00a6 0x5ec10c402b802a 0x266c00087570436 0x1d43cb80c70016) (w 0xd9c0fc8b9900b6 0x1d6414f80d70c0a 0x1b6c02181a30d82 0x25c200802b0d3e)) (q (w 0x8840068003020a 0x5c2658037002a 0x88400182268003 0x19ec0e1869a802b) (w 0x543828001001a 0x246c10481a6802f 0x5a42e38c73076a 0x400a8017048e))))))) (q (q (q (q (q (q (w 0x540da8170802b 0xb425840158002 0x3433d86a10ae2 0xc8431f40178002) (w 0x43478a1f048e 0x7ec014402b802e 0x1745c9886103ca 0x18aa014c07b0502)) (q (w 0x41467d88ad143e 0xac00b80150052 0xa600b802b127e 0x672015c29502e9) (w 0x91c347810519f6 0xa4139402d85f2 0xa4145893f0002 0xbe40824053802e))) (q (q (w 0x14c016801680ab 0x604047402d8002 0xd8c0f180691506 0x30c12b81f90376) (w 0x15c41da80fd00aa 0x40148053005a 0x63c3a24029802a 0xb6197805d03fa)) (q (w 0x5c014813d0d05 0xc02140298002 0x34110801700a7 0x62200bc029002a) (w 0x2c1425487711822 0xe04011892480ab 0x305435a81c50152 0x9c53b81e300d2)))) (q (q (q (w 0xc02a820101c6 0x171c36a86950442 0x40068029002e 0x30a43804015802a) (w 0x1d6403d802c802f 0x1c041488221015a 0x1a7c000868d036a 0xfa000c00d002a)) (q (w 0x2b43408a7b06fa 0xa8c00d40158002 0x1e2200dc2fd03d2 0x84406843f096e) (w 0xbf421d813104b2 0xc8431c402180f6 0x2c468880210047 0x91c110800309ba))) (q (q (w 0x8ca014c7050ef6 0x1fc40ba40218042 0x1dec38280290042 0x242010c221001a) (w 0x2b401080298036 0x56000800d002a 0x2c1402480c10edd 0xac50f87048043)) (q (w 0x173a015c00d0ef6 0x21a016c00d069a 0x29ec1be807b04fe 0x99201fc2470442) (w 0x97a024c48d00f6 0x12202dc37d00f6 0xb401f84e5127e 0x400a80ad0056))))) (q (q (q (q (w 0x4c41ee808a802b 0x96c04b82c708ae 0x32242128105069a 0xae0008221001a) (w 0x9a2016c18d0d11 0x3fc0d5403f829a 0x25c17b80ef01b6 0x1a2433f803f020a)) (q (w 0x91c2ba82210d0e 0xee40a989ca807f 0x6c42c74049960a 0x115c0838049180a) (w 0xc21288ed0416 0x15cc0828221048e 0x540158019007e 0x400680290002))) (q (q (w 0xfe00680ea8057 0xfc006802f0255 0x5600080150056 0xaba015c00d0195) (w 0x6144dc8297095e 0x1c4c406405d8996 0x2cfc2c589310762 0x22a46028cdf080a)) (q (w 0x115c47681070092 0xc2128cf30416 0x400a8019001e 0x884134805d0442) (w 0x1260008015001e 0x15cc1ae83b90571 0x83c0ca405d854e 0xa5c2c78499081a)))) (q (q (q (w 0xee40d78c050762 0xbc22b88ed0366 0x80a033c00d084a 0x5a4037ca1f172a) (w 0x12400a80010412 0x2dc07e402b8056 0xfc10481a700de 0x4c000802b076a)) (q (w 0x12c2015c049002a 0x232037c05b001a 0x1641c781e300d2 0xefc454802f0406) (w 0x1d63288003001e 0x12a4317813b0bed 0x78c08e40858546 0x17dc317808798a6))) (q (q (w 0x21430a8141026e 0x21602d80ad09c2 0x12a40c1813b0bfd 0x21c31b408981b6) (w 0x18740a081370bfe 0xac03780850112 0xfa037c001002a 0x884015806f00ea)) (q (w 0x5602480150002 0x414033402b82e2 0x40158981036a 0x16c3ac402b802a) (w 0xac00a8001015a 0xfc01481b4807f 0x3400080150056 0x1c1200ac22d0003)))))) (q (q (q (q (q (w 0x2ab200cc0150032 0x260c1154029848a 0x54382832f046e 0x305200ac2810032) (w 0x51c58285f30ed6 0x1a0c33d85e700ca 0x540aa4019801a 0x248c1d540158002)) (q (w 0x4544fe402b8692 0x58c126403f8476 0xa04015807b065e 0x40aa8001002a) (w 0xa342978b828057 0x1c2c13b81dd073a 0x132c439829d031e 0x69401f4049812a))) (q (q (w 0x9dc0c78149097a 0x1adc30a82b1004a 0x7dc14080950442 0x904121823f0522) (w 0x74145403f87d2 0x64202dc0010056 0x7542e982c10396 0x9401f8093017e)) (q (w 0x88429f8097024a 0x7dc024848d0522 0x173c000801d0502 0x17dc06d864b001a) (w 0x2b401580150952 0x185402d8001003a 0x7405685cf0052 0x25c02d800d0056)))) (q (q (q (w 0x9611080010a7e 0x3044538c4f0c6d 0x494078870f0b9a 0x17fc1b382210006) (w 0x94270861d0952 0x12424682910052 0x7dc0568d030b9e 0x3429f809700b6)) (q (w 0x54000801d0442 0x173a012c2810056 0x940568d0300a6 0x400e8221001a) (w 0x40aa802b002a 0x6000801503d6 0x56000830300d5 0x336404b80830821))) (q (q (w 0x794025854915a2 0x1a403183c5157a 0x6b40e481d119aa 0x19ec117868901f6) (w 0x8200ec00d0d06 0x56400e40218c82 0x9600080150442 0x1a42014c5490001)) (q (w 0x1a7c34a869b07de 0x79c2af81f48057 0x3e460a8223004a 0x52c011403f802a) (w 0x940f381f5048e 0x15cc04b802b007e 0x400a8221003a 0x8aa00ac029001a))))) (q (q (q (q (w 0x761978077026a 0x5400080ad00e2 0x336404d80608047 0x8c17c832b0772) (w 0x54006868d045e 0x8e1108029012e 0x1fa012c01f02b1 0x137c01a4029848e)) (q (w 0x7401781f50052 0x4011802502b2 0x126a00ac015001a 0x1ac02781a100fa) (w 0xec0f3401d8ea6 0x74006801902b2 0x592011c001002a 0x96000801d00e2))) (q (q (w 0x2c1409d80410be5 0x19ec01282b90c56 0x960ac8015001a 0xa8406e84b70585) (w 0x23b422b8279054a 0x2854004801d084a 0x82409b80108013 0x7400780090062)) (q (w 0x8c012801f005e 0x2600a8001001a 0x44c3a78b050ed5 0x185c04b40118d06) (w 0x8bc34686830022 0x18aa008c00d0442 0x4417c8161083e 0x19ec003868f0a42)))) (q (q (q (w 0x2400686830d1a 0x2e0c28f86168023 0x152458a80970566 0x5611080370632) (w 0x1524350805f012d 0xc6a00ac221002a 0x1a7c11080150042 0x2c5407b8096802b)) (q (w 0x3401b83190a92 0x1a8200ec0010442 0x54316801d072e 0x34000869f0d2a) (w 0x1db200ac0110012 0x6a43208b051822 0x152404b82470212 0x4aa00ec221000e))) (q (q (w 0x34000801d000e 0x7600a80110012 0xc6411a84311335 0x1eec2f2401f806e) (w 0x21043208b0509ce 0x219200bc01f002e 0x1b6c094830d0baa 0xc8442084a90996)) (q (w 0x31401e401f8c7a 0x1b0427188bd11c2 0xd8c1b5836706da 0x2104254860504aa) (w 0x7c3808ca71852 0x7437486db002e 0x11cc008801502b2 0x4600484e50002)))))))) (q (q (q (q (q (q (w 0x5634a803b03dd 0x29dc60a83c50151 0x10c02a873503c6 0x38a00ac641002a) (w 0x15cc00a81890952 0x400680110032 0x39404b40118012 0xa8c0f4868f0c1e)) (q (w 0x4400482210036 0x1c00440158d1a 0x5e006867b0d1a 0x5400b81610379) (w 0x34346867b045e 0x1cdc4cd40178442 0x1c01b8575162a 0x1842003c4470632))) (q (q (w 0x25c1df831b1002 0x5d411086a10a92 0xbc000800702c2 0x1e00680090022) (w 0x1c34f802f00ad 0x5e0068011002e 0x1a7c00b83bf1081 0x44004800d000e)) (q (w 0x12a409d85f2800f 0x19ec00a82b90c56 0x560038009001a 0x76c0f1864d1239) (w 0x184402c8099071e 0xefc67e8a1500a2 0x36200bc00f005e 0x2ec05e812d1606)))) (q (q (q (w 0xa8c18d83e90c82 0x10840d740198442 0x80c4548c530c9a 0x5c00c83bf001e) (w 0x440038013002a 0x1e004800d0002 0x26056805d05f1 0x14f400080070139)) (q (w 0x11a405240018002 0x405240078002 0x460008384801f 0xc0c39282311579) (w 0x1dac2e2401580f6 0x29400685e700ca 0x45c1c240178002 0x28200cc0070002))) (q (q (w 0x153400380ad061e 0x6400381870032 0x1fec2a581688037 0x150400380190036) (w 0x6600380cd0032 0x6400dc193001d 0x1c38280108033 0x1a3c16886ec803b)) (q (w 0x56400c80b3005a 0x6600387050072 0x17343fb8573004d 0x34c067810b03ca) (w 0x1c00c8931182a 0x1c382822d003a 0x66007854b0036 0x33040c98159002d))))) (q (q (q (q (w 0x1c140008019014a 0x26145254017800e 0xf3c39a80470446 0x2940098007001a) (w 0x4e00b80010032 0x1c38280090071 0x2940c980190026 0x4052854b0002)) (q (w 0x1c00080aa8013 0x342a586628027 0x4c1c240178002 0x23040a740198002) (w 0x5cc53b806305ea 0x78c03481c50032 0x28c099401b8012 0x6e417a81dd0016))) (q (q (w 0x1d0c43980b5038e 0x240038b290996 0x340c0be848c8017 0x313c0938a7b0eb2) (w 0x7600c80c9000e 0x1d6424680ed0245 0x1c00685cf14f6 0x2c00e82f9015a)) (q (w 0x2e00d80190502 0x2e005854b001d 0x2b406a809105f1 0x24000800d005e) (w 0x5c2e740198016 0x7b200bc007001a 0x29ec0b58123051e 0xbc00483bf000e)))) (q (q (q (w 0x152c00c80170016 0x152c3ac400b801e 0x6400780070016 0xa8c0a0860a800f) (w 0x2af4026876f1696 0x2400684870c82 0x2600080a50afe 0x3464480170159)) (q (w 0x2af409d8b4a8017 0x15fc67e8b4f0bbe 0x1c05280090016 0x150400840018002) (w 0x150400940078002 0x64c000853d000e 0x1e0cf8001801e 0x2004c1110001))) (q (q (w 0x434000400b821e 0x3e1428000801b 0x2008c2870001 0xbac00040138506) (w 0x6618e8000802f 0x200dca5f0001 0x5b4000401d86fe 0x863908000803f)) (q (w 0x2011c1210001 0x9440004025867e 0xa62dd8000804f 0x2015c0450001) (w 0x1cc000402d8236 0xc667b8000805f 0x21ca000c0330001 0xa0401740218042)))))) (q (q (q (w 0x1c00d80190046 0xa40b9823c8047 0x8415e801302b6 0x37c0eb8017001e) (w 0x7401180090016 0x2604080070c92 0x9a005c02b04d1 0x34001c00301d2)) (q (w 0x44013400b8016 0x1c1436a80ad00f2 0x54004801f00da 0x26005857f001a) (w 0xc00d89630049 0x1504001c00d000e 0xa0443540098012 0x400d80190062))) (w 0x1c0018009000a 0xb404e4001801a 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h87 h95 h97 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2456483 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,Z2270,Z3914⟩,⟨Z385,Z1481,Z2624,Z4054⟩,⟨(R u109 Z653 109),Z1789,(R (R Z2910 u119 119) u128 128),Z4167⟩,⟨(R u82 Z999 82),Z2047,(R Z3201 u190 190),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u109 Z2356 109),Z3937⟩,⟨(R u65 Z447 65),Z1533,Z2680,Z4078⟩,⟨(R Z720 u80 80),(R u98 Z1841 98),Z2966,(R Z720 u80 80)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R u109 Z2091 109),(R u63 Z3240 63),(R u117 (R u87 Z1065 87) 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R u63 Z2388 63),Z3983⟩,⟨(R u79 Z539 79),(R u63 Z1560 63),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4112⟩,⟨Z794,(R u98 Z1943 98),(R u127 (R u123 Z3051 123) 127),Z794⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2161 98),Z3318,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1436,(R u117 Z2525 117),Z4034⟩,⟨Z595,(R u34 (R u1 Z1668 1) 34),(R u63 Z2823 63),Z4142⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u123 Z3105 123),(R u82 Z909 82)⟩,⟨(R u87 Z1217 87),Z2230,Z3774,(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1286,(R u109 Z2309 109),Z3918⟩,⟨(R Z400 u80 80),(R (R Z1497 u95 95) u125 125),(R u123 Z2634 123),Z4061⟩,⟨(R u79 Z658 79),(R Z1794 u97 97),(R (R Z2933 u59 59) u185 185),(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),Z2054,Z3223,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,(R (R Z1367 u59 59) u155 155),(R u109 Z2361 109),Z3944⟩,⟨Z455,Z1538,Z2692,Z4091⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u117 Z1881 117),Z2997,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1107 82),(R u109 Z2103 109),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R Z2456 u176 176),Z3991⟩,⟨(R u79 Z544 79),(R Z1627 u160 160),Z2768,Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u127 (R u123 Z3061 123) 127),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R (R Z2193 u59 59) u171 171),Z3488,Z1182⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1440,(R u34 (R u18 Z2560 18) 34),Z4039⟩,⟨(R Z614 u80 80),(R u98 Z1736 98),Z2869,Z4149⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,Z3113,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,Z2253,Z3868,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3925⟩,⟨(R Z405 u80 80),Z1504,(R Z2643 u119 119),Z4067⟩,⟨(R u109 Z664 109),(R u98 Z1826 98),(R u123 Z2940 123),(R u109 Z664 109)⟩,⟨(R (R Z1046 u23 23) u53 53),Z2058,(R (R Z3227 u125 125) u128 128),(R (R Z1046 u23 23) u53 53)⟩⟩,⟨⟨Z186,Z1375,(R u109 Z2365 109),Z3950⟩,⟨Z492,Z1542,Z2699,Z4101⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u109 Z1893 109),Z3010,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u63 Z3268 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1421,(R Z2461 u176 176),Z4000⟩,⟨(R u79 Z551 79),(R Z1631 u160 160),(R u117 Z2787 117),Z4123⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u167 167),Z3071,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,(R u123 Z2204 123),Z3521,Z1202⟩⟩,⟨⟨(R u79 Z341 79),Z1447,(R u98 (R u82 Z2587 82) 98),Z4044⟩,⟨Z618,(R u98 Z1742 98),(R Z2884 u184 184),Z4155⟩,⟨(R u87 Z950 87),Z2039,(R u63 Z3128 63),(R u87 Z950 87)⟩,⟨Z1228,Z2258,Z3901,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1329 82),Z2341,Z3931⟩,⟨(R u65 Z437 65),Z1528,Z2665,Z4073⟩,⟨Z705,(R u98 Z1837 98),(R u123 Z2952 123),Z705⟩,⟨Z1057,Z2062,(R u63 Z3235 63),Z1057⟩⟩,⟨⟨(R Z191 u66 66),(R u123 Z1382 123),Z2370,Z3957⟩,⟨(R Z510 u66 66),Z1548,(R u117 Z2745 117),Z4107⟩,⟨Z790,(R u98 Z1936 98),Z3017,Z790⟩,⟨(R u87 Z1158 87),(R u98 Z2154 98),(R u63 Z3272 63),(R u87 Z1158 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1427,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4011⟩,⟨Z562,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2795,Z4138⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),(R u82 Z902 82)⟩,⟨(R u87 Z1213 87),(R u123 Z2216 123),Z3633,(R u87 Z1213 87)⟩⟩,⟨⟨(R u87 Z345 87),(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z4049⟩,⟨(R u109 (R u79 Z648 79) 109),Z1777,Z2904,Z4163⟩,⟨Z967,Z2043,Z3184,Z967⟩,⟨Z1262,Z2266,Z3907,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,Z2271,Z3915⟩,⟨Z386,(R Z1494 u95 95),(R u123 Z2628 123),Z4056⟩,⟨(R u109 Z654 109),Z1790,Z2912,(R u109 Z654 109)⟩,⟨(R u82 Z1000 82),Z2051,Z3220,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u59 59) u155 155),(R u109 Z2357 109),Z3938⟩,⟨(R u65 Z449 65),Z1534,Z2681,Z4079⟩,⟨(R Z721 u80 80),Z1850,Z2977,(R Z721 u80 80)⟩,⟨(R u117 Z1069 117),(R u109 Z2096 109),(R u63 Z3244 63),(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1399,(R u63 Z2390 63),Z3984⟩,⟨Z541,(R u63 Z1566 63),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4113⟩,⟨Z795,(R u98 Z1944 98),(R u127 (R u123 Z3055 123) 127),Z795⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2170,Z3325,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z329 87),Z1437,(R Z2538 u97 97),Z4035⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),(R (R Z2829 u23 23) u53 53),Z4146⟩,⟨(R u82 Z910 82),Z2011,(R u123 Z3106 123),(R u82 Z910 82)⟩,⟨(R u87 Z1218 87),Z2233,Z3794,(R u87 Z1218 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,(R u109 Z2311 109),Z3921⟩,⟨(R Z401 u80 80),(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z4062⟩,⟨(R u109 (R u79 Z659 79) 109),(R Z1795 u97 97),(R (R Z2934 u59 59) u185 185),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z1010 82),Z2055,(R (R Z3224 u125 125) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨Z175,Z1369,(R u109 Z2362 109),Z3945⟩,⟨Z460,Z1539,Z2693,Z4095⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u117 (R u109 Z1886 109) 117),Z2998,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1108 82),(R u109 Z2109 109),(R u63 Z3265 63),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1413,(R Z2458 u176 176),Z3993⟩,⟨(R u79 Z545 79),(R Z1628 u160 160),(R u117 Z2781 117),Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u167 167),(R u127 (R u123 Z3062 123) 127),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1196,(R (R Z2195 u59 59) u171 171),Z3489,Z1196⟩⟩,⟨⟨(R u79 Z335 79),Z1442,(R u98 (R u82 Z2577 82) 98),Z4041⟩,⟨Z615,(R u98 Z1737 98),(R Z2880 u184 184),Z4150⟩,⟨Z917,Z2026,Z3117,Z917⟩,⟨Z1225,Z2254,Z3895,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1323 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3926⟩,⟨(R u1 Z417 1),Z1510,Z2647,Z4068⟩,⟨Z702,(R u98 Z1827 98),(R u123 Z2941 123),Z702⟩,⟨(R u87 Z1051 87),Z2059,(R Z3229 u128 128),(R u87 Z1051 87)⟩⟩,⟨⟨Z187,(R u123 Z1376 123),Z2367,Z3952⟩,⟨Z497,Z1545,(R u117 Z2732 117),Z4103⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u117 Z1894 117),Z3013,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),(R u63 Z3269 63),(R u82 Z1119 82)⟩⟩,⟨⟨Z275,Z1423,Z2472,Z4004⟩,⟨(R u79 Z555 79),Z1643,(R u117 Z2788 117),Z4134⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,(R (R Z3092 u59 59) u188 188),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u87 Z1210 87),(R u123 Z2206 123),Z3524,(R u87 Z1210 87)⟩⟩,⟨⟨(R u87 Z342 87),Z1456,Z2594,Z4046⟩,⟨(R u79 Z645 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,Z4156⟩,⟨(R u87 Z960 87),Z2040,(R u63 Z3137 63),(R u87 Z960 87)⟩,⟨Z1234,Z2261,Z3902,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1331 82),Z2343,Z3933⟩,⟨(R u65 Z441 65),Z1529,Z2670,Z4075⟩,⟨Z716,(R u98 Z1838 98),(R u123 Z2953 123),Z716⟩,⟨(R u117 Z1058 117),Z2063,(R u63 Z3236 63),(R u117 Z1058 117)⟩⟩,⟨⟨(R Z193 u66 66),(R u123 Z1387 123),Z2371,Z3958⟩,⟨Z512,Z1551,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4108⟩,⟨Z791,(R u98 Z1937 98),(R u127 (R u123 Z3045 123) 127),Z791⟩,⟨(R u87 Z1161 87),(R u98 Z2157 98),(R u63 Z3273 63),(R u87 Z1161 87)⟩⟩,⟨⟨Z300,Z1430,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4012⟩,⟨Z565,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2805,Z4139⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R u123 Z3099 123),(R u82 Z903 82)⟩,⟨(R u87 Z1214 87),(R Z2218 u111 111),Z3641,(R u87 Z1214 87)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z1471 u157 157),(R (R Z2620 u59 59) u179 179),Z4050⟩,⟨Z650,Z1778,(R (R Z2906 u119 119) u128 128),Z4164⟩,⟨(R u18 Z985 18),Z2044,(R Z3198 u190 190),(R u18 Z985 18)⟩,⟨Z1264,Z2267,Z3909,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1282,Z2273,Z3916⟩,⟨Z389,(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z4058⟩,⟨(R u79 Z656 79),Z1791,Z2919,(R u79 Z656 79)⟩,⟨(R u82 Z1007 82),Z2052,Z3221,(R u82 Z1007 82)⟩⟩,⟨⟨Z139,(R (R Z1364 u59 59) u155 155),(R u109 Z2358 109),Z3939⟩,⟨(R u65 Z450 65),Z1535,Z2690,Z4081⟩,⟨(R Z723 u80 80),Z1852,Z2978,(R Z723 u80 80)⟩,⟨(R u18 Z1083 18),(R u109 Z2097 109),(R u63 Z3245 63),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1400,(R u63 Z2399 63),Z3986⟩,⟨Z542,Z1606,Z2753,Z4115⟩,⟨Z796,(R u98 Z1948 98),(R u127 (R u123 Z3056 123) 127),Z796⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2183,Z3327,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1438,(R u34 (R u18 Z2551 18) 34),Z4036⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),Z2859,Z4147⟩,⟨(R u82 Z912 82),Z2019,(R u123 Z3107 123),(R u82 Z912 82)⟩,⟨Z1222,Z2242,Z3820,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1316 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3923⟩,⟨(R Z403 u80 80),Z1500,Z2636,Z4063⟩,⟨(R u109 (R u79 Z660 79) 109),(R Z1796 u97 97),(R (R Z2935 u59 59) u185 185),(R u109 (R u79 Z660 79) 109)⟩,⟨(R u82 Z1011 82),Z2056,(R (R Z3225 u125 125) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨Z176,Z1370,(R u109 Z2363 109),Z3946⟩,⟨Z486,Z1540,Z2696,Z4097⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u109 Z1887 109),Z3003,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),(R u63 Z3266 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1414,(R Z2459 u176 176),Z3994⟩,⟨Z546,(R Z1629 u160 160),(R u117 Z2782 117),Z4121⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u167 167),(R u127 (R u123 Z3063 123) 127),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,(R (R Z2196 u59 59) u171 171),Z3491,Z1197⟩⟩,⟨⟨(R u87 Z336 87),Z1443,(R u98 (R u82 Z2583 82) 98),Z4042⟩,⟨(R Z616 u80 80),(R u98 Z1739 98),(R Z2881 u184 184),Z4152⟩,⟨(R u87 Z948 87),Z2029,(R Z3123 u128 128),(R u87 Z948 87)⟩,⟨Z1226,Z2255,Z3896,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1325 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3928⟩,⟨(R u1 Z421 1),Z1516,Z2652,Z4070⟩,⟨Z703,(R u98 Z1828 98),(R u123 Z2942 123),Z703⟩,⟨(R u87 Z1052 87),Z2060,(R u63 Z3232 63),(R u87 Z1052 87)⟩⟩,⟨⟨(R Z188 u66 66),(R u123 Z1377 123),Z2368,Z3954⟩,⟨Z498,Z1546,(R u117 Z2733 117),Z4105⟩,⟨Z788,(R u117 (R u109 Z1898 109) 117),Z3015,Z788⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R u63 Z3270 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1425,(R (R Z2482 u111 111) u128 128),Z4006⟩,⟨(R u79 Z556 79),(R (R Z1654 u95 95) u128 128),Z2793,Z4135⟩,⟨(R u18 (R Z900 u2 2) 18),Z1988,(R (R Z3093 u59 59) u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u87 Z1211 87),(R u123 Z2210 123),Z3582,(R u87 Z1211 87)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1457,(R (R Z2615 u59 59) u179 179),Z4047⟩,⟨(R u79 Z646 79),Z1746,Z2898,Z4157⟩,⟨(R u87 Z961 87),Z2041,Z3177,(R u87 Z961 87)⟩,⟨Z1235,Z2262,Z3903,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2345,Z3934⟩,⟨(R u65 Z443 65),Z1530,Z2678,Z4076⟩,⟨(R Z718 u80 80),(R u98 Z1839 98),(R Z2963 u125 125),(R Z718 u80 80)⟩,⟨(R u87 Z1063 87),Z2064,(R u63 Z3238 63),(R u87 Z1063 87)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),Z2374,Z3959⟩,⟨Z522,Z1552,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4110⟩,⟨Z792,(R u98 Z1938 98),(R u127 (R u123 Z3049 123) 127),Z792⟩,⟨(R u87 Z1167 87),(R u98 Z2158 98),(R u63 Z3274 63),(R u87 Z1167 87)⟩⟩,⟨⟨Z304,Z1432,Z2488,Z4014⟩,⟨(R Z587 u140 140),(R u34 (R u1 Z1663 1) 34),(R u63 Z2811 63),Z4140⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u123 Z3100 123),(R u82 Z906 82)⟩,⟨(R u87 Z1215 87),Z2223,Z3706,(R u87 Z1215 87)⟩⟩,⟨⟨Z353,(R Z1472 u157 157),(R u123 Z2622 123),Z4051⟩,⟨(R u109 Z651 109),Z1779,(R (R Z2907 u119 119) u128 128),Z4165⟩,⟨(R u82 Z997 82),Z2045,(R Z3199 u190 190),(R u82 Z997 82)⟩,⟨Z1268,Z2268,Z3911,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1285,(R u109 Z2307 109),Z3917⟩,⟨Z395,(R (R Z1496 u95 95) u125 125),Z2630,Z4059⟩,⟨(R u109 (R u79 Z657 79) 109),(R Z1793 u97 97),Z2929,(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1008 82),Z2053,Z3222,(R u82 Z1008 82)⟩⟩,⟨⟨Z159,(R (R Z1366 u59 59) u155 155),(R u109 Z2359 109),Z3942⟩,⟨(R u65 Z452 65),Z1536,Z2691,Z4085⟩,⟨(R u79 Z761 79),(R u109 Z1880 109),Z2992,(R u79 Z761 79)⟩,⟨(R u82 Z1103 82),(R u109 Z2102 109),(R u63 Z3246 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2435,Z3988⟩,⟨(R u79 Z543 79),Z1607,Z2767,Z4117⟩,⟨Z797,(R u98 Z1949 98),(R u127 (R u123 Z3057 123) 127),Z797⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2191 u59 59) u171 171),Z3328,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z332 87),Z1439,(R u34 (R u18 Z2557 18) 34),Z4038⟩,⟨(R Z613 u80 80),(R u98 Z1735 98),Z2862,Z4148⟩,⟨(R u82 Z914 82),Z2020,Z3111,(R u82 Z914 82)⟩,⟨Z1223,Z2250,Z3854,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1319 82),(R (R u109 Z2324 109) u111 111),Z3924⟩,⟨(R Z404 u80 80),Z1503,(R u123 Z2640 123),Z4064⟩,⟨(R u109 Z663 109),Z1799,(R (R Z2938 u59 59) u185 185),(R u109 Z663 109)⟩,⟨Z1023,Z2057,(R (R Z3226 u125 125) u128 128),Z1023⟩⟩,⟨⟨Z184,(R u123 Z1371 123),(R u109 Z2364 109),Z3949⟩,⟨Z491,Z1541,Z2697,Z4099⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u117 (R u109 Z1892 109) 117),Z3004,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2117,(R u63 Z3267 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1416,(R Z2460 u176 176),Z3996⟩,⟨(R u79 Z550 79),(R Z1630 u160 160),(R u117 Z2783 117),Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u167 167),(R u123 Z3068 123),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1200,(R u123 Z2199 123),Z3496,Z1200⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1444,(R u98 (R u82 Z2586 82) 98),Z4043⟩,⟨(R Z617 u80 80),(R u98 Z1740 98),(R Z2883 u184 184),Z4154⟩,⟨(R u87 Z949 87),Z2031,(R u63 Z3125 63),(R u87 Z949 87)⟩,⟨Z1227,Z2256,Z3899,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1328 82),Z2329,Z3929⟩,⟨(R u65 Z434 65),Z1527,Z2654,Z4072⟩,⟨Z704,(R u98 Z1836 98),Z2946,Z704⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2061,(R u63 Z3234 63),(R u117 (R u87 Z1053 87) 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1381,Z2369,Z3955⟩,⟨(R Z509 u66 66),Z1547,(R u117 Z2736 117),Z4106⟩,⟨Z789,(R u98 Z1932 98),Z3016,Z789⟩,⟨(R u87 Z1156 87),(R u98 Z2152 98),(R u63 Z3271 63),(R u87 Z1156 87)⟩⟩,⟨⟨(R Z296 u66 66),Z1426,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4010⟩,⟨(R u79 Z557 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2794,Z4137⟩,⟨(R u82 Z901 82),Z1997,(R (R Z3094 u59 59) u188 188),(R u82 Z901 82)⟩,⟨(R u87 Z1212 87),(R u123 Z2212 123),Z3613,(R u87 Z1212 87)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1469 u157 157),(R (R Z2616 u59 59) u179 179),Z4048⟩,⟨(R u79 Z647 79),Z1763,Z2901,Z4162⟩,⟨(R u87 Z962 87),Z2042,Z3183,(R u87 Z962 87)⟩,⟨Z1248,Z2265,Z3906,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1334 82),Z2348,Z3936⟩,⟨(R u65 Z446 65),Z1532,Z2679,Z4077⟩,⟨(R Z719 u80 80),(R u98 Z1840 98),Z2965,(R Z719 u80 80)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z2089 u45 45),(R u63 Z3239 63),(R u117 (R u87 Z1064 87) 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,Z2375,Z3960⟩,⟨Z532,(R u63 Z1557 63),(R (R u117 Z2749 117) u119 119),Z4111⟩,⟨Z793,(R u98 Z1942 98),(R u127 (R u123 Z3050 123) 127),Z793⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2160 98),Z3317,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z307,Z1433,(R Z2513 u53 53),Z4016⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1666 1) 34),(R u63 Z2814 63),Z4141⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u123 Z3101 123),(R u82 Z907 82)⟩,⟨(R u87 Z1216 87),Z2229,Z3756,(R u87 Z1216 87)⟩⟩,⟨⟨Z383,Z1478,Z2623,Z4053⟩,⟨Z652,Z1781,(R (R Z2909 u119 119) u128 128),Z4166⟩,⟨(R u82 Z998 82),Z2046,(R Z3200 u190 190),(R u82 Z998 82)⟩,⟨Z1273,Z2269,Z3912,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
