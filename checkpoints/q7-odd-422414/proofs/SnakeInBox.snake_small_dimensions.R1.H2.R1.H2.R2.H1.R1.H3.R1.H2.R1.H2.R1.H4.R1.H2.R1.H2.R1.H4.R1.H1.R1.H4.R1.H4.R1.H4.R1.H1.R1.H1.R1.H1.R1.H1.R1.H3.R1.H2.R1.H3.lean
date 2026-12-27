import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 548871) (lf 811075) (lf 3195187) (lf 548871)) (node (lf 87421443301511) (lf 132506252353681) (lf 3375485) (lf 87421443301511)) (node (lf 1482925) (lf 123709890863261) (lf 16107421808) (lf 1482925)) (node (lf 102816619585683) (lf 132506990739664) (lf 14362001475) (lf 102816619585683))) (node (node (lf 10134610055) (lf 6912925767) (lf 3539279) (lf 10134610055)) (node (lf 87421711769747) (lf 1540279456911474758) (lf 133050571571216) (lf 87421711769747)) (node (lf 11879653543) (lf 958565) (lf 1876131) (lf 11879653543)) (node (lf 101717107957911) (lf 9298276040563618513076) (lf 14362124374) (lf 101717107957911))) (node (node (lf 13624369291) (lf 7181393995) (lf 3440993) (lf 13624369291)) (node (lf 990878240020267148) (lf 123709622395033) (lf 133051108442136) (lf 990878240020267148)) (node (lf 8633913991695816810658) (lf 132506789404873) (lf 1876142) (lf 8633913991695816810658)) (node (lf 101717107875993) (lf 1693419988130136120) (lf 15369764960) (lf 101717107875993))) (node (node (lf 10403094675) (lf 14027432077) (lf 3375473) (lf 10403094675)) (node (lf 6509830169) (lf 68725987057755) (lf 133051376877596) (lf 6509830169)) (node (lf 96768768688294) (lf 59930564993069) (lf 16107618416) (lf 96768768688294)) (node (lf 4094074909) (lf 3293443) (lf 133057014022256) (lf 4094074909)))) (node (node (node (lf 1335431) (lf 1859779) (lf 3547567) (lf 1335431)) (node (lf 118208171532435) (lf 63228026216531) (lf 3383707) (lf 118208171532435)) (node (lf 1368103) (lf 1585320401323032608) (lf 1425443) (lf 1368103)) (node (lf 7852171315) (lf 1990771) (lf 1597541) (lf 7852171315))) (node (node (lf 7305658333200028598407) (lf 1646665) (lf 3473751) (lf 7305658333200028598407)) (node (lf 120407060603027) (lf 14564384919) (lf 10604445720) (lf 120407060603027)) (node (lf 15637815465) (lf 2007269) (lf 16107462768) (lf 15637815465)) (node (lf 12416639127) (lf 2040039) (lf 133055269191766) (lf 12416639127))) (node (node (lf 1171471) (lf 981896882577490058) (lf 3359079) (lf 1171471)) (node (lf 87421510402190) (lf 1794139) (lf 10940022812) (lf 87421510402190)) (node (lf 4094042157) (lf 1630362445917470794) (lf 16241770610) (lf 4094042157)) (node (lf 1116994424628641944) (lf 1711436585663037532) (lf 15705350250) (lf 1116994424628641944))) (node (node (lf 12013756563) (lf 183623811121166) (lf 3506545) (lf 12013756563)) (node (lf 352291) (lf 68725718605901) (lf 1425566) (lf 352291)) (node (lf 1450033) (lf 139104396091597) (lf 1523779) (lf 1450033)) (node (lf 139100906021045) (lf 3514795) (lf 138554706460786) (lf 139100906021045)))) (node (node (node (lf 1597579) (lf 1679561) (lf 3293509) (lf 1597579)) (node (lf 1253401) (lf 1744981) (lf 10939924496) (lf 1253401)) (node (lf 100617059360903) (lf 15101264080) (lf 1597475) (lf 100617059360903)) (node (lf 16443154611) (lf 1666395090623021106) (lf 15705071722) (lf 16443154611))) (node (node (lf 900812294115631238) (lf 14564270279) (lf 3391835) (lf 900812294115631238)) (node (lf 102815008776331) (lf 66526426882121) (lf 12483493912) (lf 102815008776331)) (node (lf 1400875) (lf 1612345298024710182) (lf 1491118) (lf 1400875)) (node (lf 12282290327) (lf 1990839) (lf 14630559834) (lf 12282290327))) (node (node (lf 87420906365063) (lf 6241755211) (lf 3506535) (lf 87420906365063)) (node (lf 87421510402190) (lf 1558295504352788506) (lf 10469531676) (lf 87421510402190)) (node (lf 12685025453) (lf 129758144512202) (lf 1491011) (lf 12685025453)) (node (lf 103916399583387) (lf 139104664395965) (lf 16644874360) (lf 103916399583387))) (node (node (lf 29139004497941) (lf 7584096337) (lf 3473779) (lf 29139004497941)) (node (lf 1400995) (lf 123709890978005) (lf 1597598) (lf 1400995)) (node (lf 97318524493969) (lf 8855504637150434525356) (lf 15033909344) (lf 97318524493969)) (node (lf 1135011022027194524) (lf 3522841) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 1105927) (lf 1876173) (lf 3408207) (lf 1105927)) (node (lf 972878684850667668) (lf 16443416787) (lf 13087408144) (lf 972878684850667668)) (node (lf 7046766631) (lf 8929260084949279064226) (lf 14630469667) (lf 7046766631)) (node (lf 12685058197) (lf 2007157) (lf 16644595832) (lf 12685058197))) (node (node (lf 10403045515) (lf 14564270217) (lf 3539291) (lf 10403045515)) (node (lf 120409073868939) (lf 123709622509781) (lf 119856968712216) (lf 120409073868939)) (node (lf 129205167038635) (lf 66527500755017) (lf 14362722390) (lf 129205167038635)) (node (lf 8120639529) (lf 2039929) (lf 131956025983066) (lf 8120639529))) (node (node (lf 96217938911367) (lf 100344827939109294114947084) (lf 3441003) (lf 96217938911367)) (node (lf 53328528777233) (lf 120960977551514) (lf 10469810204) (lf 53328528777233)) (node (lf 97318524510375) (lf 1941613) (lf 15033876576) (lf 97318524510375)) (node (lf 103366643826842) (lf 139104060407996) (lf 133056342933606) (lf 103366643826842))) (node (node (lf 1237015) (lf 132506252353741) (lf 3449251) (lf 1237015)) (node (lf 1417379) (lf 139103053766861) (lf 1294437) (lf 1417379)) (node (lf 1466419) (lf 1657386792527921232) (lf 16107651184) (lf 1466419)) (node (lf 1597507) (lf 3326245) (lf 1597507) (lf 1597507))))) (node (node (node (node (lf 548883) (lf 1630403) (lf 3277107) (lf 548883)) (node (lf 100615985504407) (lf 1008921229187940496) (lf 3391869) (lf 100615985504407)) (node (lf 1876141) (lf 139103322218653) (lf 16241639538) (lf 1876141)) (node (lf 133603213631667) (lf 132506990739632) (lf 14362894422) (lf 133603213631667))) (node (node (lf 11208351879) (lf 6912794631) (lf 3359063) (lf 11208351879)) (node (lf 87421711769739) (lf 1540279456911474710) (lf 136349106503696) (lf 87421711769739)) (node (lf 12416524455) (lf 1876195) (lf 15436374118) (lf 12416524455)) (node (lf 12416639155) (lf 9150688575524852891828) (lf 15369683030) (lf 12416639155))) (node (node (lf 13624500363) (lf 6107521035) (lf 3490145) (lf 13624500363)) (node (lf 990895282651873428) (lf 136904298930329) (lf 136349643374616) (lf 990895282651873428)) (node (lf 8633859947400709554314) (lf 132506789159081) (lf 15436464230) (lf 8633859947400709554314)) (node (lf 136901614297257) (lf 1693419987324829752) (lf 136354475212896) (lf 136901614297257))) (node (node (lf 10403111059) (lf 15906611405) (lf 3408241) (lf 10403111059)) (node (lf 6509830161) (lf 53332555816989) (lf 136349911810076) (lf 6509830161)) (node (lf 96768768688270) (lf 139104396091627) (lf 16241836146) (lf 96768768688270)) (node (lf 4094009373) (lf 3350935) (lf 136355548954736) (lf 4094009373)))) (node (node (node (lf 1597575) (lf 11953940565911115726914) (lf 3178821) (lf 1597575)) (node (lf 100615985488007) (lf 120410819158163) (lf 83572547584016) (lf 100615985488007)) (node (lf 1324080283297005574) (lf 1585320401054597152) (lf 1425571) (lf 1324080283297005574)) (node (lf 4094107701) (lf 64329148555347) (lf 1876163) (lf 4094107701))) (node (node (lf 1122313) (lf 5973352521) (lf 3490135) (lf 1122313)) (node (lf 102814874558603) (lf 1777753) (lf 10939990040) (lf 102814874558603)) (node (lf 12416524425) (lf 1892455) (lf 16241680498) (lf 12416524425)) (node (lf 100617327796375) (lf 2040023) (lf 136353804124246) (lf 100617327796375))) (node (node (lf 1140973575) (lf 1053954476615417994) (lf 3408231) (lf 1140973575)) (node (lf 10671571094) (lf 1558296054712647754) (lf 11678220316) (lf 10671571094)) (node (lf 11879686315) (lf 1630362445917470762) (lf 16644423800) (lf 11879686315)) (node (lf 1116994424494424216) (lf 1711436585663037500) (lf 16108003440) (lf 1116994424494424216))) (node (node (lf 14161240211) (lf 183623408467982) (lf 3359091) (lf 14161240211)) (node (lf 417827) (lf 51133398229021) (lf 1491102) (lf 417827)) (node (lf 3288670225) (lf 139104396091565) (lf 1597626) (lf 3288670225)) (node (lf 103916399599773) (lf 3547567) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 1745097) (lf 3342661) (lf 1335443)) (node (lf 84628054252200188107210772) (lf 5973385299) (lf 11678122000) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 1859683) (lf 1335363) (lf 127005875364007)) (node (lf 12685090997) (lf 16443662547) (lf 16107724912) (lf 12685090997))) (node (node (lf 900812294652559497) (lf 14564335817) (lf 3440987) (lf 900812294652559497)) (node (lf 120407194820747) (lf 48934106505241) (lf 10201096216) (lf 120407194820747)) (node (lf 102816082665643) (lf 1044962122311188646) (lf 1523886) (lf 102816082665643)) (node (lf 828762948696850582) (lf 1892535) (lf 15369715802) (lf 828762948696850582))) (node (node (lf 96216999387271) (lf 7315497035) (lf 3309929) (lf 96216999387271)) (node (lf 18143888220177) (lf 121510733373595) (lf 13087506460) (lf 18143888220177)) (node (lf 15906250925) (lf 129758144512170) (lf 1597622) (lf 15906250925)) (node (lf 102816351084699) (lf 139104597410012) (lf 16913309820) (lf 102816351084699))) (node (node (lf 46731190542357) (lf 6510223377) (lf 3506547) (lf 46731190542357)) (node (lf 1466531) (lf 139103322218715) (lf 14362591318) (lf 1466531)) (node (lf 132503030849705) (lf 9298226494919463764140) (lf 1876154) (lf 132503030849705)) (node (lf 499769) (lf 3522845) (lf 499769) (lf 499769)))) (node (node (node (lf 1543626759) (lf 1876181) (lf 3440975) (lf 1543626759)) (node (lf 972878684850667656) (lf 14832836821) (lf 117657408552976) (lf 972878684850667656)) (node (lf 3825606697) (lf 8929278099347788546210) (lf 14631067738) (lf 3825606697)) (node (lf 16443220149) (lf 68727597867123) (lf 16913031292) (lf 16443220149))) (node (node (lf 11476787339) (lf 1663051) (lf 3318163) (lf 11476787339)) (node (lf 8043492070650799079562) (lf 136904298930389) (lf 123155503644696) (lf 8043492070650799079562)) (node (lf 102816082649227) (lf 66527500754985) (lf 14631157850) (lf 102816082649227)) (node (lf 8120639513) (lf 66528306077785) (lf 133055537627226) (lf 8120639513))) (node (node (lf 3422740499) (lf 14832738507) (lf 3457387) (lf 3422740499)) (node (lf 6509830173) (lf 990912328639266970) (lf 126454307012636) (lf 6509830173)) (node (lf 97318524510351) (lf 68727060930667) (lf 1876150) (lf 97318524510351)) (node (lf 103366643761306) (lf 3162371) (lf 136354877866086) (lf 103366643761306))) (node (node (lf 47830433718291) (lf 123709085556881) (lf 3506553) (lf 47830433718291)) (node (lf 1417385) (lf 139103322218709) (lf 1876126) (lf 1417385)) (node (lf 1378130076700524562) (lf 1657386792527921200) (lf 16241868914) (lf 1378130076700524562)) (node (lf 581699) (lf 3211559) (lf 581699) (lf 581699))))) (node (node (node (node (lf 9518817198302440800262) (lf 1663171) (lf 3375425) (lf 9518817198302440800262)) (node (lf 100615582834823) (lf 1728595) (lf 3416479) (lf 100615582834823)) (node (lf 1876149) (lf 1843297) (lf 16644292728) (lf 1876149)) (node (lf 133603213598867) (lf 132506990543024) (lf 14631329882) (lf 133603213598867))) (node (node (lf 11208417415) (lf 1035945575462789314) (lf 3408215) (lf 11208417415)) (node (lf 102815008792731) (lf 1540279456911376406) (lf 138548129792016) (lf 102815008792731)) (node (lf 15637749927) (lf 1908965) (lf 15704342563) (lf 15637749927)) (node (lf 101717107859607) (lf 9298276040562678857908) (lf 128657222615126) (lf 101717107859607))) (node (node (lf 24740957888523) (lf 7181262859) (lf 3514795) (lf 24740957888523)) (node (lf 990895282651873420) (lf 9150593986187843240088) (lf 138548666662936) (lf 990895282651873420)) (node (lf 8633913990596238000266) (lf 9150666052579048063144) (lf 15704899690) (lf 8633913990596238000266)) (node (lf 136901614297241) (lf 16712114393) (lf 15436914790) (lf 136901614297241))) (node (node (lf 12013723795) (lf 183623811153990) (lf 3457393) (lf 12013723795)) (node (lf 1335331) (lf 68725718605909) (lf 1294371) (lf 1335331)) (node (lf 96768768655502) (lf 139104127639757) (lf 16644489336) (lf 96768768655502)) (node (lf 8389107741) (lf 3449251) (lf 138554572243056) (lf 8389107741)))) (node (node (node (lf 1204363) (lf 1646787) (lf 3195205) (lf 1204363)) (node (lf 118208171532423) (lf 8043744303020015894674) (lf 85771570872336) (lf 118208171532423)) (node (lf 100617059377319) (lf 15101296856) (lf 1491107) (lf 100617059377319)) (node (lf 12416622771) (lf 1666395641519816786) (lf 15435874371) (lf 12416622771))) (node (node (lf 13745036271623) (lf 7047028745) (lf 3539287) (lf 13745036271623)) (node (lf 102815008776339) (lf 66526963769431) (lf 11678187544) (lf 102815008776339)) (node (lf 15637881001) (lf 1612345848116297798) (lf 16644333688) (lf 15637881001)) (node (lf 12282388647) (lf 2039991) (lf 138552827412566) (lf 12282388647))) (node (node (lf 87420906365067) (lf 1053962173196812426) (lf 3424615) (lf 87420906365067)) (node (lf 10671571086) (lf 1558296054712647706) (lf 12215091228) (lf 10671571086)) (node (lf 12684992683) (lf 1630362445917274154) (lf 16912859260) (lf 12684992683)) (node (lf 103916399648939) (lf 1711436585662906428) (lf 16241279077) (lf 103916399648939))) (node (node (lf 1220629) (lf 1712209) (lf 3391859) (lf 1220629)) (node (lf 811043) (lf 68725718605853) (lf 1523870) (lf 811043)) (node (lf 7583703057) (lf 139104127393965) (lf 14362820694) (lf 7583703057)) (node (lf 139100906021037) (lf 3383707) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1597587) (lf 1876169) (lf 3440973) (lf 1597587)) (node (lf 84628054252200188107210760) (lf 14564368595) (lf 12214992912) (lf 84628054252200188107210760)) (node (lf 8486285992611741450374) (lf 63229100089443) (lf 1597603) (lf 8486285992611741450374)) (node (lf 12416622741) (lf 16443662515) (lf 16241942642) (lf 12416622741))) (node (node (lf 2885804043) (lf 15638077641) (lf 3473755) (lf 2885804043)) (node (lf 120409073901723) (lf 66526426882073) (lf 13087473688) (lf 120409073901723)) (node (lf 129204361732267) (lf 1908841) (lf 1425475) (lf 129204361732267)) (node (lf 1515577) (lf 1761463) (lf 126458467762266) (lf 1515577))) (node (node (lf 96217938927759) (lf 6241787981) (lf 3359083) (lf 96217938927759)) (node (lf 2214830105) (lf 120960977617098) (lf 117658213859356) (lf 2214830105)) (node (lf 12684992653) (lf 129758144315562) (lf 14362787926) (lf 12684992653)) (node (lf 846779546229620890) (lf 139104597409980) (lf 128658296356966) (lf 846779546229620890))) (node (node (lf 954862087250813074) (lf 7583965201) (lf 3375481) (lf 954862087250813074)) (node (lf 1859747) (lf 123709890977949) (lf 14631026778) (lf 1859747)) (node (lf 132503030849681) (lf 9298240007367613317292) (lf 15436562534) (lf 132503030849681)) (node (lf 466993) (lf 3178789) (lf 466993) (lf 466993)))) (node (node (node (lf 4765048839) (lf 1026937276964864194) (lf 3457359) (lf 4765048839)) (node (lf 1269787) (lf 16443449557) (lf 119856431841296) (lf 1269787)) (node (lf 7046897705) (lf 827491) (lf 15033720928) (lf 7046897705)) (node (lf 9002857885867424759956) (lf 66528306159701) (lf 119861129461846) (lf 9002857885867424759956))) (node (node (lf 13624270987) (lf 6107537483) (lf 3375457) (lf 13624270987)) (node (lf 8043618171440365453450) (lf 123709622493337) (lf 128653061865496) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 108807751488355205353373736) (lf 15033811040) (lf 129205167055019)) (node (lf 101717107974297) (lf 1693419988130267224) (lf 136354072559706) (lf 101717107974297))) (node (node (lf 5570453523) (lf 15906480331) (lf 3506539) (lf 5570453523)) (node (lf 2214797329) (lf 120410617757850) (lf 128653330300956) (lf 2214797329)) (node (lf 96218744414351) (lf 62129722712109) (lf 15436529766) (lf 96218744414351)) (node (lf 102816283967642) (lf 3195139) (lf 131957099724906) (lf 102816283967642))) (node (node (lf 87421443301523) (lf 132506252353737) (lf 3187075) (lf 87421443301523)) (node (lf 1482921) (lf 123709890928797) (lf 15436333158) (lf 1482921)) (node (lf 102816619602099) (lf 1657386792527724592) (lf 16644522104) (lf 102816619602099)) (node (lf 614467) (lf 3309863) (lf 614467) (lf 614467))))) (node (node (node (node (lf 1204359) (lf 1728707) (lf 3522881) (lf 1204359)) (node (lf 100615985488019) (lf 63227757764691) (lf 3441021) (lf 100615985488019)) (node (lf 1026919682631073954) (lf 1585320401323098144) (lf 16912728188) (lf 1026919682631073954)) (node (lf 1482805) (lf 132506722107568) (lf 15033983072) (lf 1482805))) (node (node (lf 13355901063) (lf 963880284776317062) (lf 3424599) (lf 13355901063)) (node (lf 102814874558611) (lf 1540278906820018198) (lf 85772107743256) (lf 102814874558611)) (node (lf 12416589993) (lf 1941733) (lf 15704809578) (lf 12416589993)) (node (lf 12416639143) (lf 2040051) (lf 131955757547606) (lf 12416639143))) (node (node (lf 918828891648401546) (lf 129207314768011) (lf 3539297) (lf 918828891648401546)) (node (lf 87421577519247) (lf 9150562459341049888920) (lf 10604478492) (lf 87421577519247)) (node (lf 7315234859) (lf 9150634525732254580904) (lf 16107552880) (lf 7315234859)) (node (lf 1116994424628740248) (lf 2072701) (lf 15704342629) (lf 1116994424628740248))) (node (node (lf 14161207443) (lf 183623811153934) (lf 3482023) (lf 14161207443)) (node (lf 319523) (lf 51133398294557) (lf 1335454) (lf 319523)) (node (lf 96218677297294) (lf 139104127639725) (lf 16912924796) (lf 96218677297294)) (node (lf 103916399665309) (lf 3482023) (lf 136355683172466) (lf 103916399665309)))) (node (node (node (lf 1335435) (lf 1745091) (lf 3260741) (lf 1335435)) (node (lf 118209782210711) (lf 8929188018558074372242) (lf 10604380176) (lf 118209782210711)) (node (lf 96218610196615) (lf 15101296848) (lf 1523875) (lf 96218610196615)) (node (lf 12685058227) (lf 1666395641519816754) (lf 15436636262) (lf 12685058227))) (node (node (lf 40133852274697) (lf 14027399367) (lf 3359067) (lf 40133852274697)) (node (lf 120407194820755) (lf 53332287348761) (lf 12215058456) (lf 120407194820755)) (node (lf 8560118009301034123400) (lf 1612345848116297766) (lf 16912769148) (lf 8560118009301034123400)) (node (lf 12282388631) (lf 1990887) (lf 123159932829786) (lf 12282388631))) (node (node (lf 96216999387275) (lf 5436448843) (lf 3457383) (lf 96216999387275)) (node (lf 10671538318) (lf 1558296054712582170) (lf 12483526684) (lf 10671538318)) (node (lf 15906218155) (lf 1630361895557480490) (lf 1523894) (lf 15906218155)) (node (lf 103916399648923) (lf 1711436585126035516) (lf 16242221170) (lf 103916399648923))) (node (node (lf 15944596496403) (lf 5436448785) (lf 3424627) (lf 15944596496403)) (node (lf 1368227) (lf 68725987057693) (lf 1294403) (lf 1368227)) (node (lf 132503030849709) (lf 9298240007368016167084) (lf 14631256154) (lf 132503030849709)) (node (lf 139100906021021) (lf 3375385) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 873787397950750854) (lf 1745101) (lf 3359055) (lf 873787397950750854)) (node (lf 972861642219094152) (lf 14832804051) (lf 12483428368) (lf 972861642219094152)) (node (lf 3825541159) (lf 8634112179769926238370) (lf 14362632278) (lf 3825541159)) (node (lf 16443187381) (lf 1099011914909499570) (lf 16643981379) (lf 16443187381))) (node (node (lf 9597722763) (lf 15638143177) (lf 3490139) (lf 9597722763)) (node (lf 120409073868947) (lf 66526963769369) (lf 117657945423896) (lf 120409073868947)) (node (lf 102815948431499) (lf 66528037642343) (lf 1597614) (lf 102815948431499)) (node (lf 8120639541) (lf 1117025763931635894) (lf 128657491050586) (lf 8120639541))) (node (node (lf 96217938911371) (lf 7315529805) (lf 3391851) (lf 96217938911371)) (node (lf 2214830097) (lf 120960977617050) (lf 119857237147676) (lf 2214830097)) (node (lf 15906349229) (lf 129207784521898) (lf 14631223386) (lf 15906349229)) (node (lf 103366643826858) (lf 139104597278908) (lf 131956831289446) (lf 103366643826858))) (node (node (lf 954862087519248530) (lf 62128917192721) (lf 3424633) (lf 954862087519248530)) (node (lf 10773348927599370633250) (lf 139103053766869) (lf 15033679968) (lf 10773348927599370633250)) (node (lf 1080961228892078224) (lf 1974385) (lf 15704997994) (lf 1080961228892078224)) (node (lf 1441184869865881632) (lf 3195173) (lf 1441184869865881632) (lf 1441184869865881632)))) (node (node (node (lf 9597689991) (lf 56630687899719) (lf 3490127) (lf 9597689991)) (node (lf 50029725442067) (lf 16443482325) (lf 128652524994576) (lf 50029725442067)) (node (lf 7046766601) (lf 860261) (lf 1335397) (lf 7046766601)) (node (lf 101717107957927) (lf 66528306159669) (lf 123159664394326) (lf 101717107957927))) (node (node (lf 11476885643) (lf 7181279307) (lf 3408225) (lf 11476885643)) (node (lf 85837127663781805736280084) (lf 136904298930377) (lf 131951596797976) (lf 85837127663781805736280084)) (node (lf 129205167022219) (lf 136905372803303) (lf 1425509) (lf 129205167022219)) (node (lf 136901614297269) (lf 1693419988130267192) (lf 138553095848026) (lf 136901614297269))) (node (node (lf 10134659219) (lf 15906513101) (lf 3285391) (lf 10134659219)) (node (lf 53328528744465) (lf 1810525) (lf 131951865233436) (lf 53328528744465)) (node (lf 792729753094504590) (lf 68726792478765) (lf 15704965226) (lf 792729753094504590)) (node (lf 1548349) (lf 3260675) (lf 136355146301546) (lf 1548349))) (node (node (lf 100615582834835) (lf 123709085524113) (lf 3219847) (lf 100615582834835)) (node (lf 1876137) (lf 139103322218701) (lf 15704768618) (lf 1876137)) (node (lf 133603213615283) (lf 1657386792259289136) (lf 16912957564) (lf 133603213615283)) (node (lf 680003) (lf 3162419) (lf 680003) (lf 680003))))))
set_option maxRecDepth 65536 in
private def p1872407 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae0fd82010659 0x101a224c4890891 0x11e423b43eb87d6 0x17b623c8440880f) (w 0x17c618585ef88ee 0x113a2f9c3370779 0x17d6198844f87ce 0x11ea2fbc48908c1)) (q (w 0x4f40b343e987d2 0xffe23e83fe88f7 0x17e60a6814f07a9 0x10fa2fdc3630701) (w 0x7622fec483090a 0x145c00b45ff83de 0x15c00b46018b06 0x180e29885530a1a))) (q (q (w 0xc4220ec4670839 0x111420f460584fa 0x181e244842e883f 0x146c00b4609887a) (w 0x181c240451b8b0a 0x14bc2cd80168c17 0x14742c380168c1b 0x15ac28780168a3b)) (q (w 0x104a2c3c0a30a1f 0xf8e1fc820b07c6 0xfe617f82fb0439 0xb52209c521002d) (w 0xf02290c205040e 0xca41e943e987d2 0x11e4213460f864e 0x184e24484228c23)))) (q (q (q (w 0x143400b461588ea 0xfa421546178aa6 0x1866308841a87d3 0x10f217cc2f90439) (w 0x1214241461b8c26 0x168c28b81068907 0x174c29781068a2f 0x108e21182a48a5f)) (q (w 0x32a2d1c0570199 0x5c2e9c0ad00fa 0x14362a785530a1a 0x146a30ec0b501a1) (w 0x187e05a80b1015a 0x342310c13d02c1 0x1896058862380ae 0x189e05880ad0c2d))) (q (q (w 0x10f4314c489082d 0x10c2316c2690c57 0x18be2128431890a 0x44c0b34631859a) (w 0x132c0f2854c8c67 0x142c29b80168c6b 0x140c18a84fe8a17 0x18e609d81628c6f)) (q (w 0xd1a08ac0ef0229 0x18ee1c28383046a 0x119231ec17d03ad 0xab42a543e787ce) (w 0x122422a44658a72 0x72407e81c688ab 0x72623c846e838f 0xdca235c48908d5))))) (q (q (q (q (w 0x4b41c3838304be 0x11ac230446f81fe 0x190623a83c28c7f 0x11dc1e683e5090d) (w 0x11de193837287cb 0x121e0c6819303b1 0xf021edc47d07b5 0xe6c282439d873a)) (q (w 0x190e242846c88fb 0xe3c322c46b08e9 0x11b4242844a8c8f 0x11f623e850688db) (w 0x512231c48308c5 0x5160b381650296 0x51407780f102cd 0x192603c80d0828b))) (q (q (w 0x192e07a83230631 0x193601f804106ad 0x193e01d803d06ad 0x105a328c36306a5) (w 0xd8c1e944178bee 0xec41d983188bef 0xbde17b82f88633 0xe8a17cc0670195)) (q (w 0x2dc16b4653853a 0x195e233845a8cab 0x19660a6815102c5 0x59a090c12102c5) (w 0x115a32dc145007e 0x8e40974457890a 0x197604480ca890b 0xb7232fc29f07b1)))) (q (q (q (w 0x32a330c205040e 0x2bc2874663813a 0x199e1ad837c8ccb 0xd1a226c4790899) (w 0x11e61c083850252 0xf02322c6450781 0xcd40974669856a 0x12d425580168cd7)) (q (w 0xfb424083ce8957 0x141ed840a879f 0xbc01683db8416 0x24c04a807300de) (w 0x66c1d2402d81a6 0x9f410e402f87a2 0x13602680cc81a7 0xc3213ec3e301ed))) (q (q (w 0xf4a1d2c30f0466 0x66c0f843e3853a 0xc8c18b43d187a2 0x89e1188226862f) (w 0x11a2118c2770615 0xbcc1eb43ed888a 0xb7412d82d68817 0x8f412183da88d3)) (q (w 0xb54020824a896b 0x98c1b942d585ae 0x19b605a81d886e7 0xf3e16583cf085d) (w 0xc2a217c35b0691 0x872337c2a50c36 0x34a338c2c1057a 0x54c1b940d384f2)))))) (q (q (q (q (q (w 0x10d213cc3870702 0xd3c165845b08ce 0xadc2f883c286e7 0x4840b3445b866e) (w 0xb3430483068243 0xe34222847288cf 0xfb422145f1886e 0xc2c315826487db)) (q (w 0x19ce1b1854c8887 0x109e21385ed060d 0x42c1f0843b07f9 0xcc419680050232) (w 0x15340f784ca87c3 0x108a1fec2e105c6 0x111421544238912 0x12261d885308857))) (q (q (w 0xc222f6c26d061d 0x88415046758c12 0x19e619b832c8cef 0x19ee1bc84630791) (w 0xcf2208c4110415 0xcf619683310232 0xc26133862b0611 0x10da315c62d0615)) (q (w 0x2e416e4437888a 0xd440218248888b 0x2d4299462d86a6 0xa6c188467d89d2) (w 0x194065467f861e 0x1a0e11082648d03 0x192a30ac6150541 0x3d418b464b8412)))) (q (q (q (w 0xa36103828c862f 0xc6a1d1c3290745 0x80c112431b81ea 0x5060788140844b) (w 0x9220a1c0f10285 0x81c1474249840a 0xe8619483a0851f 0x92a1b8c32706e1)) (q (w 0x814126424b840a 0xd161928344849b 0xdba1bac32706e9 0xc941a3436f864e) (w 0x194e1948652868f 0x89a18cc0f50631 0xa7c01742038406 0x3ae075817a805f))) (q (q (w 0x12d2085c0e70215 0xf74002417b83fa 0x161ef800483fb 0x3da113c3f501ed) (w 0x103410540f787ee 0x82e207820a87bb 0xfc212cc41504b1 0x10241f943df8812)) (q (w 0xfce23f840087e3 0x3da0fec47f03f9 0x11fc1ee40f788fe 0x1622f800487bb) (w 0x1042105c45f0415 0x3bc00b43f58876 0x3d607a801681df 0x5a072c0e5002d))))) (q (q (q (q (w 0x3cc00b40f181e2 0x3e607c801681e7 0x5a1fbc513002d 0x139c00b44018a3e) (w 0x103629180168813 0x5a207c52b002d 0x132400b44118a52 0x10ee2968016882b)) (q (w 0x5a22fc527002d 0x2408340178922 0x3e00781068013 0x41a009c013020d) (w 0x162c20941078a2a 0xc6e191831a8827 0xba18cc2090631 0x82407a402f8652))) (q (q (w 0x39628880e481eb 0x10020fcc1f907ed 0x162c08342098b12 0xca62788408820f) (w 0x103a1fbc58f0819 0x164c20844018b2a 0x103626984148813 0x117a207c5990875)) (q (w 0x126400b44118b22 0x105630a85f2802f 0x106221dc2410d05 0x9b421d445f8862) (w 0x3c00480f288ff 0x8ae115827c8923 0x9f619c833b04f9 0xb4219cc61904d5)))) (q (q (q (w 0x54c23b433b8c5e 0x3d224cc381070e 0xa3225ac08b010e 0x66403a428d80ce) (w 0x32c06080c500be 0xdf423183ca80eb 0x66622f82d0818b 0x3c00980090a15)) (q (w 0x1326120854488c7 0x18b213cc33f04f1 0x19ec1ad854506b2 0xbc416f8547066e) (w 0xbec2a685490736 0x150c29b8541043a 0xcfe13684890c96 0x12e025822304d1))) (q (q (w 0xf6a111c45f0595 0x90c11e809f0562 0x88416582cd0542 0x14c41da85390512) (w 0x18a430986070096 0x124c31a83cd0902 0x14fc136833f0502 0xb7c14885090a6a)) (q (w 0xbc429d82fd0996 0x12242a4854b0736 0x150410e82fb0a9a 0x872025c5430a6e) (w 0xa0629b85410cfe 0xa02148c60b0599 0xecc298404b8096 0xeb4298404b8096))))))) (q (q (q (q (q (q (w 0x9041e7404b8096 0x10dc228428186b6 0x904110832d0596 0x22c043850a8563) (w 0xbc6025830c859b 0xf9c1e9835906f1 0xa841cd84290a9a 0xbee19b8221082a)) (q (w 0x150a011c02301dd 0x151c29883b305f6 0x12c33f826d0512 0x14e414e82ab0a96) (w 0x150410e82f10572 0xbee24485490a6e 0x79419fc3e50781 0x18b21edc39b05da))) (q (q (w 0xf042a2839b0ce6 0x184c20e847508fe 0x150c11082a10852 0x14c418783b30632) (w 0xaac164804b0376 0x14e414482bd095a 0x14dc2a0821d0572 0x152c17884890a92)) (q (w 0x195c21442b985f6 0xc54150834905f7 0xf9614482410442 0xb5a1f3c051019d) (w 0x87418682950cfa 0x14ec02585370a82 0x22c067404b8572 0x12c15d82f08573)))) (q (q (q (w 0x12e29b8541043a 0xf6215dc2210659 0x66c1d142f18336 0x11fe0e48432882b) (w 0xf62244c5f10595 0x118a20ac3d3082a 0x12406444638a82 0xa6c1f140c9813a)) (q (w 0xe1411a838287c7 0x954128826489a7 0x139e2fe830684a3 0xe8a288c0b50195) (w 0x8dc2fd41918322 0x2ac0ed45138466 0xd0424c4515827e 0xda420a43418422))) (q (q (w 0x126612582d886d3 0xb54147800d00d6 0x147e0f6846285ab 0x148e1b381ed07b1) (w 0x12e10982170095 0xd02109c2890ced 0x55c1eb42338466 0x149e1ac83d48683)) (q (w 0x147a294c36b07a9 0xd9420a451f8326 0x184c1504365843a 0x14ae1cd83cc882b) (w 0x3aa296c5ef060d 0x85c1b445418806 0x162610b837086d3 0x9dc11883ed06fd))))) (q (q (q (q (w 0x9de14482a28463 0x32a1f6c2890541 0x18bc153458f810e 0xfe41b245998596) (w 0xc3c15f83f886cb 0xfe418645ef8622 0x17ce20f845c8be3 0xcfa2fdc083019d)) (q (w 0xec42a4460b8736 0x18b606684ea8c2b 0x772339c13b03b5 0x4fc0ee467b827a) (w 0x12540ba85608cff 0x3c30b468384e2 0x119a342c55b0026 0x24342468785c6))) (q (q (w 0x133405482da8d0b 0x2a617082ef0aae 0xd5a16dc17502c5 0xa2431842ef8c96) (w 0x294066463187da 0xb7409e824a8d13 0x19403381dd08d2 0x2d402b80590c06)) (q (w 0x153c05a8511019a 0xa32345c4eb0a62 0xe641f4428d852a 0xedc1108397054a) (w 0xd3a14ac55d062e 0x1a3632b83e98482 0xe5c1db468f8852 0x184c32043b7862e)))) (q (q (q (w 0xccc15183350c83 0xebc2b1831b0512 0xbec1a742a38aa6 0x158c2ae83150426) (w 0x90415583a70752 0x6ec151829485f7 0x4f42af82fb0aca 0x12bc0b3813103a6)) (q (w 0x185c0408025004e 0x154c31680b100c6 0x13ac298854f0556 0xa3403c85550aae) (w 0xe9416340278d16 0xedc14e802f058a 0xbec2b281bb0546 0x4c40ae813d0abe))) (q (q (w 0x19425781d903ba 0x180c06382030a1a 0xa34013805700b2 0x153c155855300f2) (w 0x1a2c2ab84eb0a62 0x9cc22140278aaa 0xc1c30482ca805f 0x88419c82128407)) (q (w 0xa5605680ca851b 0x153c14ec0590c06 0xa8e01384eb0a62 0xb16144833b0425) (w 0x9c27582a3019d 0xd4c12e8248804f 0xaa406742a386ae 0x14c427582a9053a)))))) (q (q (q (q (q (w 0x1a12013c0270a9e 0x6140ec429d8ab6 0x76c03481d6830b 0x30c0aa804680d3) (w 0x9e416340478182 0x1252061c29b0466 0x30c02a856104ea 0x9b42ae8311061e)) (q (w 0x9ac13385550442 0x180c120808900fa 0x14c42ad80490042 0xa641d140898abe) (w 0x4ac01940c38726 0x4ae17b82d68067 0x556198846d0719 0x196032802101e5))) (q (q (w 0x8ce07d816f0c75 0x9e60a8818f03e1 0xa6607880ef02cd 0x15e214dc15706e9) (w 0x19c06842a9870a 0x21c30042f7815e 0xa5c16c42fb8116 0xcfa18dc445051e)) (q (w 0xf6219cc39b056e 0x1bc05f433b86da 0x9741ab409f813e 0x88413440bf86a6) (w 0xdfe13a837e84bb 0x76a1c2c0a50195 0xa6e05f83530536 0xe4e1718675059d)))) (q (q (q (w 0x14c21d3c3ad0af9 0x2420043b78c2a 0x582222c5cf001e 0x41c007800901e2) (w 0x11b6007800901de 0x15cc00780090a1d 0x11b6083846c8aa7 0x204304c059019d)) (q (w 0xb3c22f82668c2b 0x9b413a82a888bf 0x185e15684668553 0x58c0b080390045) (w 0x119e14484668047 0x76a316c2410aed 0x1a401146758162 0x11b6009846c8d0b))) (q (q (w 0x4cc342c68503b5 0x13c627884fb08da 0x13ec004800f0651 0x199c20b82668d17) (w 0x1a2a333c2750482 0xe8a345c4fb0026 0xf6414fc3d5053e 0x1a460d181d687b3)) (q (w 0x1a2c276814b02a2 0x1a4c0d381608d27 0x1a4e276868b0266 0x13a2323c647077d) (w 0x13ac0e081bd0d26 0xe1c12f84768d27 0x9cc1c9425f8706 0x20c06546958482))))) (q (q (q (q (w 0x88414481548d2f 0x14b629683c082ab 0xc2613982410611 0xa8a34cc0cb0d25) (w 0x64c0eb469b8632 0x49c09181608d3b 0xd9c14f85228d3f 0xa2430b429f83da)) (q (w 0x17d62fa84348a47 0x92a30bc0490611 0xe8a350c2dd08d2 0xd041e9465f8cbe) (w 0x59c09a81448683 0x199e0b68666828b 0x34220ac2210829 0x19640ed46a380b2))) (q (q (w 0xecc1fb46598266 0x1194110862a8d4b 0xecc2a183b50a72 0x180c06646a78092) (w 0x1a64041808100fa 0x63434e407d8d26 0x153c30a8626831b 0x1a6603e86930a62)) (q (w 0x15ba1d0c65f0741 0x15dc24b84cf0d2a 0x27405880b30cbf 0x2b4057865e8d3b) (w 0x1a5430f465f813a 0x5c208840d0a1e 0x197e04e869d0cbe 0x1a7634985fb0d31)))) (q (q (q (w 0x9aa354c1030d35 0x15d411082890332 0xec41d9856d0af6 0x1aa42bb8241076a) (w 0x27405680af0ade 0x1a7434c80570092 0x10220ccc69300fa 0xdac120845f04ea)) (q (w 0xf5c1ea841105be 0xf6c2cd81ed053e 0x103404b85950556 0xc41d880770746) (w 0x834107861f014a 0x5c07c840f0a1e 0x16402b80550332 0x2740da869d0092))) (q (q (w 0x7040e281bd00fa 0xc634986990106 0x153428f836d07a9 0x25c155867107b6) (w 0x6d402580770746 0x132c2a585370206 0x9cc35340f98a92 0xec406b80f90a7a)) (q (w 0x6f400f80510926 0x1a640e280830382 0x2c4285867d0a76 0x14cc05284cb015a) (w 0x33c018807d0d26 0xc634986990106 0x66605685730025 0x83623180830c11)))))))) (q (q (q (q (q (q (q (w 0x904202860705a1 0xa8c06b841103ee 0x77c02a8169002e 0x75c0b3846d0512) (w 0x187c20683b10802 0x104c07980f501de 0x2941da8517041a 0x6642a980b1016a)) (q (w 0x6d4018810708c6 0x7040de807d013a 0x3c2018c6930d32 0xfc0838199041a) (w 0x1a5407c853c8333 0x14424983b101ae 0x132c2a2869d003e 0x29409c81330a76))) (q (q (w 0x664041809d016a 0x6f40e281c10062 0x1c349807d0d32 0x44402c865a800f) (w 0x6640038533026a 0x1f434c81bd0382 0x512003c0310d26 0x7040cc8533034e)) (q (w 0xc401f8699037a 0x15fa028c07d0d26 0xaa42fc845f05da 0x125c12083b10742) (w 0x15bc028804900aa 0x2840578577099e 0x274299850f026a 0x53c0a5814d007e)))) (q (q (q (w 0x6f40e281c10332 0xc4349807d0d32 0x4cc2854051800e 0x6640038051015a) (w 0x1a640e081bd0d26 0x1e03e8031007e 0x18aa018c0d3070d 0x2b432e405184e6)) (q (w 0x15402b801680fb 0xeac0e340af80b2 0x199c2b040f9800e 0x5161da8626826b) (w 0x180a07cc3b501f1 0x234313414b80b2 0x1f40a580cf019a 0x66605a81da811b))) (q (q (w 0x12820dec22304d5 0x76a0e0c4a50736 0x71605880cd0076 0x196066806503b1) (w 0x19ba106c2210845 0x109c13b42238442 0x1960e28064853f 0xe4a0e2c26306e1)) (q (w 0xaa612086950d06 0x13ac2988615095d 0xe4e02b850c86db 0x14c41c986270199) (w 0xdb6275836d095e 0x7721c9c0b10199 0x36418443ab81e6 0xc2605680cc81b3))))) (q (q (q (q (w 0x332209c22100a1 0x294211c5310296 0xa8e09e82a2884f 0x158c22fc2b504ed) (w 0x15741d483af0aca 0x9b420e86110876 0xb3c18884350866 0x9c15482410ab2)) (q (w 0x157c03c80d502ca 0x155c067802508f6 0x2740468555016a 0x236298862706da) (w 0xb8c2ac80270619 0x2d42ab808d05be 0x109c298814b099a 0xb7c05440278846))) (q (q (w 0x2a61848026811b 0x11c2ac8261061d 0x3416f808d0182 0x8e40e3812e811b) (w 0x87418882bf046e 0x24418782fd0602 0x4d42ab414b81fe 0x34e07f82fd01a6)) (q (w 0x34c0608261008d 0x155a023c4950296 0x11c2ac80df0c2e 0x17c350824d011a) (w 0xa742af80cb00ce 0x79c09e815b02ba 0xdb40ec81dd03d6 0x9c056800d002a)))) (q (q (q (w 0x2a402a84950092 0x17fc2b340478a62 0x11e01380ad008e 0xf4c1f183c5058d) (w 0x115c1a6835900bf 0xe9413682670832 0x9042ac830f061a 0x23616f84cd05c6)) (q (w 0x30600682f90d41 0x17e18683a500bd 0xccc2ae83150ac5 0xfe41cb822f046a) (w 0xd64189805f07a2 0x106422b834d069e 0x155c120826d04ce 0xfe411b848480bf))) (q (q (w 0x17bc1878311038e 0x1564065806700be 0x3042ab808d01b2 0x57414e855f01fe) (w 0x7a4098813d02b6 0x2440ec81dd03da 0x1f4056801506da 0x15424a8049004e)) (q (w 0x11c26685310152 0xe2c1cb856280bf 0xb2c1a783cd0626 0x1f621884570906) (w 0x156403e84190111 0x19c12082ed01b2 0x7c406585570336 0x4f4099855f0182)))))) (q (q (q (q (q (w 0x7640ee81df0262 0x12540248027015a 0x133429880a900aa 0x1a0402f8567008e) (w 0xc5a013c027015a 0x1a41cb813d075e 0x11e00a818500d6 0x17e1ea81c507ad)) (q (w 0x9c275406b832e 0x43c029815e804f 0xd5427f407d82e2 0x9ec13f821c8113) (w 0x840128164811b 0x5cc0b7868a804b 0x3ec08084f08123 0xc62054c15702a6))) (q (q (w 0x95411540c189f6 0xde40a4811b0316 0x34e1bd83cb0792 0x3661b182f10bed) (w 0x50a06fc3ad09d5 0x76401f80bb008e 0x13f2023c17f03ae 0xd2c1d983b10c6e)) (q (w 0x384183843d08aa 0x43e27f82df056a 0x140c1d983e509f9 0x102c18184f5008e) (w 0x75c098810f09ee 0xd8c27f84eb02fa 0x7a41eb83d506b2 0x141427982b509da)))) (q (q (q (w 0x13aa023c4a901be 0x89a023c047076a 0xa242cc410f87fe 0x4d6232853c8237) (w 0x12c204cc0070131 0x14e20a4c57d056a 0xeb41da854b056a 0x103a0a5c531095a)) (q (w 0xa20bfc4ab056a 0xa602c808b0222 0x61615682b50975 0x61426182af0b85) (w 0x167c15b84b6830b 0x66e1ad80c48317 0x6160c2818b0b55 0x59a0c5c3b50c01))) (q (q (w 0x1a2a0e2c043007a 0x4940b241c7821a 0x5740ee41258252 0x21c0c0812981a2) (w 0x87602b863883d7 0x90418a85f505a1 0x89c1518590844f 0x16541fb82890442)) (q (w 0x180431383b10226 0x2b40a280ef01ea 0x27405a80b10c3e 0xe640ce40ef8212) (w 0x516191831881eb 0x1242047c08f05f5 0x2041f3422b8026 0x8be18f827c8103))))) (q (q (q (q (w 0x92211ac52105a9 0x8de1a883530086 0x8ca115c1070455 0xe540c842338206) (w 0x8e614486868323 0x11da126c0490c91 0x90414642118422 0x986170852284ab)) (q (w 0x45607e83b30229 0x9ee089810d0c75 0x163a108c211068d 0x104c251427d8142) (w 0xcdc32082a484ff 0x9c411142a98442 0xabe16f85ec8447 0x152a15bc3fb0215))) (q (q (w 0x22c14c42bf875a 0x33a14cc0cf010e 0xecc27e42cf80aa 0xdd2178c22105ab) (w 0x103a05fc353017e 0x1744004800f0026 0x16a41cd85ac85f3 0x1004130860c85f7)) (q (w 0xbf6144838c84c3 0xc061b583a10a51 0x9a2181c3b50a71 0x4f41a94309882e) (w 0xc4e0be822a8623 0xdea18bc2750941 0xc5419b838f0c7e 0xc7e23e85028633)))) (q (q (q (w 0x67409d80610175 0x2ea0cec1d703b2 0x10603481db0082 0x13cc27e86370575) (w 0xaee15a82a88177 0xc7e1d883ad063d 0x7560f3817d03a9 0x6cc0b281710625)) (q (w 0x14e042811100a6 0xca20f3c18303ad 0x3041a943338222 0x2a6276813d0152) (w 0xca2060c09109d1 0x8403183478072 0xf5c1d683a2869b 0x3f41b8821704c6))) (q (q (w 0xbba131c3b101f6 0x124133823b0766 0x18a4131813d08f6 0x5a413a837d08c2) (w 0x13b4275810d0762 0xd6427481730a02 0x4f40a280be84c7 0x3ec276826306de)) (q (w 0x2fe274817309d6 0xefc1c6829301a5 0x7242308481077a 0xd2c22c8455080e) (w 0x13942778637066e 0x140c27f835b09f2 0x141c1d6831f0a0a 0xcdc023850081a7))))))) (q (q (q (q (q (q (w 0x6d41e083c308fa 0x11e0cb8505000e 0x100c196821f0415 0x17414380eb045e) (w 0x11f41af838d071e 0xd6412983d50a0e 0x1154235834f0696 0x64c02384750892)) (q (w 0x13bc3458187032e 0x4cc09884f909ca 0x13f431b850309fe 0x13a4276813d0766) (w 0xeb428282b50762 0xed427980070952 0xcdc05d404789d6 0xd2c1ac83830a02))) (q (q (w 0x18dc27f844908aa 0x17627e84ed0c42 0x9a41da82f109e5 0xe1c13681650092) (w 0xd641a5845d083e 0xf0c19b85010706 0x13fc31b805d08ea 0x4b409384e90c42)) (q (w 0x13f40d381b509da 0x13cc15a83b10766 0x141400384a9076a 0x1aa023c131008e) (w 0x1a7c274405d8202 0xeb4023818d0396 0x11e00384ed09d6 0xe8a035c1ed0d15)))) (q (q (q (w 0x3ee02f83d90b12 0xca2020c2d30081 0x582005c00b0022 0x2ac0ea41878122) (w 0xbb4148852a831b 0x141c0f4806a834f 0x4342818289034e 0x131c27a83b109e6)) (q (w 0x29c05b83b50366 0x7740ef809d00c6 0x37c282804700d2 0x1a627684eb0302) (w 0x13a2035c289034d 0xccc274406980d2 0x13ac27680ab034f 0x13d405c81a68157))) (q (q (w 0x37c282850700d6 0xec4281809d03be 0x131c27583b509e6 0x1a427681dd0156) (w 0x7a40f681c68157 0x13ac27680ab09d2 0x69e01083468157 0x6cc0d3816709d1)) (q (w 0x1a427580470156 0x123a055c4ed03ba 0x5a40b6815f009e 0x88413a8308838f) (w 0x5c419b848f06fe 0x13f4279804902d2 0xecc1da816702c2 0xc4c08681870a02))))) (q (q (q (q (w 0x37c28284fb03da 0x13b405584eb02fa 0xd641ad80888397 0x13c2478275018a) (w 0x13fa044c1c7007a 0xa6c0b682750336 0xca403e8145091e 0x141c0e781df0112)) (q (w 0x60c28181cb08fa 0x5f40c3850101be 0x1a427684eb0156 0xc4c0a8816080fb) (w 0x13ac05584fb00fa 0xd6c18c407d89da 0x11ec27e816909fe 0x140403e863302be))) (q (q (w 0x5f40bc8505030e 0x140c0e5847d0a0e 0x13b427580ab0306 0x8cc280407d81be) (w 0x11c4227832f066e 0x2a40ab8637071e 0x434089831309fa 0x72c23e807d0212)) (q (w 0x5e406f850509f6 0x13ac05581830a06 0xecc275407d89da 0x1f603e84e88113) (w 0x2c27680910d09 0x24603484e900fa 0x1f4275863d09d9 0xcdc28080918122)))) (q (q (q (w 0x75a055c0df0a0a 0xf62062c4ed00fa 0x123a089c0fb02a6 0xd4c0118171017e) (w 0x13ac27d80a90626 0x13b40ed80690016 0xada054c4e900fa 0x19e41ae801d01ee)) (q (w 0x6e42278319065e 0x191c23881f5036e 0x2a427f8637071e 0x24428080c502f2) (w 0x1394195864b0156 0x140c06f850509f2 0x13b4275807d03ce 0xac200ec4eb05aa))) (q (q (w 0x44c01140918512 0x13a4044864b0152 0x76c034800b06ee 0x7423e81d702fa) (w 0x1f406f81e70a06 0x13a200ec4ed09d6 0x7428080c10046 0x1f40eb81db02fa)) (q (w 0x13ac27680690016 0x8ec16e84f48017 0x140407d80d2803b 0x13b409e81330262) (w 0xecc27e83ad0016 0x7c097402389d6 0xca401180c102ca 0x5f40c08313035a)))))) (q (q (q (q (q (w 0x4cc275804709f6 0x1a6276800b0276 0x59403ec34d0365 0x11c34580c1021a) (w 0x13b4005813309d6 0x11c0ae807c8113 0x3d203ec00b09d6 0x11d404983c100da)) (q (w 0xad406e820d07de 0x5d4254848f0376 0x6cc0b28079010a 0x13a427580470222) (w 0x4241cc815480db 0x2dc0d984f5033a 0x1b41948063014e 0x4ec27580470112))) (q (q (w 0x13b40ec807d0016 0xbf427a408989d2 0xca422580b70c86 0x13ac0848111065e) (w 0x2a6276800b0276 0xad41e0820d08e9 0xca402984a90376 0x59403c806302ee)) (q (w 0x17c1cc80a90366 0x8c069833701fa 0x76403e80890a02 0x4c402384fb00d2) (w 0x1414281813b0266 0x18dc1da84f3075a 0x4f427583b309fa 0x14e00584ed09d2)))) (q (q (q (w 0x6cc0ce83990151 0xca403180a7016e 0x4941a2868b00da 0x13ac02381d900fa) (w 0x2c274813b0266 0xcd428284fd09da 0x9b41ac847880bf 0x107c22b82690696)) (q (w 0x2ec11084510896 0x8c09283430092 0xcd402f817d0626 0x13f4279863700a6) (w 0x13ec1d983ad076a 0x13fc099813109d6 0x2c27684e9027a 0x7bc26340238a06))) (q (q (w 0x7dc1e080d508fa 0xad4106840508ea 0x14140b484a90376 0x1e4012808509fa) (w 0x6cc27983b3075a 0x13ac0238111076a 0x7340ef850309d2 0x96276800b0046)) (q (w 0x3540fb820d0809 0x77c27681ef098e 0x141415a81bb02d2 0x13d2029c4eb075a) (w 0x11d432a861308be 0xc7c19f83c105be 0xad4029805f8a0e 0x1fc0b284a90376))))) (q (q (q (q (w 0x140c03c81b100ce 0x94194802303be 0x2c27684e90276 0x14e27583ad0a0a) (w 0x140413d821104bd 0x56434581e901a6 0x4cc09884fb021a 0xcac00584ed027a)) (q (w 0x13b2034c4eb075a 0xeb428282b500be 0x741a7405f89d6 0x4c4309845508be) (w 0xac335401d8016 0xfbc23a80950786 0x131c34580d5003a 0xad402f81ef03d2))) (q (q (w 0x14c254815b0376 0x6cc03c806700fe 0x11c1d6850500d2 0x140c27f813309d6) (w 0x8c0e881cd03be 0x18dc09d80250652 0x2c27684e9027a 0x13ac1da84f305aa)) (q (w 0x14aa005c4eb0762 0x76200ec3070bfa 0x22c255402383d2 0x240784025810e) (w 0xc54048402b8026 0x15bc12a856c808f 0x14e2bb857b0aea 0x103428e82e30a35)))) (q (q (q (w 0x4c004851c80bf 0xfda034c5c1001e 0x171400780130012 0x1f6009844480db) (w 0x99c11082410ba9 0x15416d408584d2 0x29403280ca8113 0x24608780ea80cb)) (q (w 0x116a053c0a30099 0xb841e640a984e2 0x65c0c983d48157 0x2fe18a83908177) (w 0x7640ee814d03e1 0x41c007802a8183 0x1f62e7807c8057 0x14ec2a482130a85))) (q (q (w 0x36c071848c818b 0x37e110867881a7 0x102203fc07f0651 0x3d600780090026) (w 0x3ee1cc81df07a9 0x146a083c0e10951 0x426009800f0012 0x42207ac5cb01e9)) (q (w 0xeb41ec41098b66 0x23c14f851a821f 0x49604380790802 0x92063c0c7034d) (w 0x64c02e40258106 0x4be080830080bb 0x76a0aac0ad03d5 0x18c06340418082))))))))) (q (q (q (q (q (q (q (q (w 0xf601e831a818f 0x55e045808701e1 0xa3c14b82170931 0x5c601e81598d42) (w 0x8401e81570755 0x198406680cb0b1e 0x119c2004175816a 0xc1430f805f0c02)) (q (w 0x8c20bbc0b1013a 0x3401e4183866e 0x61e1248354807b 0x133a0a4c1490ad9) (w 0x6ca0cbc56f05da 0x16d208ac18f022a 0x63e15282770442 0x66e2d282b50979))) (q (q (w 0x15d424b81830ae1 0xab42b841838af2 0x142a0419d8ada 0x37e18a80de800b) (w 0x145c17c82ad00d1 0x6760ce857c80d3 0x12aa0d3c1330055 0x2b42c741b78376)) (q (w 0x71e02b83928373 0x7cc262852b0981 0x2940bb41cb8376 0x21c0aa81b282ef) (w 0x38c05741558302 0x75607084aa815f 0x41c05780cd0162 0x12c2083c1070372)))) (q (q (q (w 0x6ec05441e781c2 0x7ae2ba84b103d3 0x7d627480b10195 0x20c0fa85d30a15) (w 0x189420441f589d2 0x2bc067420b82aa 0xed409a40af8106 0x174c057420d860a)) (q (w 0xab41da856c8423 0xb8427380aa842f 0x125c0b681828157 0x12b407081e88307) (w 0xfda0f4c1f50a86 0x6e425581b70152 0x5b411840a9838e 0xb3c1fb8017066e))) (q (q (w 0x1c04181550c4a 0x180200bc00b0152 0x1c04181550c4a 0xed418282ad030a) (w 0x5c10881068153 0x5e0f4800b0152 0x7ac04182cf0305 0x5c0058533060a)) (q (w 0xc141da819c820f 0x2bc05084ce8307 0x41c0f380db0d2e 0x5c299800b0306) (w 0x21c0e38408802f 0x189414a8408820f 0x15e42a3800b020e 0x7bc0324017802e))))) (q (q (q (q (w 0x7640c080f080cb 0x20c03f410783b6 0x2b4052840c80ff 0xca403f80ca8307) (w 0x20c253407f8956 0x105421e419d8146 0x7720dbc2df060e 0x1fa0e3c13d0302)) (q (w 0x7bc083407f81c2 0x2be05781d483b7 0x88a0eac0170a95 0x16ac03c8083030a) (w 0xc1428283b50c4a 0x75400b85e30bb6 0x12402a827e83cf 0x16ac00380d1030a))) (q (q (w 0x14141da8155010e 0x176c0f3840f060a 0x5c2be81d5002e 0x5c0f3857c830b) (w 0x103c056850483ab 0x15f40c2801703aa 0x2c42074185802e 0x29c20741d5815a)) (q (w 0x138c251850504fa 0x5c0c280db01c6 0xc1c30d80c4802f 0x61618281350a72) (w 0x61429d82e30995 0xba0c2c5a30762 0x14e424982210482 0xc142a181350a8a)))) (q (q (q (w 0xc9c1418380805f 0x3c10a8219064a 0x8740c6812102de 0x29c017813b00ae) (w 0xbe1828017030a 0x193c0ee81af01a1 0x192c01780a7827e 0x5bc084402f8762)) (q (w 0x15c10e8121031a 0x614017853b0276 0xbe1da800b002e 0x452027c04f05b5) (w 0xa241014109890e 0x8ec2a4853907fa 0x4560f8836306a2 0x15241fe83390a99))) (q (q (w 0x76c34b84ad0376 0x5340a18109022a 0x83408381dd03be 0x540c08087076a) (w 0x192c00b84e90a16 0x2fe14480be8213 0x32a084c02f0211 0x9cc0424115824a)) (q (w 0x72c29682fb0382 0x18a4241804900aa 0x49421e843f01a2 0x1832042c00b060e) (w 0x1a5c04282e10b1e 0x21600580a90016 0xc1408a858f00bd 0xfdc29383e480bf)))))) (q (q (q (q (q (w 0x16442ca81d90322 0x7bc10780150b06 0x214005805f03b6 0x2a02fc109005e) (w 0xed4084805f0152 0xd5c10280f280bf 0x17c0e3813d03ba 0xec4017864b0212)) (q (w 0x154028849c80bf 0x167406882210092 0x14ec1da80a9010e 0xbc28d85b50016) (w 0x168c005402f80be 0x14b2028c02f0a66 0xb84055805f83e6 0x2162bd857f0736))) (q (q (w 0x21c068804900a5 0x15b4156850f0016 0xa32029c02f00a2 0x8ec04380d10092) (w 0x15ec1b183510016 0x192c04285750a1e 0x1442b68053055a 0x922028c017005e)) (q (w 0x14e1b1835106d2 0xd44029825b0491 0xec41da805080a7 0x5cc086816080a3) (w 0xbc028856e8153 0x1463398106805f 0x2a055c1bb0c89 0x41e1da802f02ea)))) (q (q (q (w 0x17c00e41098a66 0x2ac258401d8736 0xb5c1428697071a 0xe6c18a801d05be) (w 0x15ec2bf85770016 0x163c287405f8aea 0x7416f82d9048e 0x17c2bd857f0016)) (q (w 0x41c10b802f020e 0x19a407d81f6803b 0x101c22383eb0376 0x188c125405f8882) (w 0x17c25880830157 0xd241ac84d302d2 0x115411d8577062a 0x56c068405f887a))) (q (q (w 0x194412384d302ae 0xb7c183805f06c6 0xb5c23482dd0256 0x17e2b982ad0cc2) (w 0x19c0d881c50a1d 0x19e16c83690156 0x2ae14281b70ae9 0x19c2fb80d90185)) (q (w 0x15ec005805f0156 0x15b4156864b0aea 0x5c084801d076a 0x761d88107005e) (w 0x74017c0b10015 0x146c130860080bf 0x2ae056800a80cf 0x17c1da809d00ce))))) (q (q (q (q (w 0x2142b7405f803a 0x17e02f821700be 0x2d405b80b90651 0x216059800a80cf) (w 0x21405bc6650015 0x7402f8067010b 0xed40bb800a80bf 0x30e00e80ab003a)) (q (w 0xab400e802f0315 0x19c00e80ab0186 0x13c32f402f803a 0x7405e803f0a66) (w 0x742c3802f002e 0x133a027c00b005e 0x15b42bd856f0472 0x85c04e80a1076a))) (q (q (w 0x2c017801d009e 0xd8c3268052809f 0x17c325801d009e 0x2cc05b4017802e) (w 0x5c042801c809f 0x12b200bc3b1005e 0x13a4065808301c2 0x38c070848a803b)) (q (w 0x32c03f8083009a 0x7400b402f8b1e 0x2c406d8182803b 0x36c070819c809b) (w 0x14ca01cc039019e 0x13a400e8017009a 0x5c017800a803b 0x33c02a80d2805f)))) (q (q (q (w 0xe405780630142 0x7400b802f0016 0x59c09381a6802f 0x4ec0ee401d82ca) (w 0x3405c831a805f 0xe60dd83da801b 0x1022026c1af03b9 0x1da029c0ad0162)) (q (w 0x7c04b809b032a 0x12e406a84d680bf 0x19e120842e80c7 0x59a03bc13b01e1) (w 0x6040d580f30042 0x1fe0b684a08043 0xd52042c0b10cfd 0x6bc04240418082))) (q (q (w 0x2160a282a30c4a 0x25e1c8847f05a1 0x772055c2f503e1 0x9e40af40af8346) (w 0x1964090800e8167 0x10c416540b78276 0x62404840bd884a 0x84a048c391071a)) (q (w 0xb42061c25d0c32 0x10c00640d38512 0x324162400d8286 0x2341874043851a) (w 0x32630285f0811b 0x3661a585f304b9 0xa9a006c00d0281 0x9c2a740db8512))))))) (q (q (q (q (q (q (w 0x386029800a804f 0x3d40c9820b0a01 0x382071c111021a 0x6b40ee40f38222) (w 0x38e071814d01e6 0x38c088859300a1 0x1402070c11101c2 0x54407a40e38c4a)) (q (w 0x3840c981610d3e 0x10e120804281e7 0x2c07981d10195 0x59c02c800a81e7) (w 0x6cc0c081cd0812 0x3ce07180e101e6 0x17741208315012d 0x34423d85d7013a))) (q (q (w 0x60420480590c66 0x16e414480e302f2 0xed42d380f30332 0x25e07083b10bc2) (w 0x25c07ac6910365 0x102204bc0f301c2 0x38c0c081d30d46 0xf6c02e85e481c7)) (q (w 0x16426f85b9003a 0x14c05280b5056a 0xeb425f81d90bc6 0x38c0d981b5000e) (w 0xed42d38097027a 0xec42f085cb0016 0xba02ec0f301c2 0x21c045840900a6)))) (q (q (q (w 0x1402029c50100ba 0x6ac0b3802100ae 0x8602e859300a6 0x164c09d81570a01) (w 0x2f2010c02100ba 0xd92029c3ed0512 0x19d202ec2bd0582 0x5bc1154097827e)) (q (w 0x5f40548161017b 0x36e11080da8153 0x38617f81ed0675 0x9a2020c13f0081) (w 0x121c01540e384ea 0xab418340f38246 0x41e04580d081f7 0x45605a810980b2))) (q (q (w 0x14ca090c0b10305 0x3bc00541258a3e 0x176161805c81df 0x10205bc0b1016d) (w 0xee400b40418a2a 0xf605c803c802f 0x10205bc057016d 0x2e40174041812e)) (q (w 0x12c40dd857c805f 0xfa42f9826a812f 0x133c0f2857e8173 0x2f60b980bc824f) (w 0x33a095c04904d5 0x194c186401f803e 0x4d60808341075a 0xd9c09c8041030d))))) (q (q (q (q (w 0x4d417981ed01c2 0x7b4080810e8083 0x152c19b804681c3 0x150c2a285390a76) (w 0x5842a383b5076e 0x75c16f83ad035a 0x1040708153029e 0xecc0f6813505e6)) (q (w 0x1041d6812e8083 0x128a020c3b103da 0x181c240852b075a 0xec425082890596) (w 0x12541da849b0482 0xd22070c1e505da 0xcba080c24f04ae 0xfda087c11d022e))) (q (q (w 0x33c056811780b2 0x15d42a186250196 0xbf42d0411d8016 0xc8418e85b10b9a) (w 0x62402d8004825f 0x21c045840c80b7 0x12b401c854a826b 0x14ac2a540398996)) (q (w 0x5061d980268273 0xb320a1c3850a65 0x1a5c0658075006e 0x14f4052804b0d12) (w 0x16428740378a66 0xae203ac0cd0b46 0x28c28780cd80b2 0x143a050c00b0142)))) (q (q (q (w 0x21c06840a3820e 0x28e050800b0146 0x28c02c827d0a1d 0x2842d1854f0016) (w 0x1a22050c00b0a9e 0xe1405040a380ae 0x4ac34441458016 0xa241538429083a)) (q (w 0x88420884010482 0x12d404782a30762 0x51403c80870116 0xb2400580a10146) (w 0x1a2413e81168257 0x28401380a30256 0x1662050c1410016 0x7da051c1bd049a))) (q (q (w 0x27c048810f02d6 0xfc422781c901c2 0x10d4219808907d6 0x8409881470872) (w 0xa041b982cb079e 0x3540f282ed0016 0xcf2044c241062a 0x114c22b844d00ce)) (q (w 0x9ac1fa84190836 0x10c02482b3056a 0xb94174831501a2 0x90411082890146) (w 0x88408d40678016 0x100414480888123 0x82415183b10822 0x12d4047802501ca)))))) (q (q (q (q (q (w 0x21c0a082c907ee 0x2ca012c00b0116 0x2c402881dd0356 0x22c00880570276) (w 0x9409a40118016 0x2841e3800b0022 0x11cc21b82ca8023 0x104405f82890482)) (q (w 0x6041fb86010802 0x574068402582f2 0x77406084870366 0xec432582a3004a) (w 0x9600583b50592 0x100403583ad081d 0x27405686010762 0xed40508141004a))) (q (q (w 0xbb400883c70016 0x1824005402583ca 0x129a012c011004a 0x136400580670d2e) (w 0x138415184dd09a2 0x189416483b10c96 0x136c00583b509aa 0x19c304812080cf)) (q (w 0x2c0088625004a 0x4601380a10282 0x153a012c3b10af5 0x182c01240678762) (w 0x65c2be8149012e 0xed405081270592 0x961e380110a9e 0x9203ac58f00e9)))) (q (q (q (w 0x96008854f075a 0xed42b6806b074d 0x20c03386630af6 0x153c2678127004a) (w 0xf1c00580a10022 0x27403582be8023 0x132c1da86970a72 0x2c1d885490c6a)) (q (w 0x960088531078e 0x14c41d6814b0071 0x441db8011004a 0xe61818530804b) (w 0x2c16f82e1006d 0xde01280110a62 0x14540ef83ad0271 0x109412084830a8a))) (q (q (w 0x1e416682a70122 0xa242a182210a62 0x14cc01283b70072 0xdc00581410022) (w 0x2c00880250286 0x9620b837e8023 0x3a407683e90a49 0x7dc0ef8050806f)) (q (w 0x130421080dd07d6 0x16a40da800704ba 0xecc1da81550bb2 0x128418b80ad0ac6) (w 0x16402b80550802 0x14201cc5950092 0x19e2b181070b2a 0xe2035c1bb0575))))) (q (q (q (q (w 0x34401cc05500fe 0x1524017856302ae 0x16ec2bd81dd0b2a 0x1fe00585e90022) (w 0x55c0d980390039 0x15242b1813b021a 0x1fc011802b0016 0x173c0ec81dd029a)) (q (w 0x1002015c57b0b2a 0x130201cc05900ae 0x1e404185e700d6 0x176401c80d1075a) (w 0xed40c085a90766 0x15ec00585490ac6 0xe415c402b8056 0x2b42a485630802))) (q (q (w 0x1ae2bd800b0162 0x11bc03e402b8056 0xbdc0a6848702b6 0x1a840ac81dd02aa) (w 0x442dd866d005e 0x2c2b183b50bd2 0x152433d802b0bc2 0x55c065402f8af6)) (q (w 0xbc01181dd016e 0x2c2b185950b9e 0xa62011c5490af6 0x8c05880ad0072) (w 0x15ec2ca85490ac6 0x7340b140238016 0x5f401c80bd00ce 0x2c2bd85cf0302)))) (q (q (q (w 0xac2f0806b0046 0x38a011c5490ac6 0xf8c1634025804a 0x752015c3630a26) (w 0x163c2b2402f80b2 0x16402b802f081e 0x442bf402f8016 0x8e1d880228073)) (q (w 0x8d2033c3890c95 0xe241b2406b8712 0x1fe1c4811280fb 0xf2044c3890189) (w 0xe24006403d8712 0x2461c48158801b 0x4ba02ec38900b9 0xe240b8409f8712))) (q (q (w 0x15c0dc851c8143 0x4429d40a380b2 0xe42b740b38a9a 0x3ec30d83ec8073) (w 0xf0205bc2e3055a 0x62400240bd8732 0x3061208410800b 0x274056861f01a6)) (q (w 0x376179860e818b 0x142070c3ad0ab5 0xc4408a806b0156 0x2d401183b508c6) (w 0x2c2ad85730b66 0xc8c082852f0022 0x86c10c810301fe 0x1222028c58b064e)))))))) (q (q (q (q (q (q (q (w 0xc5412080530776 0x172411080470512 0xed411b806d0a2e 0x4142ad80230766) (w 0x86408180ff0646 0xb7c07085d1064e 0x14406e85b30c1e 0x16cc0348042808f)) (q (w 0x172400b808b022a 0xc4403685d10a2e 0x8c1d983ad076a 0x15cc14e84630016) (w 0xc8c08280470b82 0x11e193810301fe 0x11c00740138026 0x260238008801f))) (q (q (w 0x1a6a028c04700f9 0x11c0184053808e 0x1a602383128063 0x23200ec0470039) (w 0x11c064406b808e 0x1f602380a880db 0x172046c04701e5 0x8c2a84047808e)) (q (w 0x185431281f880bb 0x15a429a80830ba6 0x3aa054c5510016 0x42c1cf83fb07e6) (w 0x17ac1c683910232 0x109422786430662 0x12cc15a82a10852 0x16341da85810152)))) (q (q (q (w 0xc000820103f6 0x1742cb855103fe 0x15441d685510766 0x151c01085788003) (w 0x861d6854e8007 0x2c03a80cd009d 0xb12027c5330a9e 0x1b4011802b0c5a)) (q (w 0x5c15485710af2 0x143c01f86330aea 0x52403c80870116 0x15ac2fd80cf012e) (w 0xe42b783b50ada 0x1d404e857d009e 0xae00585330a9e 0xed415580990291))) (q (q (w 0x15c2878061018e 0x153c03a802b00b2 0x30a01cc00b0a66 0x8c1108631055e) (w 0x15d400b85710072 0xac02480590766 0x15b42998075013a 0x15bc005854f076a)) (q (w 0x86010857d009e 0x84005803d0c39 0x8430e800a8057 0x10a4346853a8073) (w 0x4c409b800d007b 0x14e403c804d054a 0x151400580210162 0xac021853a801b))))) (q (q (q (q (w 0x2c2a28315001a 0x52c05385390442 0x8400580b10d2e 0xecc0338543076a) (w 0xb34065400d8046 0xf5a015c00d0016 0x184c16f8475017a 0x14c044863103a2)) (q (w 0x27405a80b30a76 0x12b40a581bb0056 0x14e411080210016 0x152c1d98543076a) (w 0xae0068023075a 0x12c023805f019d 0x132c06b80b70a7a 0x14ec05985370016))) (q (q (w 0x8400580b300ca 0x20424985110a6e 0x14e411080210056 0x152c1d98543076a) (w 0x2c1668023075a 0x1872015c00d0a16 0x8400580b50142 0x52c00f809a807f)) (q (w 0xfc29d80430556 0xb34285802b0a8a 0x14e40058023001a 0x6e41d98543076a) (w 0x1fa006c0210016 0x74c0e7816100fa 0x440d9860d02fa 0x2d430f80ef010a)))) (q (q (q (w 0x18940aa80590196 0x8c010800d0016 0x4600580cf075a 0x16140c783150d1d) (w 0xfdc0bf80910822 0x4c409d8077011e 0xed41d9867b009a 0x1e4010800d02aa)) (q (w 0x8c00580830116 0x7e00881af075a 0x5fc04280c10589 0x2d430f808f07ee) (w 0xeb400f809d0162 0x4404580830046 0x2c1d9800d02aa 0x18bc062400d8042))) (q (q (w 0x187c23d802301b6 0x1e404581a5018e 0x2c01080b1001a 0xd403d80048023) (w 0xa9c05f838d0036 0x18440e4826b07d2 0x10d4219841d0cae 0x3141448241062a)) (q (w 0x187c07284ab0822 0x2c01080ad0162 0x16a002c0010442 0x2fc135838d006a) (w 0x884120831507d2 0x177a00dc0010512 0x1c07c819b075a 0x72400d401f801a)))))) (q (q (q (q (q (w 0x10d4219841d0cae 0x90411380d301ce 0xa200dc2890442 0x8a416782250066) (w 0x18c416282e702f6 0x12f426e801f00f6 0x3e400d85c70a4a 0x4411080a5013a)) (q (w 0x19c15180050032 0x2c05a80b10656 0x6e00680070042 0x7c01682cf093d) (w 0x90412184bd09ba 0xdc168809f047a 0xf7c32b84310c86 0x36c2168429084a))) (q (q (w 0x3e40da82890036 0xa8c00880a5013a 0x2d4058832b00ce 0x3400380210016) (w 0xd8412c401b8002 0x11412282510202 0xfec0fe83dd01ee 0x1cc037822d0216)) (q (w 0xcc4196811f00e2 0x113c32b80950126 0x10a430883df083a 0x884195818f085a) (w 0x16f200fc001062a 0x1c25c82b5075a 0x8400580b5001a 0x1640b481648053)))) (q (q (q (w 0x8ba015c1110016 0xf0c1ce8265047e 0x116422e8407083e 0x4c42de83590696) (w 0x2407a83ad0176 0x146400681b500d2 0x260008021062a 0x10400480fd0039)) (q (w 0x7840f281e30b7e 0x6d401581f703be 0x840888059001a 0xf82004c5b70016) (w 0x110c21e82450892 0x6400485af0616 0x42db83150a32 0xf0c1ce822e8013))) (q (q (w 0xd641a58459080e 0xeb405d81310b7a 0x78c2df801d02ce 0x9bc0fb81e103ca) (w 0x24167849d0056 0x44402c800d036a 0xc5428c800b0042 0xd3a004c0010b6e)) (q (w 0x7f4122826b006a 0xcb408c810b07f6 0x18a422484550662 0x7c03d8009080a) (w 0x18c2db83150052 0x14642d884d70972 0xa8c00280190036 0x3400381b500ce))))) (q (q (q (q (w 0x8405280b50162 0x44110832b0016 0x142002c0230002 0x1ec0bd8229075a) (w 0xf7c0358493005a 0x90c29e842d0096 0x84c16f82eb05ce 0x6d431882c50472)) (q (w 0x142429f85370442 0x1c25680d50032 0xafa000c001001a 0x3400384ad056a) (w 0xb1400084c88013 0x14ec26580230012 0x274002850b0166 0x29405680b50162))) (q (q (w 0x472000c00b0042 0x16005808b0766 0x8405680b10d49 0x600080050016) (w 0x14e4300808f0c11 0x8405880ad0002 0x6006800b01f2 0x1600081090015)) (q (w 0x26005800101a1 0x21c0d0807703b9 0x160c00080210012 0x3407c8539000a) (w 0x163c30040098016 0x14000800900ae 0x2c00680f90a72 0x4612080b88013)))) (q (q (q (w 0xc5411086a10a36 0x3c420883f7040e 0x6609880090002 0x9b413a83870005) (w 0x3e424f819b0186 0x6e004800d000e 0x88400d83150021 0xcdc01240118012)) (q (w 0x9b406c401b82da 0xc1c1838706b2 0x16dc24e83150036 0x4600880090442) (w 0x8400580310145 0x11442158676803f 0x127c24580df056a 0xa2c00f80030036))) (q (q (w 0x88400886a1050a 0x1540248009000e 0xeb40178017002a 0x4c09680050282) (w 0x4010800b090e 0x64043811d001a 0x2c024815b0282 0x4ec09980050262)) (q (w 0xe0118021027a 0x400684870041 0x340108003003a 0x22418a803c8007) (w 0x150c00480230072 0x2415a83b30352 0x3400384ad0262 0xc010813f0a8a))))))) (q (q (q (w 0x70c0df800e800b 0x8409b80050a96 0x342002c003001a 0x40058005059a) (w 0x32c00540058006 0x1401d82cd0002 0x82001c0030016 0xc057400583ba)) (q (w 0xe000800d0042 0x6940cf81290015 0x4010800d0006 0x8409281d8800f) (w 0xc0cf81230002 0x232004c007001a 0x24059866d029a 0xc0cf8007000a))) (w 0x84005800d0002 0x4e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872407 : (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) p1872407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h80 h95 h96 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1669 1) 34),Z3555,(R u1 Z11 1)⟩,⟨Z543,Z2057,Z3873,Z543⟩,⟨(R u82 Z910 82),Z2370,(R Z3977 u15 15),(R u82 Z910 82)⟩,⟨Z1273,(R (R Z2906 u119 119) u128 128),Z4081,Z1273⟩⟩,⟨⟨(R u65 Z125 65),(R u39 Z1763 39),Z3688,(R u65 Z125 65)⟩,⟨Z645,(R (R Z2191 u47 47) u59 59),Z3915,Z645⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2561 18) 34),Z4004,(R u82 Z997 82)⟩,⟨Z1370,Z3013,Z4116,Z1370⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1866 39),Z3760,(R u65 Z238 65)⟩,⟨(R Z719 u80 80),Z2267,Z3937,(R Z719 u80 80)⟩,⟨Z1071,Z2679,(R Z4027 u23 23),Z1071⟩,⟨Z1428,(R (R Z3094 u59 59) u64 64),Z4134,Z1428⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1944 98),Z3826,(R u65 Z437 65)⟩,⟨(R u32 Z796 32),Z2332,Z3958,(R u32 Z796 32)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2763,(R Z4046 u27 27),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1512 32),Z3325,Z4162,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1695 65) 98),Z3620,(R u65 Z26 65)⟩,⟨Z551,Z2076,Z3881,Z551⟩,⟨Z917,(R (R Z2459 u47 47) u64 64),(R Z3981 u23 23),Z917⟩,⟨(R u18 Z1297 18),Z2912,Z4089,(R u18 Z1297 18)⟩⟩,⟨⟨Z139,Z1799,Z3721,Z139⟩,⟨Z651,(R u123 Z2206 123),(R Z3919 u15 15),Z651⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2587 82) 98),Z4010,(R u82 Z1009 82)⟩,⟨(R u123 Z1377 123),(R u127 (R u123 Z3049 123) 127),Z4121,(R u123 Z1377 123)⟩⟩,⟨⟨Z300,(R Z1900 u103 103),Z3784,Z300⟩,⟨(R (R Z772 u80 80) u111 111),Z2276,Z3942,(R (R Z772 u80 80) u111 111)⟩,⟨(R u18 Z1087 18),(R (R Z2721 u55 55) u61 61),(R Z4031 u23 23),(R u18 Z1087 18)⟩,⟨(R Z1445 u96 96),(R (R Z3198 u61 61) u64 64),Z4144,(R Z1445 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3831,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2337,(R (R Z3963 u15 15) u23 23),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z2793,(R Z4051 u29 29),Z1182⟩,⟨Z1533,Z3337,Z4166,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1735 98),Z3639,(R u65 Z30 65)⟩,⟨Z565,Z2117,Z3899,Z565⟩,⟨Z960,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3990,Z960⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u61 61),Z4094,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1827 98),Z3735,(R Z190 u66 66)⟩,⟨Z658,Z2231,(R Z3924 u29 29),Z658⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),(R (R Z4017 u23 23) u27 27),Z1023⟩,⟨(R u123 Z1387 123),(R u127 (R u123 Z3057 123) 127),Z4125,(R u123 Z1387 123)⟩⟩,⟨⟨Z331,(R u34 Z1910 34),Z3791,Z331⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2302 u47 47) u61 61),Z3947,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),(R Z4036 u27 27),(R u82 Z1113 82)⟩,⟨Z1481,Z3222,Z4150,Z1481⟩⟩,⟨⟨Z471,(R u39 Z2019 39),Z3839,Z471⟩,⟨(R u82 (R u65 Z862 65) 82),Z2356,(R Z3968 u15 15),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1214,Z2802,(R Z4056 u29 29),Z1214⟩,⟨(R Z1552 u96 96),Z3439,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1740 98),Z3682,Z88⟩,⟨(R Z614 u80 80),(R u98 Z2151 98),Z3905,(R Z614 u80 80)⟩,⟨(R u18 Z974 18),Z2538,Z3997,(R u18 Z974 18)⟩,⟨(R u82 Z1331 82),Z2965,Z4100,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1840 98),Z3741,(R u65 Z231 65)⟩,⟨Z664,Z2250,Z3930,Z664⟩,⟨Z1058,Z2655,(R Z4023 u23 23),Z1058⟩,⟨(R u32 Z1412 32),Z3071,Z4129,(R u32 Z1412 32)⟩⟩,⟨⟨Z343,Z1929,Z3805,Z343⟩,⟨Z792,(R (R Z2326 u111 111) u125 125),Z3953,Z792⟩,⟨Z1156,Z2753,(R Z4041 u27 27),Z1156⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),Z4155,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z512,Z2051,Z3861,Z512⟩,⟨(R u82 Z902 82),Z2363,(R Z3973 u15 15),(R u82 Z902 82)⟩,⟨Z1235,(R (R Z2880 u55 55) u64 64),(R Z4061 u29 29),Z1235⟩,⟨Z1659,Z3496,Z1659,Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u98 (R u65 Z1689 65) 98),Z3559,(R u1 Z16 1)⟩,⟨Z544,(R Z2059 u103 103),Z3874,Z544⟩,⟨(R u82 Z912 82),Z2371,(R Z3978 u15 15),(R u82 Z912 82)⟩,⟨Z1274,(R (R Z2907 u119 119) u128 128),Z4082,Z1274⟩⟩,⟨⟨(R u65 Z126 65),(R u39 Z1765 39),Z3716,(R u65 Z126 65)⟩,⟨Z646,(R (R Z2193 u47 47) u59 59),Z3916,Z646⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2577 82) 98),Z4006,(R u82 Z998 82)⟩,⟨(R u123 Z1371 123),Z3015,Z4117,(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1867 39),Z3762,(R u65 Z239 65)⟩,⟨(R Z720 u80 80),Z2268,Z3938,(R Z720 u80 80)⟩,⟨Z1072,Z2692,(R Z4028 u23 23),Z1072⟩,⟨Z1429,(R (R Z3096 u59 59) u64 64),Z4139,Z1429⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z3827,(R u65 Z443 65)⟩,⟨(R u32 Z797 32),Z2333,Z3959,(R u32 Z797 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2781,(R Z4047 u27 27),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1514 32),Z3328,Z4163,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R Z1729 u2 2) 34),Z3632,(R u65 Z27 65)⟩,⟨Z555,Z2097,Z3895,Z555⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2460 u47 47) u64 64),(R Z3982 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨(R u18 Z1299 18),Z2920,Z4090,(R u18 Z1299 18)⟩⟩,⟨⟨Z141,(R u34 Z1810 34),Z3722,Z141⟩,⟨Z652,Z2223,Z3921,Z652⟩,⟨(R u82 Z1010 82),Z2594,Z4012,(R u82 Z1010 82)⟩,⟨Z1381,(R u127 (R u123 Z3050 123) 127),Z4122,Z1381⟩⟩,⟨⟨(R u39 Z307 39),(R Z1901 u103 103),Z3786,(R u39 Z307 39)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2297 u47 47) u61 61),(R Z3943 u23 23),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2722 u55 55) u61 61),(R Z4032 u23 23),(R u82 Z1103 82)⟩,⟨(R Z1446 u96 96),(R (R Z3199 u61 61) u64 64),Z4146,(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3833,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2338,(R (R Z3964 u15 15) u27 27),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1199 32),Z2794,(R Z4052 u29 29),(R u32 Z1199 32)⟩,⟨Z1534,Z3339,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3641,(R u65 Z31 65)⟩,⟨Z588,(R u34 Z2119 34),(R Z3900 u23 23),Z588⟩,⟨Z961,Z2488,Z3991,Z961⟩,⟨(R u82 Z1325 82),(R u123 Z2941 123),Z4096,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z1836 98),Z3737,(R Z193 u66 66)⟩,⟨Z659,Z2232,Z3926,Z659⟩,⟨Z1051,(R Z2643 u119 119),(R (R Z4018 u23 23) u29 29),Z1051⟩,⟨(R Z1388 u95 95),(R u127 (R u123 Z3062 123) 127),Z4126,(R Z1388 u95 95)⟩⟩,⟨⟨Z332,(R u34 Z1911 34),Z3799,Z332⟩,⟨Z788,Z2311,Z3948,Z788⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R Z4037 u27 27),(R u82 Z1115 82)⟩,⟨Z1490,(R (R Z3224 u125 125) u128 128),Z4152,Z1490⟩⟩,⟨⟨Z472,(R u39 Z2020 39),Z3840,Z472⟩,⟨(R u82 (R u65 Z864 65) 82),Z2358,(R Z3970 u15 15),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1215,Z2804,(R Z4058 u29 29),Z1215⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3458,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1742 98),Z3683,(R u1 Z99 1)⟩,⟨(R Z616 u80 80),(R u98 Z2154 98),Z3907,(R Z616 u80 80)⟩,⟨(R u18 Z981 18),Z2539,Z3998,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),Z2966,Z4102,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1852,Z3756,(R u65 Z232 65)⟩,⟨Z666,Z2261,Z3931,Z666⟩,⟨Z1063,Z2656,(R Z4024 u23 23),Z1063⟩,⟨(R u32 Z1413 32),Z3085,Z4130,(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1936 98),Z3806,(R u1 Z420 1)⟩,⟨(R u32 Z793 32),(R Z2327 u125 125),Z3955,(R u32 Z793 32)⟩,⟨Z1158,Z2755,(R Z4043 u27 27),Z1158⟩,⟨(R (R Z1497 u95 95) u125 125),Z3317,Z4156,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z516,Z2052,Z3863,Z516⟩,⟨(R u82 Z906 82),Z2367,(R Z3974 u15 15),(R u82 Z906 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2881 u55 55) u64 64),(R Z4062 u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3500,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1692 65) 98),Z3614,(R (R u1 Z18 1) u2 2)⟩,⟨Z546,Z2064,Z3875,Z546⟩,⟨(R u82 Z914 82),Z2435,(R Z3979 u15 15),(R u82 Z914 82)⟩,⟨Z1280,(R (R Z2909 u119 119) u128 128),Z4084,Z1280⟩⟩,⟨⟨(R u65 Z128 65),(R Z1793 u103 103),Z3718,(R u65 Z128 65)⟩,⟨Z647,(R (R Z2195 u47 47) u59 59),Z3917,Z647⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2583 82) 98),Z4007,(R u82 Z1000 82)⟩,⟨Z1375,Z3017,Z4119,Z1375⟩⟩,⟨⟨Z255,(R u39 Z1868 39),Z3763,Z255⟩,⟨(R Z721 u80 80),Z2272,Z3939,(R Z721 u80 80)⟩,⟨Z1074,Z2695,(R Z4029 u23 23),Z1074⟩,⟨Z1430,(R u123 Z3100 123),Z4142,Z1430⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3829,(R u65 Z446 65)⟩,⟨Z830,Z2335,(R Z3961 u15 15),Z830⟩,⟨(R (R Z1180 u95 95) u119 119),Z2787,(R Z4048 u27 27),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1516 32),Z3333,Z4164,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1730 98),Z3633,(R u65 Z28 65)⟩,⟨Z556,Z2112,Z3896,Z556⟩,⟨Z948,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3984 u27 27),Z948⟩,⟨(R u82 Z1316 82),(R (R Z2933 u59 59) u61 61),Z4091,(R u82 Z1316 82)⟩⟩,⟨⟨Z146,(R u34 Z1815 34),Z3724,Z146⟩,⟨Z656,Z2229,(R Z3922 u23 23),Z656⟩,⟨(R u82 Z1011 82),(R (R Z2615 u55 55) u59 59),Z4014,(R u82 Z1011 82)⟩,⟨(R u123 Z1382 123),(R u127 (R u123 Z3051 123) 127),Z4123,(R u123 Z1382 123)⟩⟩,⟨⟨Z328,(R Z1904 u103 103),Z3787,Z328⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2299 u47 47) u61 61),(R Z3944 u27 27),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2724 u55 55) u61 61),(R Z4033 u23 23),(R u82 Z1107 82)⟩,⟨Z1478,(R (R Z3200 u61 61) u64 64),Z4147,Z1478⟩⟩,⟨⟨Z459,Z2011,Z3835,Z459⟩,⟨(R u18 (R u1 Z840 1) 18),Z2339,(R (R Z3965 u15 15) u29 29),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1202 32),Z2799,(R Z4054 u29 29),(R u32 Z1202 32)⟩,⟨Z1535,Z3341,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1737 98),Z3674,(R u65 Z32 65)⟩,⟨Z590,(R u98 Z2145 98),(R Z3901 u27 27),Z590⟩,⟨Z966,Z2499,Z3992,Z966⟩,⟨(R u82 Z1328 82),(R u123 Z2942 123),Z4098,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1837 98),Z3738,(R u1 Z206 1)⟩,⟨Z660,Z2233,Z3927,Z660⟩,⟨Z1053,Z2647,(R Z4020 u23 23),Z1053⟩,⟨Z1394,(R u127 (R u123 Z3063 123) 127),Z4127,Z1394⟩⟩,⟨⟨Z334,(R u34 Z1916 34),Z3801,Z334⟩,⟨(R u32 Z789 32),(R (R Z2323 u111 111) u125 125),Z3950,(R u32 Z789 32)⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R Z4039 u27 27),(R u82 Z1119 82)⟩,⟨(R Z1494 u95 95),(R (R Z3225 u125 125) u128 128),Z4153,(R Z1494 u95 95)⟩⟩,⟨⟨(R Z509 u66 66),(R u39 Z2021 39),Z3858,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2359,(R Z3971 u15 15),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1218,Z2805,(R Z4059 u29 29),Z1218⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3488,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 (R Z1745 u66 66) 98),Z3684,(R u1 Z104 1)⟩,⟨Z618,(R u98 Z2157 98),Z3908,Z618⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2551 18) 34),Z4000,(R u18 Z985 18)⟩,⟨Z1337,Z2968,Z4114,Z1337⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z1854 39),Z3758,(R u65 Z233 65)⟩,⟨Z669,Z2262,Z3935,Z669⟩,⟨Z1064,Z2673,(R Z4025 u23 23),Z1064⟩,⟨Z1423,(R (R Z3092 u59 59) u64 64),Z4131,Z1423⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1937 98),Z3808,(R u1 Z426 1)⟩,⟨(R u32 Z794 32),(R (R Z2328 u111 111) u125 125),Z3956,(R u32 Z794 32)⟩,⟨Z1167,Z2757,(R Z4044 u27 27),Z1167⟩,⟨(R (R Z1499 u95 95) u125 125),Z3319,Z4158,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z539,Z2054,Z3866,Z539⟩,⟨(R u82 Z907 82),Z2368,(R Z3975 u15 15),(R u82 Z907 82)⟩,⟨Z1262,(R (R Z2883 u55 55) u64 64),(R Z4063 u29 29),Z1262⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3505,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1694 65) 98),Z3619,(R u65 Z25 65)⟩,⟨Z550,Z2067,Z3876,Z550⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2458 u47 47) u64 64),(R Z3980 u15 15),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1288,(R (R Z2910 u119 119) u128 128),Z4086,Z1288⟩⟩,⟨⟨(R u65 Z129 65),(R Z1794 u103 103),Z3719,(R u65 Z129 65)⟩,⟨Z650,(R (R Z2196 u47 47) u59 59),Z3918,Z650⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2586 82) 98),Z4008,(R u82 Z1007 82)⟩,⟨(R u123 Z1376 123),(R u127 (R u123 Z3045 123) 127),Z4120,(R u123 Z1376 123)⟩⟩,⟨⟨(R Z296 u66 66),Z1898,Z3764,(R Z296 u66 66)⟩,⟨Z761,Z2273,(R Z3940 u15 15),Z761⟩,⟨(R u18 Z1083 18),Z2697,(R Z4030 u23 23),(R u18 Z1083 18)⟩,⟨(R Z1443 u96 96),Z3177,Z4143,(R Z1443 u96 96)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3830,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2336,(R Z3962 u15 15),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2788,(R Z4049 u27 27),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1532,Z3335,Z4165,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1732 98),Z3637,(R u65 Z29 65)⟩,⟨Z557,Z2114,(R Z3897 u15 15),Z557⟩,⟨Z949,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3986 u29 29),Z949⟩,⟨(R u82 Z1319 82),(R (R Z2934 u59 59) u61 61),Z4092,(R u82 Z1319 82)⟩⟩,⟨⟨Z159,(R u98 Z1826 98),Z3733,Z159⟩,⟨Z657,Z2230,(R Z3923 u27 27),Z657⟩,⟨Z1021,(R (R Z2616 u55 55) u59 59),Z4016,Z1021⟩,⟨(R u123 Z1383 123),(R u127 (R u123 Z3055 123) 127),Z4124,(R u123 Z1383 123)⟩⟩,⟨⟨Z329,(R u34 Z1906 34),Z3789,Z329⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z2300 u47 47) u61 61),(R Z3945 u29 29),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2726 u55 55) u61 61),(R (R Z4034 u27 27) u29 29),(R u82 Z1109 82)⟩,⟨Z1479,(R (R Z3201 u61 61) u64 64),Z4148,Z1479⟩⟩,⟨⟨Z460,(R u39 Z2015 39),Z3837,Z460⟩,⟨(R u82 (R u65 Z859 65) 82),Z2345,(R Z3967 u15 15),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,Z2801,(R Z4055 u29 29),Z1212⟩,⟨Z1536,Z3432,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1739 98),Z3680,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z613 u80 80),(R u98 Z2148 98),(R Z3902 u29 29),(R Z613 u80 80)⟩,⟨(R u18 Z972 18),Z2537,Z3996,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),(R Z2963 u125 125),Z4099,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1839 98),Z3739,(R u65 Z221 65)⟩,⟨Z663,Z2242,Z3929,Z663⟩,⟨Z1057,Z2652,(R Z4021 u23 23),Z1057⟩,⟨(R u32 Z1407 32),(R u123 Z3068 123),Z4128,(R u32 Z1407 32)⟩⟩,⟨⟨Z340,(R u34 Z1917 34),Z3803,Z340⟩,⟨(R u32 Z791 32),(R (R Z2325 u111 111) u125 125),Z3951,(R u32 Z791 32)⟩,⟨(R u82 Z1120 82),(R (R Z2752 u119 119) u125 125),(R Z4040 u27 27),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),Z4154,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z510 u66 66),Z2031,Z3860,(R Z510 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2361,(R Z3972 u15 15),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1234 u96 96),Z2859,(R Z4060 u29 29),(R Z1234 u96 96)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3489,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1754,Z3686,(R u65 Z115 65)⟩,⟨Z625,(R u98 Z2160 98),Z3913,Z625⟩,⟨(R u18 Z986 18),(R u34 (R u18 Z2557 18) 34),Z4003,(R u18 Z986 18)⟩,⟨Z1369,Z2969,Z4115,Z1369⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1855 39),Z3759,(R u65 Z237 65)⟩,⟨Z694,Z2266,Z3936,Z694⟩,⟨Z1069,Z2678,(R Z4026 u23 23),Z1069⟩,⟨Z1424,(R (R Z3093 u59 59) u64 64),Z4132,Z1424⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1943 98),Z3823,(R u65 Z434 65)⟩,⟨Z795,Z2329,Z3957,Z795⟩,⟨(R Z1176 u95 95),Z2762,(R Z4045 u27 27),(R Z1176 u95 95)⟩,⟨Z1500,Z3323,Z4160,Z1500⟩⟩,⟨⟨Z541,Z2055,Z3868,Z541⟩,⟨(R u82 Z909 82),Z2369,(R Z3976 u15 15),(R u82 Z909 82)⟩,⟨Z1268,(R (R Z2884 u55 55) u64 64),(R Z4064 u29 29),Z1268⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3553,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872407 ok1872407)
