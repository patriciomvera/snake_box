import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2574902 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (lf 1008894837687255184) (lf 1630279) (lf 133605831098546)) (node (node (lf 86321394720907) (lf 138553498501216) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 15034097808) (lf 3326245)) (node (lf 10182981059645553156114) (lf 102816619602099) (lf 122610245066907) (lf 3375457)) (node (lf 120407060603019) (lf 1548349) (lf 13060808269526108487714) (lf 10201096216))) (node (node (node (lf 2617319431) (lf 123157785346106) (lf 2617319431) (lf 2617319431)) (lf 434221) (lf 99740291233316286277107722) (lf 1711436585126035516)) (node (lf 139279) (lf 15906218125) (lf 8929188018558074372242) (lf 3359031)) (node (lf 5838921751) (lf 3557187605) (lf 53332555767837) (lf 3285391)) (node (lf 121506840682651) (lf 106115557187757) (lf 59930565173323) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 819750800901554310) (lf 6241755149) (lf 3482023)) (node (lf 88520417992841) (lf 1071953480082866318) (lf 47834326425623) (lf 3522881)) (node (lf 48932092846103) (lf 3691307031) (lf 123709890863261) (lf 3187075)) (node (lf 157232310468630) (lf 9298010295745849426076) (lf 68727060930667) (lf 12885426211))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 183623811121166) (lf 3424537)) (node (lf 5570224147) (lf 62126769446929) (lf 53332287348761) (lf 3457359)) (node (lf 1946378259) (lf 11511025036863824265240) (lf 53332555735073) (lf 9664225296)) (node (lf 35736342732817) (lf 581699) (lf 16040943791) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 319523) (lf 14430036103) (lf 2072789)) (node (node (lf 112711552835723) (lf 15704391786) (lf 112711552835723) (lf 112711552835723)) (lf 4094009357) (lf 63228026216531) (lf 3162411)) (node (lf 117108525703317) (lf 133603213615283) (lf 999920078253867162) (lf 3514795)) (node (lf 837755303000948874) (lf 68723839311931) (lf 893029) (lf 123155503644696))) (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 129207314768011) (lf 139104060407996)) (node (lf 385039) (lf 11142049619144025096206) (lf 6241853525) (lf 3359035)) (node (lf 100615582834823) (lf 12685058227) (lf 123709890978005) (lf 3457393)) (node (lf 103914654638221) (lf 139100906021045) (lf 1630362445917274154) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 15906480331) (lf 3424519)) (node (lf 114908697043081) (lf 35737416622125) (lf 122609976631495) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 12282380438) (lf 9298167940976811344076) (lf 3416479)) (node (lf 1318945) (lf 35738221944865) (lf 68727060930605) (lf 14362001443))) (node (node (node (lf 11476770955) (lf 133055269191766) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 7583965261) (lf 3522845)) (node (lf 10134659219) (lf 97318524526737) (lf 12691760790363645214744) (lf 3342675)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 53330676293657) (lf 1630403) (lf 1657386792527724592) (lf 105564793733166)))) (node (node (node (node (lf 1335435) (lf 12214730806) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 5973352521) (lf 942167)) (node (node (lf 112711552966797) (lf 16912449648) (lf 112711552966797) (lf 112711552966797)) (lf 12684992683) (lf 133605092925651) (lf 3359023)) (node (lf 1677910035) (lf 133602945163411) (lf 1810525) (lf 3342691)) (node (lf 981886983751221386) (lf 68723570860061) (lf 1958087) (lf 133051108442136))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 1053962173196812426) (lf 3187075)) (node (lf 95667176464522) (lf 1360112928808026126) (lf 1810645) (lf 3522875)) (node (lf 118209782145159) (lf 1482901) (lf 139103053766869) (lf 3391859)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 131407411962027) (lf 133051376877596))) (node (node (node (lf 9664798854) (lf 15705071722) (lf 9664798854) (lf 9664798854)) (lf 58827831877675) (lf 14027432077) (lf 3326221)) (node (lf 7674638247921714299016) (lf 62125695688745) (lf 122060220809414) (lf 3162439)) (node (lf 88520954929289) (lf 35737953558581) (lf 9298154428528259072156) (lf 3383707)) (node (lf 6509830173) (lf 1441187618644951072) (lf 139104127639725) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 6510223377) (lf 3473695)) (node (lf 10403111059) (lf 105564995960976) (lf 1558296054712647754) (lf 3211609)) (node (lf 6107127827) (lf 103916399648939) (lf 123709890896033) (lf 138548129792016)) (node (lf 106113677893777) (lf 827465) (lf 7718330451) (lf 119858445107246)))) (node (node (node (node (lf 873787397950750854) (lf 12482797626) (lf 873787397950750854) (lf 873787397950750854)) (lf 368675) (lf 7181279307) (lf 2072701)) (node (lf 1140973579) (lf 11879686285) (lf 120410953375891) (lf 3522863)) (node (lf 3691175955) (lf 8929061900174174208146) (lf 53332555816989) (lf 3506539)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 16040878247) (lf 95667980976156))) (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 7315497035) (lf 3326211)) (node (lf 26940249612303) (lf 96218744414351) (lf 5973401683) (lf 3408193)) (node (lf 1253401) (lf 3825655847) (lf 139103053766813) (lf 3252619)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1071986469458493610) (lf 12214255651))) (node (node (node (lf 1812062219) (lf 16241942642) (lf 1812062219) (lf 1812062219)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 3424531)) (node (lf 1204243) (lf 35737416605713) (lf 999917328870719638) (lf 3244363)) (node (lf 84122707067016) (lf 31339772715033) (lf 14967070935) (lf 95667175669776)) (node (lf 4362346513) (lf 12953551008) (lf 138554371817644) (lf 917539))) (node (node (node (lf 7453250302387237781643) (lf 15033213024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913991695749628042) (lf 62128917192721) (lf 3195173)) (node (lf 14161240211) (lf 63225878454323) (lf 1558295504352788506) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 123709957996704) (lf 95667712540696)) (node (lf 123705863905425) (lf 1679555) (lf 16309313747) (lf 11677859886))))) (node (node (node (node (node (lf 155655) (lf 12214362166) (lf 155655) (lf 155655)) (lf 1008911880453062808) (lf 5839069255) (lf 2072819)) (node (node (lf 95117487743115) (lf 917605) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 1728595) (lf 3162407)) (node (lf 86321931657363) (lf 100617462112403) (lf 122610245001371) (lf 3408225)) (node (lf 120409073885339) (lf 35738222026805) (lf 16309379299) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 12483076154) (lf 4764803079) (lf 4764803079)) (lf 827437) (lf 129207314784459) (lf 16980484317)) (node (lf 3154255887) (lf 8707709976289488486540) (lf 8929206032956583854226) (lf 3424567)) (node (lf 84023517546404981246148614) (lf 4094107701) (lf 68725987057741) (lf 3375473)) (node (lf 86322065875085) (lf 106115557187741) (lf 59930564976683) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 7315496973) (lf 3514795)) (node (lf 114908697059465) (lf 1071953480082833550) (lf 5839151127) (lf 3547567)) (node (lf 48932092846101) (lf 11437233557518980268054) (lf 139103322218653) (lf 3219847)) (node (lf 157232310468622) (lf 9298023808193998979228) (lf 62129722712109) (lf 12886237248))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 183623408467982) (lf 3522841)) (node (lf 3422773267) (lf 91882494582086001678942224) (lf 48934106505241) (lf 3490127)) (node (lf 1946378251) (lf 1531963) (lf 1585320401323098192) (lf 13087408144)) (node (lf 53328528777233) (lf 614467) (lf 1958063) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 352291) (lf 117661100425350) (lf 2072757)) (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 63228026183699) (lf 3244331)) (node (lf 954862087250813074) (lf 133602810945683) (lf 999920078253801626) (lf 3539297)) (node (lf 981870491076804746) (lf 33539064504349) (lf 1958115) (lf 10201374744))) (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 1053962173263995074) (lf 1958111)) (node (lf 96216999387275) (lf 1360113478899417126) (lf 5973385237) (lf 3391803)) (node (lf 118207768879239) (lf 12148170901) (lf 123709890977997) (lf 3482023)) (node (lf 121508719763613) (lf 103916399599773) (lf 1630361895557480490) (lf 10469810204))) (node (node (node (lf 9740205152083120300038) (lf 15033983072) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541129) (lf 13758980237) (lf 3211529)) (node (lf 114910844559497) (lf 62125695688749) (lf 122609976631447) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 8265136760400524181660) (lf 3473789)) (node (lf 2214830105) (lf 1441187618913452080) (lf 110016382146554406048989228) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 138552827412566) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 6510223433) (lf 3359007)) (node (lf 10403094675) (lf 106114751783057) (lf 1794139) (lf 3359063)) (node (lf 50029725442059) (lf 1414163272303001626) (lf 123710025212113) (lf 128652524994576)) (node (lf 88521223381137) (lf 1663171) (lf 1657386792527724592) (lf 11677491246)))) (node (node (node (node (lf 1597579) (lf 133053121708086) (lf 1597579) (lf 1597579)) (lf 1400995) (lf 5973286921) (lf 942135)) (node (node (lf 918828891648401546) (lf 138554706460786) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 118211795902611) (lf 3408175)) (node (lf 1677910023) (lf 133603213598867) (lf 53332555817045) (lf 3359083)) (node (lf 1286173) (lf 35738221977629) (lf 1958055) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 119859653066816) (lf 10134560903) (lf 10134560903)) (lf 30239724216359) (lf 1679437) (lf 3195139)) (node (lf 95667176464518) (lf 97318524510375) (lf 14832803989) (lf 3326269)) (node (lf 819738705199775878) (lf 1499191) (lf 121510733455517) (lf 3539315)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 131407411765419) (lf 138548935098396))) (node (node (node (lf 10201669766) (lf 917571) (lf 10201669766) (lf 10201669766)) (lf 32438747488267) (lf 15906611405) (lf 3457297)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 122060220809366) (lf 3211591)) (node (lf 720660063086346376) (lf 31339772813337) (lf 9298167940976408625308) (lf 83572547584016)) (node (lf 2214797329) (lf 106115557105825) (lf 130307900154029) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 14630649946) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 7583965201) (lf 3490079)) (node (lf 12013723795) (lf 105564995944592) (lf 12765561280206010400794) (lf 3277145)) (node (lf 3959644171) (lf 103916399648923) (lf 123709958095056) (lf 85772107743256)) (node (lf 123705863938193) (lf 827469) (lf 7718330419) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (lf 434211) (lf 7181393995) (lf 208915598770268)) (node (lf 1140973575) (lf 15906250925) (lf 133605092909203) (lf 3244337)) (node (lf 5838659603) (lf 1482805) (lf 68725718605909) (lf 3539307)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 15235342503) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 12885819456) (lf 11208351879) (lf 11208351879)) (lf 12282355879) (lf 7315529805) (lf 3350935)) (node (lf 82209907356971112272592904) (lf 792729753094504590) (lf 5973401671) (lf 3440961)) (node (lf 48930482233367) (lf 3825655831) (lf 139103322218709) (lf 3277175)) (node (lf 1812127759) (lf 139100905971869) (lf 1062978719843958954) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 16912449603) (lf 2885804043) (lf 2885804043)) (lf 90068884478223274941366282) (lf 5436432399) (lf 3326229)) (node (lf 1812111379) (lf 62126769446957) (lf 53332287348821) (lf 3342667)) (node (lf 87971199107208) (lf 35737953542169) (lf 123160269373654) (lf 100065222246416)) (node (lf 6509830161) (lf 106115489988768) (lf 130307833036972) (lf 1335408))) (node (node (node (lf 15944059559947) (lf 128657893703776) (lf 15944059559947) (lf 15944059559947)) (lf 1417261) (lf 123709085556881) (lf 3227941)) (node (lf 14161436819) (lf 32439284424723) (lf 122610379350171) (lf 3490139)) (node (lf 102814874558611) (lf 103366643826842) (lf 123709823778976) (lf 100065759117336)) (node (lf 123708011454617) (lf 1745091) (lf 16309313715) (lf 133052584837166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087719478) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1008911880453062800) (lf 5839052807) (lf 1990869)) (node (node (lf 95118293049483) (lf 16241279077) (lf 95118293049483) (lf 95118293049483)) (lf 3288702989) (lf 50033618231379) (lf 3211559)) (node (lf 117108257235091) (lf 133602945179827) (lf 999920078253867210) (lf 3473761)) (node (lf 120409073868947) (lf 35738222026797) (lf 1089999767919411362) (lf 117657945423896))) (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 827445) (lf 120410282221707) (lf 16980484285)) (node (lf 122891) (lf 1433647) (lf 1744981) (lf 3178809)) (node (lf 100615582834835) (lf 3825639445) (lf 53332555702301) (lf 3408241)) (node (lf 121506572230805) (lf 139101174472891) (lf 1630362445917470794) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 14630469699) (lf 13745036271623) (lf 13745036271623)) (lf 3825541159) (lf 14027432139) (lf 3547567)) (node (lf 114909770817679) (lf 1071952929991475342) (lf 5839052823) (lf 3178821)) (node (lf 48932092846089) (lf 100617327796375) (lf 139103053717661) (lf 3375485)) (node (lf 157232310435854) (lf 1581121) (lf 68726792478765) (lf 1335363))) (node (node (node (lf 80396297311661228071944203) (lf 128657222615126) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 102815948431499) (lf 1712209) (lf 3244315)) (node (lf 5570453523) (lf 91882494649641645356941328) (lf 53332287332377) (lf 3539279)) (node (lf 3959660571) (lf 33539064487963) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 53330676293661) (lf 680003) (lf 202317723697232) (lf 100067235512366)))) (node (node (node (node (lf 1597575) (lf 12214640694) (lf 1597575) (lf 1597575)) (lf 417827) (lf 5436416071) (lf 1745077)) (node (node (lf 112710479126669) (lf 138554169589866) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 102158438002440724053245970) (lf 3309867)) (node (lf 954862087519248530) (lf 102816619585683) (lf 990912328639266970) (lf 3162467)) (node (lf 981886983818403986) (lf 68723570860085) (lf 1859783) (lf 128653061865496))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (lf 1482925) (lf 981896882577490058) (lf 1949918)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 14832804051) (lf 3473723)) (node (lf 118209782161559) (lf 1482931) (lf 139103322218715) (lf 3506545)) (node (lf 121506572181645) (lf 139100906021037) (lf 131407546245323) (lf 128653330300956))) (node (node (node (lf 9740205152083657170950) (lf 1597541) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1400875) (lf 14832771277) (lf 3326217)) (node (lf 6493974569610265067656) (lf 35737416622121) (lf 118211661586583) (lf 3293509)) (node (lf 88520954929301) (lf 12282282134) (lf 9298167940976811344028) (lf 3506557)) (node (lf 2214830097) (lf 1441187618913452064) (lf 110016824868412175078228012) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 7583965257) (lf 3408159)) (node (lf 12013707411) (lf 106114751766673) (lf 51133398278219) (lf 3424599)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 123710025212065) (lf 9664593936)) (node (lf 106113677893785) (lf 1728707) (lf 202317723467824) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 1663051) (lf 712759)) (node (lf 918828892453707914) (lf 15906218155) (lf 133605361361107) (lf 3457327)) (node (lf 3691192343) (lf 6863008549520194945170) (lf 53332555817037) (lf 3391851)) (node (lf 33537051025421) (lf 68723839311925) (lf 1630375) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 30239724199943) (lf 5436448843) (lf 3227907)) (node (lf 95667109314694) (lf 97318524510351) (lf 1745045) (lf 3350935)) (node (lf 963853893275631750) (lf 3825655859) (lf 139103053766861) (lf 3162487)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 1071986469458690250) (lf 11677319203))) (node (node (node (lf 1138699) (lf 1597552) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 14832738445) (lf 3490065)) (node (lf 7674638256168252850312) (lf 62126769446959) (lf 118211594469526) (lf 3342663)) (node (lf 720660063086346376) (lf 35737953558569) (lf 15101321435) (lf 85771570872336)) (node (lf 4362346521) (lf 106115489988768) (lf 139104127393965) (lf 1335397))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 8633859947400709554314) (lf 62128917192781) (lf 3522847)) (node (lf 14161207443) (lf 1466419) (lf 1558296054712647706) (lf 3359067)) (node (lf 6107127819) (lf 103916399583387) (lf 123709958095008) (lf 10200834072)) (node (lf 123708011454621) (lf 827477) (lf 7718199347) (lf 11677769774)))) (node (node (node (node (lf 1006706695) (lf 117660227125306) (lf 1006706695) (lf 1006706695)) (lf 434217) (lf 6107521035) (lf 208915598770236)) (node (lf 1140973575) (lf 12684992653) (lf 133605361344659) (lf 3326257)) (node (lf 3691175943) (lf 3825639475) (lf 68725718605853) (lf 3244397)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 130857051930790) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 11745419399) (lf 5436448781) (lf 3416479)) (node (lf 82209907429036952849072140) (lf 1071953480082866342) (lf 5973401623) (lf 3473729)) (node (lf 31337759301641) (lf 3691405351) (lf 123709890928797) (lf 3342711)) (node (lf 1288047087359016974) (lf 139100905906333) (lf 1071985919098699946) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 16913031292) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 183623811153990) (lf 3162391)) (node (lf 1812127763) (lf 62125695672337) (lf 48934106603545) (lf 3359055)) (node (lf 87971199090824) (lf 35737953443865) (lf 1843297) (lf 102264245534736)) (node (lf 6510092321) (lf 12953452704) (lf 138554371571884) (lf 16241279011))) (node (node (node (lf 24740957921293) (lf 15033303136) (lf 24740957921293) (lf 24740957921293)) (lf 3288703019) (lf 15034097868) (lf 3260709)) (node (lf 7748434236364146507923) (lf 63225878437907) (lf 121510733439131) (lf 3539291)) (node (lf 120407060603027) (lf 103366643761306) (lf 1859683) (lf 102264782405656)) (node (lf 123708011454609) (lf 1745101) (lf 16309182643) (lf 138550143057966))))) (node (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (lf 1008911880453030032) (lf 12027664485213765386246) (lf 1990837)) (node (node (lf 112710479093899) (lf 16912449637) (lf 112710479093899) (lf 112710479093899)) (lf 7315267629) (lf 63228026200147) (lf 3326247)) (node (lf 99516339658901) (lf 102816485367955) (lf 8191345281055680184474) (lf 3490145)) (node (lf 120409073868939) (lf 35738222026781) (lf 827491) (lf 119856968712216))) (node (node (node (lf 2617368583) (lf 12483166266) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 129206375243915) (lf 16980353213)) (node (lf 122887) (lf 26941189349391) (lf 5973385299) (lf 3211577)) (node (lf 118207768879251) (lf 4094074901) (lf 68725987057693) (lf 3441009)) (node (lf 121508719730843) (lf 103916399665309) (lf 1630362445917470762) (lf 119857237147676))) (node (node (node (lf 22541666164743) (lf 14631329882) (lf 22541666164743) (lf 22541666164743)) (lf 3825606697) (lf 14832738507) (lf 3383707)) (node (lf 114910844559503) (lf 1450033) (lf 12617969311018801217558) (lf 3195205)) (node (lf 84626873552489231146975240) (lf 12282380454) (lf 139103053652125) (lf 3391869)) (node (lf 157231907782670) (lf 35738222010417) (lf 68727060930637) (lf 1597603))) (node (node (node (lf 10403029131) (lf 14362214486) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 6510223437) (lf 3391773)) (node (lf 82814444134824463330082835) (lf 106114751783085) (lf 53332287234073) (lf 3162451)) (node (lf 6107144219) (lf 33539064422427) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 35736342700049) (lf 811075) (lf 202317723697200) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 811043) (lf 5973286983) (lf 138554707181748)) (node (node (lf 112711552868493) (lf 16241279088) (lf 112711552868493) (lf 112711552868493)) (lf 11879686315) (lf 120410953392339) (lf 3326251)) (node (lf 1237015) (lf 133603213631667) (lf 999919527894007962) (lf 3309923)) (node (lf 981886983818403978) (lf 68723570860077) (lf 1859751) (lf 10201464856))) (node (node (node (lf 79187223900077411688054791) (lf 13087801408) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12081004706) (lf 1053954476615417994) (lf 3162371)) (node (lf 79174434898054) (lf 1360113478899384334) (lf 1745107) (lf 3506491)) (node (lf 118209782145171) (lf 1548469) (lf 123709890977949) (lf 3539313)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 130307900137643) (lf 10469900316))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 15906513101) (lf 3457291)) (node (lf 7674566190327676371080) (lf 26941189333009) (lf 122609976533143) (lf 3342661)) (node (lf 84122774184073) (lf 100617260679318) (lf 9298167940976811278492) (lf 3539325)) (node (lf 4362346525) (lf 1441187618913386528) (lf 139104127639757) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 7584096337) (lf 3440927)) (node (lf 14161191059) (lf 97318457409680) (lf 51133398212635) (lf 3178841)) (node (lf 3959644179) (lf 1414162721943142426) (lf 123710025113761) (lf 133050571571216)) (node (lf 123705863938201) (lf 1859779) (lf 1990771) (lf 117659421818926)))) (node (node (node (node (lf 1597587) (lf 105565599039546) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 6107537483) (lf 205616325509174)) (node (lf 1171471) (lf 12685025453) (lf 133605361377491) (lf 3506479)) (node (lf 5838675991) (lf 8929043885775664726162) (lf 68725987057755) (lf 3457387)) (node (lf 51131384569883) (lf 35738221912093) (lf 16040878279) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 12885729344) (lf 13355786375) (lf 13355786375)) (lf 10846928731713944436742) (lf 6241755211) (lf 3293443)) (node (lf 1187857) (lf 97318524477583) (lf 1761367) (lf 3375425)) (node (lf 963870385950048390) (lf 31339772698647) (lf 121510733389981) (lf 3211639)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 1071986469458690218) (lf 11678277678))) (node (node (node (lf 5033271307) (lf 16241279043) (lf 5033271307) (lf 5033271307)) (lf 58827026554891) (lf 15906480269) (lf 3522833)) (node (lf 7674638256168252833928) (lf 62125695688721) (lf 122060220711062) (lf 3195211)) (node (lf 87971199107220) (lf 35737953558553) (lf 15101321431) (lf 10939924496)) (node (lf 6509830169) (lf 12953551024) (lf 138554371817676) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 62128917192777) (lf 3178789)) (node (lf 12013756563) (lf 32439284441139) (lf 1558296054712582170) (lf 3391835)) (node (lf 6107389979) (lf 102816351084699) (lf 1013431976714698912) (lf 10939990040)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 1666395090623021106) (lf 128654538260526)))) (node (node (node (node (lf 1543577607) (lf 119859250413626) (lf 1543577607) (lf 1543577607)) (lf 827433) (lf 7181262859) (lf 208915598639164)) (node (lf 3154255887) (lf 15906349229) (lf 8043744303020015894674) (lf 3162419)) (node (lf 5838659591) (lf 4094074931) (lf 68725987057749) (lf 3309933)) (node (lf 103914654638235) (lf 106115557187765) (lf 1925227) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 12282290311) (lf 7315628109) (lf 3449251)) (node (lf 82209907429036952849072136) (lf 8781442908838841073806) (lf 5839151175) (lf 3506497)) (node (lf 48929945346057) (lf 3691405335) (lf 139103322218701) (lf 3449251)) (node (lf 1288047087359016974) (lf 9298023808194401697964) (lf 1941613) (lf 12483584058))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 183623811153934) (lf 3211543)) (node (lf 3422740499) (lf 62126769446953) (lf 53332287348809) (lf 3408207)) (node (lf 1269787) (lf 11511056563710617616424) (lf 53332555800657) (lf 105562780467216)) (node (lf 53328528777241) (lf 1597507) (lf 1958123) (lf 16241680498))) (node (node (node (lf 9887797121271134789642) (lf 133055940280416) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 14027423888) (lf 3309861)) (node (lf 29138736029715) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3318163)) (node (lf 102814874558603) (lf 102816283967642) (lf 13060772240729089523746) (lf 105563317338136)) (node (lf 864779649611399312) (lf 14228750530) (lf 133605898215603) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca44ac49709a1 0x173244bc76905ae 0xb843f448998b12 0xb543af489b85ae) (w 0x117244ec89b0eb2 0x27c156489f88de 0x228e3a8866a9143 0x229e0e088a58d6e)) (q (w 0xf3a454c7510d6d 0x5dc0e048ab914a 0x1b0632286c0915b 0x19cc1e886430d7d) (w 0x22c60bb8820915f 0x15a2459c7510d21 0x228c38048b583ba 0x1aa245cc1c5116f))) (q (q (w 0x22a434848bb8ea2 0x22fe24b8504917b 0xffa460c7510e45 0x191433a48c388b2) (w 0x1b2439c871c8ceb 0x19522e6c3f70b9a 0x9b416246558e12 0x57c126837c918b)) (q (w 0x19ac34881c3055a 0x8e41a646918c8e 0x23264598722918f 0x1eba465c2d507a1) (w 0x19c2466c8730a32 0x1eba467c6950e56 0x4941a448d1870e 0x2356087834891a7)))) (q (q (q (w 0x77446bc1770385 0x236e12a82ac91b3 0x23760ee81d90ed1 0x237e10a83130031) (w 0x19dc34fc7410d3d 0xf2a470c22705fe 0x1c42dc48e38712 0x233c0e148e58582)) (q (w 0x75c08a81c491cf 0x23ae45d86b691d3 0x20cc41a852d107d 0x23be2aa857491db) (w 0x23c61e788a50389 0x23ce3a387490e05 0x23d642187cb0031 0x1c1a47bc6470e89))) (q (q (w 0x23ee35f88f98e12 0x1cac37048fd8ace 0x23fe38486e28dc3 0x18fc35149018d2e) (w 0x1a8e47b866a8c7f 0x6fc47bc8b70acd 0x1d1c3a486b8837f 0x5f40c080189207)) (q (w 0x241e3a886f4920b 0x190c35749098e02 0x24363a486aa9217 0x242c37d490f8cda) (w 0x1efc482881e9217 0x1f3c00c49059036 0x5ec0bf87cf908e 0x1d12482c9050306))))) (q (q (q (q (w 0x217400c4911920e 0x1f0c00c49138fc6 0x212c00c47c3905e 0x1efc00c47d38fa6) (w 0xa5c1e047bf9036 0x1b3a48ac3d907ba 0x245e34083f70c76 0x246629f853b07fd)) (q (w 0x1a5248dc23b0579 0x1af415786958c82 0x63c007818c923b 0x4c00b8188831b) (w 0xfac1f68504831f 0x1a863a886a0923f 0x1baa376c73f0dd9 0x230433546eb8ea2))) (q (q (w 0x17b4322872e8cd7 0x248e30a88009243 0x1eec00c49259062 0x191434c47bb900a) (w 0x24a613082c0924f 0x2052495c2e707b5 0x8ec1a7492d8c2a 0x24c629a83fe925f)) (q (w 0x1d1a375c6eb0e01 0x190c33947478e92 0x1a9c3a186789267 0x1c1c2b34935844e) (w 0xb9c11749378c86 0xabc32186969273 0x1f2c11746738ce6 0x24ee36283f68f97)))) (q (q (q (w 0x1a023f1c7e3045d 0x1b3c31dc2270c76 0xb12192c3f7064a 0xa3c1bc468180da) (w 0x8ba49ec3a107ae 0xde249fc2110c0e 0x1c024a0c37b00e6 0x159c15789439166)) (q (w 0x1fcc13587d2928b 0x252624c84d2928f 0x13624a5c26d0579 0x16e24a6c3e907da) (w 0x184441e494f84da 0x185440549519062 0x1e3a4aac86112a7 0x160c2db49578bda))) (q (q (w 0x256e48e83ce92b3 0x1b724aec23b0585 0x2586380895f8ea2 0x1d2437b496388c2) (w 0x259e2c1860092cb 0x11844b4c6e10ce1 0xa5c197822e92d7 0x84410a834692db)) (q (w 0xf641ee896d12df 0x7124b8c1fb12db 0x1b8c230497392d6 0xca41a346438c86) (w 0x25bc11d89390dc7 0x25be11d82c49273 0x25d61c483870f65 0x25de3d883871051)))))) (q (q (q (q (q (w 0x25e63cc839b0ff9 0x25ee1f483ef0b39 0xd824bec8af0389 0x1a041be4935926a) (w 0x62340c62b04d6 0x4324bfc7b70fda 0x14dc0d849818656 0x1ea40b3886c9307)) (q (w 0xabc46781c4930b 0x262624984d2930f 0x262e1cf830106f1 0x2636092830d0691) (w 0x17b44c7c6410e51 0x220428e886c9323 0xa7c2dc49938f52 0x1d4438949958522))) (q (q (w 0xe4412a836c932f 0x266e16983d09333 0x1c4a4cec8c90bcd 0x240c1e647139182) (w 0xf34475836a933f 0x268e3a0862e9343 0x269611380050cee 0xdea4d3c24f04ae)) (q (w 0x1d2439849a98702 0x26ae12a82b08e63 0x26b615688bd079d 0x18be318862f0009) (w 0x9da318c7470e49 0x1d2434949af851e 0x23ac1b649b18d56 0x191632286b09367)))) (q (q (q (w 0x16f2358c8bb0e89 0x1b724dac07300ea 0x190435e46dd9182 0x2306258854a8c83) (w 0x24c2320c6410e51 0x267415645318a62 0x24c639587168e53 0xa5c16049b78d5a)) (q (w 0x9542d449b98522 0x26de4db836c9377 0x128238ac7490e29 0x1aac1b649bd895e) (w 0x18a231ec63d0702 0x232415649bf8b7e 0xfac1f6850e9193 0x1b143a086e69383))) (q (q (w 0x1fe4169876c8dcf 0x271615282d51387 0x18824e1c89d1385 0x125c28749c78b82) (w 0x272e2e085ea9393 0x1e7a4e6c52b07fd 0x8b417949cf8722 0x274e12a881693a3)) (q (w 0x27324eac4ad07fd 0x248434c45298a52 0x1e0c3bb80188d33 0x191c3a286208eef) (w 0x144d186c48c8f 0xbec4d2492187ee 0x12b42ba49a385ee 0xc3c1a749cd89a6))))) (q (q (q (q (w 0x15e4226857493af 0x276e187837e93b3 0x89a4eec3a106f9 0xa5c1ec4917922e) (w 0x177c43249df87ba 0x217c0b687a493c3 0x15341fe854e93c7 0x153e23c85688a9b)) (q (w 0xd224f2c7090e59 0x125c26949e7861e 0x1254258850893d3 0x113422a80d093d7) (w 0x25662ef895893db 0x15924f7c2eb0581 0x111c28449f1916e 0x45c0e049f38a1e))) (q (q (w 0x27de187860093eb 0x70a4fcc7490cd9 0x7641b589fb921e 0x11ec2bb49fd8712) (w 0x107449049ff83fa 0x243c1b64a01882e 0x28160b289f51407 0x14242828075085d)) (q (w 0x28261cd83cc940f 0x15cc2ba81f308fd 0x191c37a4a0b87fa 0x1692506c4f10c8f) (w 0x12f42b24a0f8b82 0x284e0f683d89423 0x1bda50ac3891029 0x13dc45686f793f2)))) (q (q (q (w 0x59c27b49f982ee 0x1cac37c4a178836 0x106c2d584f10e2e 0x64130822e8e2f) (w 0xcbc1bc4a19847a 0x22dc2b44a1b865a 0x11c450fc1c3143b 0x5940e04a218142)) (q (w 0x1d4c0e687729447 0x34c0188052944b 0x145c27b4a2781ae 0x13d448485649453) (w 0x28b62e785b49457 0x17aa383c9e50e0d 0x11bc2b349e588de 0x28c61c0837c945f))) (q (q (w 0x1792519ca1d0381 0xebc3cc4a3588de 0x28e61d18a12946f 0x284a367c6cf07ed) (w 0x23cc30d4a3b8772 0x28fe13888de947b 0x2822520c8b70381 0x134a521c70b0d82)) (q (w 0x1592522c4d10082 0x1c1c2b14a439486 0x7ec1ec4a478bca 0xe441bc87e69493) (w 0x1b742f24a4b8702 0x293e237889f149b 0x72416380d30eb1 0x70a05cc0970172))))))) (q (q (q (q (q (q (w 0xcb411748b7916e 0xffc2e985830c02 0x29463f687b70c0a 0x702529c9090acd) (w 0x113c2b94a558242 0x7e43bc4a5788a6 0x1c343a086c494b3 0x3d41a446c587ee)) (q (w 0x29762ef862c94b7 0x181c1ff85d3045d 0x29443f687b7095e 0x1b2636483f694a3) (w 0x297e2f286310c35 0x16e2530c1770fcd 0xdba531c24d082a 0x13c0674a6582ee))) (q (q (w 0x108c295850494cf 0x29ae0f9875894d3 0x15ea536c17709ed 0x29ae232847314d6) (w 0x159a366c6cd07ed 0x284537c45f12c2 0x1f9a538c47103b6 0x28de0bb8167146e)) (q (w 0x15a2373c6e707ed 0x1c2437d496392c6 0x1c260c3850e8df7 0x1bd61e688a90de9) (w 0x16dc2da80770859 0x29ce20a85b49153 0x29d61b8829104e5 0x1fb421685550c59)))) (q (q (q (w 0x270a53bc3fd00ee 0x19b41e789f514b2 0x1aac3a887490d6e 0x5dc1c4836f0d52) (w 0x7241eb87e70fd2 0x8bc2bd828f04ce 0x1ff42b985570fde 0x111c22287f10c52)) (q (w 0x1fb453b83ff0846 0x29d419682f5049a 0x18042ef85b500ee 0x1edc52889590b06) (w 0x1aae358861e8d53 0x1f9c3f4838906d2 0x8bc147826707ae 0xcb417a824d0f6e))) (q (q (w 0x29d431487fd0a2e 0x1edc4ac860100ee 0x1fc422386a90fe6 0x1fb430283ff0846) (w 0x177c52885830b6a 0x1fa40fe87588d53 0x1ede05081c28ea3 0x29661a4803f068d)) (q (w 0x2844b5c96b0385 0x2606076898094eb 0x90218cc2150631 0xfb424f42418422) (w 0x161610b8584893f 0xc5a205c3e90815 0xfb42514317842a 0x9ce10982728947))))) (q (q (q (q (w 0x9d213bc21304ed 0xfac21642758426 0x12861f684a0885b 0x9e218ac2150629) (w 0xfac21742798426 0x10ae1f5842a885f 0x2722218c3eb0861 0xf144e149c98ab2)) (q (w 0x26f61f689bc9387 0x15ca4d7c213135d 0x82c12d4a778aae 0x101e1f0840684b7) (w 0x972210c3e30841 0x83417f425d8416 0x172e2c485ca85ff 0x962246c3e50919))) (q (q (w 0x82411b42598416 0x16061078580846f 0x2622107c20f0afd 0x834470457f824e) (w 0x282e29e8a0a91c3 0x269a50cc2131431 0xf8c50049a78416 0x18de31b80049403)) (q (w 0x1231cc6390009 0x18d400246338c66 0xbe324802e800b 0x39a032c64f00c9) (w 0x19dc11340e78cb2 0x192633c82268c6b 0x89a327c67b044d 0x19fc11346598cfa)))) (q (q (q (w 0x19de36383f6844f 0x185a1fbc6cb07ed 0x1cdc30b46798e76 0x19f639e86168cf7) (w 0x199a30bc7350c2d 0x1cfc33046678e92 0xbe39f802e8cc3 0x194a073c73f01cd)) (q (w 0x1cac03246538e56 0x195e361865680cb 0x19a2331c6c30cc5 0x1d0438646698d86) (w 0x1b0e3a086d08cff 0x1a0a32ec7410cb9 0x1d0434446838e82 0x185e3a086168d13))) (q (q (w 0x18ca363c7430dad 0x1d0c32446338e86 0x19de3a186768c93 0x193a002c7390009) (w 0x1ce4364464f8e72 0x196639086588d93 0x18da1fbc72107ed 0x1bfc36646378dfe)) (q (w 0x193635a864c8d97 0x196a328c6b50ca1 0x1ad4343465b8d6a 0x1a3e35a868e8d0f) (w 0x1aca34ec6b50d39 0x1ad431c46b38d6a 0x84610880188c73 0x62115c22b0031)))))) (q (q (q (q (q (w 0x84c00c4217842e 0x85610a80188427 0x62114c2290031 0x1f5400c46b58f8a) (w 0x1b463ef80188d9b 0x6236bc7db0031 0x1f5c00c46ff8f2e 0x663ab80188e1b)) (q (w 0x8ba005c00b045d 0x5411740118022 0x8be3e3822e802b 0x83a2c0c3e70b01) (w 0x161c2c0420f87ce 0x83e2c3820e8b03 0x1ad210bc3ef042d 0x213436646b587be))) (q (q (w 0x1b4642c86d08d9b 0x1bfa36bc8550dad 0x214438646ff8f46 0x663b180188e1b) (w 0x2882390c1cb1409 0xd24120472b83b6 0x3d407d840b0b3a 0x10b41fe849f0012)) (q (w 0x1dc52e85570aaa 0x160c4ac85df0b6a 0x1b7a39aca510d52 0x24341b5473792ca) (w 0xdac358861c8e73 0x4400582148e77 0x1cfe20d84f88e7b 0x27e23a0c3870799)))) (q (q (q (w 0x1cc13a47438836 0xdec14882748e93 0x3c07c875786fe 0xd9e1b385a88f2f) (w 0x1f161e786410bd5 0x19b23e3c6f70385 0x12bc30047398e72 0x150450b87988fab)) (q (w 0x1f5e2aa87f10a22 0x118c3edc9690385 0x1e6405081670fbf 0x7240fe81f50eb2) (w 0x288637b84f8940b 0x71408f811b0c71 0x29ee1cc863a94f3 0x13da53ec979079d))) (q (q (w 0x14740b686211222 0x100c4904a7f8722 0x19041e74921880a 0x18141ff4a818712) (w 0x285a542c7ed1507 0x263c2f54a878a3a 0x1d42545c4731513 0x70c31080a10736)) (q (w 0x1bf448386750e8a 0x7242e08167142e 0x15043cc851113b2 0x226a546c7f90ea3) (w 0x2a1c2f5879903ea 0x1b7c4af89650e46 0x1fe42e080a108be 0x15cc232847b0eb2))))) (q (q (q (q (w 0x226e20d89d9151a 0x25e428e8647142d 0x2a12323c6190f32 0x226e39a87f71136) (w 0x9343f2830f1495 0x1f9c2d486150c42 0x241c53f89310e8a 0x1f5c3cc89798df2)) (q (w 0x155c3f785110a82 0x25e450b47d78836 0x29324bcc41b0a3a 0x7cc2bd4a4b8b82) (w 0x117c050875908f6 0x25e43cc8a6b1496 0x1fbc54285c10fae 0x1fdc44d841b0aae))) (q (q (w 0x283a3ebc7f90e6a 0x15f4300489b8afa 0x292e11f834c92f3 0x1fa2535c6310c39) (w 0x27ec1b646478c8e 0x1ba631c86e893f7 0x4400a800b12fd 0x2a3e23985ea951b)) (q (w 0x1f5e3eb86030ff9 0x2843edc7db08bd 0x28423987da9523 0xbd424189789527) (w 0x2a560b389f492f3 0x29fa54bc58f068d 0xd2254cc5c10836 0x8fc4bf4a9b85ea)))) (q (q (q (w 0xe943144a9d868e 0xf744ef82ee953f 0x164c2fe83469543 0x141430a87e50c5a) (w 0x2a8e2aa852b088a 0x11cc552c5c10bc9 0x714338898f0ff2 0x7ec3bc81170142)) (q (w 0x1d6455185770392 0x1fdc295855513fe 0x57c0f389f48aef 0x7240f78a7c93ff) (w 0x19d44ff877913b2 0x17042f5872f0d82 0x1d6428587f91386 0x1fdc232847b088a))) (q (q (w 0x15cc3fe852b0aaa 0x14ac2aa85770fd2 0x111428245778ffa 0x14ac2aa8a77092e) (w 0x1fbc301857693ff 0x1cd43eb87f113fe 0x102426c4577950a 0x1f5e3a3861e8e6b)) (q (w 0x13d253ec48b1401 0x240c30f4a859222 0x2a9e3eb866c9547 0x28362e0841b1419) (w 0x1fba554c5910c59 0x2ab62ab8aab8c22 0x2abe3f684b107fd 0x187a558c6f709e9)))))))) (q (q (q (q (q (q (q (w 0x2a161c8816d150a 0x13c2559c6e108c5 0x22941e64ab58836 0x117255cc1c1156f) (w 0x191a55dc5e50dba 0xa542ee464783fa 0x43c26b4abd8b7a 0x2b0601d8210957f)) (q (w 0x1c7a561c2f511a9 0x2b1614585cb0d96 0x134c52280f112fd 0x3c403a897e958f) (w 0x134c52285050a12 0x1eda565c48f1593 0x14745424acd82ca 0x2b3e3a3861c950b))) (q (q (w 0x15dc3fd8aad0ae9 0x2ab452e4ad1955e 0x2b562bb8ad38ff6 0x11fc50585c10c8d) (w 0xffc55785730ff2 0x1ff2323cad10fda 0x1fb41ff86470c12 0x1fc456a8aad0fee)) (q (w 0x142a323c5770ff6 0x2b2c5554aad82be 0xffc55786470aaa 0x191e2bb87fb0fda) (w 0x187a557c48309a5 0x19042f64ad18a3a 0x13d256bc3d115ab 0xf6256cc1670a3a)))) (q (q (q (w 0x7743f48adb8772 0x1b9e373848c95bb 0x227c56fc029080d 0x1b52570c46f08be) (w 0x122c02c80290c72 0x13dc44f845f15c2 0xffa02cc46f09e2 0x18a42a2c5450a8e)) (q (w 0x1e643f483b915c3 0x2b8e3f681d103ba 0x59c51b8ae10f31 0x2b9627b8a378fda) (w 0x120c2da841509e1 0x2b9e35485830bbe 0x25943818ae30acd 0x117c56f845c95c7))) (q (q (w 0x2ba60f483cc95bf 0x2bae200848309a1 0x128a576c89f09e2 0x2bbe26b84d101ea) (w 0xdea578c71d0b95 0x120c27a4af3865a 0x74456e879895eb 0x8fc2ce4add8392)) (q (w 0x160c2da4af78812 0x135a57dc5df15f3 0x9431c4afd825a 0x2bfe230845d00ba) (w 0x1aa2580c449085d 0x1aa63f683ff092a 0x142c24c818112fd 0x42581c5590a0a))))) (q (q (q (q (w 0x1742104b058762 0x33a583c46108ba 0x4c439a4b098896 0x2c2e24c897e8e6b) (w 0x2b22586c001080d 0x1aa2564c559092e 0x105422f46a98846 0x177c5288af8961f)) (q (w 0x2c4e1d2837c9623 0x160c57c84471151 0x2c5e20484d6962b 0xdfc1be8329062d) (w 0x2c6e47b81c09633 0x9c458ec17f06f9 0x1282590c97f163f 0x1e5a591c50b01f2))) (q (q (w 0xe0430f479781f6 0x16d413385dc964b 0x99c1be4b278b7a 0x142a595c3a11653) (w 0x259456c4b2d882a 0x10bc2854b2f8cda 0x2cce18783469663 0xffa558cab10381)) (q (w 0x1fea59ac5370a66 0x1a2c12d4b378c22 0x1b742f54b398c9e 0x23cc3104b3b88be) (w 0x2cf629383910ace 0x2a9259fc46f0ff1 0x159c3828b41931e 0xffa5a2c5111687)))) (q (q (q (w 0x4c458b4b478846 0x147c26d85629693 0x29742ac8aaa8ac7 0x1e62555c7f10ff6) (w 0x2d2e3f681d1166a 0x18a2591cb230a09 0x13425a6c5d1132a 0xffc20084251616)) (q (w 0x2b2c5818415149e 0x712585c5590fda 0xf3209fc0bf027e 0x2c2c3cc4b4f8712) (w 0x1f945a485670a4e 0x18443f785590c26 0x2c2e3fd87fd08de 0x135c5a8c5950699))) (q (q (w 0x75c3bc8b53825a 0x1c144c785e496ab 0x184c3f28b551616 0x11bc30887ef0ab2) (w 0x1422585c7fb0ff2 0x25fc24c8b5782fa 0x2c0e2ac8b03084a 0x1ff43fc85c11615)) (q (w 0x2d661c483ce9617 0x1fcc3f88b0b0fed 0x10945634b0b9556 0x2b1e2ac85050a12) (w 0x29c5adc2fd1349 0xf340e1836b063a 0x2d7636086750c8a 0x29c2fb82f916b5)))))) (q (q (q (q (q (w 0x11bc44f84610b42 0x14c06645a18b86 0x135c096820316b7 0x1b9439985a10802) (w 0x1f9c16f816516ba 0xa741d687e9113a 0x182c1c08a8d076e 0x16fc2e182c70c52)) (q (w 0x1fac3fa85e50bda 0x1e643f9846f0f6a 0x43c55484d68b43 0x1cbc3f386751446) (w 0x142c03685a1030e 0x12644bf8055084a 0x2c0c3cc8ac70906 0x2d2456587ed07fe))) (q (q (w 0x1fe43f9855916aa 0x184430987ef0fca 0x2c2c55587f70ff6 0x2d143fc45a18fe2) (w 0x1ff43fb8b3f1696 0x1fb455585a10a62 0x28b22d0c7f30fe2 0xeb431445c38846)) (q (w 0x3dc18b47338ba2 0x2aa61bc8a2d86fa 0x1eda563c55514b9 0x17943978acb8cea) (w 0x11143ac850b02be 0x15d40e4864708f6 0x1fdc2e0857308ca 0x15543fc87fd1556)))) (q (q (q (w 0x191a555c5a10fe2 0x16843f88aab0a56 0x7fc1db8a8c8a57 0x10043f284d7025a) (w 0x57c0cf8a750c26 0x18a42858b230c16 0x11ec22784450eb2 0x15d40e487fb07fa)) (q (w 0x14ac296857308ca 0x191c2d087f10aaa 0x2844be452b8b42 0x2aae186834e8b43) (w 0x12bc581c59509a9 0x2c82585c12d069a 0x187c098812f0702 0x184c3f2848309aa))) (q (q (w 0x5dc20087990fce 0x13c427b889f02ce 0x1c04483895f0a2e 0x1352590c7030e8e) (w 0x70427a810f0906 0xe9c180837a967f 0x1f9c1338a8d168b 0x57c0b381770f32)) (q (w 0x16e42da858d167e 0x28f42df8b21082a 0x1c2c3808675120e 0x1f9431585170ace) (w 0x14ac3fc846f0c26 0x183a3f3c7fb0ffa 0x2c2c5098b21865e 0x7443bc87e90f32))))) (q (q (q (q (w 0x1f943f381d703ba 0x297459b87ef0c26 0x18a23f3c7fb0fe6 0x2a325a5c5d1077a) (w 0x14643cc8b4b0c16 0x16fc2f24b558a22 0x10542c685b496bb 0x177c51b8b3f09ee)) (q (w 0x1c04483870b0cea 0x159c382898f16ba 0x2cdc3f78b5515ba 0x1fe43f9846f0a56) (w 0xff432347e78fce 0x11142238a76946f 0x2a0654085ec95bb 0x1f9a59bc55714b9))) (q (q (w 0x170452f47e795a6 0x2cfe3fc8ad388de 0x2d7628b8b558fee 0x28f42b34b5f8a56) (w 0x1fcc5af87fc96c3 0xef45464b5f8fce 0xdf45304b638776 0x17c412684f902be)) (q (w 0x241c4cb85a50b52 0x106c2df85e50e46 0x1fe423787fb0fee 0x14643cc8b630c52) (w 0x241c02c45f18a22 0x291c391840f12be 0x11bc20d8a4f0bca 0x16fc5718ae480b3)))) (q (q (q (w 0x1fe423785f100b2 0x1fec3da87eb0c22 0x14ac3f387f70836 0x18a202ccb5f0fe6) (w 0x119455d45f18baa 0x1d445778a770802 0x170430887ef0aae 0x13ac3fd86470ff2)) (q (w 0x14ac3f387f70836 0x1d463fe8059146e 0x1c8c2f68a051139 0x11ec200845d12be) (w 0x29dc2ba8aef08ca 0x246430887ef0aae 0x1fec3f687f90c8e 0x1f9c3fb841b09d6))) (q (q (w 0x1d4402c8a370a56 0x121e2438a7c80b3 0x159a295c90909ed 0x1c0c22f85ed0172) (w 0x112c22286e1131e 0x105445486f912ca 0x2c445288ae708de 0x1fb42c185df0ff2)) (q (w 0x1643fe851709d6 0x191e4cf861e8173 0x1d46187826706f1 0x1802354c6a91621) (w 0x1aa43f847b5893a 0x180c02c87f30172 0xe2437a40b980b2 0x1bd638385668d53))))))) (q (q (q (q (q (q (w 0x1ff23f3c4a709e1 0x241c57648a996ba 0x180c02c499f92be 0x22a605c87f31152) (w 0x1602502c1150381 0x283c20186c58d8a 0x292a201c5c11576 0x23e438c4a378252)) (q (w 0x14445aa87fc948f 0x17ec2ce4a4f9592 0x8fc1a683470082 0x18ac0c0817d12fe) (w 0x105428885050a1a 0x149c29187990806 0x17bc3f587f5167e 0x158c391899700b2))) (q (q (w 0x17042f2872d11f2 0x2a72201c7f908de 0x5341a445638302 0x158c0db81b50216) (w 0x2442fe861d0702 0x2a3428885270f32 0x1c943a38607167e 0x1fb424a83ff093a)) (q (w 0x1fe423785c10bca 0xdea201c0590806 0x100c3f24563861e 0x16452787ef0c2a) (w 0x1fc430187f70ffa 0x1fcc02c80b91152 0x100e2378aa48173 0x1c96133899506f9)))) (q (q (q (w 0xf5a396c08b0199 0x15dc05c47998742 0xe44568405980b2 0x1fb659083d88173) (w 0xffa3fac29504e5 0x2cd428547f78c12 0x22a60bb81c68ff3 0x3f2527c10f0389)) (q (w 0xb7c31d4105820a 0x57c0e14a5185b6 0x29f609081c494c3 0xf62546c31d11c1) (w 0x4bc2694a9d83e2 0xca418a4abb8936 0x2b8e189837e9593 0x15a2572c6f7038d))) (q (q (w 0x2d5a573c5e50e0e 0x1c1c2f64aed893a 0x2cfe23c854f1623 0xdb25aac8df06f5) (w 0x45c0e2490b9216 0x2d7617a834696af 0x1c624fcc11513f1 0x1f1c5434b5f91fe)) (q (w 0x2d963e38a1696c7 0x15a25b3c2c707ad 0x11bc2f64b119622 0x2dae0b684f496d3) (w 0x8425b6c8f9145d 0x28ba5b7c03f01ea 0x12ac1924b718a4e 0x6641238285087a))))) (q (q (q (q (w 0x12ec2b442858336 0x149c521432588c2 0x12ae3858566887b 0x290e28b88fd16b1) (w 0x13da5b9c5830b79 0x19044e54b758836 0x2de620d880896ef 0xab25bdc2870c41)) (q (w 0x5cc31c48bd917a 0xe541e64b7d82de 0x2e061ca861e96ff 0x2e0e16482cd0c69) (w 0x2e160b881750c6d 0x13ce2b3890909e5 0x2e1e2a0853d07fd 0xd6c1e64b898ae6))) (q (q (w 0xb341134b8b8706 0xca41bf4b8d8592 0x443dd4b8f86fa 0x11c43ad4b91802a) (w 0x2e560c1837c9727 0xb0a5c8c00b1721 0x1c0445a4b97815a 0xb0c4d782c49733)) (q (w 0x142c07c8504935f 0x2e7620d85aa9737 0x15945cfc90909e1 0x16dc224842c9743) (w 0x258422f4ba38b7a 0x2e96189837a92c3 0x2e425d3c3b107b1 0x6e25d4c3b50762)))) (q (q (q (w 0x18a25d5c1b501d6 0x2af25d6c2970536 0x1ed255ecaf90b06 0x2be640287bb11be) (w 0x2ebe1be80f706f1 0xdb25d8c1670385 0x1ac44e34bb38702 0xaba358c3911332)) (q (w 0x2ede4938bb58462 0xaba4dbc9b70b55 0x95446446998d32 0x26cc1e748c99396) (w 0xa5c19483c29367 0x2eee07982149773 0x2ef6300832d0629 0x18022e2c5c50c39))) (q (q (w 0xcb43004bbf892e 0x9fc4d24bc1892e 0x2f0418a86009787 0x9ac58c4bc1892e) (w 0xb845bb8b589633 0x2f1611d834c96ef 0x2f1e10982110589 0xf3a5e4c2410b39)) (q (w 0xda20f0c38703c2 0x1fd42da4bcb9362 0xb5c3ae47f58b7a 0x2f3e53585e6979b) (w 0x17725e8c6271641 0x2f2c1584bd3853e 0xec01e859c9797 0x2f5e1698b5897ab)))))) (q (q (q (q (q (w 0xda45aec23116b9 0x249c3228bd98556 0xbdc1c6836897b7 0x2f7e2dc887097bb) (w 0x1ee03d807d1349 0x1f62db84490b79 0x1ca25f0c47314e9 0x11cc2f6472985aa)) (q (w 0x2b9e2378ae697c7 0x15a25f2c4730ed1 0x2f9e237896192c2 0x1d7a5f4c2d512f9) (w 0x1eba5f5c83503b6 0x21825f6c82702ca 0x149c2b24bef8c2a 0x202430a885e97e3))) (q (q (w 0x2fd6237845e97e7 0x1f42db8bd306f9 0x96431b868c97a7 0x1dbc175883c97ef) (w 0x4400586d097f3 0x2ff6173800a97f7 0x1efa5ffc2e70e79 0xb02600c0110016)) (q (w 0x1cdc22f4c038bc6 0xaf40368ac0980b 0x546004ac18582 0x301e11782129803) (w 0x30261be8baf1581 0x12b42514c0b84be 0x1b7422f44fd89fa 0x303e20d8c0d9396)))) (q (q (q (w 0x543e14c1188e6 0xd3a609c00b0022 0xdea60ac2390252 0x26ba60bc37f0522) (w 0x160c2ce4c198bc6 0x30761d68aa89837 0x10ba60fc4ad093d 0x176a610c50f13e6)) (q (w 0x12c43148c23852a 0x98c4d74c2587fa 0x17442db4c27858a 0x145c28c87b29853) (w 0x1bd637a85ec9857 0x1e72616c46f0ad1 0x117a617c8210a32 0x106c22e4c3192be))) (q (q (w 0x30d620d845e9867 0x13c42008ab30df1 0x30de11c834e9567 0x21da61cc5e11745) (w 0x30ee61587a70a4e 0x30f62ba89d90aa1 0x30e261fc0711391 0x17844624c3984da)) (q (w 0x310613685bc918b 0x127a4c9cc3b1325 0x4ca621c5550aae 0xffa622c4d3148a) (w 0x113c23e4c4788f6 0xe401f82c29893 0xd1c5dd862b1897 0x14c42a54c4d869a))))) (q (q (q (q (w 0x12c42a2844d1232 0x313e0c0850a8a97 0xcbc50d807306f5 0xa6c15e4c51865a) (w 0x2e52629c62b052a 0xe941eb4b95875e 0x104c011804c98ab 0x11c405f856908c2)) (q (w 0x315e2ab84d6809b 0x6222a5c54b0c51 0x60c284418980ea 0x316e12a85a698b3) (w 0x127a62ec55909a5 0xaba62fc40b0012 0xd3418a4c619202 0x1f45414c638082))) (q (q (w 0x319e03e83fe98cb 0xffa634c5110c51 0x1d40c84c6b8faa 0x17f407d831898db) (w 0x263c5f14c6f865a 0x31ce1fe847e98e3 0xd1a63ac41b1119 0x31bc1a44c77865a)) (q (w 0x31ee2f1896e98f3 0x31f63c884e110fd 0x31fe17383b707ad 0xc62037c06f0579) (w 0x32061a6834701e6 0x246a641c5e10c59 0x9bc4724c858522 0x1be03782c291cb)))) (q (q (q (w 0x2eea502c1cb1409 0x321e1bd837d04d6 0xf62644c5e30c59 0x26fc2f54c8b8746) (w 0x32362378810937f 0xffa647c72316d1 0x2a40e34c918c1a 0x32561768b909927)) (q (w 0x14264bc52f11dd 0x41c0ae4c998066 0x327605481c49937 0x161264fc0a90385) (w 0xfb45b7458587de 0x2f462588bd096df 0x225227ec0f909f9 0x17844a748958ab2))) (q (q (w 0x2fae46e8bea929f 0x30da39ec0150e79 0x72c54a4c378262 0x23962f088e4952b) (w 0x1b9a503c91f140d 0x82c5fb46e787ca 0x2c400380b297ef 0x16dc03b842c8163)) (q (w 0x155453440b38b6a 0x1cf6117873c94d3 0x2c6255ec5df1579 0x177c58a4b19801e) (w 0x22040e887b2962b 0xe5c1ae86349943 0xecc1eb4ca38c5e 0x329e2388770994b))))))))) (q (q (q (q (q (q (q (q (w 0x2ba654c4710ea9 0x11142164cab8072 0x32be1948348995b 0x1e944308b3d10d5) (w 0x32ce01c834c9963 0x32d63818747138d 0x84265bc5c10b4d 0x2b0265cc011045e)) (q (w 0x10545fa4cbb80e6 0x32fe14e83da997b 0x16dc2da807704e5 0x1dc14782729983) (w 0x2fa661c95915f6 0x42a04ec045013a 0xc142c24cc5896a 0x33261828346998f))) (q (q (w 0xc14665c23b068d 0x16dc03e85dc999b 0x334600a8bc6999f 0xb9c1178bfd0022) (w 0x3356205859c99a7 0x21fc66bc61110c1 0x336e078818a99b3 0x32ae161806f1955)) (q (w 0x337656c89110c3d 0xdea66fc5550a15 0x1d241bd4ce181e2 0xe7c116898b0e93) (w 0x3396096834899c7 0x2a1a618c41b1861 0x18b2673c745120e 0xa541bc4ce98ab2)))) (q (q (q (w 0x33b623989ca99d7 0x2c0088015042d 0x33c6180873c99df 0x44679c0150421) (w 0xb9c3cc4cf5845e 0x33e6257860e99ef 0x62a67dc4730edd 0x33f65d7837d00ea)) (q (w 0x33fe13685e11811 0xfbc1f583f9164d 0x340634786ce964f 0x18e2681c4971489) (w 0x28ba682c16302c2 0x44c31c4cb5996a 0x34260c1850a9a0f 0x18c64e386311395))) (q (q (w 0xdf4685c3ab19e1 0x177c2dc4d0d86fe 0x34461768cf09a1f 0xd22689c30f06f1) (w 0x34561878b33007e 0xfc68bccf10691 0x253e4a785849a33 0x33f268dc38106f1)) (q (w 0xec6594d1d89fe 0xc3c180860e9967 0xdfc03689b89a3f 0x348e11c82c49a43) (w 0x1ba690cd2106f1 0x17842de4d25852e 0x333c14d85b69a4f 0x34ae09783489a53))))) (q (q (q (q (w 0xdea696c7231395 0x6145604d2f99e2 0x34ce0fd83dc9a63 0x272269ac3a906f5) (w 0xf2a69bc07300ee 0x543bb491d923a 0x7123bbc00b0022 0x136c48b4d39898a)) (q (w 0x1104144824b0826 0xf3c1e888b50ace 0x1adc38080bd017e 0xa2633888a30ca6) (w 0x54008800b0e19 0x34ee12f8bae8883 0x34f600a800b0425 0x80269fc303068d))) (q (q (w 0x1e9a6a0c34d0252 0x70c46b8d4382ca 0x351e20d886c9a8b 0x2e426a1c1771a85) (w 0xe941bc4d498c26 0x344ea8a449a97 0x21a4309880693ab 0x48408a87849a9b)) (q (w 0x1ffc12a880e9a9f 0x1f4c28c87ce9aa3 0x4400a800b0dfe 0x355630988089aa7) (w 0x21fc6abc6131015 0x5400587d29ab3 0x59c3ce4d5b8022 0x357e309880e9abb)))) (q (q (q (w 0x35863be81171039 0x353c3bd8117100d 0x359661a880e9ac7 0x359e0e981d70ed1) (w 0x35a615688cf11ad 0xab26b5c0110031 0xecc1ec49439286 0x2fee00a8bfa9adb)) (q (w 0x2406156890108bd 0x35a26b7c4150b51 0x15644f44d71813e 0x28bc05488b89ae7) (w 0x4c00b81909aeb 0x35e605484629aef 0xabc155805b1785 0x30a61338c289af7))) (q (q (w 0xf326bec2d5079d 0xd326bfc35703aa 0x17c12d4d819a32 0x177212dc36906d6) (w 0x338410845dd88ae 0xd2401f832f18a2 0x21fa6c1c32d068e 0x21843088d858c0e)) (q (w 0x362616a887c9b0f 0x1e2405481d5130e 0x1fcc41a8d8719ca 0xd2408783470462) (w 0x2a44c34d87865a 0xf5c0e482c71b17 0x1fcc1978d8707b2 0xd2408783470462)))))) (q (q (q (q (q (w 0x16fc4ac47f3865a 0x22a605488a89b0f 0xf626c2c6131b09 0x36144054d8d8392) (w 0x27c4be47f38fe6 0x18544344d8585a6 0x227441d4d8f8c26 0x170462d489d938a)) (q (w 0x364617583da938b 0x33761cd851d19b9 0x9d26c9c0f309a5 0xf6a2d8c5e30b62) (w 0x242c27b4d9585da 0x365e11d8c529217 0x3666150829b01a5 0x70a6cdc5110369))) (q (q (w 0x35c26cec177013e 0x106c42f4d7184aa 0x172e38f85ca9b3f 0x29ea6d0c51f0d95) (w 0x9342d44a7b872a 0x369623789ca9b47 0x369e291851f0d9d 0x17926d4c98f0805)) (q (w 0x10a42de4dab94d6 0x36862918da09b5b 0x1c426d7c5ef1901 0x9c11b4db194a2) (w 0x1ae2013c2ab055a 0x36d61e78db3959e 0x369223bc4770bc9 0x36d26dbc6bd131e)))) (q (q (q (w 0x25c65e4db58b82 0x34826ddc5bd1b73 0x36dc1e74d2184d6 0x36f60bd88f49b6f) (w 0x36fe31a8683004d 0x363a6e0c10f0381 0x10fc2e64dc38b06 0x371613782c08b9b)) (q (w 0x22de2b3815f116d 0x1e926e3c6d5080d 0x5dc42f4dc98a4e 0x37360b9862e9b97) (w 0x1f2a6e7c52f19bd 0x21941318dd18c0e 0x2bc63278af09ba7 0x374e4038dd31b1d))) (q (q (w 0x238a6eac1650f49 0x169c19a85811b62 0x19144cb836917ba 0x18743a787450d82) (w 0x1f2443188670b82 0x9344188389100e 0x363c2f7881d1ba6 0x1f463545a7900e)) (q (w 0x178440388431b86 0x311a635cd4d10ca 0x36c62bc85750a7a 0x263c6e9c40310cd) (w 0x21840ee83cd0d7a 0x1d946d887a49baf 0x15ec2a083fe9bb3 0x1d943d28ddb988e))))) (q (q (q (q (w 0xf340e481d9039e 0x181430e874f0d82 0x210c6eb88670b82 0x263c51a4dd78712) (w 0x219c2e0861d0e96 0x367a6eec38910c2 0x16042bc8a0f0aaa 0x1c444cb8c4703f2)) (q (w 0xb8452887450eca 0x219c2e08bcf0c3a 0xd5c3c28ddd0c0a 0x218c2f78dd706a2) (w 0xe2440388430f92 0x169c6c78c6b1062 0x21822d3c81d100e 0x7740ec81cf1bb2))) (q (q (w 0x2f8a635c8430392 0x1cc47a4d9f85c2 0x18043ea849e9baf 0xb046258dd68fab) (w 0x284c6b14dd781e2 0x1bf433a8dd9915a 0x5dc300848309ea 0x27be12689ee9bbb)) (q (w 0xdaa6efc517154d 0x22b419f86ab8d56 0x37860bb85171bbe 0x378e4338be30ec9) (w 0x1f2a6f2c2c705d6 0x7d41ee4de7876a 0x37943eb851d0f4a 0x37a63368671131e)))) (q (q (q (w 0x358c3b282eb1a65 0x37a40bb88ad0f6e 0x37864038de110c2 0x1b9c2d182fb06dd) (w 0x370c253861b10ca 0x13d42b284350822 0x145c51485671bba 0x201c0bb85ef10c6)) (q (w 0x7d46f283da9bbb 0x25944868ddd10c2 0x19c44c7866d0e8e 0x1e946ec88a30e02) (w 0x217c6f083810722 0x377604b82c29bb3 0x1e9429781f511dd 0xec450948ef82ca))) (q (q (w 0x19c44c78de49bc3 0x2846f0878511d2 0xbac17387650f96 0x7b41ee4de5900e) (w 0x1d940f883dc9bd3 0x379a6f6c0a11bd7 0x11405d4de78762 0x37c66f383d69bdf)) (q (w 0x5946f9c7a51bca 0x28ba6fac5a7103a 0x37e64518df78e02 0x1d943d287b70a4e) (w 0x37ee1758de510ce 0x358c3b281f707b9 0x187a6fec1c10f6e 0x37c43d28dff8a4e))))))) (q (q (q (q (q (q (w 0x37ec6fe866d0e8e 0x32242aa88611bea 0x37c640e85a71bb2 0x12405d805700fd) (w 0x369c29182270ca2 0x139c2b3845f1b42 0x1b84380872b08e2 0x19c445187650ca6)) (q (w 0x37a40e181f10f0a 0x37d46f28ded07b6 0x2104644855510c2 0x1e942d387c910c6) (w 0xe441c6838f0702 0x20746ec8df1103a 0xcbc1e040498b4e 0x378417387ca80af))) (q (q (w 0x1246c74da19bd2 0x243c0e34049900e 0x1e926f2c36d1bb3 0x74c0e687851bc2) (w 0xbac17387650f96 0x37b60e483dc9bd3 0x23be0bb88ef10bd 0x169c6f4cde907b9)) (q (w 0x4da024c0490392 0xcac0ab8c9b0066 0xb644d2430b8616 0xf3c08c835506a2) (w 0x24cc35b81c1079a 0x1abc45d809b0132 0x2661c4836b13fa 0x2640bb8c9710bd)))) (q (q (q (w 0x218c4208db10eca 0x15e204dc8430f92 0x370c694432b988e 0x178c30c8dd310ca) (w 0x263c40388610b4f 0x72416383cf0d7a 0x14bc637850893fb 0x217c3d289fd0aaa)) (q (w 0x57c0bb8165049a 0x1adc45d836b06d2 0x12417a82c7079e 0x72440e88310712) (w 0x34a608e862e93fb 0x11c443382e11501 0x7bc0f5876510c2 0xafa6f8c1c9103a))) (q (q (w 0xda404b8231049a 0x22ec2f181c50686 0x35fc35b88a30d42 0x201c3c28d6306ae) (w 0x2643b246a18712 0x1d146ff886103f2 0x1e940b2836b1176 0x7244fe86a11be2)) (q (w 0x201c3e488631082 0x20c41c4804905ea 0x169c4034099903a 0xda412686bd131e) (w 0xb1c1e786b71176 0x207402482f50712 0x169c64b88608b4f 0x5dc0b2885f0f4a))))) (q (q (q (q (w 0xf3c35b88bb06d6 0xe2402482f5058e 0x361c43245a7903a 0xda46e985eb049a) (w 0x1adc35e88bb131e 0x27f62378389079e 0x21941608dc31b75 0x263c1b48dd3049a)) (q (w 0x1adc35e88bb12be 0x374c12d4c978712 0x19b4338890d131e 0x18ba12dc389054a) (w 0x5bc0b98d87814e 0x1a2412d81c1038a 0xf341a8833b0c6a 0x27f416d82df192e))) (q (q (w 0x1f24431884110ce 0x96e1c482f5100e 0x22b435b833b0799 0x1242f1825a93fb) (w 0x20c440e80990b4e 0x26e2aa809a84b7 0x1abc45d893313f9 0x27f642f817706d6)) (q (w 0x1d142ba85110c3d 0x1e940b2836b1176 0x96c430809b0aaa 0x12417a880713fa) (w 0x26440e88310712 0x96e5c381b08137 0x1f2c07b80ed0116 0x1d943d2830b062a)))) (q (q (q (w 0x7740ec81cf10c2 0x20c402488430136 0x169c350409b8132 0x26404d878503aa) (w 0x20c402482f5103a 0x1aaa04cc8071b1e 0x26e1c881650a4e 0x12417a80991be6)) (q (w 0x145c58d430b903a 0x1ce40e045a782ee 0xf641c086a191de 0x20746d081f51ac6) (w 0x218404c804905ea 0xa4460146ab8616 0xf6419483c105ce 0x70c6b1809703f6))) (q (q (w 0x218404c86190d42 0xdac35789330616 0x1aac3d2839102ca 0x12602482f5103a) (w 0x26402481c91bd1 0xeec1de87ca8093 0x159c2df8c688133 0x1afc4c788f90bd6)) (q (w 0x180c435430b8d7a 0x4da024c0490d43 0x4de0ad815d0206 0x1eda355c6f7142d) (w 0xb841e786b71146 0x2db65b686be93fb 0x57c0bb850b10bd 0x2dae28c8b6a98d3)))))) (q (q (q (q (q (w 0xdaa024c0491a99 0x15542844c9782ca 0x36ee623857a9b43 0xcd41b54dd38c12) (w 0x10545494de9879a 0x2c3658684209be3 0x2b2e2b38acb0e15 0x37ce1d983b70f95)) (q (w 0x36d26fac8431231 0x37ee16a8db58712 0x256412680a91359 0x37ec432861d0b7e) (w 0x2d6435c8d8f0e8e 0x7746fdc86705aa 0xe243f7880710c2 0x201a6fec86b1062))) (q (q (w 0x376a6fdc3891bf6 0x201c6c788430c0a 0x7640e787650f4a 0x21ac4188dfb0392) (w 0x12440e8dfd0fde 0x37ee19b81c49bb7 0x71457d8561161d 0x187430f833f0b7e)) (q (w 0x1d1c49988ff06d2 0x15863498697121a 0x22c59a81f10369 0x217c3d28765076a) (w 0x5dc0b282d70f96 0xd046f2886702be 0x210c2b082ad0562 0x1fbc40e86070152)))) (q (q (q (w 0x201c6ed886b0092 0x18742e088668ac3 0x37f643586930e8e 0x24c42c089c510cd) (w 0xda45be86ad0e22 0x8d41a0833d1bca 0x1f244208dfd0562 0x219405485ef10d6)) (q (w 0x207402487ef0ac2 0x5bc6e64561900e 0x37346ec836e9b9b 0xd0419e82330c6a) (w 0xcfc0e34dfd846a 0x17042f3436586ca 0x23a450987849bff 0x37f415886971266))) (q (q (w 0x1fbc3e488631082 0xe341c78381100e 0x158405483910f4a 0x207443580490fde) (w 0x177c63245619bb6 0x9544328dc39b86 0x20744218561049a 0x218402487ef100e)) (q (w 0x38066e686348ac3 0x158640385611b1d 0xac2694c1191a51 0x379435683410d2a) (w 0xd941b74e0386da 0x1a4c34b890d1266 0xe3c1c68dfd0562 0x218c42080a91c06))))) (q (q (q (q (w 0xd9647788070f92 0x219440388431b85 0x1fbc1b2824d04aa 0x1246ed856110d6) (w 0x18c2024cd4d103a 0x145c30f436585ae 0x363c30180488ac3 0xa2c2f348ef900e)) (q (w 0x24726e1c2831a9b 0xab26edc2d3013e 0x145c3eb4dfd919e 0x381e20d890a9c0b) (w 0x1ae2704c58319a9 0x106c5364e0b9c0a 0x383e51788669c1b 0x36e61608db90b71))) (q (q (w 0x36e4131893f1899 0x36e6315884311ca 0x17b2708c3f70cf1 0x36cc2df8db9058e) (w 0x1adc4af886708de 0x36ca6dcc6bd131e 0x36e443288670b82 0x1bc42744db991de)) (q (w 0x8ec62646f18cee 0x210c6d585bf11ca 0x36e45ac82c711de 0x77443583891912) (w 0x2184433846f103a 0x21942e08daa91cb 0xe24433846f11ca 0x2396430881d10d6)))) (q (q (q (w 0x36ae147829b0b71 0x36de1c482d51b6d 0x32f4517851118d1 0x228c4af88f90386) (w 0xb541e786b70d7e 0x23943f780a910ce 0x2184435838903ba 0x2ed41a64c69903a)) (q (w 0x1adc08788b31b73 0x16e2709c3cf11e2 0x21944af85bf197a 0x232435b8db3049a) (w 0xb5423783cf135a 0x2a4634862b10ce 0x21840ee88e50fde 0x239640e886b0712))) (q (q (w 0x2a32634c25506d1 0x38e1b6836901c6 0x2a3604b824d18f5 0x43c17a88f106d2) (w 0x22ec11d8bc5068e 0x21ac1c483cf0d6e 0x23d270ac8ef103a 0x32040378d3f1896)) (q (w 0x3854163823b178a 0x239647787ef11ca 0xd1c0378c4b1775 0x28ba69fc23b178a) (w 0x2a465e4e158a2e 0x385e0548e12997b 0x23bc40e886b0712 0x20c4472886705aa)))))))) (q (q (q (q (q (q (q (w 0x219c6db89e091cb 0x207447285e30fde 0x774418886b10c2 0xdb2472c8611062) (w 0x5dc46b89e1951a 0x22b4561836a951b 0xf3c35b88a31176 0x1bc6264ac382ee)) (q (w 0x386609288f4989b 0x180c70dc60b1901 0x23943f788ef0476 0xdb453184f69c3b) (w 0xf3c35b88bb120e 0x217c4f187a5070e 0x144442185310a8a 0x298e30587ca93c7))) (q (q (w 0x32f44ca4e1f91ca 0xf3c35b895f1c3e 0x219c16a88610702 0x18a265ece1d1062) (w 0x1fda4f1c81d13c6 0x32f442189e30b9e 0x20c4472886705aa 0x263c5b449e39c3a)) (q (w 0x2f6265ec3cf0d7a 0xf3c35b88b31176 0x32f25ecc25505aa 0x22cc6474cbd85aa) (w 0x218464082310556 0x8b443382d511de 0x1c8c2f34e1f8c06 0xaac1188c809c43)))) (q (q (q (w 0x387c531499d933a 0x38744f1886504aa 0x7744728831103a 0x1fba4f1c83110c2) (w 0x178c4f14a638bc6 0x2b5656a83ce9c3b 0x1fbc1c08cbd10cd 0x387e41888611c3a)) (q (w 0x18a42df860b1339 0x1e94301854505aa 0x11bc18583cf070e 0x95470f886705aa) (w 0x177c4328e1d0fde 0x2184477881d1086 0x7744f188e51062 0x34fa4cec83110c2))) (q (q (w 0x38765ac89e3858e 0x20742aa8a8d10bd 0x15546e54a8d91de 0x387e58785b89b97) (w 0x228c45d8a8d14b9 0x26744218e1d0d6e 0x20c440e886b0712 0x2a446b4a8d91de)) (q (w 0x327a712c6751c47 0x1adc451862d1b96 0x207443382d516b2 0x1fbc435899d1062) (w 0x27840e14a8d951a 0x23bc40e88a31176 0x278435b8e1c93c3 0x20741c488ef1086))))) (q (q (q (q (w 0x95405489fa9c3b 0x18b46e58e1d0fde 0x20744358389133a 0x2a3654688651062) (w 0x35a270ec8a31c45 0x35bc5914e278152 0x14b431486090b7e 0x278e4f183ce9adf)) (q (w 0x278a4ddc41b1375 0x23bc42189e10d6e 0x26743168dcb1062 0x365c3e549e1903a) (w 0x1e9430585430c52 0x20744f08381070e 0x18b4546883111de 0x8c470d49e1933a))) (q (q (w 0x219c16a82af0c06 0x19c434a883111de 0x26746e580a90386 0x27843f78a8d103a) (w 0xb542f349e18c5a 0x8c4087834c93c7 0x36d44324a8d838a 0x207441889e10bbe)) (q (w 0x298a6cbc86710d6 0x365c4f08a6385aa 0x389a6cbc8671062 0x1fbc2ef886504aa) (w 0x217c4f0881d0bc6 0x372e2f189e09b6b 0x372c3f782d510cd 0x15d26dacdb51062)))) (q (q (q (w 0x16b45914e2783f2 0x177c4f04e298c12 0x180c38a8d6e9c57 0x236c4d686930702) (w 0x38ac43282550152 0x20c440e8dcb0fde 0x365c4f0862b133a 0x298c4334d6f9b6a)) (q (w 0x27864f088311ade 0x95446d89b106d9 0x3246eb81b09363 0x30e0ab815d0186) (w 0x2ca531c107077d 0x170464088650b1e 0x311c302860d0b7e 0x210c2bd8bcf08f6))) (q (q (w 0x21ac1c481c911de 0x1d944338555103a 0x27844ce862d03b2 0x4240614bcf9062) (w 0xb543f7857b188e 0x7244218bcf058e 0x1d940e787a510ce 0x26740ea878503b2)) (q (w 0x1e945c3883113c2 0x26744188843039e 0x2640dc40c393c2 0x311c084815d0192) (w 0x1d943c2857b1086 0x73c0ec81d50f4a 0x27840e4899d1062 0x73c3d240998186)))))) (q (q (q (q (q (w 0x20c406180990a86 0x31aa04cc9e1133a 0x278441880990c56 0x2646f383d88133) (w 0x2646f983d88187 0x278616988a0933b 0x15a25e7c4b70ab5 0x8c415448b99172)) (q (w 0x43c1be834d049a 0x70c0e2838102be 0x1b044938675079e 0x3411c8c4c8553) (w 0x2c761358b1c9adf 0x34346cbc293036d 0x2ac3dd4db58756 0xdfc14883c29b97))) (q (q (w 0x19940bc4dd786f6 0x10ec3104005800a 0x5e61a88b8d0d96 0x19960e288cf0561) (w 0xdfc118810f049a 0xdf2715c3470692 0x38be14f8e2d852a 0x261a718c0a91c55)) (q (w 0xeac6ad4e33813e 0x38de1bd8e35874e 0x251a71cc8a50385 0xdfc1a481291c62) (w 0x365c1be4947931a 0x15942618a409b2f 0x12f45584a419456 0x1182520ca410972)))) (q (q (q (w 0x19d469cc95f1a72 0x38f638587011c77 0x15a425e84bb12e5 0x2e4c05089739c7a) (w 0x7245c9c6150eb6 0x162720c1eb1c7f 0x39160878e43978a 0x57c0e181c1013e)) (q (w 0x184451b86d09c8f 0x2634725c30f1c93 0x85c4fb8e489c9b 0xd1c0948b6f1c9f) (w 0x26340bf8e4d0692 0x39466da800a9c9b 0x394e1be8069036d 0x42472882151a16))) (q (q (w 0x26341808d1f07f6 0x4a40088c069ca3 0xdec1a483a70756 0x26347268e5106fe) (w 0x34547244c079c82 0x393604f88f09c83 0x16e272ac58300f9 0x18444094e578ba6)) (q (w 0x396e1848e598c2a 0x224272eca2f1121 0xa5c560805905aa 0xde41c083c3079e) (w 0x29405380048787 0x91c16d8934800b 0x1d1c50483cf1702 0x28bc38587030d82))))) (q (q (q (q (w 0x149c3dc880d1022 0x185472fc79b0736 0x24b460381390392 0x263472086fe9cc3) (w 0x43c72583489c83 0x57c4c68aa70382 0x61c720839b0a4e 0x39060e484b70ab6)) (q (w 0x392e18786071bad 0x398e6eb832f06f5 0x25ba732c6110f61 0x38f24b7c0ab04d6) (w 0x11bc51780590152 0x1844724888f12de 0x39924b7c98d0392 0x8144b78e678a4e))) (q (q (w 0x224a4b7ce411c96 0x39a61878e418c22 0xde409480731225 0xf0a735c98d0692) (w 0x228c50d80130d6e 0x4a41ba81c11226 0x7241a48e6b021e 0x39a44b7815f131a)) (q (w 0x392c720437592de 0x301c730896f06ea 0xf0e1338e5686eb 0x304a491c3751245) (w 0x1f0c0bf8c511b6a 0x26341a4814d0252 0x25be1878950829b 0x248c10284b7029a)))) (q (q (q (w 0x12dc4b7414d86ea 0x1cc68d8aa6980f 0x4a40af87c30382 0x301c1a48e63021e) (w 0x1e7c293898d0392 0x248c0a6883f03d6 0xb4c726414d86ea 0x248e0a6895286eb)) (q (w 0x301e187861110fd 0xd240bf81290fa5 0x534603898d1c6e 0x187a68dc2051246) (w 0x19b40c387471326 0x4a40af81c10fa6 0x301c1a48e63021e 0x1ea41cd898d0392))) (q (q (w 0x346c440883503d6 0x38fa0a6c923029a 0x11bc3b6492383ee 0xa3c4ee4d1b88e2) (w 0x31440084db58f32 0x38de68d856698a3 0x162725cdb519e1 0xf5c00c80a917fa)) (q (w 0xdcc72381870386 0x1c2c33a8e4b02be 0x26340fb81c91c6e 0xc3c0f68e670602) (w 0x39225fec30f1c82 0xd1c49e893f18a2 0x248c4c68bcf17fa 0x181c6ad4bcf829a))))))) (q (q (q (q (q (q (w 0x38de5e7895297fb 0x24f40948c510fa5 0x38dc4c68c070692 0x1d6a0a6c14d179e) (w 0x397c4004bcf8c2a 0x7ac09c81c90c2a 0xdea628c92d1c7e 0x347a0d5c1ab0342)) (q (w 0x5346288e378962 0x153427d8e6298a3 0x31460a68c510356 0x31444918e370299) (w 0xdec49f8bd09c7f 0x13ec6da8e3f068e 0x31440f689230a9a 0x301c4054923829a))) (q (q (w 0x254a49fc9230c2a 0x6ac2a684fb128e 0x53449181c9127e 0x42c3028316829b) (w 0x8b414981b701da 0x24fe30a88109247 0xb024a3c6150ef5 0x38fe12f8c5185d2)) (q (w 0x341ff4e478e7a 0x183c2fd861515f2 0x99449185370a66 0x12dc2ad818306fa) (w 0x248e72d814d0e7a 0x248c1d383ab0e79 0x248c0a682029247 0x391e1808e469247)))) (q (q (q (w 0x391c05681351789 0xd741134e47861a 0x3936237888e9c97 0x395e18787010ad2) (w 0x228c72dc1171939 0x18440e480591cae 0x395c72382069caf 0xc3c3088c7d0f22)) (q (w 0x248e25b814d1246 0x34f611780111a79 0x5ec3058603062d 0x6dc2e780929c8f) (w 0xa54007810304ea 0x24e3018629062e 0x62a2e7c60b0e79 0x34f272bc0150022))) (q (q (w 0x398e1be8e6184ca 0xc3c4c68e4902fe 0xeb40084e678602 0xea46ad4e699282) (w 0xce41574e6b875a 0x197a737c99b1cdb 0xaa2738c1230c66 0xeb46754e7385a6)) (q (w 0x24e049837a99d7 0x14e41d781830c16 0xa545164e75972a 0x180c72c4a2d845a) (w 0xde273bc62b029a 0x13ec1bd47498e92 0xeb45944e798c52 0x38b61d68e2c9653))))) (q (q (q (q (w 0x9344a1c9430acd 0x39ee314837d0a22 0x39f616980a31359 0x232a73fca890ce1) (w 0x3a0616a846f0616 0x143403b85af1601 0x60c3018629137a 0x2c065ca8539075e)) (q (w 0x1b5a4f2c2d513c9 0x19c44c789e50016 0x57c0c381c30c16 0x1cba5cac0a9131a) (w 0x2a416a89e50552 0x16fc5ca8d2e8553 0x61c6898e48972b 0x38b64c68e2d052a))) (q (q (w 0x1640e48b95972a 0x4c7244e838c4a 0x180c29a84b107fe 0x16e2742c98d0c52) (w 0x296436b4e878852 0x3a1a744c18706e6 0x18444474e878c56 0x3a24715830f1d17)) (q (w 0xd1a744c98d0152 0x2c0088e8d8422 0xe0465e8e889d1f 0x1640e48e831d0a) (w 0x36060948d809d07 0x2502744c46f1075 0x38b46c087c312de 0x38b6312898d096e)))) (q (q (q (w 0x1f0c0c3896f1c55 0x38b474283ad1b02 0x12dc0e48e830152 0x1fda4b7c059131a) (w 0x38b64258e2b8baa 0x36043e98c071281 0x14c43144d81931a 0x39ac4258d811c5a)) (q (w 0x12dc2ad8e7712de 0x16724b7c62b029a 0x1354257860f0bf2 0x5640288035006e) (w 0x36062ad822d0c56 0x6428b8471037d 0x4ac48989050fa6 0x6742ad8d81021e))) (q (q (w 0x2a40c1817f02f6 0x57c1b181c9040a 0x6fe3838a2e833b 0x106c3ef490593ca) (w 0x360643988890152 0x38b651787071469 0x257c735c0a908c1 0x36042378a2f0e02)) (q (w 0x3ac25a810c9b03 0x16742fc85849cef 0x9046c0840109aa 0x7243158159009e) (w 0x7ac73b815f00b2 0x11bc37a4d81845a 0x39de1cd88f08deb 0x18ac18b85fb1791)))))) (q (q (q (q (q (w 0x106c5144e83845a 0x3442328b1a9d23 0x1b47418941052e 0x544267818b0106) (w 0x3604087812b024e 0x5460f5815f0392 0x33f418b85fb0b79 0xc5e3158379175e)) (q (w 0x3e4093858d09a9 0xa7c03a85b70316 0x18ac1338317132a 0x2d926c0c22d03d6) (w 0x21b43d4887b0152 0x156c4c98d8102a2 0x6740f5815f0392 0x2a9c0e1415180b2))) (q (q (w 0xe6c29380a916cb 0x2184418886b0f4a 0x6740f581510ab2 0x1644b781c902be) (w 0x224428b887282a3 0x23e439185670bda 0x227415686971166 0x1d9a0cec0591a36)) (q (w 0x6726c0c7710a2e 0x3a0e02c824d0152 0x2404749cbe510f9 0x1da443d82d31a8e) (w 0x9340548e83106a 0x17044f24e8380b2 0xab445988670e46 0x21ac3b2886505a6)))) (q (q (q (w 0x3a0c2ac88611062 0x2a41be824d04ce 0x1644b781c90756 0x1bd20a8c20502a2) (w 0xe6c5534e8385aa 0x1ebc0548bb11122 0x260274ace8310e6 0x37e45d84e97896a)) (q (w 0x20cc054879f1076 0x1640e48df99d2a 0x2a9c5d84e9583d6 0x21b43d480a90736) (w 0x264c74a8881106a 0x3a560f580590392 0x72474cce8310cd 0x20c443587a50a4e))) (q (q (w 0x3a542ac88611d37 0x1644b7815103d6 0x346c44e894282a3 0xd04157494380b2) (w 0x224274ac6b71166 0x21ca74ec7af0736 0x2bca74fc7af02ce 0x34f41bf4af3874e)) (q (w 0x1cf41bc4ea18e7a 0x1cf41bf419f833e 0x6720cfca1b033e 0x724054819f049a) (w 0xaba0cec15100b2 0x249c33a899b1bf6 0x1bc20cfc2d30d82 0x15a421b851f081e))))) (q (q (q (q (w 0x1c2c22f84610ace 0x1d94238819f0dca 0x20c450dc80710d6 0x6742ac884110c6) (w 0x2a44b781c90272 0x1fcc6ad419d80b2 0x6761028151033a 0x3a626fcc9931bf1)) (q (w 0x1e946fdc86b0a4e 0x37e66fc85591062 0x2ff63098bfd10fd 0x6740f58df91016) (w 0x1644b781c902a2 0xdf433a8a6082a3 0x250c2b3824d0e16 0x67c255419d9a36))) (q (q (w 0x2a40ce44ab88e2 0x184c442419d80b2 0x103c27486f307ee 0x15a41f184370952) (w 0x1b94385845f08c2 0xdf24a1c471033e 0xde2049c3af0126 0x3a8e6758e999a7a)) (q (w 0x144431480931c8e 0x182c10283af033a 0x2042049c1510392 0x6762df872f13ca) (w 0x67c3978d9f10f9 0x1640e487690146 0x24e049880b106a 0x35ea0cfc6910d6d)))) (q (q (q (w 0x46408e8337124e 0x11bc2b38d750e16 0x70c2df8e7e8233 0x46428881970c52) (w 0xc2c1a88355079e 0xb5423780a91d02 0x4641c08ad48233 0x1e94433846f05aa)) (q (w 0x218c3e48831100e 0x28b467541199082 0xc5e13383168617 0xcde30585cf1d31) (w 0x3a0c288830b0c51 0x1464355430b8c06 0x21cc44480a90386 0x2ec2348c7af1d3e))) (q (q (w 0x20e428c87c98d56 0xc2c3cf80a91066 0x156419b83170d22 0x395c1bf43178c16) (w 0x184c41e43379a7a 0xeb42e78336945b 0x4642ac860b062e 0x232a18bc1eb0392)) (q (w 0x202c43e82d51cda 0x228c35b86710d2a 0x2a42ac89850386 0x72418b8861106a) (w 0x67c1e8431783d6 0x149429086ce833f 0x16fc2d18bde8b9f 0x2794517841509de)))))))))) (q (q (q (q (w 0x263c47c81c317ea 0x1afc12688a312be 0xf3c4d686b70d7a 0x2b56054862b05aa) (w 0x1640a883170125 0x14442b3409392de 0x38c4728870b02a3 0x7242ad81831ce6)) (q (w 0x814051886108e2 0x347a18bc8310eca 0xc5c5efcce51616 0xc5e02c809312de) (w 0x25126bdcb010ab5 0x35ec10249458462 0x128c5814d7b931a 0xc3c1a68b0b1c8f))) (q (q (w 0x39462ac8ce5025a 0x24c4c683171af6 0x1640f58e9a862f 0x18a427d8e7a9af7) (w 0xaa416a83810b7e 0x35ec433846f197a 0x2184418855b0152 0x24c4b780590392)) (q (w 0x24c4c68e51062e 0xaa65db834c8127 0x2ec218bc4010c85 0x5dc52046438cea) (w 0x2ede30a87fe92df 0x2640e48b9312a5 0x397c40a4d7b8126 0x180c4474e518c2a)))) (q (q (w 0x39b616a86111cbf 0x70c45186b7079e 0x1e6c054838702ca 0x4e47288bb70c2a) (w 0x254c0f580590392 0x249404980991af6 0x7141ca8288976f 0x180c25e882b06ea)) (w 0x184471e8829116a 0x1d7416984710146 0x1ef404c80590392 0x35ee04988231032))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222849156487367541195838472207),(5,12081004679),(8,12081004683),(10,12081004691),(12,657604719695413264),(19,91284746309640615218200616),(23,127242025229758921382625287),(36,1135024766325276758),(38,479173073410974450646344410554907928698894),(43,1135011022429847708),(44,1425454),(50,128451098641342737766514699),(55,1071953480082833547),(61,16616688715103144019930474951534026758),(62,1071985919098724522),(73,67708074011070052714160281),(76,117660630597718),(77,563003283695091741),(78,82209907429036953385967623),(88,11678122127),(89,8781713157805590659276),(92,1711436583984914461),(97,963872585577373782),(113,52174511276858908223245567086349860904),(115,127242468005662085500534803),(130,64383048328715367900954771),(140,5131979526095841418976216018706464),(155,64684246684887753434398854),(159,5801442612927300169786127634538510),(166,623993719151244479538979348567),(168,1585388571379499040),(188,2329486767356351424437063343924869841002446768916767563810),(196,914332989407846546),(198,119859250954395),(199,107214867234971),(206,130572733094779352053628975),(207,465521974451698924828796125198),(213,995398333932773533),(223,1661890391416995872),(240,11806208973588706598929),(263,23757406307),(264,873790146729820294),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(275,14905419600110310195234),(276,873793445264703622),(277,873797843311214726),(279,13087703212),(283,1324087979945549830),(288,100067236438150),(300,10994520702001000833034),(301,68009235410685752761286796),(302,10994736881380184383498),(313,837765199746654346),(314,1053937981860438154),(315,1053944578930204810),(316,1053944579064422538),(322,212523165492200682788326650029407069528578917757329434),(324,26216800788927012968970154280951686093392832503822),(340,15975704609030874193934),(383,11289920813158069854226),(389,42040648922748038195229698396403392544),(394,837769598330101906),(395,235858599477262),(396,1089973376486105234),(402,106397794988025603334340622),(405,8302034748847827452049),(411,8043622688235676074140),(434,309519165923766788923020664849),(435,109411771653769707727052827),(442,2398346971400554856465),(481,8781708637711678005421),(507,14794739153262386675778),(513,1657393389933256801),(515,1468220762355195910),(517,14362927238),(528,12175328519691929477130),(533,128657491853515),(534,119860459298954),(535,128656552321162),(536,128657491845258),(542,37782510927659966457446429),(544,128654941454442),(571,1657386792527863881),(579,284756435538809090376894529542),(582,12470512451469814947858),(591,981902380739747986),(592,1089988771796639890),(593,1089990970819895442),(597,240188175313539363203866304526),(633,240188176272891670371462545434),(638,133055739748507),(660,123709890977986),(661,1589821252104175642),(664,139103053766850),(674,139103053562013),(677,1139540462124155068),(678,1135030266232520860),(679,12987016787981636993041),(688,1711436584387829820),(689,1094478076094898330),(699,133605763694638),(703,999917329071677587),(704,23757471843),(706,16242262243),(720,2398328957551801188369),(723,37782510941179011878092822),(728,1076485117055426698),(737,9335124487216131956941),(738,1711436585058664493),(741,14905473674646081077292),(742,2515288693821595332952751874785324),(743,123314123386407213708361757),(750,138554371309709),(760,1139531665762648237),(779,213862662717494),(791,14351864145614343323654),(792,37783101309053563100954672),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,1878104952422088730),(799,3449143),(800,3023169),(801,1950108668578209806),(802,3547451),(803,4612100385331260882976),(804,14499591230488700059682),(806,3350793),(807,14647165183078376472610),(808,3350797),(809,3481873),(810,3514641),(811,3547409),(812,14794739135668052885538),(813,3350805),(814,3186967),(816,3449113),(817,3547417),(818,1734183115005916004366),(819,3416349),(820,3547421),(821,3023135),(825,1292559484488826894),(826,3547423),(827,14499591248083033849922),(828,219909976670262),(829,215511930159158),(830,224308023181366),(831,3187043),(832,8228094636420488282251),(833,3186983),(835,3350823),(836,3186987),(839,3350827),(840,70730203930495065115713568),(842,3481903),(844,4169324475019981799438),(846,3350833),(847,3186995),(848,133605025087574),(849,3121439),(852,12802603372845937917984),(853,1292591923102179357),(856,309519165923766777377276010522),(857,3350845),(858,80273610948675),(864,3547457),(865,3187015),(866,34458075653734221088358466),(867,3219787),(868,14647165200672710262850),(869,14942313105852063088706),(870,80273610948709),(871,15052993570294320398402),(872,1089951383434608754),(875,80273610948720),(878,3023183),(880,3481935),(881,103916131229862),(883,282280555275775397087943393298),(884,12507189738243388162054),(885,2892119),(886,3449175),(888,247614909629780805311978291224),(890,508960090381221920),(891,2842911),(893,3514715),(895,702641815480746012),(899,3023201),(900,8191340772507713495179),(902,1053922586415644778),(905,3023211),(906,3416427),(907,3948044635120968810538),(912,3210003717241516040217),(914,8781708636061403816090),(916,4169450585155397042190),(917,53332219740177),(918,53199119357155448965939336),(920,3416435),(921,1139539913106481325),(922,999917328870596743),(923,2842959),(924,1292566082363998234),(925,4612172440176452583450),(926,12081062060),(927,1558304301049856026),(928,11806208973589243494429),(929,3948017612971300880406),(931,3416445),(932,8633923006042299809964),(936,8966176069101918019757),(939,8633918497494601515146),(955,98967590469656),(971,1053958323832209555),(972,106115422879917),(986,1094498968963268755),(987,157232310468625),(989,819735405792378934),(991,837749804301860922),(993,864771402066083904),(994,34156139261156903793066016),(995,190767415115790),(996,3948017612969488916494),(997,117659825176662),(999,981864992377716826),(1001,1008886590141939808),(1002,8966135553199758000274),(1003,229256563753020),(1005,360328654267564046),(1007,333304857480085518),(1009,138550546104444),(1011,12765561280206480253002),(1014,1135040161232986272),(1017,123157450440800),(1018,71939757254709658328088714),(1019,16980213954),(1020,8191340768109129867418),(1098,133605361377478),(1099,8264925050529462878257),(1100,13429788191944845393964),(1101,13356465095208189386826),(1102,864786795630829615),(1103,1504264404458881094),(1104,1360113478899417105),(1105,3383583),(1106,2629919),(1107,176473763954710),(1108,1288079525166833686),(1109,1292568831210160160),(1110,1288079525166710806),(1111,1292568830941724704),(1112,1008908577555570715),(1113,3383599),(1114,1585320401054597185),(1115,5718927562596719788046),(1116,3579064711049474392078),(1117,3383611),(1118,1445681871819456526),(1119,8966117539901095993546),(1120,1008927827197264028),(1121,71334740879533037279789196),(1122,1058448728514674830),(1123,100617059221639),(1124,309519165923712734181814820878),(1125,11806425149669892284448),(1126,981870488190722141),(1127,2482463),(1128,702623118883528763),(1129,100617260572819),(1130,12282380311),(1131,1288079525166710798),(1132,10551974509357860085774),(1133,11142315338119512449038),(1134,123154966519841),(1135,8965991420966902775942),(1136,282280554095039643588122443794),(1137,11806479192865622130736),(1138,9298167937126775603286),(1139,166578159304718),(1140,1288082823433101326),(1141,2629947),(1142,8154325639884241059904),(1143,117660227911766),(1144,2398346971950310670350),(1145,3121505),(1146,963850593868234838),(1147,1292586425543950368),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3514703),(1152,2951812344557387202574),(1153,3121473),(1154,34156139337732941200875552),(1155,3383643),(1156,2892123),(1157,27808651491857247890653210),(1158,3416379),(1159,2580767),(1160,3121499),(1161,1134987379708313724),(1162,9298028310144358809756),(1163,2028448957264014187371642338213922),(1164,139103322218690),(1165,1071957328440713386),(1166,19647258430254539801411598),(1167,122060556427459),(1168,2028456387322249135360833805762570),(1169,41875509635375061392716696427816558679),(1170,117660630564928),(1171,3547439),(1172,8781442908839042203787),(1173,869298093920985248),(1174,138550679928919),(1175,100617260753046),(1176,3481963),(1177,3514655),(1178,247605237042488134778759692312),(1179,1932097572630560800),(1180,869298644213702831),(1181,14315123807345938333762),(1182,106115422896301),(1183,12214730839),(1184,103366643826827),(1185,329409449955394363210941935761542969696270),(1186,413501292967003890497974697998),(1187,100065759387672),(1188,999919528229126291),(1189,8781708627814328426662),(1190,122060220686486),(1191,8929287105995609694383),(1192,133055269830720),(1193,123157516910679),(1194,123159665098848),(1195,1657408231125155864),(1196,133606502391978),(1197,19647258394225192422604814),(1198,1071957328440713358),(1199,3383631),(1200,3579064711052293046286),(1201,3579064711052024610830),(1202,3416411),(1203,133606435078322),(1204,2744607),(1205,360326455244308494),(1206,12953510048),(1207,3579082731498989117472),(1208,123708011634841),(1209,436896997979717646),(1210,1134992872366907451),(1211,8929061886975671803965),(1212,133597307232307),(1213,15973507238),(1214,2398328957551801188366),(1215,783706608773414958),(1216,116560246309013),(1217,66196252509633430609363084),(1218,1008926173768187931),(1219,1771099121151471960078),(1220,999917329071653011),(1221,869297544702107818),(1222,102816619372691),(1223,3481969),(1224,233653804859440),(1225,1135030266030686301),(1226,1071985917487980717),(1227,3383659),(1228,94905289007684416478355482),(1229,11806208971939372072977),(1230,1139528365952467030),(1231,1022605575765321630771361570890),(1232,19647258443769736931311642),(1233,16616688732438838669006218255830958086),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,102816283836477),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,71939720181062681064751242),(1240,32340979549718945017839630),(1241,19647258443765338347929626),(1242,1071985919098314891),(1243,32342381569829139229523994),(1244,1071960626908471438),(1245,13355929156955450859567),(1246,133055269986450),(1247,111230510447942460804562992),(1248,122060489121946),(1249,95667175825457),(1250,109412398870107956040917039),(1251,14020088508102268911676),(1252,1094495120404332698),(1253,13577366650333239574576),(1254,8302034750498369962134),(1255,7084252354570109820987),(1256,105565264421008),(1257,7084387452663326171179),(1258,999920627741196423),(1259,1094477526070509718),(1260,123709957972128),(1261,1094477526070542490),(1262,869297544030929050),(1263,12953428128),(1264,1360122824748253201),(1265,1657386792527601711),(1266,13577312604388260847663),(1267,133603213631638),(1268,1094496769940316310),(1269,1094496769940299930),(1270,8154384215269987958920),(1271,8781519470030828453931),(1272,1292586425544015904),(1273,999919527894032538),(1274,1288077324331466777),(1275,1094498968359362743),(1276,27808651491856697866321945),(1277,2213875024315052933134),(1278,4169256927621634277393),(1279,1094498419207758029),(1280,247615514018863101733507317766),(1281,1292566082363932698),(1282,1288059731944095769),(1283,8634076146574324023500),(1284,11806479192865420607517),(1285,123709958037661),(1286,37783101309053563839332412),(1287,13356005721448725102666),(1288,12986944727638752886807),(1289,106115489833113),(1290,9297978704020017471542),(1291,1558304301117038621),(1292,7158147444750977130642),(1293,23021037215447454989232657051314404531803307311118),(1294,1292586425275514912),(1295,3579064711049474424846),(1296,1292583126337929242),(1297,1288061931168702486),(1298,702645114417455128),(1299,7674638256168722636940),(1300,12765709902292852490266),(1301,29319845736440270149648410),(1302,133053792387127),(1303,1585329197751697440),(1304,102815746965565),(1305,3579064711049474424854),(1306,202317723697249),(1307,12282175623),(1308,106115422724249),(1309,139101174210713),(1310,194072191795292),(1311,73450914385104509913620614),(1312,3579082731498988896282),(1313,309514329630138468605683433504),(1314,122060220809351),(1315,2974049),(1316,123708011675801),(1317,12282151047),(1318,184175781838928),(1319,157240296472590),(1320,123616834470152191827386402),(1321,1562802403186180128),(1322,1288077325875019802),(1323,130307229204685),(1324,12282380423),(1325,116010759110803),(1326,1925342),(1327,563012083076792400),(1328,157240564908046),(1329,623979815212880184710983262357),(1330,1414180314733232170),(1331,62870046267194771252543623),(1332,1058469622188753101),(1333,202868284817468),(1334,1558296054712582203),(1335,3579082725450802528270),(1336,53332488568849),(1337,1071986469458690123),(1338,360326455244308497),(1339,123709823836368),(1340,1012721393541574235948188811274),(1341,123617277192009961460531234),(1342,1288077325875019790),(1343,4612172457219889520669),(1344,37783101187441528345591840),(1345,16309125314),(1346,562999986703786013),(1347,1558314197728321565),(1348,1914091971287842864),(1349,1914091971287580689),(1350,1288130101359411214),(1351,1657386792527462417),(1352,360328654267564049),(1353,508947441970790417),(1354,1288079527045734425),(1355,15235211442),(1356,4612194984015260246045),(1357,12282150963),(1358,106115489833105),(1359,1139540462862344379),(1360,106114550333584),(1361,176480005619772),(1362,1657393389933256784),(1363,157788307947580),(1364,8929070911221921120426),(1365,842273746773524627),(1366,999920078253801499),(1367,122060220317779),(1368,3394610782210772647958),(1369,7342218522535402225678),(1370,1558304301117038674),(1371,1292568831210225696),(1372,2398346976348357214230),(1373,1094496769671618707),(1374,1135040712532394186),(1375,122060220710935),(1376,71938244396500788295458962),(1377,55311713847557664968933408),(1378,2271899778577775247328590166507581),(1379,15772426459),(1380,851282596369686674),(1381,3579082725447983906833),(1382,1288061931168702481),(1383,229256563884092),(1384,1711436583984922653),(1385,563012083009724508),(1386,552187148147849645455399313440),(1387,4169324484366434697248),(1388,1558314196654506013),(1389,139101174235293),(1390,123709488210123),(1391,12323893262000872570952),(1392,1139540461117472925),(1393,1094477525197996179),(1394,190767012429838),(1395,508966138031046688),(1396,11806353092076122865689),(1397,122060219768903),(1398,8966117539901095518355),(1399,8929224050653896802502),(1400,2271899778577775211286597128749090),(1401,102816485187738),(1402,1558361475721682970),(1403,1071980970558021767),(1404,601707171482019217629267410998),(1405,133606502392010),(1406,999917328065290393),(1407,1012735900393173226457181380626),(1408,9335038907275722072210),(1409,118211594215574),(1410,869298643475341451),(1411,100957481266341228285886534),(1412,62871706699349633019265160),(1413,118211795673241),(1414,6694002338150520328914122431856711),(1415,183632065593358),(1416,4169401058206094327840),(1417,1139516821147566234),(1418,8966180598542350631106),(1419,122060220317831),(1420,8929066404873044705419),(1421,3579082725447983906838),(1422,846779546028187787),(1423,1058449279075721355),(1424,138554707181757),(1425,73148203431966121018425546),(1426,208919893876828),(1427,1135037963753251003),(1428,1139539910891774106),(1429,1058452027854921882),(1430,999920078253408331),(1431,1292601818639646749),(1432,70730351792736861997449354),(1433,133603213631654),(1434,121510733299869),(1435,15772426455),(1436,2150183021712667094620374800023562),(1437,4169450593403546238990),(1438,37782916796570231252451357),(1439,4169401058203946713105),(1440,1914098568693375056),(1441,37783101309056312685494304),(1442,842273747780214938),(1443,1058466323184050370),(1444,122060220588167),(1445,1139539913106366621),(1446,9335124487215729164461),(1447,11806479192865622130720),(1448,13356163222),(1449,122060220588185),(1450,73449401725068866288173190),(1451,1288077324331458574),(1452,11806479192865622065184),(1453,53198639705774138227523718),(1454,12281339943),(1455,2974031),(1456,4612172460519632535584),(1457,37782879876034095776743438),(1458,4612100382580602519566),(1459,12953550897),(1460,202317723607088),(1461,12765583798204147130397),(1462,1445717609303212064),(1463,116009685147786),(1464,12987070839973862440989),(1465,1094505567106973866),(1466,1558304301117038618),(1467,309519165923712737481087778833),(1468,981884781506158646),(1469,14020088496554242351149),(1470,15089733922307694616582),(1471,11806479192865420779552),(1472,1711436584052072501),(1473,117269494144196338226946082),(1474,14942272563556993163270),(1475,123709890773149),(1476,1013431975909277853),(1477,11806208973589042167833),(1478,122105197422654854925770786),(1479,102816485294234),(1480,100067639132214),(1481,819734303528902688),(1482,2821366891689394817730078869519459054298456096),(1483,8781442908838572466311),(1484,1855536378696826945),(1485,999920078253801619),(1486,1630361895557619754),(1487,1589821252104241226),(1488,29319845736440270149992480),(1489,8781708649257623699594),(1490,1094478076094660755),(1491,106115020095645),(1492,869298644146430006),(1493,8117414157133615882380),(1494,139102986313901),(1495,103366643761299),(1496,1288079523354746894),(1497,1414234190802927642),(1498,1360178899908419598),(1499,554664543110365133474677137561),(1500,9298023808193931911324),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1094498968963571890),(1504,73450582456316567458594962),(1505,16616688737389691836617105506075492358),(1506,12282355862),(1507,71938244391981243870298246),(1508,8781668101465398689926),(1509,18136064235225958058344462),(1510,6862837375892594237487),(1511,100065222516752),(1512,16242155709),(1513,76171108344370893549813914),(1514,130857051480199),(1515,96718677547955175890878481),(1516,453120210480749292626196684832),(1517,130872971751863002314694698),(1518,11585118260682304167978),(1519,1135025316148207769),(1520,508945242947534865),(1521,202317723205649),(1522,1008885488952279121),(1523,4169401058205691543566),(1524,34154552733070276230823950),(1525,123158188392481),(1526,102265051283483),(1527,123159664394295),(1528,12987070831177165439005),(1529,119861130215514),(1530,1504264404458881038),(1531,163425616307353245215308726278),(1532,8929021365024385925136),(1533,133052987965554),(1534,123156845822007),(1535,58640023505268317957251218),(1536,102266662387770),(1537,96768768688270),(1538,190770636734478),(1539,8264983618769524621399),(1540,71938244450550581296488618),(1541,71938244450550581296488621),(1542,37783101309046965628436494),(1543,37783101309053013345042446),(1544,37783101309053011197304846),(1545,105565197271104),(1546,824256600088977543),(1547,102816283992218),(1548,8633913992245169733770),(1549,1094505567106941094),(1550,76473487157030168680571050),(1551,995415378779332754),(1552,8634076146023963771018),(1553,130307833036971),(1554,1139539362880913579),(1555,71937949244090909535092874),(1556,9335124487216131694765),(1557,1134992874514653275),(1558,1585329197751664672),(1559,8264979100320718872634),(1560,1860045476083662862),(1561,1504261105521393734),(1562,1504261105521393678),(1563,968374537145409671),(1564,8670987648018593210506),(1565,1135026963334570077),(1566,76170628670473785576784028),(1567,8966104026349072146571),(1568,8781708649256550097071),(1569,1013432525933666450),(1570,8191322758107861549202),(1571,1013426478418247825),(1572,15906635985),(1573,1071953480082710663),(1574,71939314388726255191449766),(1575,8191345281055142944907),(1576,8781438404139701903502),(1577,1067475718978773158),(1578,139101174456496),(1579,123709488152726),(1580,8191345281055680061597),(1581,13355929156955920621615),(1582,120410953367702),(1583,981902380739748039),(1584,1508732266602610702),(1585,60150922525369571753476231),(1586,8966189605741940719786),(1587,8781708649257221243050),(1588,11585037196439035723823),(1589,999916770792316961),(1590,981896331680506002),(1591,14161494195),(1592,233653804597265),(1593,14295900304),(1594,1135035757280059467),(1595,12282405030),(1596,116010960478358),(1597,100617059385486),(1598,8929233021562488823895),(1599,139101174358189),(1600,1089973376687440038),(1601,15772401839),(1602,8781501460032446128301),(1603,58639839069350577686372486),(1604,1818799),(1605,106115422748829),(1606,100062068351030),(1607,226506979418160),(1608,13691797685),(1609,157233317101590),(1610,7121262966551994310710),(1611,1414163272303001629),(1612,10134618249),(1613,815239504021627016),(1614,157233317150742),(1615,157233317150746),(1616,1135030261869674529),(1617,1115127105272613118710286232465629873531076614),(1618,139101174407344),(1619,1134986279256858705),(1620,702640713217220636),(1621,8781442908838572515472),(1622,119860794843274),(1623,103916131229846),(1624,5111721881941108017167564483813408),(1625,12282093703),(1626,37783101309056312685330464),(1627,13356005721448725102634),(1628,810742502135054470),(1629,71938244396500787288752267),(1630,4169401045560368422944),(1631,869291496716894349),(1632,71939794188743396533059756),(1633,8966180598540001484974),(1634,98966248267922),(1635,1053967119656853683),(1636,133602945179814),(1637,12282380463),(1638,133602945179823),(1639,9298230999068712468650),(1640,589318098243708411404715376774),(1641,8781519472781755277454),(1642,1071980970490773638),(1643,123159664549984),(1644,133055941099616),(1645,981870491076845706),(1646,562999986703835165),(1647,1013430877135913114),(1648,846779546229465235),(1649,70729281732942006387622062),(1650,118209782366361),(1651,1715940184686288925),(1652,15973703895),(1653,1139541010403442861),(1654,13577366650333239312401),(1655,15235186860),(1656,102816619585708),(1657,7158147443101441015942),(1658,98967590592646),(1659,106115422871725),(1660,138554707173556),(1661,1089950282312196177),(1662,8043694750228364476572),(1663,8670843516337842946223),(1664,11031603362225638146114),(1665,1094496769940316295),(1666,15089733908563463725062),(1667,123615100178949695544115210),(1668,8191345281055143190685),(1669,851283146192609437),(1670,842273747042017434),(1671,129758144315562),(1672,7121285486199533084817),(1673,1094478076094898346),(1674,133603213631623),(1675,102816619528342),(1676,842273747176317063),(1677,9664471121),(1678,66800641758581733673107611),(1679,1135023666880766131),(1680,8781492450084345192587),(1681,8781474434036232470663),(1682,8781501455634198216843),(1683,1058470170803429546),(1684,14351864157160289263626),(1685,118209782366355),(1686,15200680128819680116784),(1687,846779546565181594),(1688,589325654546643882297691291803),(1689,123708011577497),(1690,1139513522210095258),(1691,1094495120404078731),(1692,15238298682211642376206),(1693,846779546028318867),(1694,12081004715),(1695,1071963376224436399),(1696,67706598154436270779138183),(1697,119857236893723),(1698,10552519480646496944142),(1699,1008926170479853643),(1700,100067639132275),(1701,1139516821147631786),(1702,1657386789373345837),(1703,117657945169943),(1704,8633913996085943459883),(1705,8265123228708236394589),(1706,119858982183002),(1707,123157517066336),(1708,133055940837472),(1709,123157383315552),(1710,837755298705260571),(1711,128655075205226),(1712,963872585039691799),(1713,117659959230487),(1714,100953939833753197487767566),(1715,123154966257689),(1716,27505239328232134907527182),(1717,6641602565945359908880),(1718,139101174407328),(1719,8781654582419776725127),(1720,32342123247851515010088977),(1721,133605361377430),(1722,4169401060402902859798),(1723,119859855179931),(1724,183623408468015),(1725,304930057332454444543897592588960581296186),(1726,11806425149670160719904),(1727,1441187618913443865),(1728,9298140877039728304144),(1729,106665178751157),(1730,2398328957002045374481),(1731,14351864145614343364618),(1732,1008859097451601967),(1733,216198623187435542),(1734,12953550881),(1735,16242098231),(1736,869298093920878737),(1737,999917328870563987),(1738,869298093786661009),(1739,66497856896844568011686036),(1740,8744693534779314937998),(1741,6936696433977169379421),(1742,10551947470166701637649),(1743,202317723344913),(1744,1013430877135978650),(1745,1630397080600928330),(1746,13577366650333239713840),(1747,123315045737123898500644930),(1748,1914098568693375073),(1749,1071985917487882413),(1750,8781708649257690808459),(1751,837770148085809267),(1752,8302034738949941076113),(1753,176480005750844),(1754,106115422855322),(1755,309519165923789298674753200160),(1756,11142657661718971670542),(1757,8302025741648572711057),(1758,64684431138816591129526358),(1759,50180385215554181418736295569766285346),(1760,157240296472602),(1761,202317723312173),(1762,8781708621766947094667),(1763,1837515931799576582),(1764,7895909093815544946774),(1765,55012581810496695578968118),(1766,14351864159359312551942),(1767,1013430326238879898),(1768,133605025480790),(1769,9335065932172490965137),(1770,963856087936098331),(1771,76169411027718040785748122),(1772,173174826385422),(1773,2398346976349363945489),(1774,1071953480082833423),(1775,1292601819042373692),(1776,106115020071065),(1777,1657442320280895536),(1778,2213875024314650247182),(1779,963876435814228054),(1780,792376528217830102324822147098),(1781,7896075755043330637840),(1782,12953452577),(1783,673463561068343382183501725703),(1784,914292848910876689),(1785,1139528366422466646),(1786,1139534415615672406),(1787,1855545175393927200),(1788,5111721884662519493052617044910112),(1789,623986460910236736814894546973),(1790,1292559484488859662),(1791,1657393389933256752),(1792,2028404386283927211470834052063238),(1793,18136064257743956195098638),(1794,1878069770600538172),(1795,32342160285461448380203034),(1796,8966189605741135184006),(1797,1445724206372970556),(1798,1558304301117038651),(1799,12987471651544270290976),(1800,282280555275775393239384211510),(1801,55310754594341236060192782),(1802,12987070839973862924320),(1803,6751801097942045417504),(1804,64684283546847403920375894),(1805,1139543759115444390),(1806,1860036677842886688),(1807,100954087650979337919397902),(1808,226506979508272),(1809,1288079525166833696),(1810,1950108670390296608),(1811,1013431976714248337),(1812,5132048864944949278444710256140502),(1813,139104127303853),(1814,508966138031079456),(1815,130304678666394),(1816,6899906540166051127328),(1817,1771099121151471960081),(1818,1008910232930459744),(1819,1135028614683091123),(1820,176473763954702),(1821,15976740402312700493838),(1822,1589818502586564622),(1823,8781492448434943303822),(1824,138554706460759),(1825,12282150958),(1826,12281298967),(1827,73148055835491681759838354),(1828,8929048374529670332503),(1829,1000285777286411091199117246489),(1830,133048558166097),(1831,519991340534124161365844213847),(1833,66497856896835771717288075),(1834,1094505567106998442),(1835,981883686357270683),(1836,16241836119),(1837,1288077325338148889),(1838,12987642803173852938272),(1839,16979476592),(1840,102816418193547),(1841,846779546363707531),(1842,133051376656412),(1843,56826413428428287220326487),(1844,1139513522142986379),(1845,183623811121199),(1846,1139458538843021359),(1847,6491118808599336832133614406869006),(1848,1744450650320982378149293051691014),(1850,626463855466928354413874716816),(1851,37781330155877120197443598),(1852,76473265958251212253388978),(1854,2398346971401226027025),(1856,626454483561325352230268035104),(1857,4169401060404110942240),(1858,626468994582280366051613155415),(1859,8707921671313585160331),(1860,105559626489920),(1861,16241262679),(1862,7158160957197448724614),(1863,7158160958299108114578),(1864,12765709907790813421594),(1865,123154966773841),(1866,11843057419692470886414),(1867,12013764757),(1870,1134992875521056829),(1871,119857237327899),(1872,102816418201754),(1873,9335119957775363768498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574902,get4 s2574902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d21b0c6a706c1 0xabc1c98397048a 0x1a5c35f83cf07a2 0xe6c65e88268d4f) (w 0x180c728c79d1056 0x35ec0f586111052 0x24c04c80590392 0xbd446a8a229af7)) (q (w 0x2cfc4484e73954e 0x329c14481c5097a 0x216c44387e10ee2 0x72470983890706) (w 0x385a59fc9c30152 0x149c5b24e1792ea 0x2d963d7889117da 0x228c3808aa71cb9))) (q (q (w 0x38f671e88b49cf7 0x2a45b2c97516c9 0x7ac70bce1705aa 0x2cfe02c81c9167e) (w 0xa240e284bd1c79 0x1f7442b888508e2 0x18441c186030ede 0x7244e180a91c26)) (q (w 0x2edc6bd8b3f00b2 0x25da144c0930132 0x2a470986110c06 0xa240f58e3d9cda) (w 0x26402c81c9167e 0xa266bd8bb70126 0xdac1e6831d1269 0x19b4451890d0d6e)))) (q (q (q (w 0x7ac3d481650386 0xb2416982cd0ed2 0x72409c83891c26 0x2cfe3e888790666) (w 0x2204308860310fd 0x26402c80a9167e 0x24c1448821176e 0x2cfe18e836a8513)) (q (w 0x7240548e8912e5 0xa2441a809900b2 0x180c41542898126 0x4e425585171286) (w 0xc5c34b4bb7903e 0x8c463782af09aa 0x1ffc096834d0692 0xb4c2ac84b7176e))) (q (q (w 0x2a40e4875d08e2 0xcec1a08dda862f 0x202443b838906ea 0x1a5435b8e6e976f) (w 0x290c33888a3102a 0x11c41698bb71c46 0x12ac3018942976f 0x1b840ce8e1e8957)) (q (w 0x19c433a880f049a 0x20247118d711ad2 0xb4c2388bb70956 0x377a0cec1390c56) (w 0x180c3b844ab8712 0x184c3b784ab1287 0x6743ad87671c46 0x6760548559096e))))) (q (q (q (q (w 0x33941a68c6f1605 0x1640ce8bb7825a 0x35ee1c48e04833b 0xc5a6edc41b0ed5) (w 0x24c02c81c9033a 0x184c43f419d8512 0x220418bc80b0c06 0x387c096834c9c3f)) (q (w 0x1adc1578bd70462 0xb4c33888a30d2a 0x208443687691c46 0x1640e480a9033a) (w 0x67614485590126 0x228c3808a2f104d 0x1e740548c2f1762 0x2b544394bd7903e))) (q (q (w 0x387e2ac87a7070e 0x1ec425586030f65 0x2382255c79b0c26 0xc842fa8335101a) (w 0x66407282c9059a 0x2dac1e783cd06d6 0x199c25583870a32 0x1adc3368965121a)) (q (w 0x387c0bb8bb71146 0x156402c80a91a8a 0x24c02c81c917ae 0x6740f582890ab2) (w 0xcd4672880a81cb 0x1adc1b582f5079a 0xe1c33688a3121a 0x21b43d489851c46)))) (q (q (q (w 0x6740f580e51042 0x156404980590392 0x1a546dc40e58512 0x192c02641998ce2) (w 0x103c28986f0809b 0x20b441b872b0ace 0x117c20b847114ea 0x72409c875f08e2)) (q (w 0x15644198835096e 0x11ac25386f0833b 0x20b441b85670aca 0x2dac53684170a32) (w 0x6740f5879f0a32 0x228c4b286e10e02 0x235c0bb866d0ce2 0x20d440b80a91066))) (q (q (w 0xa2425b855901ca 0x4e40e4809300b2 0x39640689348127 0x1e6c35389331761) (w 0x6760ee880d0f72 0x92e317824b0c69 0x186c30f843b1589 0xc862af85ec8513)) (q (w 0x59c520443b8e5e 0xdf2255c8750f62 0x1a9e1d6864b84ca 0x6d2520c17f1b79) (w 0x240c54ac58116 0x99c2db4b6b800e 0x56a5ebc62b1c5e 0x34d26dcc04f0252)))))) (q (q (q (q (q (w 0xcda69ac01119e2 0xa3c06643378e7a 0x34f26decd0d0116 0xc3c1bd837f0756) (w 0x36f40054e1f968a 0x36f65a2804f1966 0x286a736c1dd1725 0x2a40ee884110c6)) (q (w 0xdf414981ae90c7 0x39b44314a1b8756 0x192a431c13900b2 0x2cd40da4e6d8756) (w 0xeac1be82931cdf 0x39d44314e7f8306 0x22c73748638ab6 0x60c006800b0756))) (q (q (w 0x40c30a87ba9cdf 0x39bc7508a1b1cda 0x39d60c18af30306 0x286c73681030451) (w 0x210c57987cb1cde 0x24c4318e750306 0x399c71848638ab6 0x342c0ee80590306)) (q (w 0x77402c81831c62 0x210c73f8cf09437 0x1640c18e311436 0x156c049886303ba) (w 0x2c00a8d6a90c7 0x342e29387b09437 0x35ae30a8c8d12e5 0x399e1d483ad1d41)))) (q (q (q (w 0x16405481dd1ad5 0x39bc08c8df89cdf 0x466431805903ba 0x56a6fcc32d0e79) (w 0x39be094834d006a 0x263428081871c9d 0xfe42a9850c9c9f 0x39d61f683fb07d6)) (q (w 0xdf41c08cbd1d15 0x263473a82151cc2 0x393c7188301061e 0x32f60ee855b1cde) (w 0x77402c8b951d09 0x39bc7278cbd1cce 0x218c2ad80590126 0x7746fd4b958232))) (q (q (w 0x32f435387ca997b 0x23d40c38e310602 0x1e940ee898d1cde 0x156c4318119172a) (w 0x64208cc0590126 0x1ffa431c0070012 0xef45624b9582ee 0x33c01c815a997b)) (q (w 0x2a46b580989bf7 0x35ae08c81dd00b2 0x230a727c03902a5 0x6c2461c0d300e2) (w 0x572531c1b514c6 0x2eac6364e6780a2 0x12c40d94e6f88b2 0x32441df83ff0212))))) (q (q (q (q (w 0x14cc08481b09923 0x54e08381529ceb 0x151e1de85470be1 0x3204008800b0421) (w 0x1cf47474e7f8c06 0x39fe00a8e7e9d0b 0x662747c5470fed 0x5f40e182290252)) (q (w 0x3a660ee815f0302 0x77474dcd1b12e5 0x332752c0590152 0x8a4163804f1966) (w 0x22c0c0817d1d32 0x28dc46182289d33 0xa7c14b897308ca 0x260c29b8103036a))) (q (q (w 0x77474c8e7507fe 0x260e04580590152 0x244c4288db70dad 0x5c1f587f50f7e) (w 0x18ac1f7800d0026 0x3a9274cc05903ba 0x54a4c1ce991306 0x4a41a6800b006a)) (q (w 0x3aa610a8e8c9d4f 0x298a755c18102fa 0x3a94648808d0a6e 0x3a644c18ea71d56) (w 0x3a3c3058e7e9307 0x5c3018e489cff 0x156c4c18e7f0026 0x46404c80931ad6)))) (q (q (q (w 0x1640ee8e509307 0x38f40ee80591c2e 0x77402c89831ad6 0x25ba08cc1190132) (w 0xcec6c5496f8a2e 0x3a544be49838672 0x385e4c183d11ad7 0x204271ec0a903ba)) (q (w 0x145c71e81dd1d06 0x392602c8e3d1012 0xebc408830b1721 0x202440a819d0c16) (w 0x15640ee81391c7a 0x1642ac8e490152 0xc2e2ac8872833b 0x2ad45784e498232))) (q (q (w 0x11ac367861b094e 0x1c042b2856708ce 0x19b445189650e8e 0x5d46944ab58a2e) (w 0x2e0c55a81c50386 0x220c3ec885314f6 0xb2416a80a903ba 0xb544088395059a)) (q (w 0x71419d8646956b 0x186405481dd1cf6 0xb5428b8ab51022 0x34a672f8890956b) (w 0x392455a88110c26 0x16408c819d05aa 0xc3c25a8e46833b 0xd341a4898d02ae))))))) (q (q (q (q (q (q (w 0x1564049819d025a 0xac738419d8232 0x197e32f8122956b 0xabc0ba81711569) (w 0x1adc45188b30386 0xac255ac3cf11e2 0x21ca723c20b0412 0x16471e8e4985aa)) (q (w 0x2edc2ac88090ab2 0x209c1c488909ca3 0x39ee02c8e3d05aa 0x285673d8a150ffd) (w 0x38f430982d51cbd 0x39271eca1500b2 0xb5474082af048a 0x19c434a88110f72))) (q (q (w 0x1ffc71183850706 0x77409c8a151c7a 0x4640ce8e510152 0x37a250ac38100b2) (w 0x19b4451890d0d6e 0x209c0bb8e231bd3 0x39271ec1dd00b2 0x1adc1b583cd063a)) (q (w 0xb3433688a3121a 0x2ad40bb8e230592 0x2a43dc88030ffe 0x156456a8e3c81cb) (w 0x285407281dd00b2 0x394425b81dd0272 0x2edc02c8119033a 0x1f7a072c19d0232)))) (q (q (q (w 0x1f4a08cc3e107c6 0x21fc51b830f1282 0x1854405898d0c22 0x39443080e50702) (w 0x25560728954833b 0xdd61ba8c0711a9 0x1f4c0c38c071c61 0x21841ba87691b72)) (q (w 0x25542ad8059131a 0x6760ce80e50126 0x20470f8e750c1d 0x60c5798dbd0fa6) (w 0x25544c6855b1602 0x6740e788dd0f52 0x356a0cec0e50126 0x2964109437584ce))) (q (q (w 0x22024aac3791282 0xe1c1c487a91cfe 0x2a44258d891c26 0x21840ce882112a6) (w 0xac250ac05901ca 0x2d1a55ac36916ba 0x18ac04589951cea 0x22c0468c9095ab)) (q (w 0x232423288c295e7 0x40c43e887b0fa6 0x6c414b829f15aa 0x2bcc0da8a631cea) (w 0x28dc6c48b351d56 0x23743d48e7f1102 0x2a44a98a15039e 0x212c02c80930ab6))))) (q (q (q (q (w 0x3940ce882110c2 0xe041a0891c833b 0x2a44c1819f12fa 0x57c1a081c6833f) (w 0x249c33a837d055e 0x179c394872f049a 0x256430383748e53 0x1ca42df85c110f6)) (q (w 0x21fc02c80a910fa 0x1ea471a880b0c26 0x202c02c819f039e 0x1646c480e51102) (w 0x394410831701ca 0xdd65ef819c833f 0x2c2c68b854707fd 0x212c0cc8bb10f52))) (q (q (w 0x164054855910da 0x3a3c6ad4199825a 0x73c3d4884b0c16 0x67c41083750332) (w 0x1646c480e5033a 0x39bc0da419981ca 0x2bec58a8445033f 0x356c1ff85d30122)) (q (w 0x156442586050fe6 0x73c4c1864686eb 0x21fc1ba87a91326 0xd8c049880b0c26) (w 0x22041c489b110f6 0x21b40cc81770152 0x39402c819d0ab2 0x1ca61b18bb686eb)))) (q (q (q (w 0xffc1df829100f9 0x21fc2c186050fe6 0x1ca440583750c26 0x212c31589b110f6) (w 0x5dc1b180590152 0xe240ce855910da 0x36240cc80e51102 0xc5a1bac0e500b2)) (q (w 0x6740cc8363176e 0x162072c37501ca 0x24b443541999b12 0xc5e3158ba2833b) (w 0xdd627b848709e9 0x121e408861510cd 0x572394c7230bd9 0x5437f48c38212))) (q (q (w 0x300246ec0110016 0x1e9248ec3bd0776 0x4240ab492d9cca 0x2c00a86d69363) (w 0x211448b4a158022 0x245a531c86f0f9a 0x245e3ec888310a6 0x2bce446851710e1)) (q (w 0x2c061df829d0361 0x18ac2db82911981 0x2d7639785ec968f 0x20f25d1c62b1851) (w 0x39440086130c06 0x20cc2ac8924980f 0x100c36e8bf49853 0x2a441a841b1076)))))) (q (q (q (q (q (w 0x32460728c290fd2 0x330620a85110a19 0x20e46038c91107d 0x1cdc5364c0781ca) (w 0x2bec40b841517ea 0x304c03e85bf04ce 0x181c1ff851714be 0x20f43018605107e)) (q (w 0x18ac400882f0c26 0x301c41a883b08de 0x30a407287e90152 0x160c5164c2981ca) (w 0x39460388011852 0x28fe51f807c945b 0x2992603c1d10f3d 0x151c0864a6584aa))) (q (q (w 0x182c0ab8d17131a 0x2c2c0968bb707fe 0x20bc049855b021b 0x2eda614ca2d01ca) (w 0x28b4614855b17be 0x3aac68688169853 0xac43cf824d04aa 0x1cbc4b9892703a2)) (q (w 0x18ac66a82310806 0x15644188a37105e 0x324623787e90152 0x265c6dcc7230805) (w 0x163c5994dbd938a 0x32442be8dbd102e 0x2544301883f1076 0x1fa441a8c290ab2)))) (q (q (q (w 0x32460728839145a 0x2f7a6dec5190f3d 0x2b12086cbb7021a 0x1e7c59a8eab15aa) (w 0x11bc4b981d117d6 0x2544303883b1826 0x1fa441a8c290152 0x20bc0868c911062)) (q (w 0x28b451b809301ca 0x39628c8a168127 0x186a086cb5f141d 0x5fc3e14a179222) (w 0x2b561478d3c945b 0x4400a86130da1 0x2d9a5afcb910016 0x11bc5af8901076e))) (q (q (w 0x106c408860b0152 0x357c30987ff04aa 0x70a5dbc09300b2 0x30a60e88bdf82ca) (w 0x23bc648c5591011 0x2ede5db8e590c26 0x145c569cad31021 0x2edc309880f102a)) (q (w 0x184c64880489c27 0x1265db8e131cb2 0x20425dbc3a507b1 0x1d6c20d81671526) (w 0x384e309880f0f36 0x39643098c91100d 0x7b40fb8e131923 0x1240498bb70392))))) (q (q (q (q (w 0x184c5698814976f 0x2edc6af84eb1876 0x324404980491472 0xf5c16389008093) (w 0x380c447838108de 0x21d405481770836 0x20a412a8d8f0ab2 0x222c40980590126)) (q (w 0x190c37e4ad38092 0x2a407281d10c87 0x1ec46c7855910ea 0x204c4458ad31472) (w 0x356402c80930092 0x106c0b38a928093 0x1cf400a87d495a7 0x1eb40548c28976f))) (q (q (w 0x7446a24c29904a 0x30ee40f87a70152 0x32461db83b319dd 0x2ec26acc6030091) (w 0x23ba6afc51911ee 0x76c3aa4e039726 0x3a8c73c4e1383a2 0x38c633a81c29c3f)) (q (w 0x30ea71ac73d0fa9 0x185464a4e3d9762 0x76c3ad4e5187ba 0x23bc72886151726) (w 0x1a4a728c0931bc2 0x2a446d87cf1c0a 0x1f8c00a800b0022 0x39442ac8c010882)))) (q (q (q (w 0xb1c6ac80591bc2 0xf641c083dd052e 0x181c1e04e518126 0xa5c0248e511cb3) (w 0x356404983d907ba 0x209c12a88889ca3 0x76c1a0875a9cbf 0x19d415781c3038e)) (q (w 0x23243b64e65924e 0x39be3ae876b0ee2 0x30ec6af8d450f39 0x264c2b3870b0cea) (w 0x2a468d8e030ab2 0x7240f681f71cf3 0x356402c80931ca2 0xcdc2ac87ca9ca3))) (q (q (w 0x39fe1cf83d89cf7 0x1cf4300850106fd 0x39fc2ad8cef1a7a 0xcda740c3d90742) (w 0xf641d08e810ab2 0x1240498e7f1472 0x1dc2741ce511d03 0x1a4430f86f505ae)) (q (w 0x264c2b387030e8e 0x149c1b246919a36 0x219c3d2876510ca 0xe043488559033a) (w 0x272a1b2cd1b07ae 0x219c4328e650e5e 0x39943854691833a 0x1a442ac89930ace)))))))) (q (q (q (q (q (q (q (w 0xb1c1778db502be 0x53468d80a906ca 0x3a0c0e481ed03ee 0x24c3158d591ca2) (w 0x107c032436580b2 0xb3c11a807b1346 0xac4141838b05f6 0x1a541b6836f055a)) (q (w 0x70c3368671121a 0x1ea43b480a902ca 0x21e40e481ed03ee 0x19612a88490fa2) (w 0x1da45f280a31191 0x1ec1768d5a80f7 0x22041ee82c70fe6 0x2084032887d0c06))) (q (q (w 0x21ec02480590126 0xf62024c3651016 0x3a0402440658742 0x21b42ac8bee8093) (w 0x202c43d887d15a6 0x1da40f687a90392 0x24c02481f706ca 0x8d63218a868093)) (q (w 0xbd41a481251d09 0xab2167c22f06d2 0x1ab434a83658152 0x11046008255059e) (w 0xf641db83811ada 0x3a12167c3dd058e 0xecc1c5c22f002a 0x24c348c3b70c87)))) (q (q (q (w 0x8b417747f38092 0x14444a28c809ab3 0xbbc14d86290c06 0xf5c6ac82c700b2) (w 0x7dc0548d1b0fe6 0x12404982cf0392 0x54431447f380b2 0x30a42938aa6928b)) (q (w 0x1eb41c8888d0f5a 0xe2a728c825111a 0xf741ec82971bc2 0x7446c54e6583ee) (w 0x36945f64e818f5a 0x1c8c65081c71b4b 0xabc34b88b31266 0x43c7408d8b0152))) (q (q (w 0xf043718231195e 0xf7414b82c71cca 0x12402c81f707b2 0x2a82732c7f30126) (w 0x95455a4e8183da 0x19c434a866d121a 0x2ad44b9881c956b 0x3a0e087812d038a)) (q (w 0x209a5e5c2551795 0x8c45e58bcd979a 0x3a0c1a4834d05ea 0x209a742c0a91a36) (w 0x2f2c459882b1a5a 0xd3417a8231055e 0x346c7428e830692 0x2f8c4134bcb8152))))) (q (q (q (q (w 0x19c44c7869511b6 0xb1c737810f038a 0x2a45e5838107ae 0x1247408e131ca2) (w 0x1fcc7328d1b0126 0x6543d94e8380b2 0x1c8c05e81c31b4a 0x1a5c45986551266)) (q (w 0x3a0c1a68231055e 0xe041eb82c71cde 0x2a47098e511796 0x1fcc7328d1b1d02) (w 0x1956049804900b2 0x2eec0c386a71a5d 0x26341d289550252 0x1a9c4b988428d4f))) (q (q (w 0x346c0e4812d0ab6 0xe941ec81f70152 0x36d44998a608d4f 0xabc67887f38d2e) (w 0x1a9c1a4834d0462 0xf6416381c90152 0x12402c83a518aa 0xe2a353c6550126)) (q (w 0x39fc1ec89558742 0x35d2697c1f71797 0x219c43587a50a4e 0x345c6d2c10f025a) (w 0x18ac1ee8799029a 0x394651c8d2f1c26 0x394469783a105dd 0x16402486550d4e)))) (q (q (q (w 0x1fcc1774e658126 0x36941a68231055e 0xb1c73283d9029a 0x34bc0548e131ca2) (w 0x18ac32a8a390d4e 0x1956049804900b2 0x1a541c08b6711b5 0x1ea2353c671156a)) (q (w 0x1fce0e481ed159a 0xe043b480a9156a 0x2ad61ee83d703ee 0x2f6c2e0874f0c39) (w 0xf6416783811102 0x2ad4163825503ee 0x2eca167c87b1042 0x1ea41ec890d02ca))) (q (q (w 0x236c51d87f30d26 0x1ec05188810d4e 0x2ad416382cf0ed2 0x21ec049882104aa) (w 0x195402c804910fa 0x18c42ac89928093 0xe044308be5112e 0xf5c440814d03ee)) (q (w 0x28e43158c5507ba 0x39fc6ad407b8126 0x2a84167c1f705da 0x13ec54f4a3b8126) (w 0x5346ad8db50536 0x21b42ac88611476 0x1da46ac81cd15a6 0x28e43d4807b059e)))))) (q (q (q (q (q (w 0x195443d887d0092 0x2d1a024c0930c56 0x24c1ec8c910c4a 0x34f4667407b8092) (w 0xb3e315814d99de 0xb3c27dc32f07b1 0xf741ec82970092 0x288a03dc07b0126)) (q (w 0x724701462583a2 0x28ee049865583ee 0x1ea55ac2d717c5 0x159a32ac0930caa) (w 0xedc45187011aa6 0x2b362ac80930766 0x35145b3ce3d0f39 0x7b40e48acd1767))) (q (q (w 0x7dc68d80590152 0x19542ac809300f6 0x233232ac09307ae 0x1c042b38511137e) (w 0x2ecc33888a3131e 0x7b40e48a3b0ab2 0x7dc68d80590152 0x195404983d3058e)) (q (w 0x5946f8465580f6 0x72432a8e789477 0x16403d81f703da 0x16fc2f446558126) (w 0xab420a824d0b72 0x21f444b8be51526 0x594338898f0d2a 0x20843d487690fe6)))) (q (q (q (w 0x7b40fb80a90caa 0x124315807b0392 0x6203dc09300b2 0x23742de86d71476) (w 0x34f400580150022 0x17a63158c0119de 0xc5a32ac4471181 0x532460ccef1a7a)) (q (w 0x18ac1d2839f0742 0x36ac2818cfc829b 0x7dc1778b2b04ce 0x28e40a683d907ae) (w 0x1ec04980490c56 0x5360e687a880f7 0x17ac49685bf1985 0x11bc15788b30e46))) (q (q (w 0x1640e887af0152 0x1640248d8b058e 0x71a51dc10f058e 0x2a40b282af119e) (w 0x28ec41087a9119f 0xca41188349021e 0x190c1678de10dc6 0x164049804900f6)) (q (w 0x1cf2321c297058e 0xa5c3218ce50652 0x494108464380f6 0x28ee1a4834714b2) (w 0x2b361a68d411775 0xb5c3ae81650ea9 0x2a43ed4bb397da 0x2ecc630845e97b7))))) (q (q (q (q (w 0x28ec566823117b6 0x2654743841507d6 0xcbc167829f0522 0x7b40e4862b1a36) (w 0x190c1ee81f70152 0x1ec2ad869100b2 0x19c2167c0930092 0x2f943f98bb39322)) (q (w 0x208443e8769112e 0x190c1ee81f7059e 0x346c53742cf8126 0x2f6e0fb80a90392) (w 0x21f43b489851525 0xedc20a899317b6 0x339419485e9132a 0x7b40fb82cf0ab2))) (q (q (w 0x18ac32183dd0392 0x24c024807b00b2 0x159c71e8ca8859f 0x2a434b893311f2) (w 0x35122f4c0a9055e 0x22043d483910e72 0x264c2f48821130a 0x195431445e98152)) (q (w 0x17a4177829b1b56 0x33941a682f50462 0x164315855b025a 0x7dc0e48a130092) (w 0xb3c1eb82c707b2 0x20722f4c09300f6 0x346c22f46439baa 0x195647f81f70152)))) (q (q (q (w 0x195441087f30ed1 0x8c415786971266 0x10541f58a3b159a 0xa3c14d8dab1d0e) (w 0xb1c05485e905de 0xf6450983d703ee 0x1243158059059e 0x2552167c09300f6)) (q (w 0x33f46d545e9873e 0x3394180833704ce 0x25fa32ac62b0ab6 0x250408782311b16) (w 0x1ce61a4834714b2 0x33c459585031b55 0x72416386550e72 0x28e42f483d907ae))) (q (q (w 0x12431582cf131a 0x3652024c09300f6 0xe44739407b8742 0x1ebc41380938136) (w 0x24c43b42cf9122 0x20ea049c81f0f4e 0x1dfa281c78f03d2 0x38d232ac1dd03ae)) (q (w 0x1f3a39cc01519de 0x1fce00a80110016 0x75c3a982ed0eed 0x182c1c5495583b6) (w 0xf6410082ed131b 0x1a462ae869107ae 0x1dca566ccdb0691 0x2872595c1d703a2))))))) (q (q (q (q (q (q (w 0x287a5edce5b08de 0x1df4054846f02ca 0x327a630c7730f1e 0x1a9c72d46438c86) (w 0xa9402486908d4f 0x7c468d46918aba 0x330e0f88d949923 0xaba697c1a10c51)) (q (w 0x2a364938675151a 0xee414d8d1b1289 0x251415282ee928b 0xf5c1ec81f10e16) (w 0xb1c0548a8d0772 0x363434883b907ae 0x4fa348c6910772 0x20e209fc6750cae))) (q (q (w 0x235c20d88171652 0x20c40af85591066 0x257c72d81c308be 0x251638587010cea) (w 0x3a3a6a0c5591061 0x304a6a9c691105e 0x1a446a98dd58c16 0x20cc2708d409aa7)) (q (w 0x3a246af89450ad2 0xa9402486550efe 0x354c3cf8dd50aba 0x2bea348c6910152) (w 0x2d9a4a2cb73052a 0x15643214b678152 0x372443546439876 0x30ee2ae89930ab2)))) (q (q (q (w 0x159438586750c85 0x396c3b94d419876 0x159428b8ca69aa7 0x2a45464dc98ad2) (w 0x10ea6eac70b058e 0x159c28b8891151a 0xb1c0548dc91a36 0xa6c177443b9baa)) (q (w 0x1d9c2ac87649b93 0xc2c4334df188e2 0x1cbc2b485670642 0x2a41638a8d1be2) (w 0xc8668d85688617 0xc842708d1b12ad 0xa940248a8d0e5e 0x2a418582c70aba))) (q (q (w 0x7240f8843b1baa 0x1eba185c3d707b2 0x31845ed88910a4e 0x264c04943218aca) (w 0x8c40878d8a8127 0xe2c19683470692 0xb1c185820105da 0x1241ec83d70392)) (q (w 0x21aa185c55d054a 0x285221dc79309c2 0xc846a0495785da 0x2a362ae82a50092) (w 0x2dc63b98b710f1d 0x13844338c3b145d 0x1242ac843b16e2 0x24a5b8c55d054a))))) (q (q (q (q (w 0x24e5468b710aba 0x396c3b981650ef9 0x1c2c33a8643193e 0x157415280490126) (w 0xb3a049c30b076a 0x30a2167cc2b145e 0x13dc12a8415132a 0x241c5b3817706da)) (q (w 0x1c2c38086750c8a 0x24c2758c2b059e 0x18ac197838b076a 0xc2c2f4830b0702) (w 0x145c4f88e228127 0xed40eb8776859f 0x1240498b2b0762 0x24e185855d054a))) (q (q (w 0xc2e3d980a91761 0x17a60ed81d70ea5 0xaba321c0a30ecd 0x21cc3b3864305ae) (w 0x1e3c0ef87ae8c87 0x2a363718c8083bf 0x15644728bdb1075 0xa9402486550efe)) (q (w 0xb3c41948e58aba 0x195440b883f11ca 0xb3e2ae82a50092 0x1c04472ca2f1075) (w 0x20cc28b8e231146 0xb3c27088310ab2 0x195441f88170efe 0x24c2ae82a50092)))) (q (q (q (w 0x251441c42cf8d22 0x396a5b3c4150836 0x156441884e113e2 0xa9402486550efe) (w 0x20bc6c149f18aba 0x6d25b8c6910126 0xdec1be89230526 0x15641d581831062)) (q (w 0x145c29388330f3e 0x20fc315855d0a22 0xac412182369247 0xdf4342824d055a) (w 0x57c0ba86330756 0x70c06e81130f3e 0x249c33a81c51762 0x1f0419985650e16))) (q (q (w 0x19544918833105a 0xa942ae80490efe 0x2dd2614c6910126 0x117a615c1c30dee) (w 0x18e450086cf08ce 0x70c06e811302ea 0x1c0433a895f038a 0x139427388e50e16)) (q (w 0x27c441980a91852 0x19545b88c131246 0x157415280490efe 0x24c41b882d0f82) (w 0x42a049c2cf0d22 0xb3e0d781b50966 0x346c50a81f1174d 0xc82348c5690642)))))) (q (q (q (q (q (w 0x11bc34889df1922 0x8fc09a43218ad2 0xc82348c3470692 0x19d472d43218272) (w 0x75c190870b11cb 0xed41d887f28643 0x27c61dc8a9c9247 0x13840eb8bdb111d)) (q (w 0xc8430886031403 0x181c00a432189c2 0x2804187893d0d22 0xc8430884b70272) (w 0x1a461d087508643 0x29723a8c03913ad 0x1802500c3c50126 0x225254ec3470b32))) (q (q (w 0xb5c6f54b718b22 0x17044648cb1058e 0x2a42378a0110ca 0x1574435881d10ce) (w 0x18b25edc32103ae 0x2f6c1e2809316e2 0x11e416b88c896e3 0x7c40614bdb813e)) (q (w 0x228c3808e0e8187 0x21ac40e85171c46 0xa640db4c2990be 0xd1a630c3b507ae) (w 0x18b46378c918b26 0x35062c884d09963 0xc84614862d1962 0x2dc41e2809303ae)))) (q (q (q (w 0x30a61da8cc296e3 0x32c6415817710ed 0x7c41ec83b11971 0x5dc3ae4cb99852) (w 0x18b41878c909987 0x4bc09882169923 0x24c6488b709bab 0x164c3164b71878a)) (q (w 0xd1c1e280931923 0x37c605486649bd7 0x1ac629381650d61 0x37ac079832d0631) (w 0xed45824deb96e2 0x380e238876e960b 0x24c707cc910699 0x22326f5cdeb078a))) (q (q (w 0x22e271ac82b04aa 0x338a45cc0a908de 0x34443cc4ce38602 0x1d9271ec34719e2) (w 0x19c4163886718e2 0x12bc0e287991a82 0xd1c30780a919e2 0x18b46488ce31c7a)) (q (w 0xf140498a5d054a 0xf140498e0f021e 0x37ac5b881d718e3 0x9c42de43218642) (w 0x8bc0058cf296e3 0x43c6f24cf38022 0x379630183209a83 0x37ae31685931c35))))) (q (q (q (q (w 0x379419083c50126 0x30be617881e9bcb 0xa6c68681a1153d 0x38f46788201051e) (w 0xf5c1ec8593068e 0x24c2ae862d074a 0xc846f28139078a 0x37963018dea8643)) (q (w 0x2caa6f5cda90e95 0x1dda645c1c91916 0xed41c54e0f8762 0x384c3a98e1b9bc2) (w 0x38f60e483d903b6 0x39463bb83b11655 0xa5c7288e1b1cb1 0x39460e483d907ba))) (q (q (w 0x3966054846f12e5 0x76c7098de11435 0x12ae30884aa9437 0x39963ce8167103d) (w 0x1dda739c3b507b1 0x30a40f88e79974e 0x2f6c35887530ee6 0x1df43c9878f0f1a)) (q (w 0x386e70d8a128d63 0xb1c336863d07ad 0x9540ed8d711b3a 0x1d9442f881d02ee) (w 0xcbc1eb463d90ca 0xa5c02b4e819ab2 0x7dc02bc3dd07b2 0x3a160548e9a9d07)))) (q (q (q (w 0x2072728c3211ca2 0x21943b2886b17b6 0x2d4c728881d90ce 0x24c1908a010d62) (w 0xbb41e04bdb878a 0x2f6c0fb83dd07b2 0x28043588e1b0c0e 0x3a1440e43c18642)) (q (w 0x38f4740860f1616 0xc8450086b1054a 0x1ac470d8e830782 0x381a1e0ca010642) (w 0x180c1e046b182ee 0x28061188698903b 0x207423c809f1902 0x27c416387531ab2))) (q (q (w 0x284c3c782a507ae 0x27c619083c10772 0x804176860b0eed 0xf042ae83d907ae) (w 0x1dda585c32113e2 0xf0458583b70766 0xecc46e4b0b8642 0x184428c88748767)) (q (w 0x7dc4ce44ab8956 0x12ae49684ab0c7a 0x18f63088e59111d 0xf5c31481f71b91) (w 0x210c6f9853107b2 0xf140498a5d0956 0x24c31e8b53054a 0x22b43d344ab878a))))))))) (q (q (q (q (q (q (q (q (w 0x2074255499d9446 0x12ae1e089f11616 0x7441ec83b70765 0x27c41e084ab0392) (w 0x338c49e87768767 0x31c21e0ca5d061e 0xa941e087910c22 0xc841e280930766)) (q (w 0x2a740088b6e8643 0x2974316893d19c6 0xf06599830f0692 0x345c3cc82c70de9) (w 0x21ac4338da50a4e 0xecc51c892d0c7a 0xf041e2809316a6 0xf1404983b30642))) (q (q (w 0xe8446e4321854a 0x322c51c83d9073e 0xecc19081c903a2 0xf0647382ac8643) (w 0x2a7c5898511116d 0x372468d80a9051e 0x72462a82a505de 0xecc19083a507b2)) (q (w 0x18f605483c08957 0x352c1bd824d02be 0xb1c0e484ab1a22 0xecc1d28c5507b2) (w 0x138443343218642 0x271c43943b38f1e 0x20762e08b3c8957 0x149c3b984e10f49)))) (q (q (q (w 0x175c2278d98916f 0x1440ad45d98bb2 0x177615085dc93e3 0x227254ec5591a05) (w 0x177c5b9489d854a 0x2cf60bf8e6c9617 0x24724a2c5df1289 0x30c04c491d875e)) (q (w 0x2dbe3158d6e8187 0x34fa5b9c0f319c1 0x18ac6264bdb8bc6 0x25564aa8654989b) (w 0x1732578c58915e1 0x7ac6d845cd8b12 0x322e0ec8d8498e3 0x1fe2569c1cd15a5))) (q (q (w 0x8344d147f99382 0x338668e837c9347 0x10f209fc1d3027d 0x7446af443d83ca) (w 0x3476238845e9a07 0x2cc269fce8b10cd 0x308425084ad07fa 0x352e14a8d3c9663)) (q (w 0x357e3b786110ec9 0x21ea6b7c28f04e9 0x45c5114d858b82 0x397c16b876a9b33) (w 0x5b43d94db184aa 0x207c28e879c9be7 0x38f60e987549c0f 0x394604f81cd1761))))) (q (q (q (q (w 0x39663b888770f66 0x1dbc43a8e510f61 0x39b60e587b29ca3 0x38f2741c1cb0f5d) (w 0x3362512ca250396 0xe7c1c54e3d8642 0x2322743c2971d0b 0xa7c6674e8b88e6)) (q (w 0x541088cd49d2b 0x846117800b0022 0x178c02c4e9999de 0x852751c62d1d37) (w 0x2c9c6044ea5861a 0x1eba753c5e104da 0x2f6a756c78f1b32 0x3abe11d85e312f6))) (q (q (w 0x5343b44eb180b2 0x17842db414d9c26 0x219c75688269c27 0x3ace28b85649d5b) (w 0x1e3a495c3b51255 0x72c3d44e839d06 0x2afe2008abe9d6b 0x3ade40f8a870f39)) (q (w 0x1db275cc0a10ee1 0x7240fe8bed0f6e 0x3af617383d69d77 0x325a745c2d71d15) (w 0x72c3d84ebf8722 0x27346234ec18f22 0x5945f049cd929a 0x3b160378dd49d87)))) (q (q (q (w 0x1e743ae809f1761 0xc11b4ec7903e 0x83432488e10d0a 0x161c2c48c5a8007) (w 0xa0c18f82430006 0x236c532836d0562 0x243438a869504aa 0xe0bb866d0ce2)) (q (w 0x1464517890916e9 0x7d475d420d82da 0xe0018e228487 0xedc6ca431f8152) (w 0x36561868d2a8b0f 0xde22a7c1db0a9d 0x3aee67883470566 0x2f6c186830117fd))) (q (q (w 0x2092764c23b068e 0x30fa75bc82b1d6e 0x30fe69b82c11582 0x333a6e2c0ab1b89) (w 0x4bc4a44ccf8426 0x3540d480d09293 0x3b2e05482b08353 0x3b3640b81e90ef9)) (q (w 0x34d2767c46f1865 0x34d2768c37d075a 0x28b269aced104ca 0x28b60e8879f02f6) (w 0xdec12683811359 0xc341094ed186fe 0x3862769c37d06f6 0xeec00a4e19825a)))))) (q (q (q (q (q (w 0x40c2a28cbd0366 0x13d44838df6997b 0x36b61378dac9dab 0x301a6decdbd1065) (w 0x14e42844c0783ba 0x3b661d78ed29daf 0x3b6e41c873f1065 0x1f0a516c1dd1459)) (q (w 0xc443da4edd83ba 0x3b7e39b8c328f6b 0x10b2770c4b5036d 0x3ec52d4ee3888e) (w 0x20fc293879e81f7 0x3b9e22380b29dcb 0x3ba607b80f90c01 0x1522775c1dd1825))) (q (q (w 0x2a6c1b54eed8962 0x9ac1bf4a9b8d5e 0x334c49480109ddf 0x334e21285049253) (w 0x3bc61f683e909a1 0x2c8e1fe84491645 0x3bce21281870a15 0x281a1a5c9810695)) (q (w 0x11cc5bb498199a6 0x3a2e0518e8a99a7 0x3bd61fe8495140d 0x333e10b8229199d) (w 0x33c06a82990129 0x3bde4c78d9e812b 0x271a547c2e1151d 0x3bc41ff4ef98736)))) (q (q (q (w 0x1e6c4cc87fe9df7 0x367c4084efd901e 0x3be44154eff8eb6 0x3c063ce8825104e) (w 0x21944338ef910d5 0x21541ff4f038f4a 0xf2e32083ca9e0b 0x3c1e3ad8b770ffd)) (q (w 0xfbc1f680171779 0x3b7e76f8b749e13 0x3c2e4468b7510ed 0x10aa6f9cdf310ed) (w 0x12ac438442b888e 0x106c12a89008957 0xf401c84d69e1b 0x3c3e7118870807b))) (q (q (w 0x20cc41c8a99107d 0x1d5254cc83b0f3e 0x2a402c4f118142 0x7640e787549e27) (w 0x3c5e0bb84f49e2b 0xb8408a83570b41 0x7cc40b877d0eba 0x16860e481f503de)) (q (w 0x3c6645686f71e2d 0x21ec3c48d4713f1 0x359c3c449f99016 0x4543a14f1b8bd2) (w 0x1d0c2d3887a9e3b 0x3c860ee88389e3f 0x7744194f2390f6 0x3b7e0bb8ede9e4b))))) (q (q (q (q (w 0xe245368911138d 0x21f4436887b1a8e 0x27bc02c4f27906a 0x235c71185a9012e) (w 0x2a4c33a89310ed2 0x29b40bb86fd0df2 0x21b443d8d470b82 0x241c5ba49ef90fa)) (q (w 0x3cae5c38a989e53 0x1dfa796c1cf0f4d 0x1dca797c79f0396 0xe444854f3183aa) (w 0x3cd620d8f3382da 0xd9a79bc3890ac1 0x3cdc41d89c70b82 0x265c4838b750836))) (q (q (w 0x159438187470e02 0x20cc1c484aa9e6f 0x240605189008957 0x2dd2706ce0d10e5) (w 0x265c483841b06ce 0x3ce605088e886cf 0x20943ce8ce71e01 0x7544174ce79056)) (q (w 0x114c25885509e03 0x95479a4f3b962a 0x1ac612a86b09e7b 0x73c79fcaa71c45) (w 0x1ac61c486b10f5a 0x2a44cc890f1a89 0x4544534f419a86 0x25e427848a79afe)))) (q (q (q (w 0x106c12a8c690b56 0x25e64cb89071176 0x3bb27a1cf2510d9 0x1ada776cb1508a6) (w 0x2d3a70ec0591c3a 0x2b2a475c36b11d6 0x1ac47514acb88e2 0x3d1649889ba8d63)) (q (w 0x3cd27a3cb371dd9 0xd8c44487af1cbe 0x3cec3588f2a9e6b 0x1ac65c385570a22) (w 0x23ce51788f30c3d 0x129c233846b0dcd 0x241c47c84f10ace 0x3cdc30f87450e9a))) (q (q (w 0xd9c6dc4f2b8836 0x20ec41c88350b82 0x37c1b543678712 0x19b44568f2b0c8a) (w 0x5dc6bd81dd0dfa 0x20ec2f788831c1a 0x20e40ee88f281bf 0x37ac4e348f39112)) (q (w 0x3c9c47980df1b73 0x12dc3588eed06ce 0x285c5ba40df8a22 0x24445ba43678b82) (w 0x277c22046b1938e 0x23ce30f874512f2 0x30f4488c1c91e7d 0x144464484b100b2))))))) (q (q (q (q (q (q (w 0x3d1437c49798aae 0x3cd43d68b750b82 0x3cec0bb89790722 0x155c64480590a22) (w 0x181c4794979970e 0x322402c85111222 0x2224237887a91e7 0x134c0878b751e3e)) (q (w 0x19b44b28f170906 0x724054817711ae 0x35d2488cc8900b2 0xf6250bc1d7022a) (w 0x144447983811222 0x2b2c5ba876a91e7 0x159c380890702ee 0x7240f889ef1a36))) (q (q (w 0x11041b38a149223 0x181c48881771ce6 0x153477688f30c56 0x37e06f851112f2) (w 0x7245ac82d51d45 0x30f4255874f0d82 0x20cc43985111e76 0x37c2ab84b1170e)) (q (w 0x23e47928a2e91e7 0x21b477684ab0e9a 0x37c439851111e6 0x21c40e48f408e9b) (w 0x1e9c79d8c3d00b2 0x37c5c384b11912 0x363451748f38aae 0x248c43885c1147a)))) (q (q (q (w 0x15343a685111dda 0x37c43988f310da 0x25c08781c681bf 0x1d3611d8c7b069e) (w 0x12c41e681c91879 0xbd43a68815066a 0x93471a836b00b2 0x242c36086750c8a)) (q (w 0x2234785841b0dfa 0x144479d8df312ea 0x2e1c06f887706c6 0x7745298a6c8e9b) (w 0x3bb4237888d0836 0x14443a688f39102 0x37c448883f10ee 0x1d342ab88f28e9b))) (q (q (w 0x224441f88770a22 0x7f472c474d81be 0x1bf433a84b1187a 0x144479d8df31e16) (w 0x37c5c38c8900b2 0x2a475148f38e9a 0x29b437c86e117ea 0x2204776888d0836)) (q (w 0x224443b851111e6 0x37843f148f381be 0x1643c9892b1217 0x28bc05481c903ae) (w 0x241c370870108be 0x2234785841b0df2 0x5dc776846f10ee 0x23cc2ab854d1102))))) (q (q (q (q (w 0x37c43b88910e9a 0x73c79840df8a22 0x23ce6c2887c8e9b 0x21ca488c5c11375) (w 0x106c507492388de 0x26ee711886c92f3 0x301c41a81cf0f51 0x2ef4079860093df)) (q (w 0x49c0aa4a3d89a6 0x180c06f4c078206 0x36160e6801881bf 0x2b9678b817715c9) (w 0x20ea6c8c1f11b21 0x2f6c02c48d191a2 0x37ce2ab8ef09bd7 0x180c1fc83fb0a92))) (q (q (w 0xc2a06fc0df1c1b 0xc2e3d9888d0d56 0x20fa355c74d1e5d 0x1ca23a6c7b3039e) (w 0x1d9c459847305ae 0x3b1a321c8730c86 0x207c415879d165e 0x106c56c87ac965f)) (q (w 0x339c40b4e3589e2 0xe6c55183ce99cf 0x1ebc60887549cb3 0x2b4c3af4ec78f5a) (w 0x3b1c72c88391076 0x3966185889d0152 0x28243c783571021 0xe6c551839b1afa)))) (q (q (q (w 0x4541ab8be89547 0x1e6c3d787730152 0x2a411a4aa39546 0x2a8c3cf883917d3) (w 0xa5c6894aa38616 0x395c036807313da 0x2d246eb80530316 0x2a8c303830f1576)) (q (w 0x15dc6738e5903f2 0x155c06f85111912 0x153425885510392 0x240e4818d7c93db) (w 0x32241cd8ef90aee 0x1e9c419887110e6 0x155c28889ed10ee 0x2d8a4f6c1c90a9a))) (q (q (w 0x1f22551c8891d3e 0x38d25b1c1c90152 0x10044b284d10906 0x59c0e18a750cda) (w 0x2a8c5b1876b08e6 0x3b1a5b1c0a90392 0x2d8c3d7875505ae 0xc2e0e4830b0152)) (q (w 0x195c0e181950179 0x17ac318872f0cea 0x1d9c2e0847305ae 0x21dc3d3887110e6) (w 0x32242bb80a90616 0x27b40fe81c90aae 0x155c28884b1187a 0x1cf205ecf3b0a9a)))))) (q (q (q (q (q (w 0x31120cac30904be 0x2c745aa430b9b26 0x15de0958b168a9b 0x6561be819506f5) (w 0x1d5a4f6c23d172d 0x120c5594b5591be 0x275a559c4d309ae 0x84a5b1c23f0262)) (q (w 0x344c2b1807302f6 0x205c0ee8820972f 0x339e2ab8c88987b 0x15346c9c17b042d) (w 0x11bc4444e35963a 0x28bc1e489ca9caf 0x1c644cb88f90e46 0x3ca439143c988de))) (q (q (w 0x294412c89cb00be 0x16a42c087110d1e 0xe641ca83c9141e 0x106c6dc85c108de) (w 0x20ac40b88271042 0xa943de88251046 0xb1412f8cee8e23 0x102411e84d50072)) (q (w 0xeac6774e598bc6 0x181c72c8e351d8f 0x17bc5c387110bf2 0x8f42ce4e358a22) (w 0xde272cc5e30812 0x3bb646f817b0426 0x3a822a6cb1d0a9a 0x39642a681a70756)))) (q (q (q (w 0x14443888e350c0e 0x2f45c380df0bde 0x11bc1e486308e23 0x208402c897905aa) (w 0x20944158817104e 0x18c60bf8d928793 0x118c230841b1cad 0x2fac0548e309b27)) (q (w 0x68427a80cf0dfa 0x2202718c51102be 0x17ec1bd4e3591e6 0x2fac31e4e578c62) (w 0x33c0af824d113a 0x1d5c1bc844d08aa 0x12c42fd85490356 0x1c26a80330072))) (q (q (w 0x37c2be83c90812 0x395c2fc851100b2 0x2e1c388857d0792 0x33e28880df017a) (w 0xf2406783a71d8d 0x2e1c06f85110afa 0x267a067c711017a 0x24143918ecd0092)) (q (w 0xb5423785c11396 0x209c41080590836 0x6ae412882b102e 0x2e5a1e4c903138d) (w 0x2f94480463d96c6 0x21ec43e87690836 0x240e0bf8eec9203 0xdec1be8e6111bd))))) (q (q (q (q (w 0x2e1c0d586071206 0x17f41bd499f8a22 0xf424180331c62 0x1644cf8a45162e) (w 0x2e1c0d58455089a 0x445aa499f8a22 0xeac00583ab0c0e 0x6ac303899f034e)) (q (w 0x424cfc511170e 0x240c5aa4e57967a 0x17f471887569207 0xfc01a84d50906) (w 0x6ac2048bd50b3a 0x240a718c0590a22 0x395c7188b55034e 0x1154226899f0c56))) (q (q (w 0x14445c381ab0c0e 0x6ae08a8c9c834f 0x359222ac8110f1e 0x69c2a449038682) (w 0x2e1c38880cf0962 0x6fa067c0bd01be 0x21c42e08a351e4a 0x21dc5c3886d10e6)) (q (w 0x33e05e8511019e 0xe046c88a710eb9 0x28d20d3c41b1b72 0x2a45fa895f0e46) (w 0x106c2e081a700b2 0x209441588271042 0x6540d083d8834f 0x225c48041bf8746)))) (q (q (q (w 0x240c64e471190fa 0x249c33a895f0562 0x2a42b3870b0e02 0xdf412687109203) (w 0xf641d181a103e2 0x93448047118746 0x6840f8837d1a36 0xf641d185110392)) (q (w 0x18f402c83a30e22 0x14440d383a3037e 0x285c40441a1970e 0x6fc31e87870fe2) (w 0x21cc43683a31472 0x33c5c381a1103e 0x2f605e80df0a22 0x3022067c26b0425))) (q (q (w 0x37e1e682c70702 0x1eda05ecf470179 0xb541b241a183b2 0x2f630180bc834f) (w 0x20e20dfc0a91855 0x25f231ec79f0f92 0xb844be47119306 0x28c34c47f18142)) (q (w 0x1d7c44e84731203 0x37c1e849039076 0x1ebc0f2887c81bf 0x267e0ee880a83cb) (w 0x2d564088be10eb5 0x1da25f0c2ed066d 0x1ea443d887d15a6 0x30142784e3190da)))))))) (q (q (q (q (q (q (w 0x1cc6894c058836 0x383405e4e618ac6 0x30dc0978212817b 0xe41624e0d869e) (w 0x3a861868345042a 0x1a02691c0391a45 0x162692c62b1a4a 0xe8418a4ec78582)) (q (w 0x3b361eb83290e7a 0x3cca776c3050e79 0x1f243ce4f1f8a3a 0x2702792c81f104a) (w 0x22b46ae4f27831e 0x27c3b24d5d8382 0x3cae05081c49e53 0x349e1368cfd1a4d))) (q (q (w 0x59c797cce910e9 0x11bc02c8b1b0bc6 0x1ec43c88115142e 0x7f40f881f710fe) (w 0x232a798c1c91b1e 0x20f26b5c2d51ad6 0x3cce16382d507ba 0x277c79ac32f16bd)) (q (w 0x1c4279bc33307b2 0x2a44ec887f03ba 0x134408784af07fe 0x363c42c859109ae) (w 0x178c3fd8f330c56 0x1c4679b883d111e 0x2a416a89831ad5 0x7dc55a876e9307)))) (q (q (q (w 0x19c44c78983107a 0x164426b810f193a 0x223c3fd87110392 0x1c466c7862b0bc6) (w 0x1cbc55ac6751939 0x35ae34c85ed0682 0x2a43b78cfb05ae 0x3cee2ab85789e6f)) (q (w 0x3cfe232846f10fe 0x3cfc79980a91ad5 0x363c4478f3703ee 0xf641768f349ad7) (w 0x35ac0e4833307ba 0xa946b581c91542 0xf641738f349ad7 0x3cba799c33307ba))) (q (q (w 0x21fc3d880a11a06 0x7ec0f6876f19f6 0x35ac02c8f3303ee 0x35ae3888d8f111e) (w 0xcec799c6751e55 0xb846cf8ad70e5e 0x35ac41e876f19f6 0x70279ac88f0392)) (q (w 0x1b0433a83cf032e 0x1bd456b872f0676 0x3cba0cbc46f0bda 0xe6c30f4f2f8a32) (w 0x58c0b08d869e8b 0xd440e081c50c6a 0x97c1514d878676 0x361c1e6838112ee))))) (q (q (q (q (w 0x182c1ff8b5f011e 0x16fc7a288930c12 0x19d44c787470bca 0x1c2c38287030d82) (w 0xb6c16f8f2f145e 0x21fc2378197058e 0x3cd40f581f90f62 0x1f7442b888510b2)) (q (w 0x7246b5883d0e22 0x3cd61998d8f111e 0x288c19f833b1341 0x1ec44bb81651bd2) (w 0x260c44749a19052 0x3cd47a4c7fb1e8f 0x3cd60e48d6b107a 0x361a7a5cabf08c1))) (q (q (w 0x361e1aa852711ee 0x1b8438086490099 0x19c445183990ca6 0x2841708f2b11e2) (w 0xcc425a860e809b 0x3d3630c8f3502ae 0x2db61e68b6d111d 0xe243d88b1d1051)) (q (w 0x1327a7c3810736 0x2045b6876f06aa 0x22140d981af0a22 0x43c79a81390fba) (w 0x223c4c180591e9e 0x3d3409581270da2 0x3d466c78d6b107a 0x3d427a9c0810361)))) (q (q (q (w 0x3d46083831b065e 0x60458d851710e9 0x1b440878f5102be 0x11bc7a6812b024e) (w 0x2a227a8cd8f111e 0x361c38285c905b6 0x22142938b6d145e 0x172623787dd10ae)) (q (w 0x271c1638dc51115 0x1b043a3876f079e 0xd543858703009a 0x22145b68a2f06a2) (w 0x43c38881390fba 0x223c4c180591e9e 0x3d3409581270da2 0x1366c78d6b107a))) (q (q (w 0x53c06682e916bd 0x222e04080ab0362 0x1dbc05082e111e1 0x145c43a81811116) (w 0x1ec47a8804d0a22 0x260c02c8f4f0b92 0x49c09586d1111e 0x20f46c78f4d021e)) (q (w 0x1361998f351ad6 0x9ac2ca80ab0589 0x268402c84d10da2 0x2e1c4c184ad0afe) (w 0x275423f888f07fe 0x155c2ba857913b2 0x363c42c804d10fe 0x3cd46b5883d0e22)))))) (q (q (q (q (q (w 0x172648c8574809b 0x3072388c8590aae 0x2d7c4d0888b84be 0x35ac41e80490c16) (w 0x13444987110666 0x15146448d8f1e6a 0x3d2442c804d1126 0x26824e3cd6b107a)) (q (w 0xcbc5af83bd075a 0x35ac41e83330c52 0x38ac0268893138e 0x224c3058b5f10b2) (w 0x31c2026c333009a 0x21fc3b787b10aae 0x1340ee81d9039e 0x363c42c8d6b107a))) (q (q (w 0x268642c8b86809b 0x7547a48ce71b1d 0x3d1a4e3c04d0f22 0x2a26026879103aa) (w 0x18e402580ff028d 0x139c367864d14a2 0x22d405280a709ca 0x228c33088f911d2)) (q (w 0x45435b86bb0d7e 0xb7c23781d506ae 0x139427386ce96db 0xc9c06d89a49ad7) (w 0x23a40a480a5014e 0x15a438586750cc6 0x2b5a6c3c1151466 0x2d7a6e2c46f03aa)))) (q (q (q (w 0xe0c4148aa904be 0x35fc52883810636 0x1643ee8b6d1ad6 0x271c43f8dc51512) (w 0xccc026879106ae 0x2d825b6c88510ae 0x3cd653d8da70b8e 0x263c56f84391469)) (q (w 0x11bc380870512be 0x10fc5268ade9e8f 0x1b547a38a2f086e 0x222c4144a4d88de) (w 0x3cd4449838316be 0x11bc54480591afe 0xb7c5268a510636 0x37143ee861503aa))) (q (q (w 0xd5c4e3887f111e 0x215c199804d0f22 0x36c0a3488b910a 0x29405386390096) (w 0x228c33088e90382 0x193444586b70d76 0x1f742738b6d149a 0xb7c0ea81150c2a)) (q (w 0xd5c4e3887f1b8a 0x223c42b804d0f22 0x1c2c3608d7e8097 0xb7c02585691b0e) (w 0x223c2378dc505b6 0x1f7442b8885016e 0x1343c881d506ae 0x223a025c9c710fe))))) (q (q (q (w 0x754025876f0fe2 0x1343c8811506ae 0x17405386e88097 0x13d427b8461091a) (w 0x19b433889650dc2 0x59c06c8401140a 0x12b443a813309a2 0x1ec4288852913aa)) (q (w 0x282c25289cd0aea 0x11f41ff855703fa 0x363c3ee885710b2 0x20f402687910c2a) (w 0x123623283330096 0x1645fc89ed16b5 0x19363b780970152 0x19dc36c86d31619))) (q (w 0x147c28b84e70d92 0x118422f8a2f0ad2 0x263c37087010806 0x75c0e286711146) (w 0xd77 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671080314557490545295374),(2,222849156487367541195838472207),(5,12081004679),(8,12081004683),(10,12081004691),(12,657604719695413264),(19,91284746309640615218200616),(23,127242025229758921382625287),(30,122060220260487),(36,123160269013145),(37,133048557903927),(38,133051175551031),(43,1135013221453004956),(44,1425454),(50,106115422855328),(55,1071953480082833547),(61,869297544030847121),(62,1071985919098724522),(73,1004403328727646255),(74,515044717463179285298995609736),(76,117660630597718),(77,563003283695091741),(78,82209907429036953385967623),(88,11678122127),(89,8781713157805590659276),(92,1711436583984914461),(94,133605495619799),(97,963872585375948886),(103,7158178969948368552070),(111,6490960391267036498490452380942368),(113,52174511276858908223245567086349860904),(114,1558304301452582941),(115,127242468005662085500534803),(125,14161469587),(130,64383048328715367900954771),(134,12359881541468409315402),(140,36835787227150),(155,64684246684887753434398854),(159,130869503854043088608698382),(166,123155772473377),(168,1585388571379499040),(169,6678442016945168629896),(188,2329486767356351424437063343924869841002446768916767563810),(196,914332989407846546),(198,119859250954395),(199,107214867234971),(202,1094478076094832794),(203,34155733365227789408796701),(204,1008901980485591089),(206,138552827887740),(207,39216688545572550453213186462837874828),(208,157234525061137),(211,1360149214235320362),(212,62871116281940435107168392),(213,1288059733152104473),(223,3948017612970495574042),(239,702645112270495777),(240,11806208973588706598929),(242,1008892085954682913),(262,34156102444244243623182365),(263,23757406307),(264,1071980970490888364),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(275,14905419600110310195234),(276,873793445264703622),(277,873797843311214726),(279,13087703212),(282,4612167953617443332110),(283,1324087979945549830),(288,100067236438150),(289,10552551026193377534064),(293,16616688727486171559200521059907477510),(300,10994520702001000833034),(301,68009235410685752761286796),(302,10994736881380184383498),(313,837765199746654346),(314,1053937981860438154),(315,1053944578930204810),(316,1053944579064422538),(322,212523165492200682788326650029407069528578917757329434),(324,63140865378314569445641990112813842498),(340,15975704609030874193934),(359,465519862336850895076083253388),(383,11289920813158069854226),(389,8191322758107861770392),(394,837769598330101906),(395,8670987650769452613770),(396,1089973376486105234),(399,34458333872108710631170080),(400,106115153797167),(402,106397794988025603334340622),(405,8302034748847827452049),(411,981887535184969884),(421,7822243737254594003093),(432,14462504088657352523800),(434,166029477404714),(435,4612194984015327617050),(442,7017998479299053705291418459914246),(453,12282396844),(473,963853890657984601),(480,1771099123350495248398),(481,8781708637711678005421),(484,309519165923766780676683456544),(485,1661864000654606384),(507,14794739153262386675778),(513,1657393389933256801),(515,1468220762355195910),(517,14362927238),(528,12175328519691929477130),(533,128657693294795),(534,119860459298954),(535,128656552321162),(536,128657491845258),(541,9298122867041077305433),(542,4612122915974116999197),(544,128654941454442),(554,10552357348864445243424),(571,1657386792527863881),(579,14362787952),(582,8929165496157461168183),(591,981902380739747986),(592,1089988771796639890),(593,1089990970819895442),(597,940905160060981640721525850171),(633,240188176272891670371462545434),(637,12953493664),(638,133055739748507),(641,864774698855833633),(660,123709890977986),(661,1589821252104175642),(664,139103053766850),(674,139103053562013),(675,139101979648157),(677,1139540462124155068),(678,73449401725068867697614982),(679,1585329197751664657),(688,1711436584387829820),(689,1094478076094898330),(699,122060220342407),(703,999917329071677587),(704,23757471843),(706,16242262243),(707,1139516820207960209),(720,68008940267284170283630647),(723,37782510941179011878092822),(728,1076485117055426698),(737,9335124487216131956941),(738,1711436585058664493),(740,1139534415682617504),(741,14905473674646081077292),(742,307042076882487431396084695084),(743,123314123386407213708361757),(748,9298226494914899878030),(750,16913375373),(756,83572548182049),(760,1139531665762648237),(779,213862662717494),(786,1288082823701569558),(791,14351864145614343323654),(792,1022419930287661190),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,579413972580698003048348516366),(799,3449143),(800,3023169),(801,981863889644150822),(802,3547451),(803,4612100385331260882976),(804,14499591230488700059682),(805,846779545893945483),(806,4908932431905045308956285776035855),(807,14647165183078376472610),(808,3350797),(809,3481873),(810,105563317608481),(811,3547409),(812,14794739135668052885538),(813,3350805),(814,3186967),(815,118477903405421912725274630),(816,3449113),(817,3547417),(818,1734183115005916004366),(819,3416349),(820,3547421),(821,3023135),(825,1292559484488826894),(826,3547423),(827,14499591248083033849922),(828,219909976670262),(829,215511930159158),(830,224308023181366),(831,3187043),(832,8228094636420488282251),(833,3186983),(835,3350823),(836,3186987),(839,3350827),(840,8966176071850697089197),(842,3481903),(844,4169324475019981799438),(846,3350833),(847,3186995),(848,133605025087574),(849,3121439),(851,3914958171901126514900807148838926),(852,12802603372845937917984),(853,105563586494497),(856,37783101309053563839152154),(857,3350845),(858,80273610948675),(861,170159960834390840396037419234844150513678),(864,3547457),(865,3187015),(866,34458075653734221088358466),(867,3219787),(869,14942313105852063088706),(870,80273610948709),(871,15052993570294320398402),(872,1089951383434608754),(875,80273610948720),(878,3023183),(880,3481935),(881,103916131229862),(883,282280555275775397087943393298),(885,2892119),(886,3449175),(888,247614909629780805311978291224),(890,508960090381221920),(891,2842911),(893,3514715),(895,702641815480746012),(899,3023201),(900,8191340772507713495179),(902,1053922586415644778),(904,9335142496116344619122),(905,3023211),(906,3416427),(907,3948044635120968810538),(912,3210003717241516040217),(914,8781708636061403816090),(916,226506979278896),(917,53332219740177),(918,53199119357155448965939336),(920,3416435),(921,1139539913106481325),(922,999917328870596743),(923,2842959),(924,1094494570581229740),(925,4612172440176452583450),(926,12081062060),(927,1558304301049856026),(928,11806208973589243494429),(929,3948017612971300880406),(931,3416445),(932,8633923006042299809964),(934,1135012669683630113),(936,8965959893569615552647),(939,8633918497494601515146),(955,98967590469656),(971,1053958323832209555),(972,106115422879917),(986,1094498968963309715),(987,157232310468625),(989,819735405792378934),(991,837749804301860922),(993,864771402066083904),(994,34156139261156903793066016),(995,190767415115790),(996,3948017612969488916494),(997,117659825176662),(999,981864992377716826),(1001,1008886590141939808),(1002,8966135553199758000274),(1003,229256563753020),(1005,360328654267564046),(1007,333304857480085518),(1009,138550546104444),(1011,12765561280206480253002),(1014,1135040161232986272),(1016,4169256925422610989073),(1017,119858848432218),(1018,71939757254709658328088714),(1019,16980213954),(1020,999919527356768410),(1038,309519165923789306921090285597),(1073,119859250946183),(1098,133605361377478),(1099,8264925050529462878257),(1100,13429788191944845393964),(1101,13356465095208189386826),(1102,105562780344367),(1103,1504264404458881094),(1104,1360113478899417105),(1105,3383583),(1106,2629919),(1107,2398346975798601400345),(1108,1288079525166833686),(1109,1292568831210160160),(1110,1288079525166710806),(1111,1292568830941724704),(1112,1008908577555570715),(1113,3383599),(1114,1585320401054597185),(1115,64683287418149527574257753),(1116,4169401058203879604246),(1117,3383611),(1118,1445681871819456526),(1119,8966117539901095993546),(1120,8670974137219241312394),(1121,959354692097482888),(1122,1058448728514674830),(1123,100617059221639),(1124,309519165923712734181814820878),(1125,11806425149669892284448),(1126,981870488190722141),(1127,2176931999320914501654),(1128,864776897878794299),(1129,100617260572819),(1130,12282380311),(1131,1288079525166710798),(1132,10551974509357860085774),(1133,11142315338119512449038),(1134,98967590502428),(1135,8965991420966902775942),(1136,282280554095039643588122443794),(1137,11806479192865622130736),(1138,1950106470561611801),(1139,166578159304718),(1140,1288082823433101326),(1141,309504657079788838461712367642),(1142,8154325639884241059904),(1143,117660227911766),(1144,2398346971950310670350),(1145,1053965466496508000),(1146,963850593868234838),(1147,1292586425543950368),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3514703),(1152,4169324475019981799441),(1153,864770297587687462),(1154,34156139337732941200875552),(1155,3383643),(1156,2892123),(1157,9298028302446233854076),(1158,3416379),(1159,2580767),(1160,109412398870107955571154991),(1161,1134987379708313724),(1162,9298028310144358809756),(1163,33853022344527157685223464),(1164,139103322218690),(1165,1071957328440713386),(1166,139100905775162),(1167,122060556427459),(1168,2028456387322249135360833805762570),(1169,119853277724753),(1170,117660630564928),(1171,3547439),(1172,8781519472781620789387),(1173,869290946961080477),(1174,133055269535772),(1175,100617260753046),(1176,3481963),(1177,3514655),(1178,247605237042488134778759692312),(1179,1932097572630560800),(1180,869298644213702831),(1181,14315123807345938333762),(1182,106115422896301),(1183,12214730839),(1184,103366643826827),(1185,133600327467024),(1186,133606435012781),(1187,100065759387672),(1188,999919528229396627),(1189,8781708627814328426662),(1190,122060220686486),(1191,8929287105995609694383),(1192,133055269830720),(1193,123157516910679),(1194,810745249907089441),(1195,869293696008462448),(1196,133606502391978),(1197,19647258394225192422604814),(1198,1071957328440713358),(1199,3383631),(1200,3579064711052293046286),(1201,3579064711052024610830),(1202,3416411),(1203,133606435078322),(1204,2744607),(1205,360326455244308494),(1206,12953510048),(1207,4612122917624860860448),(1208,123708011634841),(1209,436896997979717646),(1210,1134992872366907451),(1211,8929061886975671803965),(1212,13356005721448725102683),(1213,15973507238),(1214,2398328957551801188366),(1215,783706608773414958),(1216,8634076146574324023435),(1217,508942495712141344),(1218,1008926173768187931),(1219,1771099121151471960078),(1220,999917329071653011),(1221,869297544702107818),(1222,16980041900),(1223,3481969),(1224,233653804859440),(1225,1135030266030686301),(1226,1071985917487980717),(1227,3383659),(1228,94905289007684416478355482),(1229,11806208971939372072977),(1230,10552519480646496944150),(1231,1008906376451637281),(1232,1089994819714130034),(1233,2028404386284037923462673126735878),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,102816283836477),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,71939720181062681064751242),(1240,959354692097482902),(1241,19647258443765338347929626),(1242,1071985919098314891),(1243,32342381569829139229523994),(1244,1071960626908471438),(1245,86446461225628507155324960),(1246,133055269986450),(1247,111230510447942460804562992),(1248,122060489121946),(1249,95667175825457),(1250,109412398870107956040917039),(1252,1094495120404332698),(1253,13577366650333239574576),(1254,68010268676080447706546321),(1255,7084252354570109820987),(1256,105565264421008),(1257,7084387452663326171179),(1259,1094477526070509718),(1260,123709957972128),(1261,1094477526070542490),(1262,869297544030929050),(1263,12953428128),(1264,1360122824748253201),(1265,1657386792527601711),(1266,13577312604388260847663),(1267,133603213631638),(1268,1094496769940316310),(1269,1094496769940299930),(1270,1071953480082661511),(1271,123158188490785),(1272,720660063086313606),(1273,999919527894032538),(1274,1288077324331466777),(1275,1094498968359362743),(1276,38884462676256876118072180736528965664),(1277,2213875024315052933134),(1278,4169256927621634277393),(1279,1094498419207758029),(1280,6161721471360569827342),(1281,1292566082363932698),(1282,1288059731944095769),(1283,8634076146574324023500),(1284,11806479192865420607517),(1285,123709958037661),(1286,37783101309053563839332412),(1287,13356005721448725102666),(1288,12986944727638752886807),(1289,106115489833113),(1290,12081004656),(1291,4169401060403439853593),(1292,7158147444750977130642),(1293,7121217915710098645025),(1294,1292586425275514912),(1295,3579064711049474424846),(1296,1292583126337929242),(1297,1288061931168702486),(1298,85772108693537),(1299,7674638256168722636940),(1300,12765709902292852490266),(1301,29319845736440270149648410),(1302,7084391982655930638369),(1303,1585329197751697440),(1304,102815746965565),(1305,3579064711049474424854),(1306,202317723697249),(1307,12282175623),(1308,106115422724249),(1309,873798944970449034),(1310,73450582469827367951351990),(1311,4929214864178786508055403566620806),(1312,7896048723000072126550),(1313,309514329630138468605683433504),(1314,122060220809351),(1315,2974049),(1316,123708011675801),(1317,12282151047),(1319,157240296472590),(1320,123616834470152191827386402),(1321,1562802403186180128),(1322,1288077325875019802),(1323,130307229204685),(1324,12282380423),(1325,116010759110803),(1326,1925342),(1327,563012083076792400),(1328,157240564908046),(1329,539769061058762446553242501160),(1330,11585037213481465954351),(1331,62870046267194771252543623),(1332,1058469622188753101),(1333,202868284817468),(1334,1558296054712582203),(1335,3579082725450802528270),(1336,53332488568849),(1337,1071986469458690123),(1338,360326455244308497),(1339,123709823836368),(1340,1012721393541574235948188811274),(1341,123617277192009961460531234),(1342,1288077325875019790),(1343,4612172457219889520669),(1344,37783101187441528345591840),(1345,16309125314),(1346,562999986703786013),(1347,1558314197728321565),(1349,1914091971287580689),(1350,1089975026156232870),(1351,1657386792527601681),(1352,360328654267564049),(1353,508947441970790417),(1354,1288079527045734425),(1355,15235211442),(1356,76170960693838416429187131),(1357,15791237168294584082458),(1358,133605361377415),(1359,1139540462862344379),(1360,106114550333584),(1361,4746623636264338460445666212814862),(1362,1657393389933256784),(1363,157788307947580),(1364,8929070911221921120426),(1365,842273746773524627),(1366,999920078253801499),(1367,122060220317779),(1368,3394610782210772647958),(1369,67103315764154142051352590),(1370,238047421792278),(1371,1292568831210225696),(1372,2398346976348357214230),(1373,1094496769671618707),(1374,1135040712532394186),(1375,122060219670551),(1376,71938244396500788295458962),(1377,55311713847557664968933408),(1378,66497856833787026402918545),(1379,15772426459),(1380,851282596369686674),(1381,436899743537512465),(1382,8043604672736178430090),(1383,229256563884092),(1384,1711436583984922653),(1385,508965587872096273),(1386,12081045675),(1387,4169324484366434697248),(1388,1558314196654506013),(1389,139101174235293),(1390,123709488210123),(1392,1139540461117472925),(1393,1094477525197996179),(1394,3394610782212584554510),(1395,508966138031046688),(1396,11806353092076122865689),(1397,122060219768903),(1398,8966117539901095518355),(1399,8929224050653896802502),(1400,277331515939561726010775109666),(1401,9298212975316300472413),(1402,1558361475721682970),(1403,1071980970558021767),(1404,601707171482019217629267410998),(1405,133606502392010),(1406,999917328065290393),(1407,1012735900393173226457181380626),(1408,41875144472763757057525538908229812372),(1409,118211594215574),(1410,106115556941963),(1411,100957481266341228285886534),(1412,62871706699349633019265160),(1413,133606435012778),(1415,183632065593358),(1416,4169401058206094327840),(1417,1139516821147566234),(1418,8966180598542350631106),(1419,122060220317831),(1420,8929066404873044705419),(1421,3579082725447983906838),(1422,846779546028187787),(1423,1058449279075721355),(1424,138554707181757),(1425,73148756843296081651089613),(1426,208919893876828),(1427,1135037963753251003),(1428,1139539910891774106),(1429,85772108308513),(1430,999920078253408331),(1431,5111707018198156017429247556968480),(1432,599233709365912283561411625098),(1433,133603213631654),(1434,121510733299869),(1435,15772426455),(1436,2150183021712667094620374800023562),(1437,4169450593403546238990),(1438,102815948316811),(1439,11584825526706659303450),(1440,1914098568693375056),(1441,37783101309056312685494304),(1442,842273747780214938),(1443,71335294344913888814252206),(1444,122060220588167),(1445,1139539913106366621),(1446,9335124487215729164461),(1447,11806479192865622130720),(1448,13356163222),(1449,122060220588185),(1450,6715263399663149252634),(1451,1288077324331458574),(1452,11806479192865622065184),(1453,53198639705774138227523718),(1454,237502095556656),(1455,133053122248876),(1456,4612172460519632535584),(1457,1094492919501873287),(1458,5111627780967074580824920493916174),(1459,73451025056554050428428352),(1460,202317723607088),(1461,119857237680263),(1463,1004403334030155911),(1464,8781708649256550097035),(1465,103366643605651),(1466,1558304301117038618),(1467,309519165923712737481087778833),(1468,981884781506158646),(1469,14020088496554242351149),(1470,15089733922307694616582),(1471,11806479192865420779552),(1472,1711436584052072501),(1473,117269494144196338226946082),(1474,14942272563556993163270),(1475,123709890773149),(1476,1013431975909277853),(1477,11806208973589042167833),(1478,122105197422654854925770786),(1479,102816485294234),(1480,100067639132214),(1481,819734303528902688),(1482,837769592356388891),(1483,73449401725068868234485894),(1484,1855536378696826945),(1485,999920078253801619),(1486,1630361895557619754),(1487,1589821252104241226),(1488,29319845736440270149992480),(1489,9335110971469245931693),(1490,1094478076094660755),(1491,106115020095645),(1492,869298644146430006),(1493,8117414157133615882380),(1494,139102986313901),(1495,103366643761299),(1496,1288079523354746894),(1497,157787502542896),(1498,1360178899908419598),(1499,8966135553199758016684),(1500,9298023808193931911324),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1094498968963571890),(1504,73450582456316567458594962),(1505,16616688737389691836617105506075492358),(1506,12282355862),(1507,71938244391981243870298246),(1508,8781668101465398689926),(1509,106115422937248),(1510,837748699420827695),(1511,100065222516752),(1512,16242155709),(1513,76171108344370893549813914),(1514,130857051480199),(1515,8670987650767372263578),(1516,453120210480749292626196684832),(1517,106664910258351),(1518,11585118260682304167978),(1519,1288061931168702478),(1520,65893578454481840152739985),(1521,202317723205649),(1522,1008885488952279121),(1523,4169401058205691543566),(1524,4612167953618449989661),(1525,123158188392481),(1526,102265051283483),(1527,123159664394295),(1528,12987070831177165439005),(1529,119861130215514),(1530,1504264404458881038),(1531,163425616307353245215308726278),(1532,8929021365024385925136),(1533,133052987965554),(1534,123156845822007),(1535,58640023505268317957251218),(1536,102266662387770),(1537,96768768688270),(1538,3948017612972844777486),(1539,7932820613957418115208),(1540,71938244450550581296488618),(1541,71938244450550581296488621),(1542,37783101309046965628436494),(1543,37783101309053013345042446),(1544,37783101309053011197304846),(1545,105565197271104),(1546,824256600088977543),(1547,102816283992218),(1548,8633913992245169733770),(1549,1094505567106941094),(1550,76473487157030168680571050),(1551,995415378779332754),(1552,8634076146023963771018),(1553,130307833036971),(1554,1139539362880913579),(1555,71937949244090909535092874),(1556,106114483200145),(1557,3948017612969488891918),(1558,1585329197751664672),(1559,8265123232005697019962),(1560,1860045476083662862),(1561,1504261105521393734),(1562,1504261105521393678),(1563,968374537145409671),(1564,8670987648018593210506),(1565,9298163401634934923350),(1566,1008911882129981473),(1567,4929214859342677351677772946358411),(1568,8781708649256550097071),(1569,1013432525933666450),(1570,8191322758107861549202),(1571,1013426478418247825),(1572,15906635985),(1573,1071953480082710663),(1574,8228121655819296432294),(1575,8191345281055142944907),(1576,8781438404139701903502),(1577,1067475718978773158),(1578,139101174456496),(1579,123709488152726),(1580,8191345281055680061597),(1581,13355929156955920621615),(1582,120410953367702),(1583,981902380739748039),(1584,8117436682278578372756),(1585,60150922525369571753476231),(1586,8966189605741940719786),(1587,8781708649257221243050),(1588,11585037196439035723823),(1589,999916770792316961),(1590,981896331680506002),(1591,14161494195),(1592,8302034738949739716753),(1593,14295900304),(1594,1135035757280059467),(1595,12282405030),(1596,116010960478358),(1597,100617059385486),(1598,8929233021562488823895),(1599,139101174358189),(1600,1089973376687440038),(1601,15772401839),(1602,8781501460032446128301),(1603,58639839069350577686372486),(1604,1818799),(1605,292764765258956817),(1606,100062068351030),(1607,226506979418160),(1608,1818791),(1609,157233317101590),(1610,7121262966551994310710),(1611,1414163272303001629),(1612,10134618249),(1613,815239504021627016),(1614,157233317150742),(1615,157233317150746),(1616,1135030261869674529),(1617,1115127105272613118710286232465629873531076614),(1618,139101174407344),(1619,1134986279256858705),(1620,702640713217220636),(1621,8781442908838572515472),(1622,119860794843274),(1623,103916131229846),(1624,1135026965348057115),(1625,12282093703),(1626,37783101309056312685330464),(1627,13356005721448725102634),(1628,7121195399911119659142),(1629,71938244396500787288752267),(1630,626456298684318982015147991185),(1631,869291496716894349),(1632,986403777450582091),(1633,837748701635239952),(1634,98966248267922),(1635,1053967119656853683),(1636,133602945179814),(1637,12282380463),(1638,133602945179823),(1639,76171108344353298612043910),(1640,589318098243708411404715376774),(1641,37783101309038718284464145),(1642,1071980970490773638),(1643,123159664549984),(1644,133055941099616),(1645,981870491076845706),(1646,562999986703835165),(1647,1013430877135913114),(1648,8154375214670621786268),(1649,8633945524040772264110),(1650,118209782366361),(1651,15101255855),(1652,15973703895),(1653,1139541010403442861),(1654,13577366650333239312401),(1655,15235186860),(1656,102816619585708),(1657,12081004711),(1658,98967590592646),(1659,106115422871725),(1660,138554707173556),(1661,1089950282312196177),(1662,8043694750228364476572),(1663,8670843516337842946223),(1664,11031603362225638146114),(1665,436899197002948622),(1666,15089733908563463725062),(1667,123615100178949695544115210),(1668,8191345281055143190685),(1669,8928926761944420720733),(1670,842273747042017434),(1671,129758144315562),(1672,7121285486199533084817),(1673,1094478076094898346),(1674,133603213631623),(1675,102816619528342),(1676,842273747176317063),(1677,9664471121),(1678,1504255606821888014),(1679,1135023666880766131),(1680,8781492450084345192587),(1681,8781474434036232544391),(1682,8228090126223656927371),(1683,71032730812568866141888668),(1684,8322433136),(1685,118209782366355),(1686,15200680128819680116784),(1687,9335115454173991379099),(1688,589325654546643882297691291803),(1689,123708011577497),(1690,1139513522344116363),(1691,1094495120404078731),(1692,15238298682211642376206),(1693,846779546028318867),(1694,12081004715),(1695,16242098288),(1696,5571186958676338622478),(1697,119857236893723),(1698,10552519480646496944142),(1699,1008926170479853643),(1700,100067639132275),(1701,15906275499),(1702,1657386789373345837),(1703,117657945169943),(1704,8633913996085943459883),(1705,86443952171191958642098204),(1706,119858982183002),(1707,123157517066336),(1708,99517682008208),(1709,123157383315552),(1710,10552375365460568571926),(1711,133055269437456),(1712,963872585039691799),(1713,117659959230487),(1714,100953939833753197487767566),(1715,123154966257689),(1716,27505239328232134907527182),(1717,123314123386405014953541657),(1718,139101174407328),(1719,1053939631262097546),(1720,32342123247851515010088977),(1721,133605361377430),(1722,4169401060402902859798),(1723,119859855179931),(1724,183623408468015),(1725,15385147560759608746043),(1726,11806425149670160719904),(1727,1441187618913443865),(1728,9298140877039728304144),(1729,106665178751157),(1730,5387097863744825597981),(1732,1008859097451601967),(1733,216198623187435542),(1734,12953550881),(1735,16242098231),(1736,869298093920854161),(1737,12323478936883206602766),(1738,118210050842771),(1739,66497856896844568011686036),(1740,10551929455767185498137),(1741,6936696433977169379421),(1742,10551947470166701637649),(1743,202317723344913),(1744,1013430877135978650),(1745,1630397080600928330),(1746,5111620353328351744769289158516768),(1747,123315045737123898500644930),(1748,1914098568693375073),(1749,1071985917487882413),(1750,8781708649257690849419),(1751,837770148085809267),(1752,70729023284802011896602667),(1753,176480005750844),(1754,106115422855322),(1755,309519165923789298674753200160),(1756,4612194984015663169596),(1757,8302025741648572711057),(1758,8043645193034236928064),(1759,50180385215554181418736295569766285346),(1760,157240296472602),(1761,202317723312173),(1763,1837515931799576582),(1764,130304007585936),(1765,55012581810496695578968118),(1766,14351864159359312551942),(1767,1013430326238879898),(1768,133605025480790),(1769,9335065932172490965137),(1770,1022435325195247754),(1771,76169411027718040785748122),(1772,173174826385422),(1773,1053921483749416976),(1774,1071953480082833423),(1775,1292601819042373692),(1776,106115020071065),(1777,1657442320280895536),(1778,139103120605367),(1779,963876435814228054),(1780,86742825904327642453377050),(1781,106664910258222),(1782,12953452577),(1783,673463561068343382183501725703),(1784,211692274780995606),(1785,15101255875),(1786,1139534415615672406),(1787,1855545175393927200),(1788,1466540),(1789,62870046267194771118293127),(1790,1292559484488859662),(1791,1657393389933256752),(1792,2028404386283927211470834052063238),(1793,1089950282312065105),(1794,1878069770600538172),(1795,8043618171438351753274),(1796,8966189605741135184006),(1797,1445724206372970556),(1798,532372856547274895651708911754),(1799,7121294487349997273112),(1800,282280555275775393239384211510),(1801,1062978719843737770),(1802,12987070839973862924320),(1803,2398324453953180532750),(1804,6752197464743073595478),(1805,106115154288793),(1806,1445751144004935712),(1807,76472786324873854798168242),(1808,226506979508272),(1809,1288079525166833696),(1810,1950108670390296608),(1811,1013431976714248337),(1812,5132048864944949278444710256140502),(1813,139104127303853),(1814,508966138031079456),(1815,130304678666394),(1816,8634085152669838737504),(1817,1771099121151471960081),(1818,1135035763991093344),(1819,1135028614683091123),(1820,176473763954702),(1821,15976740402312700493838),(1822,8929233055652651655215),(1823,8781492448434943303822),(1824,138554706460759),(1825,12282150958),(1826,12281298967),(1827,166029410197518),(1828,981834201152495663),(1829,1000285777286411091199117246489),(1830,133048558166097),(1831,5903647235703502340231),(1832,86447125308448151752818735),(1833,66497856896835771717288075),(1834,1094505567106998442),(1835,102816418078859),(1836,124259243778183),(1837,1288077325338148889),(1838,12987642803173852938272),(1839,1053944574902657067),(1840,1094478076094898315),(1841,846779546363707531),(1842,981886983817609243),(1843,720660062952095878),(1844,1139513522142986379),(1845,183623811121199),(1846,1134992876326101017),(1847,5111746632278970139491206711869454),(1848,1744450650320982378149293051691014),(1849,106114483224733),(1850,66196547657538609962229900),(1851,37781330155877120197443598),(1852,7121217919559262208024),(1853,8228090128972368805974),(1854,2398346971401226027025),(1855,106115422920864),(1856,106115020210320),(1857,85772108431393),(1858,869298644482187436),(1859,869298644482187441),(1860,105559626489920),(1861,4612194984013112664081),(1862,7158160957197448724614),(1863,139101241450653),(1864,12765709907790813421594),(1865,123154966773841),(1866,76171108353383043224281258),(1867,12013764757),(1868,130856246476972),(1869,1957934),(1870,1134992875521056829),(1871,119857237327899),(1872,4827693862928374670001550256169098),(1873,1818670),(1874,7158178974346951868550),(1875,9298217462428689891503),(1876,873798942822842502),(1877,8080547703228344787078),(1878,86446092146664836478926880),(1879,12282364079),(1880,12282363950),(1881,12987070831177367224352),(1882,1008892084880678937),(1883,104581381609640745281749050),(1884,138548129792015),(1885,6936818045462303334572),(1886,106115489980589),(1887,1414199006430904349),(1888,1089956881932107809),(1889,4169279445070015340561),(1890,589328073173028348253332357271),(1891,1071953479747092526),(1892,873804443132813487),(1893,166029410254886),(1894,869294795654561938),(1895,12322934006826255736902),(1896,463043377573595008880301309966),(1897,58639839069354975732777094),(1898,34155733486844772838801434),(1899,9335052420824926757018),(1900,626456299680560257235109888134),(1901,104580717454782197068726298),(1902,7084207325725359611937),(1903,3948017612972710477883),(1904,8117526762517462990988),(1905,121510666264714),(1906,9298023790046486437952),(1907,71939794188743398882230475),(1908,133605830647955),(1909,864790096045154337),(1910,133602945163436),(1911,842270998598467723),(1912,14899929283),(1913,8191345281055344517259),(1914,8966171584196203208917),(1915,233653804736529),(1916,114852565058373786924490781),(1917,122060220825804),(1918,6369256027706776000641441565368346),(1919,1657424728094679094),(1920,107215268880409),(1921,940910600817564813145750028353),(1922,14228750448),(1923,30908242657111673064529238687224348704),(1924,133603750527158),(1925,104581381609640741120475162),(1926,32342123342433154566053902),(1927,86446830160515478904496160),(1928,85771570872335),(1929,1425423),(1930,85771571175457),(1931,1558296054712647739),(1932,3394610782212584636438),(1933,123155504037921),(1934,32342160285460898355871769),(1935,4612095886679368613917),(1936,1053947873035296801),(1937,1053965470992777249),(1938,579421831705618373486062075918),(1939,999919526887243932),(1940,963849490866233359),(1941,157232310435857),(1942,981870486714064929),(1943,73148793705200749374054429),(1944,599221315625425135269046878263),(1945,238046415077393),(1947,73145325262450777039167520),(1948,1288082823433101329),(1949,123709488234656),(1950,37782879880570133010571293),(1951,8929192493563889197137),(1952,539789009847558706420095647773),(1953,1008926176184057889),(1954,1711436584052072477),(1957,12323424958558125613070),(1961,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b260f88d0b1e61 0x16436485e30c99 0x114443f86bb0152 0x1194246843308f6) (w 0x45430a8857110a 0x1dbc447804d0f22 0x1236449804b107a 0x193602c8bf907b9)) (q (w 0xf5235dc83d0152 0x32fc5af860d1642 0x1b66199804d144e 0xbb45af860d0fd9) (w 0x20f43b783330db2 0x7f4364887e8db3 0x223c449848d0db2 0x12363b7804b107a))) (q (q (w 0x4cc369801b080d 0x139c26b8b9b0cee 0x117c2b48401082a 0x228c370870108c2) (w 0x1fec0548c9d0ce2 0x11bc43a85591912 0x144429285190a42 0x7c4798887f0f62)) (q (w 0x215c44281c903fa 0x1e4408a86151b1e 0x12c41e888f009a 0x168c44c45218666) (w 0x362c33282cb146a 0x1b4c203802d0c9a 0x139c36586770e3e 0x28bc2b4843709ca)))) (q (q (q (w 0x1b84380846108be 0x75c33888a3131e 0x3cfc35d887f11d2 0x123430c85210e22) (w 0x18546c78857110a 0x223c0268791022a 0x12363b7804b107a 0x2fc05d82dd00fd)) (q (w 0x1b4c20380010046 0x10dc36786770ca2 0x28bc0c984e509ce 0x221443f82010ad2) (w 0x11cc05b879110ae 0x24ac5d38b5e85bb 0xb745178f2f0f62 0x363c2f18ce710fe))) (q (q (w 0x228c38086530c2a 0x19c4370846108be 0x1e4408a81d3038a 0x123423980a1009a) (w 0xccc025883d111e 0x12c79b87fa8097 0x223c24680b703a6 0x2d6a025c04d0f22)) (q (w 0x2d3a026c2c700ce 0x123646b82dd914a 0x148645186b716b1 0x37aa292c2c71bd5) (w 0x1492326c2c705ae 0x1c8a292c3cf1afa 0x33ec6cf872f1c76 0x1aee054888f0ede))))) (q (q (q (q (w 0x2ebc11b801b0269 0x36fc341824d069a 0xe5c4bb86950c6a 0x8c412283810726) (w 0x362c478897d0ce2 0x1e443d881171cb6 0x72435d81f903e6 0x12c40987dd110a)) (q (w 0x21a444782d50152 0x131c24284208d93 0x1b3c2f384dd0b46 0x1184231846d08d2) (w 0x1a0c11b8001080a 0x9fc31d86350db6 0x263c34a86e1055a 0x19c412283230dda))) (q (q (w 0x362c478897d0cde 0xb5405481171cb6 0x9141918934880b 0xabc1e783d10516) (w 0x263c34a86b70bce 0xa2e16a86711146 0xffc307853f0af5 0x55c25a8331188e)) (q (w 0x1e441458c9d021e 0x215c4428859080a 0x2a4447804b0fba 0x1b42242c6c910d2) (w 0x2fec0928c81167a 0x1a6430689b10462 0x28dc2bd8465188e 0x73c3c887b1170e)))) (q (q (q (w 0x204c42c848503aa 0x223c16a80a90096 0x76435d44858d92 0x121643484850ede) (w 0x73c2ba89a10f61 0x1ec235dc5570392 0x27344d0810f1cee 0x15d44ec889308fe)) (q (w 0xb5405487110af2 0x121435d8557111e 0xe5c1ae863a8d93 0xe5e478897d0646) (w 0x10043ef80630781 0x44426b8d050c72 0x2a41cb810f0226 0x14a41458e5080c7))) (q (q (w 0x1ec4031879103f2 0x215c44288591342 0x223c16a80a90fba 0x12c25b867d0aae) (w 0xe5e36484850d76 0x31cc2ca834b02b1 0x4b40fc84d700a2 0x22143d880630f22)) (q (w 0x223c16a87dd10ae 0x155c5a484b70cfa 0x1b2435d804b1026 0x18e242839714ee) (w 0x18ec013827f079d 0xd6c1ae86c1124e 0xb546cf8ad70e5e 0x7cc3c8876f0d0e)))))) (q (q (q (q (q (w 0x29dc232806303de 0x19f435d86c9072e 0x1f744428485096e 0x3caa013c88f0096) (w 0x339c02c4063821e 0x8ec63b434b804e 0x204c0138059072f 0x253c66a44858096)) (q (w 0x31ec6918ea100e2 0xd1c640828f0536 0x8ec2f18bc517b6 0x21641a5848517f6) (w 0x9c02c804b1026 0x8ec63b8c80804f 0x20f41a5c8591d92 0x3a02242c04b1026))) (q (q (w 0x3b046c546bb816e 0xb1c1188caf021e 0xf641ee8ba70dc6 0x1fec35d876f03fa) (w 0x204c41e8971090a 0x2fea35dc0270096 0x7f41ec83dd052e 0x19d4031834c8d93)) (q (w 0x2f8c34c872f0462 0x2c8c31440638152 0x19340e980628db3 0x1aec364876f19f6) (w 0x25c43c884850ff6 0x204c42c8027107a 0x1672013c88f0096 0x38e40f044858b0a)))) (q (q (q (w 0x3d2c0e241e182ca 0x1b26451895f0d77 0x20f2371c12f1311 0x12c409832105aa) (w 0x80a374c02710fe 0x712376c0d10116 0x28423c81db1766 0x21fc42c876f0c9a)) (q (w 0x12c409888f004e 0x3354137858488f3 0x2f141a381291776 0x1642f1823b18f6) (w 0x12c40988590152 0x20f470d87b08e23 0x9c43f81dd03a2 0x16238fc04b1026))) (q (q (w 0xf6419083dd1272 0x2d6444947b183ee 0x2fec678860b1052 0x2f6c1a382c705d2) (w 0x1ec441e88590476 0x12c409802710fe 0x1fb414587fa8fdb 0x22140e288a30d6e)) (q (w 0x20f438f888f0fba 0x204c013887f0f62 0x25c388428b8096 0x21fc27084790516) (w 0x9c63e84b7097a 0x159c21f85ea8517 0x10fe23a87010e46 0x70c01580dd0245))))) (q (q (q (q (w 0x22cc05481c5055e 0x19741fb843f1146 0x4e427486ef0de6 0x7741458857110a) (w 0x12c4098321107a 0x89a091c02710fe 0x1b2c1ad835d1a9a 0x1c8c21f88cb1afa)) (q (w 0x1f7442b88850d6e 0x12c4098321107a 0x26421fbc02710fe 0xf4449d86bd08ea) (w 0x44c0a0805f0c5e 0x7140e182ad0222 0xfdc45188b30152 0x215c44281230f22))) (q (q (w 0xc8441e81dd0fba 0x9c43f804b1026 0x14542b34123911e 0xd2c02c43f788ce) (w 0x20f4013887f0642 0x15a21a5c04b1026 0x194c38080bf028a 0x19c445182e10fe2)) (q (w 0x2ac0e2876f1c06 0xd2c013887f012e 0x10fe222847c828b 0x2f6a23ac96917e9) (w 0x11e6025881310b2 0x348c147832d0015 0x178c11d83471776 0x11e4025881310b2)))) (q (q (q (w 0x380c4518b9888f3 0x31ec04b80ab038a 0x8ec66a858504de 0x204c434828b0bc6) (w 0x21fc1a581dd0096 0xc62274c007004e 0x51463d826b18ee 0x77411d8347111e)) (q (w 0x3c013887f0696 0x11e4274812d0f22 0x2f140258813021e 0x18e20a2c04b1026) (w 0x60c68644798222 0x19766fe81c489d3 0x1bbe003800f0269 0xd2c01381dd10fd))) (q (q (w 0x1bcc14588b88de7 0x21fc0a287fb021e 0x1c46434888f004e 0x21fc27384e50245) (w 0x48e0a287fb004e 0x1c7e0a280a90ff5 0x10dc27384e51c21 0x393422f85690ace)) (q (w 0x9c43f8857110a 0x1c440968791096e 0x19c4370804b1026 0x1c7c0e288a30e02) (w 0x92a379c6f3021e 0x9145e1401f803e 0xab406e805f0056 0x249c0e281c3055e))))))) (q (q (q (q (q (q (w 0x18e2125c3230cea 0xab406e802b00be 0x22cc64e81c3055e 0x352015c0a91146) (w 0x92c372405f8dda 0x1adc73583d1079e 0x12426b86c90802 0x215c44281230f22)) (q (w 0x1bcc1a580270fba 0x1fec054828b10d2 0x2d6444c4123828a 0x2c4443f428b84aa) (w 0x1fec44786e9004e 0x9c43f846f028a 0x11bc09146c9911e 0x223c374802710fe))) (q (q (w 0x48e36481450ff6 0x1b041e8824b079d 0x52406d81c0828b 0x77409140db8222) (w 0x92e013887f0696 0x18ea1a5c00f1975 0x7e42bd46c984fa 0x1bb61cd8d7c8dd3)) (q (w 0x2282379c2d50289 0x3384687471185ae 0x1e460558e3e8e3f 0x1ec618680f106fd) (w 0x13e23eec30d0692 0x3d461047ed92ca 0x4c43e147f1830a 0x204e4b284f08ff7)))) (q (q (q (w 0x20d2414c23b0b39 0x2ee460140938126 0x28bc5238978907b 0x30e458e8d2690af) (w 0x1bdc50248698aaa 0x21fe2008e6a90eb 0x221614b829d01ad 0x162445ce9702ad)) (q (w 0x2c6684893855e 0x35c443d48998022 0x75472d48e98ed2 0x24e60f98574926b) (w 0x3c43e1494f8a86 0x262679986e492ef 0x235a4c8cef11085 0x117a4d0c1771442))) (q (q (w 0x1444370857308ca 0x106c0e18c2b0ce2 0x26746ae881e938f 0x16d422280b2933b) (w 0x229e0ea88a693ab 0xf72523c2d515ad 0x181c0084a4d83fa 0xc5c43480711372)) (q (w 0x155431585831616 0x98c628486984da 0x2b5e0fa8e729513 0x27d256fc62b1ca9) (w 0x144427a49f583aa 0x33ac1bd862902be 0x1b042924b0d875a 0x73c27c86fd1647))))) (q (q (q (q (w 0x22343d9883f0836 0xeb41d583a11122 0x13e25afc3ef0702 0x305c0af8b0d18ea) (w 0x2e74301888c961b 0x93458686f91262 0x305c0af8b5f06f2 0x702586c57d061e)) (q (w 0x1adc4518b5f8986 0x1ecc41f81cf0a4a 0x2db61c083ab0742 0x23fc0e384c108c5) (w 0x1c6c38c80a90cea 0x93412f8b9d0ffa 0x305c0af8b6d06f2 0x2244435888d0836))) (q (q (w 0x180c2be83ef0aae 0x21da260c30f161a 0x1f523fec5550c06 0x305c3fe84c11dd2) (w 0x13062ab8555061e 0x21aa3fec1fd00f5 0x18446fa4b0d9c82 0x186426085570496)) (q (w 0xeb471586288983 0x210c308885896db 0x2e662ab8b6d10b3 0xe7c67b8ebb07ad) (w 0x28160b38a049737 0x277a5d9c23b00b1 0x36425dcc55b03f6 0x9346874bc38746)))) (q (q (q (w 0x2fee0e7883097f3 0x1e12601c1dd10c1 0x7440e5886112e2 0x30e06187a511de) (w 0x1ec3e581c91cfe 0x2fec03dc1c90186 0x96e421825a8187 0x2e1c37480c902b9)) (q (w 0x23d4081884304b6 0x1ec41881d50f0a 0x2fee0e480c30f4a 0x1e9404081c904b5) (w 0x41c3e5425b8186 0x2645fd8b3d04b6 0x7543c280c30f4a 0x37ea12dc07b1062))) (q (q (w 0x311c12d804f0392 0x20c40ea87850212 0x210c06187a500f6 0x2fec0d686e897f7) (w 0x1e944218109188e 0x20c40ea87850186 0x96c027815d00f6 0x20c40e481d50f0a)) (q (w 0x7240ae41ad80f6 0x20c40ea8785009e 0x30c3d281ad1482 0x36ea12dc07b0132) (w 0x1e1412d8109034a 0x72442181ad03aa 0x30c3d2807b1062 0x1ee03d88311806)))))) (q (q (q (q (q (w 0x7644188de71425 0x1e92061c07b0eca 0x1ec3b280c3039a 0x30c0e987848187) (w 0x1f2a061c07b0eca 0x68c72741a58742 0x68e02780d701aa 0x145c0d6c41b14e1)) (q (w 0x2fee08181b084b7 0x300e0558d3b11e9 0x203a617cc2f1e49 0x1a82628c8650c2a) (w 0x2a470b4c7d8b82 0x374265dc8070186 0x2f5e432858317ae 0x1bd2350c5170d41))) (q (q (w 0x32fe43388610186 0x30ec4e5818317ad 0x217c2378603033a 0x363c4778c890d42) (w 0x60c0ca4bd7900e 0xf3c0cb83810f4a 0x219c5eb872f0d82 0x218465f86a110be)) (q (w 0x23bc65d80590186 0x6520cbc8071b1e 0xcec1c081c102be 0x1b0433a83d1079e) (w 0x1cbc63e85e68d43 0x363c06188670d42 0x32240cb886918a2 0x201c6c78cbb00b2)))) (q (q (q (w 0xb9c604419791de 0x1f2c350c25f0742 0x6925ebc8430bc6 0x181c5eb41a5873e) (w 0x30260618c9e97af 0x57c1be824d06c9 0x6945eb80591812 0x179c39789270cea)) (q (w 0x201c6c7886718fa 0x65e0cb883111de 0x1f2c1338adf07fd 0x23bc3038a5d1086) (w 0x363c0cb88650c0a 0x181c6c74197900e 0x3ba46eb41a5900e 0xeb42c788f511be))) (q (q (w 0x300c15e80ab0756 0x6943e5825f1c7e 0x219c170876513da 0x210c2f18bd71062) (w 0xb1c47788071b1e 0x30ec6ba41a5832e 0xb543cc883097af 0x1640cb82c711de)) (q (w 0x181c3e58867034a 0x1220cbc8071b1e 0x2a445e41a583f6 0x3a9a403c2d51196) (w 0x22f614f8ba30536 0x23be0fc89191ba5 0x1e9443585271e05 0x300e77f88009747))))) (q (q (q (q (w 0x2f32604c5290ae9 0x30ee15782b11b62 0x31f626d84df0d9d 0x269265dc4e10ad1) (w 0x92400e8283064e 0x52c1e880db0292 0x160c18b401d838a 0x14140c485088293)) (q (w 0x6266ac83d68297 0x1e3c41d8bc30091 0x75c0ee876d0f5e 0x92643e81db03a2) (w 0x222468d841b1521 0x73c3a049a58eda 0x5ec0bf86d68e83 0x32fe14b8a149787))) (q (q (w 0x33462f18bd518f5 0x2ada00ec01d0799 0x2ac1794ab78702 0x9ac670c06f058a) (w 0x341649e8a1499f7 0xd14162806d1d41 0x349e11d8b329a17 0x34ee09781310dad)) (q (w 0x34ec6a6c61110cd 0x223e693888f178a 0x2154678829717b5 0x1a046444d59868e) (w 0x1a0611d888f1ab2 0x1e72447cf2d1065 0x209a536c7a714da 0x20d26acc87302ee)))) (q (q (q (w 0xb541554d5d8caa 0x35c64878ebe8557 0x361e75f81651bb1 0x2c226c7c70b145d) (w 0x1e5c6104b09888a 0x11f23cbc00f030a 0x4a470c4db19416 0x56406081569b77)) (q (w 0x5660bd81ae8183 0xa8c687806b1dc5 0x36fe13385d10e66 0x2c26e2cbf51101) (w 0x1cf43cc8cf71a22 0xa5c64340b18602 0xe42f18bdb19f6 0x2c41a2806d0026))) (q (q (w 0x31062f08c408163 0x8541a2862b12f5 0x18444c84c87861a 0x85418786d1190e) (w 0x2b5469146d1861a 0x18ac368830116de 0x3724697820096df 0xeb46da8c551542)) (q (w 0x24645cc873c98ab 0x321e187800d0602 0x48a1b2c89d06c9 0x2ad439785e71a9a) (w 0x16fc2ee80d1113a 0x347c1fe842d1a1e 0x99c08781c90ade 0x32cc09880330016)))))))) (q (q (q (q (q (q (q (w 0xc3c1808c870aaa 0x48e5b786d100b2 0x9c30880c30389 0x9c3088de28bbb) (w 0x2a42ee8671131e 0xa846874027913a 0x48c06a80cd195a 0xcc0058267004e)) (q (w 0xc045b780591966 0x43c36881310aaa 0x7cc58440d5861e 0x36ac14b842d19fa) (w 0x2c133802701aa 0x4c4659810f00b2 0x2dbc2aa862b0066 0x9e180830f0da2))) (q (q (w 0x7d40c58db50e79 0x155418680271796 0x2a8c43940278602 0x1212091c7af01ab) (w 0x1041a2830f004e 0xf72013c62b0da2 0x7546ae42a19a22 0x177632a8789090b)) (q (w 0xa860e48f1b0542 0x2ca429885450315 0x228c0e04aa38e66 0x2c26098855a956b) (w 0x92c3088bd710cd 0x2a8c58484e919b2 0x1614677826700b2 0x2dbc01382a10b3a)))) (q (q (q (w 0xc04186830f0c56 0x4a40068345021e 0x9e36880410262 0x92c4a886111745) (w 0x57c0c18ab50e8a 0x43c19085df1662 0xc3c186862d0542 0x9c36881290262)) (q (w 0x2a8e4de850889d3 0x12841be85b30a1d 0x128655186090c4e 0x13fe31184ff1a1d) (w 0xddc27f8e290c51 0x1fda250c4a106e6 0x2cc429883730db2 0xc3c31684e90942))) (q (q (w 0x9c098800d061a 0xb544e544a18da2 0x13fe308824a89d3 0x4c418784a119b1) (w 0x9c64444a18da2 0x20c2250c4a100b2 0x106c5fa45b38c22 0x19c443388650dc2)) (q (w 0x189e0548c9d09fe 0x217c43984051065 0x21bc42287cd0f0e 0x18b419985df0c4e) (w 0x9c25081290542 0xc3c08786d10262 0x1b44187813119b2 0xf5a202c0271d46))))) (q (q (q (q (w 0xaee5ff82bb06e2 0x162250c7990e79 0xaec098830f1c7a 0x1b440068cb3080a) (w 0xaee1868301068a 0x112414d85ad0bb5 0x1282202c6290a0a 0x2a4c6af44498602)) (q (w 0x14a428284151a7e 0x33e40058db502be 0x1b44180800d0262 0xf640e48d11061e) (w 0xaec01384491d0e 0x14b44de84048943 0x9c186862d0942 0x1b44098830f0576))) (q (q (w 0x2a202c4491d0e 0x7d4202818b1b6a 0xc342248e8707b2 0x101615d86d10602) (w 0x21aa224cb871271 0x13fc49688670dda 0x1aac55a86b712a2 0xbc41be815f0892)) (q (w 0x2b5414b8c7b00b2 0x32cc006810f0016 0x101401381310252 0xc0415d830f0da2) (w 0x170427f88648943 0x1fbc6358c9c8b5b 0x19d44a884ff17b6 0x16b42f346278e5e)))) (q (q (q (w 0xb545ed87ee8b5b 0x16b436cc95109fe 0xc3c69f45ad8c4e 0x9d2313c6d10262) (w 0x2c323f7c0d10526 0x3408786270b5a 0x1b440988405004e 0x17c2202c4a1061e)) (q (w 0x24645b644a1875a 0x12822d6c00d0016 0x16b420244a18a7e 0x297436882bb0602) (w 0x3b8468f4027804e 0x38d44f142bb9c6e 0x21f2202c83510fa 0xe6c1e445ad8766))) (q (q (w 0x20c443587a50793 0x10122f8c86710ca 0x12bc25146278806 0x9ac0588c7a895f) (w 0x15ea058c059004e 0x6d4043808108fe 0x21e009817f170e 0x1aac09684ff0185)) (q (w 0xf64013830f010e 0x13fc03d40878392 0xa845f5812d00f7 0xc3c0e483d9010e) (w 0x6dc024810a810f 0x24e60bf8d348da3 0xffc18085d50e79 0x18a401386090026)))))) (q (q (q (q (q (w 0x1c7e138871e937b 0x278e4448c2b10e5 0x1bd443d8c2b10d9 0xb1c551c0a913c6) (w 0x61c033873d0546 0x1444043837d02be 0x24e44de86230e3e 0x188e01383010162)) (q (w 0x9c31183771a69 0x1c7e13282a28c47 0x18ac66a84cf0b39 0x80c2ec889c9273) (w 0x2a8c16383d70e3e 0x1b40c380671326 0x994096837d02be 0x336427f8da48bb3))) (q (q (w 0x176600385d9026a 0x17640bf80850575 0xc04186830f0e7a 0x188c04380b1004e) (w 0x186c2f38890810b 0x19b43388747131e 0x17c44e80a9037a 0x1246d5805307ae)) (q (w 0x43c52e85df0e7a 0x16fc6248993054a 0x1b403a81871a1e 0x9c458f837d02be) (w 0x1c1808623010a 0x21604380b1004e 0x6f641d8e9d079d 0x228c4c786b70bce)))) (q (q (q (w 0x340215dcc9d0ce2 0x1bb4236825d105a 0x16242f685c10b8e 0x1e8468045d98502) (w 0x17042e385d904ba 0x17b423682810b12 0x4d40fc87708b8f 0x119453b857b0b8e)) (q (w 0x19740de8be30bda 0x228c4c786b70152 0xd8c15d8c9d0ce2 0xaee02a8007021e) (w 0x171e44882d5107d 0x29dc268846510fd 0x1b6443345d98aae 0x19c437085d909fe))) (q (q (w 0xaec163810f193a 0x29da15dccf90026 0x34442ecc13508fe 0xff471b897107ae) (w 0x9c00380851a3e 0xaec0584623861a 0x347c2528e37010e 0xc341808027010a)) (q (w 0x394a043c623061e 0x38dc04384b502fe 0x26f4043c0271a3e 0x4c04280871232) (w 0x156409a4085804e 0x34d467c40878092 0x21e00380870a12 0xe844f784ff0be1))))) (q (q (q (q (w 0x12bc2c8873d09a2 0x2f4404389930c5a 0x2c4152808506e6 0xc3c1868301004e) (w 0xdcc0138d3514ba 0x23c40494087810a 0x80c513889d0152 0x1cf41d08297053a)) (q (w 0x34d468f83fd08fa 0x43c04380490542 0xa9404283730702 0x343418080270162) (w 0x21e042837106e6 0x15d423f855700f5 0x2145e881c90af6 0xc3c0438d1f07fa))) (q (q (w 0x129468682ba80f7 0x21c1808d1f00f6 0x9c058837117a2 0x2141b9830f061a) (w 0x2f2c0fe85d880f7 0x347c1fe807b12e2 0x9c0428bd1000e 0x34d4043830f061a)) (q (w 0x9e013808506e6 0x1ee64e89691af1 0x37fa042cd1b1d25 0x21ac433886505aa) (w 0x9c44da8bd2810f 0x3ca45d840b18c56 0xa8627f892d10be 0x9c68b823b1a49)))) (q (q (q (w 0xdce013834c8577 0x129641885570125 0x1a64397846f0809 0x101605482d50552) (w 0x101474f80a913c5 0x10162ab85591326 0x21ac04386410dd9 0x101427f892d10ce)) (q (w 0x21e02c84ff094a 0x21c0e4888b0d55 0xa82043c30f004e 0x2a415786971266) (w 0x61c100855700b2 0x7240d282c71a22 0x21c5e5879913ba 0xc3c118858f0162))) (q (q (w 0xaec6788b3d04ca 0x1f4a043c027069a 0xd3402c823f0642 0x33dc1868027010e) (w 0x1e646888c54834b 0x6960d28cf70092 0x33c2150c26d1c25 0x2e6c1c541a5834a)) (q (w 0x2dcc593822a8577 0x262c1cf8ce304e2 0x296415d862b0716 0x8ae0d2893d0692) (w 0x2dcc3e9832112fd 0xaec11583a51282 0x69449e834914b2 0x18ac67480bc834b))))))) (q (q (q (q (q (q (w 0xaee23788908457 0x16b21cfc61f1cb9 0x32141eb440588de 0x1eca2ecc2e70c56) (w 0x2e722f8c82b17be 0x1f6a311c66d0e2a 0x1b6643d86418836 0x16d412684151e3d)) (q (w 0xe2a38fc62b0b6e 0xf722ecc3970bb2 0x222e0e4887f85da 0x9543888e230ed2) (w 0x1da461487a892d3 0x156443087110e42 0x1a54499896910da 0x95463486ad0d5e))) (q (q (w 0x2c3a356c0490f12 0xf5c3388dab0dc2 0x2f9478d83b51e56 0x18ac55082010ed2) (w 0x45c02c80a910fa 0x1243c4855910c2 0x361c44049698bb2 0x30a41eb87a9076e)) (q (w 0x2a408b896905da 0x1e2402c855910c2 0x69441085d90092 0x72443f8f1a92ff) (w 0xdac35789331c46 0x21ec4bf886d02ee 0x21f441080490d5a 0x1ab60d285d900b2)))) (q (q (q (w 0x8c41a385fb1901 0x16dc3388695055e 0x72431588e91c46 0x27c147829b058e) (w 0x176402c882107b2 0xf5c1768769034a 0x21ea474c38b0702 0x15644b488610d4e)) (q (w 0x1da404f88e910da 0xf641eb81c905da 0x20841c580590702 0x17640248789034a) (w 0x225c78d8e328d4f 0x163c5a348e98ed2 0x19b4486899910f6 0xa7c0b28a231102))) (q (q (w 0xf5c3d481c9076e 0x23a41768c2907ba 0x694410804900b2 0xd1c11885d910fa) (w 0x1ab417a8349021e 0x164190838b0d4e 0x174431446a78bb2 0x220479e87a88d5b)) (q (w 0x264c410886d10f6 0xb542e0883892d3 0x25fe2f685e50b8e 0x22443d780a901a9) (w 0x59c5af8ad881ab 0x2b324c5c9071146 0x158c689830f00e6 0x2d641c0879d137b))))) (q (q (q (q (w 0x27763d782d51afa 0x14744c587451e89 0xe444de881693c7 0x262c3a28ad10702) (w 0x18540c989e31002 0x20ea4c5c4eb09fe 0x2a44d049bd8b82 0x289e20a848313c7)) (q (w 0x1bec0e084c309f1 0xdbc35789330df7 0x5dc513860105ea 0x98c1338059102e) (w 0x10543038bb7144f 0x256457d8583049a 0x12dc2df89bd1072 0x289a4dec4eb09fe))) (q (q (w 0x2edc4a28415049a 0x13ac2c18607096e 0x177c2c18c6509fe 0x1bea513c82f09fe) (w 0x16a438d87190cea 0x1854308831e8df7 0x93420d86fa9543 0x1854400883918f6)) (q (w 0x106c25f84628df7 0x19c44b286e11db6 0x1bec04b81c30cda 0x13ac0bb8aa10fd2) (w 0xe9c60946fb9072 0x34545cb4aa18e92 0xc3c6938aa10756 0x26f451386fb102e)))) (q (q (q (w 0x18543cf8801105e 0x85a37dc98b09fe 0x39840bd87d51a2a 0x13ac25b83ab0ac6) (w 0x336a4dec4ff061e 0x289e2f1892f1a42 0x1adc1a488a31b81 0x57c513805913ba)) (q (w 0x186427589bd1bae 0xc3c11686fb1316 0x145c6c749bd89fe 0x6546ba805893bb) (w 0x277433a81c102be 0x1e6c1d584ff1022 0x26f440585171316 0xb340a249dd8c2a))) (q (q (w 0x6545c0863500b2 0x57c0dd87470c5e 0x28ac385870300c2 0x47c2618a111742) (w 0x145c4ee811b097a 0x9ec27f86fb1016 0xeac40687b91006 0x262c30a89bd0f36)) (q (w 0x22c0af8b5480c3 0x14f408481b90366 0x311c533411f83de 0x5ec1148b550116) (w 0x47c0f7880502fe 0x3c4a08fc0970756 0xeac0e1811f032a 0x18546b184c509fe)))))) (q (q (q (q (q (w 0x1bcc02c411f896e 0x47c0af81bb032a 0x20343dc88030cea 0x185427f88110756) (w 0x1bce2398460823f 0x105420d894518a1 0x118a4eec4b709fe 0x1bf44ee84f90376)) (q (w 0x1314261811f0dca 0x1d6c2f18e3e823f 0x25c05480a100b2 0x46ff825c8987) (w 0x193c342868b046e 0x261c1ca82450c92 0xb544658d7d0cba 0x228c35b8671131e))) (q (q (w 0x277444d4245838a 0x32240a48bd5101e 0x153458e823d058a 0x91402c85e304be) (w 0x130c0e2866d0e2a 0xeac0308811023e 0x1ee43cd880d100a 0x13ac30a827b137a)) (q (w 0x18627f86fb1316 0x13fc27586070e71 0x2843ad411f896e 0x27dc52d87d4872b) (w 0x18408f4685861e 0x18541a387fe80c3 0x1cbc0548144823f 0x47a345c2d50bce)))) (q (q (q (w 0x163c03084ff0bf6 0x20643de868a823f 0x2f54613468b9046 0x8ec2f18cd5000e) (w 0x35e420a89449137 0x170437284c5104a 0x2a43458145048a 0x9ec44d805905aa)) (q (w 0x47c41386071802 0x1ffc3de88191046 0x13fc30a84b700c2 0x2f6c40840618df6) (w 0xb6c164805910aa 0xb54441411f858e 0x21344068bdb00b2 0x1a941af811f11c2))) (q (q (w 0x185430882ff0d3e 0x91618e8247058e 0x33d217fc40d0bc9 0x3bb218ec3dd052e) (w 0xf641ee8a8d052e 0x35c4511435f868e 0x1a7e63c84d28d17 0x1a963ae8d611c65)) (q (w 0x1dcc3d2809f16ad 0x7d456d46fb8eaa 0x161c6b6873c9197 0x2f34352458783fa) (w 0x35b418e83d88d4b 0xedc17683d6930f 0xbd4087868a937b 0x1bea4eec347069a))))) (q (q (q (q (w 0xabc34b893317be 0x29b41c888768df7 0x24344b2836b09ee 0x28466a18d450cda) (w 0x622515cddf11ad 0x6261d88ba703e2 0x275a1b9c373068d 0x1d42020c0430082)) (q (w 0xa445b9403b8076 0xfb44fb47518f62 0x2dcc52dc213042e 0x16c44fb4a679a26) (w 0x3c3d880f50ea2 0x8b460e40f593ce 0x1222d8cc230bb6 0x27ba3a8c5551996))) (q (q (w 0x7343af47b19dae 0x12a546cf150f3e 0x17846d6404b8c26 0x25262ac89489543) (w 0x121245fc559117d 0x72c6cc44858272 0x27b62f189ec9547 0x299a1a5c0130695)) (q (w 0x3c3f84a679cc2 0xa8645e82a08fe3 0x3ab21afcbcb06bd 0x76c56548bd9d06) (w 0x8be1178898956b 0x78244cc20b1671 0x7ac0d141e1839e 0x2b2e1bb8d0a8347)))) (q (q (q (w 0x27322d8c5b10bad 0x4c61f45d78aae 0x2b360c98f40939b 0x21b2140c2810515) (w 0x289437d428b93f2 0x5e61e381788df7 0x27e613685e10581 0x27324c3c98706bd)) (q (w 0x156477d49cd801e 0x2c261fe8db095a3 0x70a586c5171b71 0x22ae04f82d31156) (w 0x3bba587c5551911 0x8140ae4b1d830e 0x11d623a81c4840b 0x15d21c7c38f0b89))) (q (q (w 0x95433245c583ea 0x2cc608b8786963f 0x19b43ef84bf0fd9 0x230600888c08fdb) (w 0x13e4278815f1b35 0x2d562ab8de49673 0x3ae25abcc7f1e25 0x1db25afc88103fa)) (q (w 0x15546484b6d8146 0x70c1b98e9f16df 0x1db405081c90486 0x180c6404b7383fa) (w 0xe2c5cdc373045a 0x13fc07d89669743 0x2cdc1a48867026a 0x3afc1b682f51cbe))))))))) (q (q (q (q (q (q (q (q (w 0x8fc11d890d00b2 0x2fb41c889dd0cda 0x1ebc41382431122 0x25b40fa81c912e2) (w 0x2f8c799872e8487 0x3bc434f864d021e 0x90c4b681c90aae 0x259e1638eae8d3f)) (q (w 0x13fc49689dd10d5 0x332c75782e71dda 0xb5c0314ba38476 0x72434f8ba300b2) (w 0x90c239896d03ea 0x72403180588d3f 0x90c40d864d08e6 0x31dc5ff406392da))) (q (q (w 0x332c5e28eaf01e6 0x1a7c40d80630476 0x1bbc0a484fe80c7 0x29742ab85550eca) (w 0x30ec17a824d0692 0x243434a8ebf06da 0x2a45ef866d0ce2 0x2774118823b00b2)) (q (w 0x1d743b881650722 0x7244b880630eaa 0x18e4b681f503fa 0x360c1c5869109fd) (w 0x177c2ab8b270eca 0x25b40fe806314ba 0x8d45b787668487 0x90c3b883730ed6)))) (q (q (q (w 0x7243aa87590152 0x8ec4b681f503fa 0x2dca121c06306e6 0x22cc499872317c6) (w 0x8c40fa82af0d2e 0x8ec02c80a90486 0x90e4b6806306e6 0x1a463cc8e8507ad)) (q (w 0x18c34882c70485 0x18a42b68c9080c7 0xe9411d81fd1b92 0x90e03183731796) (w 0x1bea34fc60309fd 0x7240fe86a50152 0x2d5416388cb12e2 0x261c121805900c6))) (q (q (w 0x90e0318231047e 0xd1c5cd858705dd 0x2632121c0630486 0x18c12182ef98fe) (w 0x32941db838a8487 0x18c12183b787ae 0x2f945ab869880c7 0xe2c5d089bd0462)) (q (w 0x164190887d0c16 0xedc163806305de 0x1da40f8835e8487 0x1a9c52e887b1d16) (w 0x2a46c387a90312 0xd3417a8821021e 0x220443e834706e6 0x90c03180590642))))) (q (q (q (q (w 0x165426c8cd88313 0xd1418883030d4e 0x3ec03180590642 0x1ea41d8831c85df) (w 0xc760e481cb07b2 0x238452e831b0d4d 0x1ea412a8ebf10f6 0x1a4448681f11042)) (q (w 0xb4433685ef07ba 0x336433282c70596 0x23a418e8d8b038a 0x43c09287890152) (w 0x36417783491a56 0x624118823f0fa6 0xc8443e88791102 0x90c031833300b2))) (q (q (w 0xbbe2ec8c8883e3 0x11bc40e41f183e2 0xc7620d881e8637 0x24020c4c2ef0311) (w 0x8c444b876917ca 0x8ec02c832110fa 0x2f7a177c0630312 0xd7e0e480a90ce6)) (q (w 0xf64657810f119d 0x1c65c87a906be 0x208417781f1001e 0x8c411d80590642) (w 0xd7c48a80630312 0x32e43d488210462 0x7c4007800705de 0x62411d80590642)))) (q (q (q (w 0x1a9a1afc0630486 0xb1c1eb8a5d065e 0x2b3a1afc06306be 0x1a4c76543b78722) (w 0x23cc43d8255076e 0xbbc65c87a906be 0x7c400780071042 0x16419088810462)) (q (w 0x90c03181890476 0x18c0d28c9083e3 0x205a031c1f10312 0x8a20c4c83313c6) (w 0x3520d2c131025e 0x264c4b481f1945e 0xdb46be8e5e8487 0x90c2ea86290702))) (q (q (w 0x228c48686b70e02 0x30bc6a18d450cda 0x20d46de863c8487 0xe4430f42ef9066) (w 0x30ac3d643218f4e 0x3c2c1908e050722 0x19b414589650e8e 0x264c1778d4500c6)) (q (w 0x3ad43c443219a86 0xc84792435f9656 0x1f1c27a43b786be 0xe247058b5889b3) (w 0xe246ef88d88b0f 0x7240d986aa8bb3 0x1e1c08a88088c7b 0xc5c4da837c8ce7)))))) (q (q (q (q (q (w 0x32c478546918c56 0x63403381b88d4b 0x2c040d9418d8322 0x21dc18f882a8d4f) (w 0x155c1db46fb911a 0x28fa1dbc3c50ab2 0xfa426a47598c56 0x17f426a47c787da)) (q (w 0x2076189830f0266 0x2a437a82d505dd 0x2cac02c80d51326 0xf645f08200912f) (w 0x349444b83a10f32 0x1d6440e86030b2a 0x1f1c46f83ff1cae 0x155c2ac81330e7a))) (q (q (w 0x1f1e189830f0c0a 0x1e4474b80510409 0x12467b862b1cae 0x145c52f42058e7a) (w 0x244c36b85c108de 0x180c102870d0f9e 0x1cf415083130ab2 0x8162ab87c70092)) (q (w 0x395c15087911c61 0x156431580490e7a 0xc4c2ab82050fa6 0x20d41ab80de8543) (w 0x21ea3e3c84b0d42 0x118c1ff8d470eb2 0x1645e480a90802 0x228c37086b70f8e)))) (q (q (q (w 0x26141af81c10ce2 0x18ac39e8e5704ca 0x1f4c42586050ab2 0xa843c481150626) (w 0x155c102830f1016 0x3c6c6148484840b 0x4545028c9d0f52 0x1e6441a42658f12)) (q (w 0xd0c1578357058e 0x19bc338863f0d2a 0x1e24054811504ca 0xb92150c86d1016) (w 0x2d9c34d8bf51a3a 0x3b3441988370c9e 0xd0c1ab835306b2 0xb1c105863f0dc2))) (q (q (w 0x362c332866f0ce2 0x9ec17a80a9193a 0xc3c2ac811503ae 0x18ac2ce82310626) (w 0xd0e04580d085cb 0x11c4072875b0f36 0x5246b2880f08ca 0xabc15882c7049a)) (q (w 0x19c44b286950dc2 0x365a1a9c8090cda 0x70c3cd815f0756 0x202426183531762) (w 0x8ac2ac81d705ca 0x18ac2ce8231061e 0x3c6c530837c85cb 0xd4e1d5808b0526))))) (q (q (q (q (w 0x6e40af81c90385 0xd4e1d58353036e 0xd4c5958bb10ee5 0x11941a1875286a7) (w 0x39422f8d1d0ee6 0x9340a4878d0836 0x1b8415782b1058e 0x19b433889650d2a)) (q (w 0xb943c380a906a6 0x42c5ea80070456 0xa8401a83130c0a 0x10242ce82310e7a) (w 0x396402480590c56 0x155c17a830f040a 0x38fc02c42058ab2 0x25fc2b380971b02))) (q (q (w 0x11bc6e281dd1b3e 0x1162150c891107e 0x250404884650862 0xe0474e85bf09e6) (w 0x158430d883b0492 0x1d1415085170806 0x1be448386e10e02 0x57c315841b09f2)) (q (w 0x100c4394249982e 0x2222124c24910ee 0x21c45798f231daa 0x92660b815f0492) (w 0xcec02c825f01bd 0x70c0e084c30152 0x19d44838edb03ba 0x92439787230d82)))) (q (q (q (w 0x8ac30183ff127a 0x18ac60b815f07da 0x15642ab86010906 0xeb4675862881bf) (w 0x26d413381488493 0x368c1bc42a18c56 0x264c37c83ab1262 0x21ec20d836709f2)) (q (w 0x21b4440887d11e6 0xb941a480de85cb 0x305c0af82490542 0x132c264859d19e6) (w 0x18ac10286010906 0x181411585570ab2 0xa6c240845881bf 0x9840338ac105d2))) (q (q (w 0x218c63681911792 0x1dc45218766840b 0x2bca150c75d0ebe 0x32c46ac80a1181a) (w 0x346c1508a9114e2 0xb0416382e917d6 0xb9620a80711252 0x145c40f8b771065)) (q (w 0x356452f8af31b02 0xd0e5f58d1b1962 0x263c51a89a510e5 0x2fac1a181c30ce2) (w 0x11642df829f07ae 0x25c15b80ab0902 0x2245e482e500f2 0x1e62ce8cf3000e))))))) (q (q (q (q (q (q (w 0x22678d88e71875 0x1b8420d8dc51121 0x13643388af30a2e 0x6c459542b78386) (w 0x36a443942e58392 0xadc338887110ee 0x22404782e50386 0x2c7a044c6030152)) (q (w 0xade438881f0ce6 0x5dc28b8c051049 0x1e1c0eb82b685cb 0x3564054846f05ca) (w 0x22630180891962 0x396450c80790451 0x132c1a482050c06 0x1674679860507fe))) (q (q (w 0x18041f6849b0992 0x15642ab822b01be 0x42c04440798c56 0x120c03c804900b2) (w 0x132c1a482050462 0x1674679860507fe 0x18041f6849b0992 0x15642ab822b01be)) (q (w 0x35a459740798c56 0x6dc4e180a90c86 0x42c32a818900be 0x1641eb8bd5006a) (w 0xa3c14882130092 0x112c213824d04c6 0x251456f8415088a 0x180c118848300f2)))) (q (q (q (w 0xffc2658349040a 0x13242ce8cf30c0a 0x37c30083ed0936 0x18ac2ac85570456) (w 0xa4436887a880f3 0x174c38f844b04c6 0x1b12044c94515be 0x24c42f2897908da)) (q (w 0x13e428d86f9131e 0x23cc43d8d4706ce 0x220443e81770112 0x21e4424886d1042) (w 0xd24219820500f2 0x15642f7860307fe 0x37c302822b0aae 0x126c265848307da))) (q (q (w 0x1804264859d19e6 0x5dc39f40798c56 0x222418f88268113 0x31bc03c418990e6) (w 0x133c1a6420581be 0x2c0a15bc62b0b3a 0x81403c82b7068a 0x25c4c983b6856f)) (q (w 0x156431589b9076a 0x24dc35742e58aae 0x209a145c3690516 0x207c4158825161a) (w 0xd9a145c28b1042 0x2094413879d02ce 0x5221a1c81f1056 0x25d4177435384c6))))) (q (q (q (q (w 0x18f44c9828b1e4a 0x93414883d90362 0x116415e8465018a 0x2bc04782e90182) (w 0x18ac62989af012e 0x1564218822b0aae 0x2a6405482428183 0x3164c9834306be)) (q (w 0x264c06280a9076d 0x31611585570ab2 0x19d4391897f08a9 0x2a423086e512be) (w 0x72414b81a908ca 0x6c463081b7040e 0x2d402980c50122 0x155c060804900b2))) (q (q (w 0x284473240918456 0x264c44e80a90782 0x6dc02989ef00be 0x12402c80b507ae) (w 0x112c126828f0522 0x5241a98415087e 0x10042ca8091128a 0x180c39e83ff09aa)) (q (w 0x3c77480ed01e6 0xadc7848bbd0012 0x37c03c82f5040a 0x181411585570ab2) (w 0x209c2ec883a80bf 0x16d203cc89110e6 0x24631584570896 0x1c0430d8e5d1101)))) (q (q (q (w 0x30633688a30e8e 0x3166a28e650385 0x180206fc9b50321 0x236a0a4c49b0626) (w 0x1e443e41a99166 0x816036819080f3 0x81e4d782610589 0x20ac446841b1341)) (q (w 0x176441c424390ee 0x256a145c871104a 0x18ac10342b785aa 0x1c041cf8e34840f) (w 0x19b445180c10e8e 0xaf414883d68183 0xbbe315804905ce 0xd0e004800f015d))) (q (q (w 0x37141accc7510ed 0x12478d43699122 0x7240da89ee873f 0x112e23787da876f) (w 0x21f222bc6d910d9 0x2f945484481900e 0x21ec20d887d0ed2 0x2a446c0448590da)) (q (w 0x130c29585668987 0x160c02f44c38836 0x132e2fd805e8993 0xf02060c0c1193d) (w 0x2d6c267c0a9113a 0x2d4126829315aa 0x3041c0894106f2 0x57c02480590406)))))) (q (q (q (q (q (w 0x8ac12489930992 0x305c2ac8b6b0aae 0x30602f8cef0996 0x126c15e859b09a9) (w 0xde410b8cdb052e 0x18ac060825f1a42 0x132c60b855916d6 0x21ca060c05f19de)) (q (w 0x1c544c78b9d12fe 0x2c6c336867115e6 0x116408784650382 0x17e430283ff09aa) (w 0x15642be83ef0456 0x97c14a829300b2 0x10c41bc8409049a 0x30459e83ab0c62))) (q (q (w 0x9242ac8c1702be 0x13241158cef0996 0x33bc265893d00be 0x2b471f40c180be) (w 0x28b432a8beb0092 0x305c31581c900ca 0x33bc26585570182 0x25e443e40c180be)) (q (w 0x164132866d0e2a 0x99643d886d0092 0xe041d589930d61 0x99412f837910fa) (w 0x17c60b815f0afa 0x924440855910da 0x155c43d880b0456 0x132c02f8cef0182)))) (q (q (q (w 0x6fc43d40c18992 0x1c040f841bf90da 0x6fc05481c31146 0x27bc51380591326) (w 0x3040318b630c62 0x156460b815f0aae 0x8ac67784cb0492 0x3af2060c05f0992)) (q (w 0x17c67780c105ca 0x155c2c782ee837f 0x6fe02f8cef037e 0x1d4c3b58f1d0eb9) (w 0x5dc41241f18eb6 0x7c60f88ab5035a 0x106c6538cb11521 0x7c457985171b02))) (q (q (w 0x1fc6f7840684cb 0x35ac49d86510d86 0x107c20c851f09ce 0x347423085670ad2) (w 0x228c32986e10e02 0x3ce423880a10ce2 0x21dc40487670f0e 0x994422886f10e2)) (q (w 0x160c0df42e584f6 0x95431141bf80be 0x21b4410887b1376 0x107e12a8b9c85df) (w 0x107e20f8e250e35 0x2a46178c2904c9 0x30a4190426580c6 0x107c57980a903e2))))) (q (q (q (q (w 0xbbc03183c504ca 0xc8461482e483e3 0x21dc40f80a9159a 0x15f417781f110e2) (w 0x1642c18063078a 0x156425b81bf0092 0x30402f8cef0aae 0x30a4495839e837f)) (q (w 0x30448a41f18392 0x6fc0e4855703e2 0x6fe301805f19de 0x170459d8b770639) (w 0xa8405080790516 0x1212132cbeb1a36 0xb96436882102ee 0x20cc41c81770985))) (q (q (w 0x223218ecbeb102e 0xc8643b8cb10986 0xb9468d831d04ca 0x99616382e917d6) (w 0x20cc3b38b7710e5 0x130a1cfc871103e 0x20920d6c1ad1986 0x1c0c18e81ad1af6)) (q (w 0xc841cf85170ace 0x29420d6c2e51a36 0x1b3c5ac8b4f06a2 0x1ac438d851b0d82) (w 0x21f42d2846d08d2 0x1f4442488791c6a 0x22041c4887b0836 0xb0412689b685cb)))) (q (q (q (w 0x5dc1728457012e 0x21ec41a841b0712 0x21b4440880b1042 0x57c0f58ac485cb) (w 0x2a1c5ba841b14da 0x20946bd8838863b 0x1c043818907063a 0x12aa18ec5170ace)) (q (w 0xc862b387030e8e 0x2eac0da834b042d 0x207a1cfc1eb0116 0x241c352831d0642) (w 0x26a18ec5670e02 0x22243d78743067e 0xaec23788271022 0x6b4172831d1246))) (q (q (w 0x27b41cf899304ca 0xc76132857d035a 0x2fac4f789ed073d 0x994115862b063a) (w 0x3040df80490c06 0x15642ab805f19de 0xa442c782bc8457 0x18ac30182650456)) (q (w 0x30402f8cef0ab2 0x8ae2ab8049037e 0xc7622f8bf517c9 0xa863b48d1b0541) (w 0x8ae02f85830455 0x156478d85830359 0x6fc11580c100be 0xd6422541ad8aae)))))))) (q (q (q (q (q (q (w 0xd5c16e439f9962 0x19cc3c38833038a 0x215a20fc809103e 0xa2c20f844b8a2e) (w 0x1e4172828b873e 0x3042be85570c56 0xba42c1822b037e 0x156402f81ad19de)) (q (w 0x207c225882485cb 0x25c2c782c2883f 0x33bc174862b05ca 0xbba0d6c05f035a) (w 0x1e2172c57d0b06 0x15f42c180a90516 0x6b402c85dd05ca 0x1774060805f0ab2))) (q (q (w 0x180c2ab81bf0456 0x2a44ae805880f3 0x176416381ad812e 0x2c8c3a7422b8b0e) (w 0xe2411584ab10e6 0x3774615422b8c56 0x1640bb823b04ca 0x8ac25288331072)) (q (w 0x994626422b8c56 0xa2e2ab85590476 0xa2c02c8db70311 0x8ac57985171066) (w 0x155c2ac85ef096e 0x107c41341898666 0x15f41f785590312 0xe7c44841898b06)))) (q (q (q (w 0x8ec13282c3012e 0x17bc0c486fb00b2 0xccc2ab85590c56 0x6262ab85dd0b06) (w 0x2f1411d82651d89 0x160c0c482ef00b2 0x156431585dd0c06 0x1220c4c57d0aae)) (q (w 0x8ae0968557178a 0x3040df80790312 0x279a02fc05f19de 0x3cac3b44079821e) (w 0x49c07e40c19ace 0xd401882c281fb 0xe6c41540318c56 0x6ca01ac9750f3a))) (q (q (w 0x181c02f4189831a 0x16d46a585bc80bf 0x15ec77385b4831b 0x65a0dfc5790c56) (w 0x16204cc09900c6 0x11bc413426585aa 0xb962c1818c8517 0x3382177c6070319)) (q (w 0x11ac6d3439f84de 0x18d220fc5650ad2 0x91c3108b81050e 0xa12225c3cf079a) (w 0x40c0ac42858822 0x2b4027872c82b3 0x3cec5848c468823 0x121629480bc88db))))) (q (q (q (q (w 0x1bfa255c6f71529 0x3400980171b0a 0x1d6c569880e8987 0x65a264c8110f36) (w 0x155c4c844cb89fe 0xffc27f84f39086 0x180c5d6853f0a76 0x14ae77889188a37)) (q (w 0x26229dcbad0aae 0x161e2ab853f89fe 0x24622d2c82f1231 0x39922dec5430f46) (w 0x36fc26045d99a86 0x65c73d83ad0a36 0x150c2ab858709fe 0x354c3d244c18aaa))) (q (q (w 0x130228dc0a91762 0x262260c60b0c06 0x1a7c04c45878c22 0x3b1a311c5570bcb) (w 0x18f631580970152 0x1ba231fc1cf105d 0x18fc3d14643988e 0x19ce1c385248c7f)) (q (w 0x27f234dc07108b1 0x7643ad46a583b2 0x2e5440446c59002 0x34f448e83788da3) (w 0x1b661b183371bf2 0x1bde30a84c917e5 0x188c2aa860b0db1 0x1db40ec81448db3)))) (q (q (q (w 0x1f644418853113a 0x190c3c7471f9076 0x1cb60e787ae8c87 0x1db21e5c3cb0bd5) (w 0x1a42321c8550c86 0x2e62348c3790bf6 0x188c36c8249061e 0x180c2d842498982)) (q (w 0xeb431487330942 0x92431186d90982 0x178c78989c68493 0x13fc42f80c310ca) (w 0x12bc26982490c5a 0xdf40af8baf0e66 0x18a414a8379004e 0x1fda260c249075a))) (q (q (w 0x128412484c1123e 0x14ac42c89190943 0x62a250c4a10492 0xa5431485430a5a) (w 0x344c730856301ea 0x9241d684a10c5a 0x13fc1b980988317 0x1d7c44e8cec8943)) (q (w 0xa4c68944c19076 0xa142b2429d853a 0x1c041e783cd0ace 0x19b445186670d6e) (w 0xa9c5fb452b870e 0xa40b5816904fa 0x30cc5ba85a91396 0x257c4838997131e)))))) (q (q (w 0x170451787010e0a 0x149c3b0876d010a 0x1c04618841b0ed2 0x1db40428a2f041a) (w 0x1d6a014c7690a4e 0x283c30a857d13ee 0x28343a28483132e 0x14743af839b1df2)) (w 0x106c2e08a7f0eba 0x2d3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282282671080314557490545295374),(2,222849156487367541195838472207),(5,12081004679),(8,12081004683),(10,12081004691),(12,657604719695413264),(14,29233222134314316329596799643072931738253458063370),(15,16616688727486171559200523809223426057),(19,102816619585687),(20,554640663541524443422540406800),(21,124836680609126723541549088),(23,127242025229758921382625287),(24,1004399485672038535),(26,1135009371148263485),(29,1094477526070321287),(30,122060220260487),(32,1094484123408851079),(36,123160269013145),(37,1982519),(38,396187664055295053276566831153),(43,1135013221453004956),(44,1425454),(47,16309280983),(48,7084112724291507142688),(49,1581239),(50,106115422855328),(55,1071953480082833547),(60,133603213631511),(61,333304858486767638),(62,1071985919098724522),(66,15033565265),(67,9298163418683137220747),(68,1558304301049856059),(72,1058470172212961421),(73,8265145753304180457519),(74,515044717463179285298995609736),(76,14362820694),(77,563003283695091741),(78,82209907429036953385967623),(88,9298217483321826828427),(89,8781713157805590659276),(92,1711436583984914461),(94,133605495619799),(96,10552546495649674371094),(97,14362001441),(98,10552519497145680920590),(103,7158178969948368552070),(106,76170960693818622266957856),(109,86448526675474819022266387),(111,71939757254718454420955282),(113,52174511276858908223245567086349860904),(114,1558304301452582941),(115,127242468005662085500534803),(122,1094506113641406611),(125,14161469587),(126,64987511238522682488291475),(130,64383048328715367900954771),(134,12359881541468409315402),(140,36835787227150),(143,35737752182829),(145,70730203930502212947804174),(155,64684246684887753434398854),(159,130869503854043088608698382),(162,8782530966338704686193726175051790),(164,1094498968694907027),(165,67103500542408130997485714),(166,123155772473377),(168,1585388571379499040),(169,6678442016945168629896),(172,56826413324833400894414988),(180,40379194951175235175673109513024806928),(188,284361177655804617240852458975203837999482091549876258),(196,544759510679549847462585991314),(197,1139534413333717165),(198,1071985919098699956),(199,107214867234971),(202,1094478076094832794),(203,14362787926),(204,1008901980485591089),(206,138552827887740),(207,39216688545572550453213186462837874828),(208,157234525061137),(209,62870636581025026764054663),(210,7932973750639742083210),(211,1360149214235320362),(212,15237492522483032907790),(213,1288059733152104473),(214,130854166069263),(222,96723363592960381469196320),(223,71335294344914990272217248),(239,702645112270495777),(240,2398342468350481932302),(242,1008892085954682913),(248,8265145753853265944609),(258,981886983751221391),(259,70730388533078430749868174),(263,23757406307),(264,1071980970490888364),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(275,14905419600110310195234),(276,873793445264703622),(277,122609976402073),(279,1071955679106138254),(282,4612167953617443332110),(283,1324087979945549830),(288,100067236438150),(289,623992510003897268199158448142),(290,391844507085578258),(292,16980386015),(293,1982578),(300,10994520702001000833034),(301,563008783803703313),(302,10994736881380184383498),(306,95665095450673),(313,837765199746654346),(314,1053937981860438154),(315,1053944578930204810),(316,1053944579064422538),(320,60486364449180741304786930597185806368),(322,25942769225122153660669548427196984680334556897306),(324,63140865378314569445641990112813842498),(325,102261091606586),(334,1094477526070567053),(336,5111721883151362353668155370635280),(340,15975704609030874193934),(341,11142342363015744405542),(347,34154552751084675143041038),(349,138546787393617),(359,465519862336850895076083253388),(366,10588994084000791724064),(370,1094505567106973876),(375,1094505567107170506),(383,1657386792527667271),(389,8191322758107861770392),(394,837769598330101906),(395,8670987650769452613770),(396,1089973376486105234),(397,37783101309056310470508573),(398,12323433926726932578318),(399,34458333872108710631170080),(400,38884340917409142943120490685717241888),(402,106397794988025603334340622),(405,8302034748847827452049),(411,981887535184969884),(417,9866182799),(421,1071953480082743435),(425,73450914515725941269176458),(428,1135035763588563019),(431,123155772538913),(432,14462504088657352523800),(434,1360192650246217770),(435,4612194984015327617050),(436,100954604150800158439735310),(441,12550856870),(442,7017998479299053705291418459914246),(453,12282396844),(455,1711436585058656301),(458,100065222246415),(459,12282405039),(463,71939757101572426650927243),(473,963853890657984601),(475,67707963330606158870315041),(480,1771099123350495248398),(481,8781708637711678005421),(484,309519165923766780675810918429),(485,34156139261156903793131568),(507,1585320401255899168),(513,1657393389933256801),(514,8265105198911530410065),(515,1468220762355195910),(517,14362927238),(520,435807790716356108556700885127),(527,1010265462141132823407404531744),(528,12175328519691929477130),(533,128657693294795),(534,119860459298954),(535,128656552321162),(536,128657491845258),(541,9298122867041077305433),(542,4612122915974116999197),(543,15034097867),(544,128654941454442),(548,1013431974969450641),(549,64475265903537215234865257122017591328),(554,10552357348864445243424),(555,579423646274669193570778562574),(566,68010268676072201369395345),(570,4169401050506291494926),(571,1657386792527863881),(572,123615100178949695544049670),(576,67703387966046151276576800),(578,1094498419341975746),(579,14362787952),(582,37782289463144991978422286),(591,981902380739747986),(592,133055269757094),(593,1089990970819895442),(594,8228112648614000984111),(597,1562799104315334681),(599,133055538421906),(608,111228259602857261540048943),(609,107212853870625),(612,8633895967399822975030),(613,16242098358),(615,7084198268492151259162),(620,3394610782210772647950),(628,111225787599529898595065903),(633,15101091926),(637,12953493664),(638,133055739748507),(639,1982551),(641,864774698855833633),(653,86446092011554644540383264),(656,10588994084000791658528),(658,96721223730091791860858912),(660,123709890977986),(661,390660774542806199975480254115423709274138),(664,139103053766850),(669,1139534415212716205),(671,16242098362),(674,139103053562013),(675,139101979648157),(677,1139540462124155068),(678,73449401725068867697614982),(679,1585329197751664657),(688,1711436584387829820),(689,1094478076094898330),(699,122060220342407),(703,999917329071677587),(704,23757471843),(706,16242262243),(707,14362820723),(720,68008940267284170283630647),(722,1139534415615492160),(723,37782510941179011878092822),(726,1008923974476628057),(729,117660630016064),(734,139103322218524),(737,9335124487216131956941),(738,1013431976714576029),(739,1135012667535532079),(740,1139534415682617504),(741,14905473674646081077292),(742,307042076882487431396084695084),(743,123314123386407213708361757),(747,8302003221998886633617),(748,119859250954267),(750,123158188458017),(754,16980295866),(756,83572548182049),(760,86447494099214436525146126),(779,213862662717494),(785,139103322235066),(786,1288082823701569558),(787,7464550726654040001231821747347503),(791,14351864145614343323654),(792,1022419930287661190),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,122607359049743),(799,107215269888033),(800,3948013103322547568654),(801,8302025741643068669968),(802,3547451),(803,4612100385331260882976),(804,14499591230488700059682),(805,846779545893945483),(806,873798940607520785),(807,14647165183078376472610),(808,3350797),(809,3481873),(810,105563317608481),(811,3547409),(812,14794739135668052885538),(813,3350805),(814,1771099123350495215630),(815,118477903405421912725274630),(816,3449113),(817,3547417),(818,1734183115005916004366),(819,3416349),(820,3547421),(821,3023135),(825,792340264796911958924089098269),(826,3547423),(827,14499591248083033849922),(828,219909976670262),(829,215511930159158),(830,224308023181366),(831,3187043),(832,102816619552880),(833,3186983),(834,8966135553199758074039),(835,3350823),(836,3186987),(837,4611951758295341178902),(839,3350827),(840,73450914515725942141706410),(842,3481903),(844,4169324475019981799438),(845,71334740861516985543000203),(846,3350833),(847,2072663),(848,8781523983528879317165),(849,3121439),(850,508942496047513617),(851,5111711971772808855189187672096916),(852,12802603372845937917984),(853,105563586494497),(854,1139539913106489517),(856,37783101309053563839152154),(857,3350845),(858,80273610948675),(861,100955858475349018096697358),(864,3547457),(865,3187015),(866,864791193677381665),(867,3219787),(868,123616354638624696568184866),(869,14942313105852063088706),(870,80273610948709),(871,15052993570294320398402),(872,981886985562406939),(875,80273610948720),(878,3023183),(880,3481935),(881,999917329071923347),(883,282280555275775397087943393298),(884,1013430876397314193),(885,2892119),(886,96718677764131256539545629),(887,117657945956491),(888,247614909629780805311978291224),(889,1504264402646474766),(890,508960090381221920),(891,70730204191742330370392151),(893,5111746641951926421105099669889056),(895,702641815480746012),(899,3023201),(900,8191340772507713495179),(902,1053922586415644778),(904,1360149213027319825),(905,3023211),(906,3416427),(907,3948044635120968810538),(911,15975745138133280612366),(912,3210003717241516040217),(914,8781708636061403816090),(916,226506979278896),(917,53332219740177),(918,85769423691809),(920,3416435),(922,999917328870596743),(923,2842959),(924,1094494570581229740),(925,4612172440176452583450),(926,12081062060),(927,1558304301049856026),(928,1441187618846343197),(931,3416445),(932,8633923006042299809964),(934,1135012669683630113),(936,1004423125709242521),(939,8633918497494601515146),(955,98967590469656),(968,8781492448434943303819),(971,8634076146022420430995),(972,106115422879917),(984,626465367915641610839782539297),(986,1094498968963309715),(987,157232310468625),(989,819735405792378934),(991,837749804301860922),(993,864771402066083904),(994,34156139261156903793066016),(996,3948017612969488916494),(997,117659825176662),(999,981864992377716826),(1001,1008886590141939808),(1002,8966135553199758000274),(1003,229256563753020),(1005,360328654267564046),(1006,102816619511955),(1007,333304857480085518),(1009,138550546104444),(1011,12765561280206480253002),(1014,86743785256624910082719758),(1015,4746598883509989897574609851596936),(1016,8634076146022420242579),(1017,119858848432218),(1018,71939757254709658328088714),(1019,16980213954),(1020,999919527356768410),(1021,64986847178252377344000064),(1022,1013416031581216913),(1033,1878051628255952970),(1044,1071980969417171119),(1054,623979815212848661163731550350),(1073,119859250946183),(1076,8966176089445299085487),(1082,1562779309213696025),(1087,106114483224721),(1090,7674696810111240904840),(1093,106114483101729),(1095,981890282352754721),(1097,1360182748199043086),(1098,133605361377478),(1100,262473513392659557448776220682),(1101,8338892193903838355629),(1102,105562780344367),(1103,1504264404458881094),(1104,1360113478899417105),(1105,3383583),(1106,2629919),(1107,292766964819116057),(1108,1288079525166833686),(1109,2398346971400554889233),(1110,1288079525166710806),(1111,1292568830941724704),(1112,1008908577555570715),(1113,3383599),(1114,1585320401054597185),(1115,64683287418149527574257753),(1116,4169401058203879604246),(1117,3383611),(1118,10552501482747172421744),(1119,1094495670428688586),(1120,1058468522609770668),(1121,959354692097482888),(1122,1058448728514674830),(1123,100617059221639),(1124,309519165923712734181814820878),(1126,981870488190722141),(1128,864776897878794299),(1129,100617260572819),(1130,12282380311),(1131,1288079525166710798),(1132,10551974509357860085774),(1133,11142315338119512449038),(1134,98967590502428),(1135,8965991420966902775942),(1137,11806479192865622130736),(1138,1950106470561611801),(1141,309504657079788838461712367642),(1142,8154325639884241059904),(1143,1139534413803233425),(1144,2398346971950310670350),(1146,963850593868234838),(1147,1292586425543950368),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3514703),(1153,864770297587687462),(1154,34156139337732941200875552),(1155,3383643),(1156,2892123),(1157,9298028302446233854076),(1158,3416379),(1159,2580767),(1160,109412398870107955571154991),(1161,1134987379708313724),(1162,9298028310144358809756),(1163,33853022344527157685223464),(1164,139103322218690),(1165,1071957328440713386),(1167,122060556427459),(1168,2028456387322249135360833805762570),(1169,119853277724753),(1170,117660630564928),(1171,3547439),(1173,869290946961080477),(1174,133055269535772),(1175,100617260753046),(1177,3514655),(1178,1288077326546231321),(1180,1017936122473537670),(1181,14315123807345938333762),(1182,106115422896301),(1183,12214730839),(1185,133600327467024),(1186,133606435012781),(1187,100065759387672),(1188,120410953146515),(1189,8781708627814328426662),(1190,122060220686486),(1191,1139534415682314385),(1192,133055269830720),(1193,123157516910679),(1194,810745249907089441),(1195,869293696008462448),(1196,133606502391978),(1198,1071957328440713358),(1199,3383631),(1200,3579064711052293046286),(1201,3579064711052024610830),(1202,3416411),(1203,12282355761),(1205,360326455244308494),(1207,4612122917624860860448),(1209,436896997979717646),(1211,7084247865269100265536),(1213,15973507238),(1214,2398328957551801188366),(1216,8634076146574324023435),(1217,508942495712141344),(1218,1008926173768187931),(1220,184170345316369),(1221,7084112724291506929693),(1223,3481969),(1224,14899765334),(1226,1071985917487980717),(1227,3383659),(1228,94905289007684416478355482),(1229,11806208971939372072977),(1230,10552519497145680920598),(1231,1008906376451637281),(1232,3357676757270472687630),(1233,2028404386284037923462673126735878),(1235,2170465435547780508135207559380998),(1236,102816283836477),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,71939720181062681064751242),(1240,959354692097482902),(1241,19647258443765338347929626),(1242,1071985919098314891),(1244,1071960626908471438),(1245,86446461225628507155324960),(1247,111230510447942460804562992),(1248,122060489121946),(1249,95667175825457),(1250,109412398870107956040917039),(1251,68010268189626808173543438),(1252,1094495120404332698),(1253,13577366650333239574576),(1254,73451025178174335816687755),(1255,7084252354570109820987),(1256,105565264421008),(1257,7084387452663326171179),(1258,8781713157805590659281),(1259,1094477526070509718),(1260,123709957972128),(1261,1094477526070542490),(1263,12953428128),(1264,1360122824748253201),(1266,13577312604388260847663),(1267,133603213631638),(1268,1094496769940316310),(1269,1094496769940299930),(1270,96768768483463),(1271,123158188490785),(1272,720660063086313606),(1273,999919527894032538),(1274,1288077326546059289),(1275,1094498968359362743),(1276,1058448728581857422),(1277,2213875024315052933134),(1279,1094498419207758029),(1280,6161721471360569827342),(1281,1292566082363932698),(1282,1288079524898250777),(1283,8634076146574324023500),(1284,11806479192865420607517),(1285,123709958037661),(1286,37783101309053563839332412),(1287,13356005721448725102666),(1289,106115489833113),(1290,12081004656),(1291,4169401060403439853593),(1292,7158147444750977130642),(1293,7121217915710098645025),(1294,1292586425275514912),(1295,3579064711049474424846),(1296,1292583126337929242),(1297,1288061931168702486),(1298,85772108693537),(1300,12765709902292852490266),(1301,37782510941168016761815054),(1303,1585329197751697440),(1304,102815746965565),(1305,3579064711049474424854),(1306,202317723697249),(1307,12282175623),(1308,106115422724249),(1309,873798944970449034),(1310,73450582469827367951351990),(1312,7896048723000072126550),(1313,309514329630138468605683433504),(1314,122060220809351),(1315,4169324484366434689056),(1316,123708011675801),(1317,12282151047),(1318,123708011577489),(1319,157240296472590),(1320,123616834470152191827386402),(1321,1562802403186180128),(1322,1288077325875019802),(1323,130307229204685),(1324,12282380423),(1325,73449143448125039587704966),(1326,1925342),(1327,563012083076792400),(1329,539769061058762446553242501160),(1330,11585037213481465954351),(1331,8965964399369407094918),(1332,1058469622188753101),(1333,202868284817468),(1335,3579082725450802528270),(1336,53332488568849),(1337,1071986469458690123),(1338,360326455244308497),(1339,123709823836368),(1340,1012721393541574235948188811274),(1341,123617277192009961460531234),(1342,1288077325875019790),(1344,37783101187441528345591840),(1345,16309125314),(1346,562999986703786013),(1347,1558314197728321565),(1348,8781708621217057087630),(1349,1914091971287580689),(1350,105563586428961),(1351,1657386792527601681),(1352,360328654267564049),(1353,508947441970790417),(1355,15235211442),(1356,76170960693838416429187131),(1357,15791237168294584082458),(1358,133605361377415),(1359,1139540462862344379),(1360,1058470171944280203),(1361,1288077326143430681),(1362,1657393389933256784),(1363,157788307947580),(1364,8929070911221921120426),(1365,842273746773524627),(1366,999920078253801499),(1367,122060220317779),(1368,3394610782210772647958),(1369,67103315764154142051352590),(1370,53332488175633),(1371,1292637001266692128),(1372,2398346976348357214230),(1373,1094496769671618707),(1374,1135040712532394186),(1375,122060219670551),(1377,55311713847557664968933408),(1379,15772426459),(1380,851282596369686674),(1381,589318098501998861084173492375),(1382,65891069336933316285431837),(1383,229256563884092),(1384,120410953384140),(1385,508965587872096273),(1386,12081045675),(1387,123708011552925),(1388,1558314196654506013),(1389,139101174235293),(1390,123709488210123),(1392,1139540461117472925),(1393,1094477525197996179),(1394,3394610782212584554510),(1395,508966138031046688),(1396,11806353092076122865689),(1397,122060219768903),(1398,8966117539901095518355),(1399,8929224050653896802502),(1400,277331515939561726010775109666),(1401,9298212975316300472413),(1402,1558361475721682970),(1403,1071980970558021767),(1404,601707171482019217629267410998),(1405,133606502392010),(1406,999917328065290393),(1407,1012735900393173226457181380626),(1410,106115556941963),(1411,100957481266341228285886534),(1413,133606435012778),(1415,15101288623),(1416,4169401058206094327840),(1417,1139516821147566234),(1418,8966180598542350631106),(1419,122060220317831),(1420,8929066404873044705419),(1421,3579082725447983906838),(1422,986391134678147211),(1424,138554707181757),(1425,130873378134205066046308384),(1426,208919893876828),(1428,1139539910891774106),(1429,85772108308513),(1430,999920078253408331),(1432,981868287690989591),(1433,133603213631654),(1434,121510733299869),(1435,15772426455),(1436,856711332602670283501880361034),(1437,4169450593403546238990),(1439,11584825526706659303450),(1440,1914098568693375056),(1441,37783101309056312685494304),(1442,842273747780214938),(1443,71335294344913888814252206),(1444,122060220588167),(1445,1139539913106366621),(1446,9335124487215729164461),(1447,11806479192865622130720),(1448,13356163222),(1449,122060220588185),(1452,11806479192865622065184),(1454,237502095556656),(1455,9298028296396704841743),(1456,4612172460519632535584),(1457,1094492919501873287),(1458,5111627780967074580824920493916174),(1459,73451025056554050428428352),(1460,202317723607088),(1461,119857237680263),(1462,79172353777679),(1464,8781708649256550097035),(1466,1558304301117038618),(1468,981884781506158646),(1469,14020088496554242351149),(1470,15089733922307694616582),(1471,11806479192865420779552),(1472,1711436584052072501),(1473,117269494144196338226946082),(1474,14942272563556993163270),(1475,123709890773149),(1476,1013431975909277853),(1477,11806208973589042167833),(1478,122105197422654854925770786),(1479,102816485294234),(1480,100067639132214),(1481,819734303528902688),(1483,73449401725068868234485894),(1487,1589821252104241226),(1490,1094478076094660755),(1491,106115020095645),(1492,869298644146430006),(1493,8117414157133615882380),(1495,103366643761299),(1496,1288079523354746894),(1497,12282290222),(1498,1360178899908419598),(1500,8228229759253924389017),(1501,873796744135131270),(1502,8966135548799832473746),(1503,1094498968963571890),(1504,73450582456316567458594962),(1505,842259452384034928),(1506,12282355862),(1507,71938244391981243870298246),(1508,8781668101465398689926),(1510,837748699420827695),(1511,100065222516752),(1512,16242155709),(1514,130857051480199),(1516,453120210480749292626196684832),(1518,11585118260682304167978),(1519,1288061931168702478),(1521,202317723205649),(1523,4169401058205691543566),(1524,4612167953618449989661),(1525,123158188392481),(1526,102265051283483),(1527,123159664394295),(1528,12987070831177165439005),(1529,119861130215514),(1530,1504264404458881038),(1532,129758144315435),(1533,66496823744058005826723980),(1534,123156845822007),(1536,102266662387770),(1537,1657430228203601974),(1539,7932820613957418115208),(1540,1013431976647475360),(1541,71938244450550581296488621),(1543,37783101309053013345042446),(1544,37783101309053011197304846),(1545,105565197271104),(1546,824256600088977543),(1547,102816283992218),(1548,8633913992245169733770),(1549,1094505567106941094),(1551,995415378779332754),(1552,8634076146023963771018),(1554,1139539362880913579),(1555,71937949244090909535092874),(1556,106114483200145),(1558,1585329197751664672),(1561,1504261105521393734),(1562,1504261105521393678),(1563,968374537145409671),(1564,8670987648018593210506),(1565,91282533294879697443012622),(1566,1008911882129981473),(1568,1058470170803527855),(1569,1013432525933666450),(1570,8191322758107861549202),(1571,1013426478418247825),(1572,15906635985),(1573,1071953480082710663),(1574,8228121655819296432294),(1575,8191345281055142944907),(1576,128657223237738),(1579,123709488152726),(1580,8191345281055680061597),(1581,13355929156955920621615),(1582,120410953367702),(1583,981902380739748039),(1585,60150922525369571753476231),(1587,8781708649257221243050),(1592,8302034738949739716753),(1593,14295900304),(1595,12282405030),(1597,100617059385486),(1598,123314123386405015691821122),(1599,139101174358189),(1601,15772401839),(1604,1818799),(1605,292764765258956817),(1606,100062068351030),(1607,226506979418160),(1609,157233317101590),(1610,7121262966551994310710),(1611,1414163272303001629),(1612,10134618249),(1613,815239504021627016),(1614,157233317150742),(1616,1135030261869674529),(1617,1115127105272613118710286232465629873531076614),(1619,1134986279256858705),(1620,702640713217220636),(1621,8781442908838572515472),(1622,119860794843274),(1624,1135026965348057115),(1625,12282093703),(1626,37783101309056312685330464),(1627,13356005721448725102634),(1629,12986944724889504055321),(1630,626456298684318982015147991185),(1631,103915929870448),(1632,986403777450582091),(1634,98966248267922),(1635,1053967119656853683),(1636,133602945179814),(1637,12282380463),(1638,133602945179823),(1639,76171108344353298612043910),(1640,1017914132845117575),(1641,37783101309038718284464145),(1642,1071980970490773638),(1643,123159664549984),(1646,562999986703835165),(1647,1013430877135913114),(1650,118209782366361),(1651,15101255855),(1655,15235186860),(1656,102816619585708),(1657,12081004711),(1660,138554707173556),(1663,8670843516337842946223),(1665,436899197002948622),(1666,869297544500756592),(1667,123615100178949695544115210),(1668,8191345281055143190685),(1670,842273747042017434),(1671,129758144315562),(1673,1094478076094898346),(1674,133603213631623),(1675,102816619528342),(1676,842273747176317063),(1678,1504255606821888014),(1681,8781474434036232544391),(1682,8228090126223656927371),(1683,133603213631663),(1684,8322433136),(1686,15200680128819680116784),(1688,589325654546643882297691291803),(1689,123708011577497),(1690,1139513522344116363),(1691,1094495120404078731),(1692,15238298682211642376206),(1693,968374535333167216),(1694,12081004715),(1696,5571186958676338622478),(1697,119857236893723),(1699,1008926170479853643),(1700,100067639132275),(1703,117657945169943),(1704,8633913996085943459883),(1706,119858982183002),(1707,123157517066336),(1708,119859250593819),(1709,123157383315552),(1712,963872585039691799),(1713,117659959230487),(1714,100953939833753197487767566),(1716,27505239328232134907527182),(1717,123314123386405014953541657),(1719,1053939631262097546),(1721,133605361377430),(1722,4169401060402902859798),(1723,119859855179931),(1724,183623408468015),(1726,11806425149670160719904),(1727,1441187618913443865),(1729,106665178751157),(1731,4611951758295139794958),(1732,1008859097451601967),(1733,216198623187435542),(1734,12953550881),(1736,869298093920854161),(1737,12323478936883206602766),(1738,118210050842771),(1742,10551947470166701637649),(1744,1013430877135978650),(1747,123315045737123898500644930),(1748,1914098568693375073),(1749,1071985917487882413),(1751,837770148085809267),(1753,176480005750844),(1754,106115422855322),(1755,309519165923789298674753200160),(1757,824242854582894678),(1760,157240296472602),(1761,202317723312173),(1763,1837515931799576582),(1765,55012581810496695578968118),(1766,14351864159359312551942),(1767,1013430326238879898),(1770,1022435325195247754),(1771,76169411027718040785748122),(1773,1053921483749416976),(1776,106115020071065),(1780,86742825904327642453377050),(1782,12953452577),(1784,211692274780995606),(1785,15101255875),(1787,1855545175393927200),(1788,1466540),(1792,2028404386283927211470834052063238),(1795,8043618171438351753274),(1796,8966189605741135184006),(1798,532372856547274895651708911754),(1799,7121294487349997273112),(1802,12987070839973862924320),(1803,2398324453953180532750),(1806,1445751144004935712),(1807,76472786324873854798168242),(1808,226506979508272),(1809,1288079525166833696),(1811,1013431976714248337),(1814,508966138031079456),(1815,130304678666394),(1818,1135035763991093344),(1823,8781492448434943303822),(1825,12282150958),(1826,12281298967),(1827,166029410197518),(1828,981834201152495663),(1829,1000285777286411091199117246489),(1835,102816418078859),(1836,124259243778183),(1837,1288077325338148889),(1839,1053944574902657067),(1841,846779546363707531),(1843,720660062952095878),(1844,1139513522142986379),(1845,183623811121199),(1846,1134992876326101017),(1847,5111746632278970139491206711869454),(1848,1744450650320982378149293051691014),(1850,66196547657538609962229900),(1852,7121217919559262208024),(1854,2398346971401226027025),(1855,106115422920864),(1857,85772108431393),(1860,105559626489920),(1862,7158160957197448724614),(1863,139101241450653),(1864,12765709907790813421594),(1866,76171108353383043224281258),(1868,130856246476972),(1869,1957934),(1870,1134992875521056829),(1871,119857237327899),(1873,1818670),(1874,7158178974346951868550),(1876,873798942822842502),(1877,8080547703228344787078),(1879,12282364079),(1880,12282363950),(1881,12987070831177367224352),(1883,104581381609640745281749050),(1884,138548129792015),(1887,1414199006430904349),(1889,4169279445070015340561),(1893,166029410254886),(1895,12322934006826255736902),(1896,463043377573595008880301309966),(1897,58639839069354975732777094),(1900,626456299680560257235109888134),(1902,7084207325725359611937),(1903,3948017612972710477883),(1905,121510666264714),(1906,9298023790046486437952),(1908,133605830647955),(1909,864790096045154337),(1912,14899929283),(1913,8191345281055344517259),(1914,8966171584196203208917),(1915,233653804736529),(1918,6369256027706776000641441565368346),(1920,107215268880409),(1922,14228750448),(1923,30908242657111673064529238687224348704),(1924,133603750527158),(1926,32342123342433154566053902),(1927,86446830160515478904496160),(1928,85771570872335),(1929,1425423),(1931,1558296054712647739),(1932,3394610782212584636438),(1933,123155504037921),(1936,1053947873035296801),(1937,1053965470992777249),(1939,999919526887243932),(1941,157232310435857),(1949,123709488234656),(1953,1008926176184057889),(1954,1711436584052072477),(1957,12323424958558125613070),(1961,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a60b48063179d 0xa60c9814d0051 0x1d9405e805f0ae9 0x1db401484eb02d2) (w 0x18c3ad86130ede 0x59c43a8a8682d3 0xa40b481fb0ea6 0x1db2014c0630eb6)) (q (w 0xe6c28e816d0d62 0x250a014c0290ebe 0x5a6031875f0712 0x1d943a981d500c1) (w 0x2e5c3b38b63146e 0x1dc41cd87550306 0x5a43ae85630c06 0xe04031875f0ec6))) (q (q (w 0x5ae2c18ee882d3 0x134a0b6c1d91155 0x14920c9c05f0922 0x17c316420d91f6) (w 0xa9e309880084fb 0x31f22d8c5df1835 0x7643b646d994f2 0x2fcc30a8d648e67)) (q (w 0x257c156824d0b72 0x1d0e3978723124e 0x13e2399c7331075 0x27c0a2475982ee) (w 0x35bc3f7476585a6 0x1f1e25a83fe8edf 0x15e23f7c2d51621 0x20762ab88078bae)))) (q (q (q (w 0x155c54681c9100d 0x2074546480793de 0x1aac4f781c9025a 0x73c37f481d80c6) (w 0x155460446ff8f86 0x16de74a85b690af 0x21213ec27d0495 0x322242cc46514ee)) (q (w 0xe246f4487580be 0xcfc19d88ea912f 0xcfe1c48897115a 0xf4444882e10ee1) (w 0x36dc3e148cb969e 0x233e48986d70e1a 0x184c43ac8750495 0x1d52470c615032e))) (q (q (w 0x52473c7670052 0x20a2474c3b1076a 0xc143ea48298bc6 0x1b7636e8be291d7) (w 0x3802236c1f308d9 0x155402448f39716 0x10542888a6e91f7 0x1412480c50f0a12)) (q (w 0x228c20a870102a2 0x24040af81c30fb6 0x3740ba801e82a3 0x70c05f8b810732) (w 0x1d1c4cd83cf038a 0x1c0c36086750cae 0xb4c28b85670e16 0x11e46b5401f813e))))) (q (q (q (q (w 0x11e60fd85788733 0x1872480c52f0ae9 0x24a61cd891d8b82 0x1d2e4948b410e95) (w 0x25da494c23b06e5 0xba4057493180da 0x25060318950926f 0x2b54609829b12b1)) (q (w 0x332c03183051d5e 0x32cc1cf8bba9287 0x178c11d882f069a 0xc624adc0631996) (w 0x256c11682e90686 0x24a44a18ccb18f6 0xc0c3fd834c8633 0x18c18c826f15aa))) (q (q (w 0x25047578ccb0476 0xc0e03187e91286 0x18c3f482b51d5d 0x18c1cb87e8856b) (w 0xe5e0e98f2a8633 0xad4161831915a9 0x18c3f485e30476 0x8ec0978cd4856b)) (q (w 0x1b74379412f8bc6 0x4bc3e180ab0ebe 0x334441484011076 0x31ec04b83030b0a) (w 0x8ec15a82bd058e 0x2f1403187e90bc6 0x2a92097c0630fd2 0x322215accb70e26)))) (q (q (q (w 0x373c41943198c46 0x361c59d879f16ce 0x178c18c883f0b82 0xc6640b883b1072) (w 0x1bcc2a784bb1061 0x20cc37087011392 0x3cac5b386711146 0xc6441a8beb08ea)) (q (w 0x43c49880711826 0x3aa432682f5060a 0x332c5e28b331966 0x20bc1a1883b08e6) (w 0xc0c3f485e30476 0xc66031875f025e 0xb0c63d828f05e5 0x1fa42f1823b0632))) (q (q (w 0x2843af431980c6 0x304a18cc0630632 0x18c3f482e9199a 0x1fa47578319025e) (w 0x177c704412f80c6 0x153e17a8cca8633 0x134a311ca5d0f19 0x150c2ba464d81f2)) (q (w 0x1c4e5c385748dbb 0x1e0c3f4c1c90d56 0xbf473847fb8aae 0x16e1b6802500b6) (w 0x5945118bdf1d7e 0xb842328a809263 0x11b45c387530ae6 0x228c45d89310ee6)))))) (q (q (q (q (q (w 0x1e4c1c485250d6e 0x12dc3c187810eea 0x1dec3bf878f0aae 0x24c612587fb0c26) (w 0x1dfc3c782e1137d 0x1cbc3b28eb09283 0x1d4c2b984651282 0x1dd42368543077a)) (q (w 0x155c3c1878b0f02 0x1ddc29d87fb0efe 0x16c1b5453b8c16 0x228c45d8a2317be) (w 0xe1c0b285250d6e 0x1fec498853b0ee6 0x1e043ba86130ef6 0x1dfc3c784b70f06))) (q (q (w 0x180c02dc77d0496 0x1e1c08789e88a77 0x1adc4518e23193a 0xb5429d879316b2) (w 0x1df43bf8ce70ef2 0x155c3c7805b0ff6 0x14ee1c4861e80b7 0x188a025c04b0ef5)) (q (w 0x14443c785570d62 0x1e0c29487930f0e 0x1de63c185288c47 0x59c3c0cb870ee5) (w 0x188c3c187790f0e 0x188c1cd87808c47 0x188e3bf87830f26 0x188e31187831231)))) (q (q (q (w 0x18a452b8a5d0bb5 0x1e0c62381ff075e 0x155c31185750ae6 0x1fda1d7c05b0316) (w 0x12c1d783fd0f06 0x1d2c3b943af8c06 0x1dfc3c7878308da 0x15cc23283af0f26)) (q (w 0x2cdc3c685570c46 0x106c68487868bb7 0xb840508b3b082a 0x17042ed875303fe) (w 0x1dfc3c78b370f1a 0x11942ba879300b6 0x188c1d785570ae6 0x16c031804a80b7))) (q (q (w 0x12c3bc80bc8097 0x2847a58f2a875f 0x1e1c4ff8ad08bb7 0x31cc52e878d15a6) (w 0x7f43b987530096 0xebc2ba85c50ae6 0x12e02d878f0aae 0x92a1d7c44d08fd)) (q (w 0x145449d45b18b62 0x7743c446238a26 0x180e301824a8e97 0x14ce29b853315a1) (w 0x1dfa29bcbbf0495 0x383a3bcc74b1b1a 0x1d2c3bf8779076a 0x39e23bcc7891656))))) (q (q (q (q (w 0xfac62047819852 0x1b8473547fb87de 0x9543ff48bb8ce2 0x24c60cb861518a2) (w 0x36824a0c1150095 0x1804125452d8a5a 0x256e1d287489287 0x17224b4c2490c59)) (q (w 0x92a2e4c24903fa 0x25046a7496d962a 0x25c630a81969283 0x20024bacae30495) (w 0x17bc3098951103a 0x160c2e981be92ef 0x2a646098c4707fe 0x72442b86070c0a))) (q (q (w 0x1aac546882f11de 0x2f471341bf93de 0x25dc0df824a8ba7 0x155c42b85d2837f) (w 0x17641878dd68ba7 0x2c543d6836702be 0x1e8c477874d111e 0x27bc54681cf0d56)) (q (w 0x15ec22988570a22 0x181c3028c4707fe 0x174c06186150f36 0x72439681cf0f46) (w 0x223e4f786ab151a 0x25de2ab89910ba5 0x2494342858f06e5 0x6fc40b88570ba6)))) (q (q (q (w 0x2a340e4888f105e 0x25da0dfc9ef0d56 0x262c41f4857896e 0x20c42aa82491066) (w 0x24c097488f80be 0x223c4bbc9250127 0x223e02f879f037e 0x147443286b110cd)) (q (w 0x25e60b3898b0736 0x31ec1618cc915a9 0x25c05480590476 0x1fb45d8497f8c56) (w 0x6741ac886b12fe 0x155402f816712f2 0x149409147ed8492 0x1e40e241238736))) (q (q (w 0x48c35b88a3018a 0x2fcc423887712fe 0x1554124888f0fda 0x1f7a03cc1bf00be) (w 0x350c4bf89a1097e 0x1854030841b0f36 0x1e943d387b30f5a 0x155402f81bf00f2)) (q (w 0x25fc0e140798492 0x21cc4c587ae8247 0x3abc02c8d7d0b8e 0x228c35b83cf058e) (w 0xd404c81bf0246 0x1a142ec8249111e 0x155402f80790b06 0x2fcc4c5879a80f3))))))) (q (q (q (q (q (q (w 0x1e40cb8615033a 0x17c0df85550492 0x48e3a5877e80f3 0x1fb609181e912ed) (w 0x75c3c0488f80be 0x15740e48b2b1e36 0x1fb42ae80490f03 0x1fb62ae805f0092)) (q (w 0x223e3c0855d111d 0xf7417382eb1435 0x7744bb49798392 0x1fb42ae805f12f2) (w 0xbac1ee47ed911e 0x25e61748eea911f 0xb924c3c41b1111 0xad440842e58c56))) (q (q (w 0x1854628819d1262 0x14fa15ac059032e 0x20408481b102fe 0x24c62b7856b0aae) (w 0x21944358be910bd 0x155427f892d0186 0x8ba496c2490aae 0x16416082610c1a)) (q (w 0x311c3158931125a 0xba4117498d8026 0x24b402c422f8c56 0x32c46180c7045e) (w 0x162063c60d0ade 0x24c44c6892d0156 0x31e0098c47018e 0x8145de858f040d)))) (q (q (q (w 0x2f5416248c38aaa 0xde42a685fb047a 0x2eac0da8c431186 0x183c14b8dab00f2) (w 0xbc44e882f315aa 0x15bc2b582490c56 0x11fc228844507f2 0x2c841978738847b)) (q (w 0x155411e8a491772 0x8f663985570492 0x332c30785fb1051 0x28dc17889d10816) (w 0x155c124823d00c6 0x17ec54b423d98e6 0x18041a2859c85e3 0x27c40928c4305e2))) (q (q (w 0x155c3158a370816 0x31cc124860f0ade 0xcc452c8e6685e7 0xbce2b782f3065a) (w 0x22743a186151805 0x312c2fdc0590152 0x15542ab81970c56 0x56c01885fa8e87)) (q (w 0xf74232862b0e86 0x1114227856f047a 0xbcc0cb855508fe 0x14409b40318aae) (w 0x8f41ee80790062 0xc62ab82f30ade 0xcc40ab8c9902b9 0x15bc12480310c1e))))) (q (q (q (q (w 0xdcc0cb403198e6 0x4de2c784ff0132 0x63465680b10a7d 0x15542ab862b026e) (w 0x28ec26541378492 0x13c09b80c71776 0xfec25a815702ba 0x15bc12485570c1e)) (q (w 0x184427940c78062 0x92c063860d188e 0x25fc22f40c78062 0x1854391880512be) (w 0xb94428841b154a 0xfac279884710ba 0x15543028c470c86 0x4e42b584650492))) (q (q (w 0x31c3038031016e 0x31e315891a8063 0xa8c0da82690321 0xf6c03c41379756) (w 0xf0c6d58995026e 0x18ac227844508a2 0x4de2b7856b0aaa 0x6461d583a100f1)) (q (w 0x8f62aa82670d22 0xa8e1c481770d49 0xb962ab862b1d31 0x18c179c611032d) (w 0x163c10382b48743 0x305c1a181370afa 0x311c3e383490c02 0x3a407680eb01de)))) (q (q (q (w 0x1194124810b002e 0x15542ab87390062 0x1d6a074c6050c0e 0x75462380610546) (w 0x18543bd8811100a 0x65c0ce8bf3124a 0x39bc0b6890281d7 0x2a444e82310702)) (q (w 0x311c66a818901be 0x57c6bb88631dd2 0x1a1444d86a700b2 0x18ac56b80eb05e2) (w 0x15bc2b584650492 0x15542ab87390062 0xc607486050c0e 0xc403c80651229))) (q (q (w 0x9242aa86070e72 0x1a62018c56f0aae 0x254402c80a905aa 0xdcc03182310476) (w 0x13fc04c819710ce 0xc623285570062 0x1960ec81d50ea5 0x65a074c3951ac9)) (q (w 0xdaa075c0990d0a 0xdb2076c1770712 0x23dc795410b8712 0x2564125413788e2) (w 0xa8e24b824a82db 0x92a15ac3050495 0x181c12542f18612 0xc262c1824a860b)))))) (q (q (q (q (q (w 0x16121a1c8df0495 0x17fc12543c38bde 0x125e2fc824a87f7 0x92a251c5ef0945) (w 0x125412544918922 0x127624e824a892b 0x92a24dc49b0495 0xc3c12544b58bfa)) (q (w 0x132e302824a861f 0x92a189c3130495 0x272412543118622 0x14fe4fb824a89ff) (w 0x92a2b5c9eb0495 0x27fc125456f93ae 0x16162f78aee8b07 0x92a2fccafb0495))) (q (q (w 0x2aec12545fb912a 0x17fe576824a8bfb 0x92a300cbc10495 0x17bc58c4605957a) (w 0x183657c824a8c0f 0x13f2307c5ef17a1 0x2e9412544fd8bde 0x1a4654e824a8c87)) (q (w 0x92a34ccd150495 0x2ccc12547439a26 0x1f1e5de824a8ea7 0x92a44acd370495) (w 0x1f5412548c39ae6 0x237e585824a8fab 0x92a481c9450495 0x273412547b58f6a)))) (q (q (q (w 0x24b6774824a9237 0x92a05ec0bd0495 0x1534125493196c6 0x251651e824a8a9b) (w 0x92a4a8cef50495 0x2e5c12548bf917e 0x6560ca824a92b3 0x92a4c6cf090495)) (q (w 0x1ce4125499393b6 0x26562f78aa88e73 0x92a4d2c5ef19f1 0x349c125486990d2) (w 0x158e2b1824a936f 0x92a257c5ef095d 0x279c12549bd94b6 0x2726533824a937f))) (q (q (w 0x92a07ac0f50495 0x104125403b8076 0x12862f784a08083 0x92a1a9c3530495) (w 0x17c125416982d2 0x5260a4824a80bf 0x92a14ec29d0495 0x23ac12542ef85de)) (q (w 0x5ae0b5824a8bdf 0x92a475ca830495 0x64c12549cd93d2 0x1a16342824a8327) (w 0x92a18cc3190495 0x174c1254485890a 0x6fe0df824a8ba7 0x92a42bc8570495))))) (q (q (q (q (w 0x1e4125497f92fe 0x1fb63f6824a80f3 0x92a0c8c1910495 0x3ac125423d847a) (w 0x92e2948e2681d7 0x275e2ba80310af5 0xf2a468c8d1104d 0x21f44408e350712)) (q (w 0x190c067837c93b7 0x20542e08e2c819f 0x184c4058811101e 0x27761518c208c87) (w 0x33524f1c2e90021 0x2224f3c26f0786 0x7ec4a049e98906 0x7a60f4874a93d7))) (q (q (w 0x20423a5c6130ffd 0x71a4f8c80f1d9e 0x23bc3ad49f7814e 0x7741ec880093fb) (w 0x28462708a1c93ff 0x72c3cd4a1d9cb6 0x7344fe880a944f 0x202a4fec80503a2)) (q (w 0xee44ff4a2d83b6 0x202c0e4899f1002 0x1e6a477c80511de 0x1dea477c8ef13fa) (w 0x253a4fec8ef144e 0x27f40eb880b0492 0x1b12477c8ef0ef6 0x253e47781c915b6)))) (q (q (q (w 0x1e6a4fecf0d101d 0x23bc3ad894f039a 0x253e0e8880a91df 0x1ba637480311c4d) (w 0x7343bd880b0eb6 0x289e3cd81cb03a2 0x5724a7c94f0f35 0x311c2598d330196)) (q (w 0x72440285570af2 0x20142588c4682bb 0xb92259c1cd0eb6 0x18441ee830505da) (w 0x12cc0ae8579032e 0x1dec0e6875b144e 0x1e6c0e4894f0396 0x5740e7880082bb))) (q (q (w 0x267c400415d8f36 0x253e14b83be8967 0x31c24cfcba90965 0x572513c15d100a) (w 0x202a4cfca27133e 0x267c0e48a2713fe 0x76c2ba880a933f 0x27fe4cf875b0392)) (q (w 0x11fa362c99f0d89 0x27fe4ff844d133e 0x1b144ff84791459 0x2e42362c99f0eb6) (w 0x5740e48de11256 0x1b1402484b31257 0x267e5c3857a8967 0x57401881c9100a)))))))) (q (q (q (q (q (q (q (w 0xc12259c6c50966 0x310a362c1970c22 0xc44cf49ff81f2 0x7545268800944f) (w 0x2002516c4b30ef6 0x1dec5168c9503aa 0x74c3ad4a2d8966 0x28b6259877b145a)) (q (w 0x1dec51681d71015 0x2e9c4004a2d8966 0x12cc3bd8a2d03aa 0x267a0aec1c902ba) (w 0x1124402803103e6 0x257c2ed44b3900a 0x1c8c6014a2d9146 0x17142328a3b945a))) (q (q (w 0x155c5c38a770eb6 0x201430881970966 0x105466f4a3d82ba 0x257c404845f0a5e) (w 0x1a9435b815f02ee 0x11cc0ae838916b2 0x180c40a4a3f85c2 0x1d6c51e8a3f1493)) (q (w 0x7d44eb4a3f8966 0xe5451f8801149b 0x12fc53a4a3f8966 0x2f40bb819709b2) (w 0x28fc288852f1012 0x574408839508e6 0x12cc3ad87ff147a 0x295e29780bc947f)))) (q (q (q (w 0x29664eb8805170d 0xa8c22f8d631311 0x15546848c59082a 0x296e51e86029313) (w 0x7d40ae85571475 0x1d6c408847314b2 0x18440a4a3b8966 0x5744c4880914b6)) (q (w 0x7d451f8363147a 0x1d6c4088473072a 0x7bc51d81970966 0x12ce4028b8714b2) (w 0x13424c4c2491911 0x3b744254a3b8ab2 0x23ba52cc00d0026 0x184406148ef8c26))) (q (q (w 0x298630a80c294b7 0x299e3e981db0031 0x1694477c06311dd 0x27ba2d2c5bd039e) (w 0x1ec22d2c5a511de 0x3bc4a145bd8a5a 0x14dc07988c281df 0x27cc56846018c02)) (q (w 0x18323d8c2a300be 0x1804306c1870d22 0x23bc25887b091df 0x1ec430685088f63) (w 0x1836151805f0c02 0x1a443dd80f11399 0x17c45f850900ea 0xc2430647b18546))))) (q (q (q (q (w 0x1d3c33a8a2291df 0x43c288815d0c3e 0x1e6c1c8805f139a 0x1ec42988815166a) (w 0x1f923d8c7ff100a 0x1054038807b058a 0x1fc43dd8709112a 0x574477859b0f62)) (q (w 0x1004348860d0546 0x17c4e6810f0bf6 0xb1630685fb0b2e 0x92c3cd8ec30eb5) (w 0x1836402815d0966 0x108421986030c09 0x2bfc20a805d0db6 0x200c3dc889f08c2))) (q (q (w 0x1086237859f09d6 0x257c38084bd1859 0xb140cb815d0842 0xb140cb811b1022) (w 0x155430688108237 0x358c3ff811b1016 0x13140cb411b858a 0x1fba08dc11b058a)) (q (w 0x6043dd442188de 0x36a4382460d82fa 0x1ec630887848db7 0x1f964bd89e7178d) (w 0x20fa3f8c7fb19fd 0x31623fdc035139e 0x231a477c5550a5e 0x170448249cf8262)))) (q (q (q (w 0xe8c1ed49e78a2e 0x63c297891e94db 0x29be0f98900831f 0x159a53ccedd0fa5) (w 0x5dc5104a7f973e 0x1d40d84a21915a 0xd143ea407580d6 0x21b45108820868b)) (q (w 0x2a560f58f529507 0x205a54bc9c3079d 0x20aa01ac7fb006a 0x1ffa3fdc8771442) (w 0x27ba510c8091442 0x131a54ec1c900ea 0x2052263c5690dd6 0x202c40487ff0b4e))) (q (q (w 0x128c05e46eb82ba 0x4cc5828a129553 0x8a255dc063000e 0x228255ec12b1de2) (w 0x238440548a1924e 0x28418e48e180c6 0xa8c0cb431d8ed2 0x2b1653d83cc9583)) (q (w 0x1d1435b81790d9e 0x34641b94179859a 0x35e2569c22d15a3 0xf8c1f0869711fe) (w 0xd041a6880295af 0x23c256dc231021e 0x2c4c4168adb1462 0x2b6c0af811895b7)))))) (q (q (q (q (q (w 0x93446d8819055e 0x388208ccad7055a 0x216c2e08a0f132e 0x4661f383e30232) (w 0x184c02f86151081 0xf941f1875895af 0x2b5e56b862c8eb3 0x2b6e1f183e11af1)) (q (w 0x1c5450785df109d 0x214c1f383e30dbe 0x184c3014adb95b6 0x2b5c56d885b15bf) (w 0x178c56b4adb8fd6 0x29a44754ad795b6 0x108c3fa4a6987be 0x8fc2d8804107fe))) (q (q (w 0x1ed42ef83df0d6a 0x10656b88030612 0x10421489b519bd 0xc242ef8a69092a) (w 0x14a2020c3df0a52 0xe1c4d9442987be 0x6fc40c87a104aa 0x20b40af81870302)) (q (w 0x213c56b880300c6 0x1d8445086e48d6b 0x15cc2328c4708ba 0x214c16a83e307c2) (w 0x200c031882d07be 0x264c40c825515ae 0xb5435a850b00ee 0x10a44c0849510a6)))) (q (q (q (w 0x2b5c4018063105a 0x10442787eb0aaa 0x216c0e48b588d6b 0x1c6c36086030aea) (w 0xf9c1f182550b56 0x2b5c4018063105a 0x2a408c47618fd6 0xc3c3ab8183037e)) (q (w 0x20b416a87611032 0x155456b880300c6 0x1ad4020884f0fd6 0x1554644842910a6) (w 0x466301885a8083 0x1b7c38a83e7141e 0xf8c0208849113e 0x108c475404187c2))) (q (q (w 0xc24182818d0853 0x10442786b58bbe 0x29fa020c85307be 0x11721f2c3e507c6) (w 0x180c232885b021a 0xf9c1f183e114ee 0x43602080bd10a6 0x7a41f285170231)) (q (w 0x3394086884908de 0x214c4228063105a 0x2b5c401884f061e 0x16643a9410d8082) (w 0x200c020810d0d0a 0x18ac52e410d95ae 0x46613e810d821a 0x118a0f4c10d0c59))))) (q (q (q (q (w 0x283c38c88ff12fe 0xf8c1f08309109e 0x214c56b880307ce 0x216c4b4855a84fb) (w 0x464342810d04fa 0x7a40208ad71006 0x216c126810a821b 0x18c416898918f6)) (q (w 0x212437e864502ee 0x35e43f58853113e 0x21143ac86f90dc2 0xf8408688190082) (w 0x42e56b880307c6 0x118c36f89650eb1 0x43440c810b012e 0xf8c1f08041108a))) (q (q (w 0x42e30888408083 0x214a086c387192d 0x1b9408cc2a905aa 0xf8c1f08d790152) (w 0x2b5c4018063105a 0xf8c1f0807a83d3 0x200c031882d03ba 0x7a4087884915ae)) (q (w 0x9f644f885283d3 0x21241f183e10dca 0xf8c1f0827c8553 0xb1c5b4885284fb) (w 0x257c39180970586 0x1fac11d85e304fa 0x2b5c401884903d2 0xf960878bc484fb)))) (q (q (q (w 0x20b40ee827d038a 0x2b5c401884900c6 0xaa433a81e90fd6 0x18c08c882c83d3) (w 0x1ec0878ad71006 0xf8c1f084630dca 0x2e1c40e41198152 0x2b5c40183df0aea)) (q (w 0x4640f485570392 0x32243f580410216 0x4642ab810a8233 0xc52020c1e90082) (w 0x1f541968df9047a 0x111456e84470ae6 0x177c17784cb07fe 0x8fc00680090612))) (q (q (w 0x92452e410b8b62 0xc246448bc88233 0x17c0f4c10b0bbe 0x1f1c25a87d484fb) (w 0xc1446042a98612 0x21a4154800f06a6 0x177c5e4827d03d2 0x6da0f4c10b0612)) (q (w 0x2d1c188892d01de 0x3b8c2d782130122 0x1fd418b83eb085a 0x3312048c05f0d0a) (w 0x2e1c0da81b703de 0x1ac03b85b701df 0x3c4da85ef031a 0x92403c80910026))))))) (q (q (q (q (q (q (w 0x42c18485df00be 0x16c40f4823b00c6 0x177c633406b94ba 0x132c03583e90612) (w 0xcbc14883be8123 0x240218c628217 0x317c205823d1286 0xc1453b85730e72)) (q (w 0x25b4021c06b0612 0xfa418485df13aa 0xff405941b780d6 0x2ce18485df036e) (w 0x16bc08c83fd0c09 0x10a048c0910166 0xfa41ff8453089e 0x10e04880b300d6))) (q (q (w 0x1ae13c86850481 0x1a1408580ef00f1 0x2864316824100c6 0x1cc03487d5065a) (w 0x1a60038013001e 0x246342823b04f1 0x36d422c8b8700f1 0xa54149800d07fe)) (q (w 0x10c018827500d6 0x1f1c1bb8371032a 0x18b421887d5093e 0x24602180690122) (w 0xc141898c171a79 0xf5c03c40b3925a 0xc41ff8459170e 0xa5414989b901df)))) (q (q (q (w 0xacc15c80b304ee 0x244004801700d6 0x10c03484310c5a 0x1ae00b83fe80d3) (w 0x1c343df817706cd 0x8fc36b89130f9e 0x15c03c40918f8e 0x185451f40578ada)) (q (w 0x1a44ba805701f6 0x127c4ff800919aa 0x17c075862b0962 0x150403540b38aaa) (w 0x2cc4a1831300ae 0x25ec07740578962 0x38bc0348ad50526 0x155402f862b06fa))) (q (q (w 0x1e2034c2e50322 0x6442b68b8707b2 0x2172035c32d05ca 0x211c428885506ce) (w 0x1f1c034815f00d6 0x250c196842b0a22 0x155402184b10166 0x2444bd406980ae)) (q (w 0x1a1403c8b870026 0x2cc02b806900c6 0x18ac02f85550086 0x17c4bb40578a22) (w 0x24c40040698c26 0x5d40e1406980d2 0x444683406b814a 0x2e3c11740918082))))) (q (q (q (q (w 0x29da059c0970c7a 0x129452e40eb988e 0x11b2077c303096e 0x17c2ad40fb8aae) (w 0x250c1f68e8c8217 0xc3c0bf817b0c62 0x1d0c1d383ab0016 0x64645781c28233)) (q (w 0x28c20cac681104d 0xd1c1a683cf1596 0xb1c0e188a30d6e 0x9b446282bd012e) (w 0x8ec4bd82a5025e 0x346410941b78bc2 0xffa0f4c27104ce 0x80c04a422f891e))) (q (q (w 0x8f62478c46812b 0xd32120cc470ae5 0x365413881e91a76 0x416249810483d3) (w 0x9b62a484ad09a5 0x252a138ca030381 0x7543c342758c56 0x18540ae42779066)) (q (w 0x1d7a149c06304fb 0x196032877f03a6 0x2962154cf010f05 0x11b43b842b3802e) (w 0x39b40eb81d31102 0x79c4cd41d390ba 0xae602f8b1683cf 0x224215ec05f14b9)))) (q (q (q (w 0xf14308860300c2 0x180c579430390ce 0xc5621983fe8627 0x25641d383ab0e71) (w 0xb1c0f0435380be 0x202c11d812f189a 0x212c02482a50c2a 0x208405085590132)) (q (w 0xdc62aa87690f52 0xdde75c85271e21 0x159c34f84bb08c2 0x15540a680850ad2) (w 0x1b9419243bf8dca 0x15641df8098864b 0xd241ca43bf86e2 0x2f7c17a8a55021e))) (q (q (w 0x1d7404d81650c4a 0x26e6548471194e 0x70c0b986d90ad1 0x148c3d5879d0f2a) (w 0x159c1bb85f10a4e 0x5342ac80990136 0xefc33a83710aaa 0x15642f2409b8082)) (q (w 0xbd4086409b8136 0xe5403183490ebe 0x18945ef8a55021e 0xdde3ae875502ca) (w 0x2f7c0878bc50ffd 0x1240508f2b14fa 0x1c2c33a864506ee 0x15540a683710136)))))) (q (q (q (q (q (w 0x1e6a1dfc5590132 0x3cac53e810f178a 0x19141bb83bf0142 0xdc404d870b0cea) (w 0x5342ac80990092 0xd74364409b8aaa 0x1d045c58721079e 0x2044031809311a2)) (q (w 0x15543ec88830b9e 0x159435b846b08de 0x26430a88a30e02 0x11bc41380410ab2) (w 0x1ebc2378559117a 0xdc6237878f08de 0xe1405386371c95 0x5bc0b98b8b003a))) (q (q (w 0x28740978525038a 0x1e8c3cd81171466 0x2643d5879d0f2a 0x198c33a86c10ab2) (w 0xdde02085690e16 0xefe03186730125 0x29c00e83931945 0x24c292816102c6)) (q (w 0x1ffc51981c500c6 0x208c3de881b1ac2 0x1b042aa83771546 0x156404c86150cc6) (w 0x1042b4870b0cea 0x1dcc1df877a82c3 0x18540b087830efa 0x1c2c3608675117a)))) (q (q (q (w 0x2642aa83710ad2 0x7dc44741618ab2 0x30e44da860682c7 0x38fc69e43718c56) (w 0x25c05480590166 0x10449040b38c56 0xe4e315872486ef 0xae401f84090b61)) (q (w 0x21f40eb8454877f 0x21542f1846d00b2 0x1ebc02f862d0f1e 0x20441cb8a050eda) (w 0x3aca1efc78f1262 0xfdc28b86770fce 0x101c43e86d303ae 0x30d4232840d14ee))) (q (q (w 0x322402c80a91af2 0x228c4b286e10e02 0x22441ef866d0ce2 0x1e3c05e841b0c06) (w 0x12dc441810f0256 0x222400d805f10e6 0x17c58b8041077e 0x40c0f78156877f)) (q (w 0x7a642a81e887bf 0x3c555859b062d 0x2c44da8d34862f 0x135418b86d70b1a) (w 0x1564315881103d2 0x184c02f40b194ba 0x17c30980b0862f 0x8fc1b940b194ba))))) (q (q (q (q (w 0x17c309881107c3 0x70c351862087c7 0xf9e448872d1d3a 0x2f0c0e18e9d154d) (w 0x3a92204c89102be 0x10241bf8087810e 0x102642a88910a2e 0xdfe5948cf106fd)) (q (w 0x34ec013860b1cd1 0x233426c84830162 0x10241bf815f1786 0x21cc43e881103d2) (w 0x155c1f183170152 0x2bc2058c0590ab2 0xf9c0cd8b810886 0x1d1c3338e9d0fb2))) (q (q (w 0x224450482470cda 0x228c35b81bd0f5e 0x1b5a18bc3c50386 0xc5a1bfc185030e) (w 0x1adc0de83e7050e 0xa1e1e281c31146 0x17414686370b95 0x188407080250872)) (q (w 0x70456c84f70336 0x228c48386670e8e 0x10428e86b70d72 0xb1c4fc8f12804b) (w 0xa1c04b8025037a 0x1f644488e9d0a3a 0x21cc3d7859f078a 0x1764978058804b)))) (q (q (q (w 0x2f7a070c6131021 0xdb435789330152 0x209c0af816b1cbe 0x1cb40c288d10f5e) (w 0x66e02c817d1076 0x3c43088c5d10cd 0x21f20cdc19b01f2 0x155412541bd8aaa)) (q (w 0x73443e876d0497 0xa363d78e8303a2 0xc5e30a89cd10cd 0x184c031881101e2) (w 0x20421f1c0631022 0x66c49780e1062e 0x66e07b80f107c6 0x219c30a83491021))) (q (q (w 0x3c407b819b0ab2 0x31ec49b80c681ef 0x241268e5f00b2 0x2354138419b801e) (w 0x285444883890336 0x1ed418286030612 0x156443386110622 0xc5e031883b104e)) (q (w 0x143c1f1c309085d 0x3c24e87b513e6 0x34ec62e43e781ee 0x1844204c8670932) (w 0x3c408831707ce 0x13fc4f983e2862f 0x12741f1c5590c02 0xccc30a861310ce))))))))) (q (q (q (q (q (q (q (q (w 0xc5e07b800f062e 0xf3c1e6824701c5 0x187a071c6c10c8a 0x1c6c3a785ab1982) (w 0x285413d819b01c6 0x2224448838907ce 0x15f41848603060a 0xccc03187b51076)) (q (w 0x127441380f71106 0x156429985fe8817 0x102c408861510ce 0x184420488108817) (w 0x2fb420584098c26 0x102218bc00f062e 0x1a043ab4409801e 0x219c2ac89dc8817))) (q (q (w 0xc2420588110c2a 0x10241a1849d1286 0x3dc00780170012 0xf9a18bc3170817) (w 0x18c41d81dd037a 0x219a0dec409062e 0x6f4408861507c6 0x3c2058409093a)) (q (w 0x23bc43e40f781ee 0x4320dec28d03ba 0x2222086c625121e 0x77c2b2428d986a) (w 0xd5c0f341df919a 0x145c47e8b4e83cf 0xf8e1c08ed2862f 0x219c1f3c4850ae9)))) (q (q (q (w 0x126c26944098c2a 0x103643381270817 0x18b2204c0170811 0x119414640f581ea) (w 0x1b8443985790086 0x1db405081a10ce2 0x5c07a8d590892 0x2044031883b01ee)) (q (w 0xe2469441a18812 0x10ae66580588813 0x209c6ac84091156 0x7d441d81c901ee) (w 0xc440d081f30eda 0x93473e8058885b 0x158c4c986810702 0x20ec0e4842d02f6))) (q (q (w 0x6840f9876d03ea 0x1adc4518396885b 0x5ec06783811afe 0x322c02c80170012) (w 0x7d441d878f06ae 0x20444a081f30eda 0x10be0d081ef085a 0x209c6ac8409114d)) (q (w 0x20ec2168811085e 0x6840f781f50f1e 0x155c24341a181ee 0x234c3c744098342) (w 0x18c41d831103aa 0x2564413442d8812 0x5c00483810712 0x182217c0631076))))) (q (q (q (q (w 0x18c07b887306c6 0x235c0cd8a028863 0xc14021897f05ca 0x10bc21888271ab2) (w 0x219c4488409085a 0x21cc0d085570492 0x22ac02c419b81ee 0x155c2368bc50eda)) (q (w 0x5c30888671a76 0x18c41d819b001e 0x3dc4138d590712 0x66a0d0c0631076) (w 0x365443344098c22 0x3b620d0c1a10812 0x3c00b800902f6 0x270c5b681908813))) (q (q (w 0x216404e442d80b2 0x18d432982530c5e 0xd743388385099e 0x10b46ce88ab0646) (w 0x3645e280591386 0x20ec43988830fb2 0x3dc6ac882700c6 0x3c69d876d0f1e)) (q (w 0x224420485430082 0x1844433846d0342 0x2244124819b002e 0x7bc2ba409d8342) (w 0x22442a18249013a 0x5c224409d8342 0x289c031809d0e66 0x38400b809d0392)))) (q (q (q (w 0x35402c409d8336 0x3dc74f8681004a 0x96031883b0e5a 0x3a7c14380a91c85) (w 0x1474031883b0e5a 0x1ebc07b88731122 0x390a0cdc00f1a76 0x94413819b159a)) (q (w 0x3dc3d7800f1a76 0x20ec04e88910e5a 0x96309881100c6 0x94433848919b9) (w 0x3dc3d788731122 0x184c40880631076 0x5c48c4025813a 0x1b8c120819b804a))) (q (q (w 0x9243098811002e 0x6863088867004a 0x10042b9846514e9 0x6843b68c570336) (w 0x92430888671a76 0x18c41d872d004a 0x3a7c00786131022 0x34a2012c0f7013a)) (q (w 0x3dc43981bf1316 0x94206809d0f5e 0x132c623847e8337 0x6860fd857913b2) (w 0x66c120c063127d 0x219a0cdc025081a 0x66c2ab80790482 0x2420cdc025013a)))))) (q (q (q (q (q (w 0x34a2120c1c100d6 0x222404e87af150e 0x3dc43980250086 0x43c188805c84a7) (w 0x2ec40e088110152 0x94c37e8675140a 0x3dc74f87af10e6 0x274741878f004a)) (q (w 0xc441a440258336 0x17c2fe405d824a 0x1c047598d28813b 0x16b44fa819b9146) (w 0x1743c7809d10ce 0x21cc031883b03ba 0x276012887d01ee 0x49c2694253890e))) (q (q (w 0x259421a84f6850f 0x2ac458d866d0dce 0x139427385170382 0x180c3c7889103ae) (w 0x364269810f024e 0x9443e88731106 0x94c24d805f096e 0x66c0e0432381ee)) (q (w 0x1e3a0cdc1d7022a 0x126c191819b050e 0x274408825300be 0x9443e80f710e6) (w 0x66e02089a6813b 0x1b2a129c0410c71 0x10449d43238082 0x103602086ce8813)))) (q (q (q (w 0x18ba216c0410ced 0x104319442f8082 0x10d60208b848863 0x369a21cc04116f9) (w 0x1044d144438082 0x11560208dcc88a7 0xa2222cc0410b99 0x10400242898082)) (q (w 0x5160208144800b 0xaa236c0411ad5 0x10400e402b8082 0x11fe02086f0803b) (w 0xa12243c04118f9 0x10420f42858082 0x1226020852a883f 0x1d9200fc041003d))) (q (q (w 0x10447944938082 0x127e0208622893b 0x5e21ccc0410731 0xc0c41d40418082) (w 0x219c30a881100c6 0x162c316417986c6 0x17e4444430380be 0x2dc2252c4150836)) (q (w 0x105420d88890bbe 0x28a40af8e6289ff 0x1b5c27f85610702 0xc0c1828149077e) (w 0x1d1c380890709d6 0x5e46948eb30e06 0xf7473f89568293 0x7940f1883b0eda))))) (q (q (q (q (w 0x5e63d7855d0392 0x78e1ee8cbf07b1 0x7dc3b68e9f1569 0xc1427588cd03c6) (w 0xc143cc8a1483cb 0x28e44ab85e88607 0x5e60e481791cfe 0x8020f1c30503c5)) (q (w 0xc144ab855d03ca 0x31120f2c30303c6 0x79451c83b300be 0x2b5449e8baf096a) (w 0xc140f183d3142a 0x18c18181790292 0x145c4d4864682f3 0xc2c1ab86031122))) (q (q (w 0x5e4281883b1022 0x17c5228bc30f1e 0x1ec0f4898683c7 0x78c340899300b2) (w 0x2914200810f1786 0x5e428184d109a6 0x204c33641e380be 0x7a44448c9d0836)) (q (w 0x26fc3408059021e 0x19a414241e58906 0x1bf450483cf0ace 0x13d43d786b90e06) (w 0xe040af81190fae 0x145c0f287431326 0x1f6444186031122 0xecc0bc85031076)))) (q (q (q (w 0x10412c41198906 0x2ba41e88c3304fe 0x160436086e10e2e 0x1c3c37e86f9120e) (w 0x11b419184f10d1e 0xffc44484330836 0x220c26b8401057a 0x139c27288550fb2)) (q (w 0x4cc28b835700be 0x126c24186d700aa 0x180c44888110922 0x140c3c783b30232) (w 0xefc1b181791076 0x3272020c4eb0766 0x43c09889c9156e 0x185c5c14119937e))) (q (q (w 0xd24118810f1b16 0x75408c835b0ea6 0x1a04187883b00b2 0x1f64441833300c6) (w 0x12d42684179896e 0xc14682805f0b22 0x246a0f2c05f0c5a 0x1645c789e30bc6)) (q (w 0x1db451d840100f6 0x105428881bd14e2 0x143c284810f112a 0x1a441bf88c30dae) (w 0x20ec02f885510fa 0x6f607b82a303ca 0x16458e883d019d 0x1b5c03d889500e2))))))) (q (q (q (q (q (q (w 0x105451d86910802 0x17c42a850f0a5a 0x23bc3d781cf01ee 0x79441d82a3037a) (w 0x1ec348837e80f7 0x79a03dc8c3021e 0x11743b686e50d82 0x16453b846508f6)) (q (w 0x2f4408841b1912 0xaf40bc888907fe 0x79441d88550f1e 0x135c200807b10e6) (w 0x33e02f84d30922 0x16406ac1ef01a9 0x17c3018c8913b2 0x215415e83ff00f6))) (q (q (w 0x33c02f84d30922 0x15ec6238732819f 0x33c05e81c910aa 0x79402f84d30922) (w 0x77441d40cf80f6 0xe042a6417990fa 0x1647a2861f0f5e 0x2acc48387450152)) (q (w 0x180c448851709e2 0x21540f2887d1076 0x120c15e88890836 0x21cc067805f09a6) (w 0x33e03d83bf00f6 0x72406a80250265 0x180c02f80430aea 0x12942784025817a)))) (q (q (q (w 0x11fc30d84a70b7e 0x1c041fb856708d6 0x19b445189650e8e 0x12dc4418139193a) (w 0x27206ac517021e 0x10409981e31d3e 0x524301889101aa 0xefc012887d02f2)) (q (w 0x794067887500b2 0x19e2012c07b10e6 0x91c164835b0cb2 0xe040ea88f10232) (w 0x272402c878f0152 0xccc3408131025a 0x20ec067810f004a 0x12dc3ec888303ca))) (q (q (w 0x1060318ba8804b 0x26203dc0631929 0x18c049409d9482 0x33e0078aba8127) (w 0x4da06ac5e11511 0x2aa460f411983b6 0x4de0eb8a1c8263 0xe7a0a4c05f1289)) (q (w 0x145423641798bc2 0x20e20dec8b50ace 0x1db20e7c76b1156 0x20ec41387af03c2) (w 0x674783881083c3 0x65c30a892518a2 0xe1408f83ce83c7 0x74053835d093a))))) (q (q (q (q (w 0x1b0433a8663038a 0x22d4519870b02e6 0x1e4c21d81170576 0x2643f088870666) (w 0x18c41f81dd06c6 0x2b543f282b4803b 0x2f147578751024a 0x18ac63d823b146e)) (q (w 0x293a08fc8fb0ab2 0x23ec08f8bc5012e 0x263c5b4889083cb 0x3abc0f282c70ce2) (w 0x2204031883f03ba 0x6720f2c8fb0aaa 0x22e444841e78ab2 0x45c415892900b2))) (q (q (w 0x19543c9843b003a 0x21ac0f3806303ca 0x762aa88810ab2 0x1e4c41f81f11215) (w 0x22040eb81dd1942 0x79e151850883cb 0x33417681530fc5 0x1dc441f804f011a)) (q (w 0x220465081db03ba 0x244c1ff89d90392 0x1e4c0c981c910ba 0x17c205805f03a6) (w 0x64e02f840a82a7 0x54c0c9803d1225 0x155c4ec403d80be 0xcc44d241538392)))) (q (q (q (w 0x75c3c984d302ae 0x7240a9888103ca 0x4241ff403d807a 0x244a0c9c85d02a7) (w 0x5541ff80370afe 0x32840f284d70326 0xf642e803d0392 0xf42ab85d708f1)) (q (w 0x155c0f2403d8392 0x77422488808327 0x1e4c01e883f0e9a 0xf642e819303a6) (w 0x20fc4408b870b89 0x7340ec81db0f66 0x21740c9803d0ee2 0xe401f8c18807b))) (q (q (w 0x17c64180070572 0xd6465887de8073 0x17e0c087f8807f 0x25641d583a70fc5) (w 0x18c0df885d0d32 0x1adc2e383ce8327 0xd2408781c11146 0x8b41d58dd702be)) (q (w 0x164031883f061e 0xcbc3f141cd8702 0x27241a441cd839a 0x26dc0e6830f0d32) (w 0x184c40a41938326 0x7cc44282ce839b 0x43c47841d38116 0x76e49a877c83af)))))) (q (q (q (q (q (w 0x19c40b48ef71cbd 0x270c64e88f10cba 0x74c05480650086 0xc4004810f0066) (w 0x1e451b855510c6 0x18c2ab80990c22 0x1c6138059045a 0x261a6862b1966)) (q (w 0x8fc0048c7705c9 0x184402188388013 0x324c33687151222 0x5dc08b812f1076) (w 0x20fc40b88330efe 0x18c04c8a370012 0x262ab85550492 0x5a611f85570941))) (q (q (w 0x1d4a0e9c23f0941 0x26004823f02d2 0x75443e8c710f1d 0x2154396873303ba) (w 0x29421741699076 0x274c41c41e5893e 0x7c6217863483d3 0x20fa100c3090f8d)) (q (w 0x18544c8425983ba 0xae64c68212850b 0x20a413c85df0fe9 0xfa410b8613100a) (w 0x9ca15dc21307d6 0xae441482791206 0xfac1f482170576 0x43c26a42738426)))) (q (q (q (w 0x9e61f483ed0cca 0x29641548dbb18ad 0x2a41b9823104f2 0x164031861111ea) (w 0x93410b83e91052 0x9e61098273137a 0x2f242ce825f19e5 0x11bc0a842b987d2)) (q (w 0xae417889428577 0x84c139861307da 0x9ce13c87bb042e 0x1eec139862b0509) (w 0x235a109c21304f2 0x2702139c51711ee 0x3c9a0c7c555031e 0x84a13cc91f0a72))) (q (q (w 0x383461b8213802e 0xdc42c78274850b 0xa3c14b837c84eb 0x8ec49c8bc48573) (w 0xb9611d8dae859f 0xa12178c1791ba9 0x8ec12f826b19e2 0xbc45e240c7818e)) (q (w 0x42c11d83c300c6 0x692135c5570ab2 0x42c1a68daf1a4a 0x69611685570ab2) (w 0x10ba142cc771b5d 0x182c50a42f182e2 0x77c4488e8f0607 0x4e4759855910aa))))) (q (q (q (q (w 0x4440f2837483bf 0x4460e181c1014e 0x7960e180a706e9 0x364c08980911b8d) (w 0x2d1405980b1038a 0x57c0bb8d59032a 0x1ac0318069096e 0xc2e2ab85590fb2)) (q (w 0x3a7a088c46b0221 0x1db4088830b8616 0x19d44af89070fb2 0x11ac0ef870b0e02) (w 0x4462ab85590216 0x2d1405980b10519 0x57c0bb8d59032a 0x2a472240b18ab2))) (q (q (w 0x19d40efca1f0382 0x3a7a146c5690e16 0x15643b6828d0162 0x257c2ab806300d2) (w 0x2c608885690e02 0x44623781670519 0x2cc1338c350f59 0xdec1be83011a7a)) (q (w 0xa341c0815f0bb2 0x11bc3d187550a4a 0x1c044af870b0d82 0x8fc1f140b3985a) (w 0x16742928b451cae 0x18ac1e18851104a 0xcc61c98d168603 0x16d42dc826304d5)))) (q (q (q (w 0xbfc0d385bf00b2 0x1a342038dc304ba 0x24421a85250daa 0xc0419887bd1036) (w 0x43c08984150802 0x7145f38461186a 0x1564085862b096e 0x11bc2ab806300d2)) (q (w 0x1c044af89270d82 0x19d40358705131e 0x5dc0af8c2d0e16 0x9ac4e782ce834f) (w 0x16411d82c305d2 0xa340d380970152 0x31a131c46f0c56 0x2d141be805915aa))) (q (q (w 0x5dc0d3875d0152 0x1d8c292838102be 0x156408880b304c6 0x1b042ab806300d2) (w 0x11bc0ef8c2d0e16 0x2c4616870b0cea 0xf4409e80be8163 0x4460ca80588167)) (q (w 0x46405982d305c2 0x1c2c27786c10cae 0x1cac2b4896102ee 0x1a405884710142) (w 0x2ba058c55700c6 0x8ec161806f118e 0xb1c169810f00b2 0x18ac33a813f072e)))))))) (q (q (q (q (q (q (w 0x2dc2ab806300d2 0xb6403f406f8142 0x11432980bf0176 0x1b0c3db84070ce2) (w 0x107420484ef0ca2 0x11841fb8567037a 0x340c372870b1a3a 0x11c403784710142)) (q (w 0x155c0318069096e 0x11605884e709ca 0xe64359821b0739 0x44c28b851508da) (w 0x105c361840880df 0x257c230845f080e 0xb6c03785670e02 0x44c0a083d1079a))) (q (q (w 0x19d403588d7038a 0x340c27384e50d82 0x116451a406f88de 0x159c28b85ed05b6) (w 0x1b94385872f186a 0x11bc27384e500de 0x30cc22c85ea80df 0xe7203fc6e50e5e)) (q (w 0xf441ad8141115a 0x1fc3608675079e 0x17b433581c080ff 0x864048825302e2) (w 0x1b0c359840700fe 0x146428a849f08da 0x11bc27384e50a2e 0x1fe03780a7014a)))) (q (q (q (w 0x24241ba40af8dea 0x39c33740b38ace 0xb1c4ae40b781fe 0x25c0548059015e) (w 0x39a057c62b00de 0xf440a18ccb05ea 0x1adc11d82c3058e 0x704245866f1146)) (q (w 0x29402c8399085e 0x127c28a80970152 0xbc205dc96b09ce 0x1b0c20380bb02ea) (w 0x17da05dc4e7093e 0xabc02c8ccb05ea 0x2e345c5825c817f 0x3abc02c82c90562))) (q (q (w 0x13b410780bf058e 0x118422f8c35005a 0x1cc434a86e10d6e 0x71433686711146) (w 0x2ec00080a70226 0x42c03180690c56 0xc8c25b85570ab2 0x145424f86890cfe)) (q (w 0x1f6405884e509ce 0x18c03480b1015e 0x1db2000c4b70aae 0x1c2c33a85590616) (w 0x139c0f2870112be 0x1a405880af008a 0x155c2ac810b00c6 0x241c3858675096e))))) (q (q (q (q (w 0x1f6400085670e02 0x18c03480b1015e 0x209a000c4b70aae 0x16e4126826706de) (w 0x224430588c10ba2 0x17d420a82891112 0x1d1c27a8b7509ee 0x904336890d12ca)) (q (w 0x157c233846d0c56 0x18c03480af0002 0x2c427284e7096e 0xb62ab85590216) (w 0x9741e882b105c5 0x2ee110821d06b6 0x29ec1138b7b11e1 0x71433687471702))) (q (q (w 0xd740238146817f 0x196c5c08101017e 0x19bc330866d0e8e 0x106c05d4047838a) (w 0x51c011802108c6 0xf34141839d064e 0x2e34758402187a2 0xab40884023858e)) (q (w 0x89c01183cf04fe 0x11c010835b06ba 0x198434a86e10d6e 0x71433786711146) (w 0x59c0488253014e 0xb40bb817502e2 0x18c03480af008a 0xc8c2af84b70aae)))) (q (q (q (w 0x1a7434784e709ca 0x4233846d0d66 0x2c405787d90162 0x155c25b806300d2) (w 0x190c3f887fe8003 0xb1c3098619169e 0x861e6838107a2 0xa445a6863d1ac9)) (q (w 0x18ac305854b1722 0xf1c0104023900a 0x16401188150c3e 0x17b422682c705aa) (w 0x1d1c21f8c4908fa 0x1c0c360895f131e 0x159c38587010e0a 0x3522010c46f0c26))) (q (q (w 0x20543cd860b1d1e 0x201401085170a32 0x42c30980011022 0x1ffa010c5570ab2) (w 0x1d1c02c853b04ea 0x190c38182c705aa 0x205428b85670dea 0x34a011c46f0c26)) (q (w 0x25c1ca82c7011e 0x80c28c8d030dea 0x2e441ff85470f36 0x84011860b0c12) (w 0x4e41e2881108de 0x42c3098001100a 0x340a010c5570ab2 0x151c02c879b0152)))))) (q (q (q (q (w 0x18245c883ff18fe 0xf5a016c8050c16 0x1c0c1638747164a 0x205428b85670dea) (w 0xb6408846f005a 0x184c000802100d2 0x62ab85590216 0x279427284e708b1)) (q (w 0x1c2c3978c2d0ace 0x11bc05482d5028a 0x11611d81a48043 0x11e16a814516b9) (w 0x114047c0590152 0x202404987cd108e 0x155c08586130002 0x1fca057c46f0ab2))) (q (q (w 0x156400080af0c16 0x2be2ac800110e6 0x2a44398923008d 0x202404987cd00b2) (w 0x155c08586130002 0x202442380450ab2 0x15642ab810b0c26 0xdcc14240458002)) (q (w 0x155c2ac810b0476 0xe2415b8872808f 0x362a058cd17103e 0x8c4058810f1c92) (w 0x2a42ab809318ee 0x1fcc2ac804700b2 0x20240578877008a 0x156408586130002)))) (q (q (q (w 0x2c36640018aae 0x245a022c0150022 0x221a057c517120a 0x11c02c80af0c16) (w 0x87c11183f30b12 0x21bc1fa83f1044a 0x184c000880d0126 0x2be2ab85590216)) (q (w 0xffc68185470f55 0x2a4441860908de 0x21bc426804700b2 0x184c40680af008a) (w 0x155c2ac810b0002 0x145c7168916808b 0xfd44378045110e 0x88c10f822507e2))) (q (w 0x1564000858907e6 0x28bc0a2870a8003 0x24c28b878f05aa 0x1e2c2ac87870aae) (w 0x2a4000822b0eea 0x22c04700b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1004420920913428505),(1,282282671080314557490545295374),(2,27202970916779489044348943),(4,123710024900743),(5,12081004679),(8,12081004683),(10,12081004691),(12,657604719695413264),(14,138553432170620),(15,20771215915287549316696197796276207633),(16,168798831488408975128322126631985706434585),(17,343041848763705087297341893791674221994016),(18,118210050277488),(19,102816619585687),(20,43525941674080269544693776),(21,15238852603523117629472),(22,7121262920916489650208),(23,127242025229758921382625287),(24,15101321425),(26,1135012671697158205),(28,968376186211197042),(29,842273745229897842),(30,9298127369542132793377),(31,623992510003897268198353141774),(32,106115556941878),(33,129207717544050),(34,8228216231408048021536),(35,122609976402095),(36,123160269013145),(37,123709487775768),(38,396187664055295053276566831153),(43,9298176950375424958578),(44,1425454),(45,1013428126544494616),(46,100615582802034),(47,999919527356768395),(48,7084112724291507142688),(49,1581239),(50,105563317993505),(52,123160269160512),(53,157236269940747),(55,18777373921610175839476466020272775182),(58,8117481711128026448011),(60,1013432524591038578),(61,869293696008462390),(62,1071985919098724522),(63,153824247165835512841722036024666675740697),(66,15033565265),(67,76170554757379656795971718),(68,1558304301049856059),(71,52592442567800975022899232),(72,1841990940970115082),(74,37222603128312774212600210940209741960),(76,14362820694),(77,8228234247457905778832),(78,963856642323038294),(89,156546506101200544669018357662805964046342),(91,710602367484690443780088840211),(92,1711436583984914461),(94,121510666362994),(95,556769080831991280749670487092035387047950),(96,10552546495649674371094),(97,14362001441),(98,10552519497145680920590),(99,8228216233610964238511),(103,106113409409163),(106,1058442131310518414),(109,86448526675474819022266387),(111,71939757254718454420955282),(112,12214755440),(113,71946777714161043026866710741162213408),(114,1558304301452582941),(116,100953939833782335284314166),(117,8302025743299048390801),(118,11585118278275161350194),(119,1058464122818453568),(122,999901933895573618),(123,14698045552),(125,1013428126678753425),(126,64987511238522682488291475),(130,64987621918987124745617555),(133,123160269373554),(134,3578961116714380795926),(141,71032472414033342697488407),(143,1004423125709037710),(145,1008911879848075288),(151,12281446446),(152,995415378645115026),(155,436896997979840537),(162,1072086299564922611997169942542),(164,8338896710697806643314),(165,67103500542408130997485714),(166,123155772473377),(168,67103463608325457410523150),(169,918840987148820629),(172,56826413324833400894414988),(174,12214255649),(176,552187453072794944083541557280),(177,106114617385105),(180,122058676502561),(181,129203019341938),(182,129758144053362),(188,8670834501990755909771),(196,544759510679549847462585991314),(197,1139534413333717165),(198,1071985919098699956),(199,123709756563642),(200,2398328957551801221134),(201,1135009922716500082),(203,14362787926),(204,1008901980485591089),(205,264949393471234821048244518918),(206,138552827887740),(207,39216688545572550453213186462837874828),(208,8302034738952155635826),(209,62870636581025026764054663),(212,15237492522483032907790),(213,1288059733152104473),(214,130854166069263),(219,8670811988390865797146),(223,105563586183201),(230,138550679928947),(231,579413972138039178630531383322),(233,117660026200179),(235,5571209477224633991182),(237,86445058975836382423367727),(240,58035302232938334562680846),(241,5111746640743222241679921342185504),(243,8191345281056015335538),(244,8633941019883402027051),(248,247603725516224686323537100806),(256,8670915572832033456242),(258,981886983751221391),(259,70730388533078430749868174),(262,106694861741912482552184864),(264,1071980970490888364),(265,107213860454534),(266,873796743799586950),(267,124804368777350),(275,14905419600110310195234),(276,873793445264703622),(277,122609976402073),(279,986406530055766210),(282,4612167953617443332110),(283,1324087979945549830),(286,68010157995617108249559185),(288,123623217003052254913314841),(289,623992510003897268199158448142),(290,391844507085578258),(292,16980386015),(293,1013430325701976209),(300,1135012667535925281),(301,563008783803703313),(306,95665095450673),(310,623989487837079861888829456534),(312,2213875024315052933142),(313,37782510941179011878092814),(315,981890282084319265),(316,1139532766213857466),(318,12214525985),(320,60486364449180741304786930597185806368),(322,102266863665267),(323,999917328870350995),(325,102261091606586),(329,12952723489),(334,842273747243212914),(336,5111721883151362353668155370635280),(337,120410953375858),(339,105565331021888),(340,107215269855265),(341,11142342363015744405542),(345,123158390112289),(346,100617462112370),(348,102816216883354),(349,67103463608334254644396046),(350,15772344434),(354,986406528108871734),(366,10588994084000791724064),(370,837770148085882995),(375,1071985919098699890),(377,14362787955),(385,16979951728),(386,1482866),(388,15772442738),(391,102816619585650),(392,100617327632498),(393,8634058073894114041949),(394,14228668493),(395,309514329630138468605683499040),(396,1058463571317407858),(397,37783101309056310470508573),(398,12323433926726932758602),(399,34458333872108710631170080),(400,38884340917409142943120490685717241888),(401,1824012830304206920),(402,130576975463104840372322318),(405,8302034748847827452049),(411,981887535184969884),(415,37782289463144991911313434),(417,7158178972145177116786),(418,559614792110191595643278082162),(421,1071953480082743435),(425,552187151136627574240506331250),(428,1135035763588563019),(431,123155772538913),(432,14462504088657352523800),(434,1360192650246217770),(435,4612194984015327617050),(436,100954604150800158439735310),(441,12550856870),(443,247614305093047990154204168202),(453,12282396844),(455,1711436585058656301),(458,100065222246415),(460,2028481147634191950828891317288966),(464,14362878067),(471,14832771216),(475,67707963330606158870315041),(480,1771099123350495248398),(481,15705333875),(484,309519165923766780675810918429),(485,34156139261156903793131568),(495,1013396238090027155),(496,12550856839),(498,12282355735),(499,8302034750497094893682),(509,124808731189362),(513,1657393389933256801),(514,8265105198911530410065),(515,1468220762355195910),(516,1747451636638908488),(518,1837523629186318408),(520,435807790716356108556700885127),(527,123323420671525002857349152),(528,4169401058205087686688),(532,1058466322579996786),(533,12282380334),(534,1769969634775760968),(535,1751918947952836614),(536,1769933346462318598),(538,1824007879146037254),(540,1842004685469474822),(541,9298122867041077305433),(542,4612122915974116999197),(544,128654941454442),(545,15053106169082507141192),(548,1013431974969450641),(549,64475265903537215234865257122017591328),(553,247605841542286926641138581510),(554,1751932692922064902),(555,579423646274669193570778562574),(566,15052993577442018426905),(570,4169401050506291494926),(571,1657386792527863881),(575,30226429398166602210934808),(576,67703387966046151276576800),(578,1013431426623225970),(579,15052993577442018517068),(580,47688082829932397421023843468236267546),(582,37782289463144991978422286),(584,118211795902578),(585,130869909614858166656565265),(586,120410819158130),(587,15235440754),(589,118211661160562),(591,14315123814493904920648),(592,117660026454131),(593,981901281160478835),(597,1562799104315334681),(599,119860928594035),(601,123707273224246),(602,14161436786),(608,111228259602857261540048943),(609,107212853870625),(611,240186967199498103152342990870),(612,8633895967399822975030),(613,1745010),(615,7084198268492151259162),(620,3394610782210772647950),(628,111225787599529898595065903),(633,15101091926),(637,12953493664),(638,121510196109427),(653,86446092011554644540383264),(656,10588994084000791658528),(658,96721223730091791860858912),(660,123709890977986),(664,139103053766850),(665,121510733471901),(667,1017933926738837618),(671,1017928977057505394),(674,139103053562013),(679,12282355763),(688,1711436584387829820),(693,999919528094941298),(695,842273746773524594),(699,122060220342407),(703,999917329071677587),(705,1013430327111688306),(706,8191336271657536372851),(707,14362820723),(720,68008940267284170283630647),(722,1139532212229529633),(723,37782510941179011878092822),(726,1008923974476628057),(729,117660630016064),(731,9298230999068712607914),(734,76472749431397802342301729),(737,9335124487216131956941),(738,1013431976714576029),(740,1139534413803561105),(745,68010010327060885093359730),(748,119859250954267),(749,100955858475349018096697361),(750,123158188458017),(764,129758144315506),(765,120410953269362),(768,8338914727845095194738),(769,2072690),(770,1135036312405491826),(774,8080493645739030790198),(775,14832607347),(779,213862662717494),(787,7464550726654040001231821747347503),(792,1022419930287661190),(794,14315123789751604543522),(797,15089887040847405711394),(798,122607359049743),(799,107215269888033),(800,3948013103322547568654),(802,3547451),(804,14499591230488700059682),(805,846779545893945483),(806,999917325179338899),(807,14647165183078376472610),(814,1771099123350495215630),(815,118477903405421912725274630),(817,3547417),(818,1734183115005916004366),(826,3547423),(829,215511930159158),(830,224308023181366),(833,3186983),(834,8338910223695779127410),(835,3350823),(837,4611951758295341178902),(840,120410952753266),(842,3481903),(844,102816619225202),(845,71334740861516985543000203),(847,2072663),(848,8781523983528879317165),(850,508942496047513617),(851,5111711971772808855189187672096916),(852,12802603372845937917984),(853,105563586494497),(854,1139539913106489517),(856,37783101309053563839152154),(858,129207314694258),(861,100955858475349018096697358),(864,3547457),(866,14362788021),(867,3219787),(872,981886985562406939),(875,80273610948720),(877,1589839395522699361),(878,1139534415682338973),(880,3481935),(881,999917329071923347),(884,123709823328401),(885,623989487689348263511924850710),(886,96718677764131256539545629),(887,117657945956491),(889,1504264402646474766),(890,508960090381221920),(891,70730204191742330370392151),(893,5111746641951926421105099669889056),(895,7084252366119948566561),(899,3023201),(900,8191340772507713495179),(904,1360149213027319825),(905,1013431974969475229),(906,3416427),(911,15975745138133280612366),(912,3210003717241516040217),(916,226506979278896),(922,999917328870596743),(923,2842959),(924,981902378591944818),(925,4612172440176452583450),(926,12081062060),(927,1558304301049856026),(929,846779546565165170),(931,3416445),(932,8633923006042299809964),(933,102266796138554),(936,1004423125709242521),(937,102816619479154),(939,8633918497494601515146),(951,579418808948415062281202778248),(955,98967590469656),(956,123155503128600),(960,106113073422369),(968,8781492448434943303819),(971,8634076146022420430995),(984,117657945661464),(986,1017933924591100018),(987,157232310468625),(989,819735405792378934),(993,864771402066083904),(994,34156139261156903793066016),(996,3948017612969488916494),(997,117659825176662),(1001,1008886590141939808),(1002,8338910223695174844530),(1005,360328654267564046),(1006,102816619511955),(1009,138550546104444),(1012,8302034738952088518689),(1014,122603197702177),(1015,34155733468824325874638880),(1017,119858848432218),(1019,16980213954),(1020,999919527356768410),(1021,623987673119747942697870295062),(1022,1013416031581216913),(1027,968379483471134753),(1038,118209782186017),(1044,124258102993071),(1067,8302003195060381950066),(1068,120960708640849),(1073,119859250946183),(1082,14429839474),(1087,106114483224721),(1093,106114483101729),(1095,106114617442449),(1097,1360182748199043086),(1099,86745039536134485736423450),(1100,262473513392659557448776220682),(1101,8338892193903838355629),(1102,105562780344367),(1103,1504264404458881094),(1105,3383583),(1106,2629919),(1108,1288079525166833686),(1110,1288079525166710806),(1112,1008908577555570715),(1113,3383599),(1114,1585320401054597185),(1115,64683287418149527574257753),(1116,4169401058203879604246),(1117,157785287868463),(1119,990912328974811250),(1121,120410952876146),(1124,309519165923712734181814820878),(1125,96723363376737568019644448),(1127,41875428426485210457255985605949906976),(1128,864793393506418749),(1131,1288079525166710798),(1132,10551974509357860085774),(1133,11142315338119512449038),(1134,98967590502428),(1135,129206173646962),(1136,123158255755360),(1137,11806479192865622130736),(1138,1950106470561611801),(1139,65892213201735360400810000),(1140,106115556941971),(1141,13691797618),(1142,8154325639884241059904),(1144,2398346971950310670350),(1146,963850593868234838),(1148,3514721),(1151,3514703),(1152,1013431976647196829),(1153,129206173671538),(1155,3383643),(1158,3416379),(1160,109412398870107955571154991),(1161,1134987379708313724),(1162,9298028310144358809756),(1163,33853022344527157685223464),(1164,139103322218690),(1166,1711436585461702716),(1169,119853277724753),(1170,117660630564928),(1171,3547439),(1173,7121262963801603883041),(1177,3514655),(1182,106115422896301),(1184,123705259122711),(1185,124258908258418),(1187,100065759387672),(1188,120410953146515),(1190,122060220686486),(1191,9298023808194401697969),(1192,8634076146574324047986),(1193,123157516910679),(1194,810745249907089441),(1197,76473192036149335736828076),(1199,3383631),(1201,3579064711052024610830),(1202,3416411),(1203,12282355761),(1207,4612122917624860860448),(1208,14362787895),(1209,436896997979717646),(1212,58035080966602086868066337),(1213,15973507238),(1214,2398328957551801188366),(1215,122607828353039),(1216,8634076146574324023435),(1217,508942495712141344),(1218,1008926173768187931),(1222,107214867447922),(1223,3481969),(1224,14899765334),(1225,842273747041992818),(1226,6936818044912748806259),(1227,3383659),(1228,94905289007684416478355482),(1230,10552519497145680920598),(1231,1013424278388080797),(1232,3357676757270472687630),(1237,11142315338119445266446),(1238,19647258394225192691040270),(1239,71939720181062681064751242),(1240,959354692097482902),(1241,19647258443765338347929626),(1243,102816619552882),(1244,1071960626908471438),(1245,86446461225628507155324960),(1246,56524034345510701504708722),(1247,102816619348082),(1249,95667175825457),(1250,109412398870107956040917039),(1251,68010268189626808173543438),(1252,6936818045460558168178),(1253,13577366650333239574576),(1256,105565264421008),(1259,15101296800),(1260,123709957972128),(1261,5111746643761994538408454409093168),(1263,12953428128),(1264,1360122824748253201),(1265,810745251450986635),(1267,309519165923789312968807014432),(1268,1558361476728315963),(1269,1013416029835419671),(1270,96768768483463),(1271,123158188490785),(1272,100953939833756496760979510),(1273,999919527894032538),(1275,157231907782663),(1277,2213875024315052933134),(1278,4746534484934804898650395385389070),(1280,6161721471360569827342),(1283,8634076146574324023500),(1285,123709958037661),(1286,37783101309053563839332412),(1288,10588867995307262345241),(1289,106115489833113),(1290,12081004656),(1291,4169401060403439853593),(1293,7121217915710098645025),(1296,539798078894022058797917536278),(1297,1288061931168702486),(1298,85772108693537),(1299,1013432524725289117),(1300,12765709902292852490266),(1301,37782510941168016761815054),(1302,15238010522204234842129),(1303,1585329197751697440),(1305,3579064711049474424854),(1307,12282175623),(1308,106115422724249),(1309,120410953367750),(1310,1013409982253522998),(1311,1013412182954844214),(1313,309514329630138468605683433504),(1315,4169324484366434689056),(1316,100063880560694),(1317,12282151047),(1318,123709823656093),(1320,123616834470152191827386402),(1321,1562802403186180128),(1323,1013431426622922866),(1324,1008913531800797217),(1325,14362239009),(1326,1925342),(1327,563012083076792400),(1328,14361747489),(1329,539769061058762446553242501160),(1330,11585037213481465954351),(1331,8264798949741574537249),(1333,202868284817468),(1334,869297544232173725),(1335,1013431976647172241),(1337,1071986469458690123),(1338,360326455244308497),(1339,123709823836368),(1340,8265006116423945207841),(1344,37783101187441528345591840),(1345,554663030919640546513952964630),(1346,562999986703786013),(1347,1558314197728321565),(1349,1914091971287580689),(1350,105563586428961),(1351,1657386792527601681),(1352,360328654267564049),(1353,508947441970790417),(1354,66496713050082214595928203),(1355,11806699912678475268128),(1356,76170960693838416429187131),(1357,15791237168294584082458),(1358,67707963380147953391984673),(1359,1139540462862344379),(1360,1058470171944280203),(1362,1657393389933256784),(1366,999920078253801499),(1367,122060220317779),(1368,3394610782210772647958),(1372,2398346976348357214230),(1374,67103315867770472612642954),(1375,122060219670551),(1376,986404329085616214),(1377,55311713847557664968933408),(1378,8296297847301297351307029624668192),(1379,15772426459),(1380,851282596369686674),(1383,229256563884092),(1384,102816619528327),(1385,102816619602055),(1386,12081045675),(1391,2072631),(1392,1139540461117472925),(1394,3394610782212584554510),(1395,508966138031046688),(1397,122060219768903),(1402,1558361475721682970),(1403,1071980970558021767),(1406,999917328065290393),(1410,106115556941963),(1411,100957481266341228285886534),(1415,15101288623),(1419,122060220317831),(1421,3579082725447983906838),(1422,986391134678147211),(1425,130873378134205066046308384),(1430,999920078253408331),(1432,981868287690989591),(1434,121510733299869),(1436,856711332602670283501880361034),(1439,11584825526706659303450),(1441,37783101309056312685494304),(1442,842273747780214938),(1444,122060220588167),(1445,1139539913106366621),(1447,11806479192865622130720),(1448,13356163222),(1449,122060220588185),(1452,11806479192865622065184),(1455,9298028296396704841743),(1456,4612172460519632535584),(1458,5111627780967074580824920493916174),(1460,202317723607088),(1461,119857237680263),(1466,1558304301117038618),(1468,981884781506158646),(1471,11806479192865420779552),(1472,1711436584052072501),(1473,117269494144196338226946082),(1475,123709890773149),(1476,1013431975909277853),(1477,11806208973589042167833),(1480,100067639132214),(1481,819734303528902688),(1497,12282290222),(1498,1360178899908419598),(1506,12282355862),(1510,837748699420827695),(1516,453120210480749292626196684832),(1518,11585118260682304167978),(1519,1288061931168702478),(1521,202317723205649),(1525,123158188392481),(1526,102265051283483),(1527,123159664394295),(1528,12987070831177165439005),(1529,119861130215514),(1530,1504264404458881038),(1532,129758144315435),(1533,66496823744058005826723980),(1534,123156845822007),(1536,102266662387770),(1537,1657430228203601974),(1539,7932820613957418115208),(1540,1013431976647475360),(1541,71938244450550581296488621),(1543,37783101309053013345042446),(1544,37783101309053011197304846),(1545,105565197271104),(1546,824256600088977543),(1547,102816283992218),(1554,1139539362880913579),(1556,106114483200145),(1558,1585329197751664672),(1561,1504261105521393734),(1562,1504261105521393678),(1565,91282533294879697443012622),(1566,1008911882129981473),(1570,8191322758107861549202),(1571,1013426478418247825),(1574,8228121655819296432294),(1575,8191345281055142944907),(1576,128657223237738),(1581,13355929156955920621615),(1593,14295900304),(1597,100617059385486),(1601,15772401839),(1604,1818799),(1606,100062068351030),(1607,226506979418160),(1613,815239504021627016),(1614,157233317150742),(1621,8781442908838572515472),(1624,1135026965348057115),(1626,37783101309056312685330464),(1629,12986944724889504055321),(1630,626456298684318982015147991185),(1635,1053967119656853683),(1637,12282380463),(1639,76171108344353298612043910),(1641,37783101309038718284464145),(1642,1071980970490773638),(1643,123159664549984),(1650,118209782366361),(1655,15235186860),(1656,102816619585708),(1657,12081004711),(1665,436899197002948622),(1668,8191345281055143190685),(1670,842273747042017434),(1671,129758144315562),(1675,102816619528342),(1681,8781474434036232544391),(1686,15200680128819680116784),(1688,589325654546643882297691291803),(1690,1139513522344116363),(1692,15238298682211642376206),(1694,12081004715),(1696,5571186958676338622478),(1697,119857236893723),(1699,1008926170479853643),(1700,100067639132275),(1704,8633913996085943459883),(1706,119858982183002),(1707,123157517066336),(1708,119859250593819),(1709,123157383315552),(1713,117659959230487),(1714,100953939833753197487767566),(1716,27505239328232134907527182),(1722,4169401060402902859798),(1724,183623408468015),(1726,11806425149670160719904),(1727,1441187618913443865),(1729,106665178751157),(1732,1008859097451601967),(1733,216198623187435542),(1736,869298093920854161),(1737,12323478936883206602766),(1748,1914098568693375073),(1751,837770148085809267),(1753,176480005750844),(1754,106115422855322),(1760,157240296472602),(1761,202317723312173),(1765,55012581810496695578968118),(1773,1053921483749416976),(1782,12953452577),(1784,211692274780995606),(1785,15101255875),(1787,1855545175393927200),(1795,8043618171438351753274),(1802,12987070839973862924320),(1803,2398324453953180532750),(1806,1445751144004935712),(1807,76472786324873854798168242),(1809,1288079525166833696),(1818,1135035763991093344),(1823,8781492448434943303822),(1825,12282150958),(1827,166029410197518),(1835,102816418078859),(1836,124259243778183),(1837,1288077325338148889),(1839,1053944574902657067),(1845,183623811121199),(1850,66196547657538609962229900),(1854,2398346971401226027025),(1860,105559626489920),(1863,139101241450653),(1864,12765709907790813421594),(1869,1957934),(1873,1818670),(1874,7158178974346951868550),(1876,873798942822842502),(1877,8080547703228344787078),(1879,12282364079),(1880,12282363950),(1883,104581381609640745281749050),(1893,166029410254886),(1896,463043377573595008880301309966),(1902,7084207325725359611937),(1903,3948017612972710477883),(1906,9298023790046486437952),(1912,14899929283),(1913,8191345281055344517259),(1918,6369256027706776000641441565368346),(1922,14228750448),(1927,86446830160515478904496160),(1929,1425423),(1931,1558296054712647739),(1932,3394610782212584636438),(1933,123155504037921),(1936,1053947873035296801),(1937,1053965470992777249),(1941,157232310435857),(1949,123709488234656),(1953,1008926176184057889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc3058e8f0eed 0x15643c3846f1a06 0x1e3c05480010f06 0x11c02c80450f26) (w 0x1182022c0010456 0x205a049cd931246 0x1dea057c83302ee 0x10c432f40b18c26)) (q (w 0x39e5a5880e8177 0x1e6c3058e8f1721 0x201428b8519102a 0x156408586131012) (w 0x35440740ff8aae 0x340c0728097072a 0x394747879a81cb 0x2014024860b1722))) (q (q (w 0x1c0c4b286131012 0x405880ff0ace 0x1142ac85570216 0x204401188008003) (w 0x184c4048001005a 0x155c2ac810b008a 0x42c3098045191a 0x202a000c5570ab2)) (q (w 0x15640858613008e 0xa12011c0010aae 0x184c40582af0462 0x26ec33886950152) (w 0x42c410802300b2 0x36242ab80010ab2 0x18c41a802300b2 0x408586131016)))) (q (q (q (w 0x662011c5570ab2 0x18c41a8023018e 0x3432016c0010aae 0x2bda022cd5b04be) (w 0x395c13387d30786 0x3b441868d5b1a1a 0x18c41a810b0c56 0x42ab8985168a)) (q (w 0x2c6011815f0ab2 0x2d14058804500b1 0x8c2ac815f130a 0x11601685570002) (w 0xdcc75782311125 0x1140e186710d2a 0x18ac0d68023005a 0x155c2ac810b1aae))) (q (q (w 0x2ed41b9402d8002 0x2c40e186710d2a 0x16405486131016 0x155c2ac80010216) (w 0x11c01682c70046 0x156408580011aae 0x184c0ae40018aae 0x1774016c0630047)) (q (w 0x184c115880a808b 0x15640858001008a 0xb9c5f540458aae 0x1044005404785d2) (w 0x27bc5f58edd12f2 0x286a058c0490392 0x7241ed82eb008e 0x31c0ee8068818f))))) (q (q (q (q (w 0x402285570092 0x1564085860f018f 0x41c69e40e58aae 0x7241a582c10362) (w 0x27bc5f580810156 0x3fc197897881ff 0x18ac5f580ab1372 0x155c02480450002)) (q (w 0x532072c0e5018e 0x7240728b05111e 0x31c2ab80490002 0x18c309892a81cb) (w 0xcbc06340ff8092 0x49c0818156818f 0x3940e480c70162 0x42c02280ff13de))) (q (q (w 0x2c600085570ab2 0x42ab87810bb9 0x1e22000c0b1008a 0x184c30040458096) (w 0x31e3098a568163 0x3400b81331299 0x396031800101f6 0x2ff207fc6130609)) (q (w 0x5746f682ed01ca 0x15d2072c78100c6 0x184c24241018002 0x18c0ae87a30202) (w 0x3941af81c90396 0x572072c781008a 0x3c6c5128063018e 0x39478d857501ca)))) (q (q (q (w 0x1c4a063c1c90002 0x477880e58002 0xb400083e68203 0x4060e481010986) (w 0x31c080861310ad 0x406031815d0392 0x4461d883b50fc5 0x18c0ae8cef0161)) (q (w 0x241c3a285608163 0x31a08ccc011e2e 0x120c4a1413d9426 0x1fcc28b802d0232) (w 0x4446778d5b0162 0xee41d888e91592 0xbb409e83810746 0xb608080631bda))) (q (q (w 0x2c646e81d11ab5 0xcbc01681011116 0x572016c1c907b2 0x299a07fc06301fe) (w 0x4460068013002e 0x31c09380cf14cd 0x466080802d029a 0x4ac0aa803709ad)) (q (w 0x144603413d8002 0x6e4033813d14ce 0x53406381c90366 0x55a033c101005a) (w 0x19c1da800b0232 0x3fc080802d029a 0x532033c1c9018e 0x4040168111166a)))))) (q (q (q (q (q (w 0x7240ab406780ce 0x46608c80c70223 0xa640d78a3910c5 0x3fc00583b500ce) (w 0x404016814d0392 0xed41ea80c70232 0x5340e481190016 0x19e07f8101005a)) (q (w 0x466005801114cd 0x56c26b803700a1 0x33c55e40518002 0x724000811900a2) (w 0x31c033810301fe 0xb6080802d029a 0x135a028c4250ff1 0xde00080370066))) (q (q (w 0x1fa2033c001162d 0x3401680c78002 0x33c095815a819f 0x177201bc0370392) (w 0xdc01680010aee 0x12640be8506806f 0x313c53c40cf8002 0x27bc01b8001019e)) (q (w 0x296459a40cf805a 0x3fe067802d13de 0x33c07f80171669 0xf2067c02d13de) (w 0x49c24c817d0b7a 0x27bc2ee8001001e 0x964440400f805a 0x2a742128152807b)))) (q (q (q (w 0x3c01e8a790a72 0xb44f785dd006e 0xffa007c0cf07d6 0x72404084251cea) (w 0xb45f589ef0bba 0xca435340ff87d6 0x126407e8b350366 0x72407f8a790206)) (q (w 0xb44f785dd006e 0x29e207ec61907d6 0x3c07e818102fa 0xdc01689ef019e) (w 0x14bc0e48574801f 0x92a067c00f0002 0xb43558a8d0026 0xdc01680cf0dfe))) (q (q (w 0xa1c35540cf801e 0x240424c802d0002 0x724000800f019e 0x6fc40e8022801f) (w 0x3ea067c02d0047 0x33c07dc0011de2 0x3f609383de819f 0x6600c81d90f85)) (q (w 0x6400981c90e25 0x194546803701fa 0x33e01680cf0002 0x30cc36f89650111) (w 0x11445fd84a281ff 0x29e2080c3fd089a 0x9b43718109152a 0x724000810107fe))))) (q (q (q (q (w 0x4b45f589ef006e 0x11f208cc02d0bba 0x3e4251812b87fa 0x3fc79182bd0232) (w 0x3d0c61e84650c32 0x33c1f48401001e 0x32f208cc483005a 0x12bc15e413d81f2)) (q (w 0xef41dd8010827f 0x1b7c4b28b390287 0x4fc7918c330836 0xf409e8a790102) (w 0x11940e484830232 0x3c7a18beb13de 0x177401b83e90802 0x4b4269802d019e))) (q (q (w 0xb406785dd0002 0x133430982008233 0x177408c815d024e 0x128a09ec0cf005a) (w 0x11f41fe810101f2 0x409e84d3057a 0x3c4f785dd0392 0x114a080c0cf005a)) (q (w 0x9444fb83cb05be 0x21e471a887d066a 0xe24514836b06da 0x29e402a81770836) (w 0x2594269810f024e 0x1b7c24186750c8a 0x3c8c61980ff0dca 0x1194000803d0202)))) (q (q (q (w 0x3c7a18c3d0bba 0xdc200802d019e 0x57456f811902ba 0x124426841018232) (w 0x457e41198002 0x4663098118827b 0x32e4f180cb1935 0x13e420d816d1e45)) (q (w 0x6c4227815f00e6 0x32c066814f08fa 0x2042ee81c90156 0x3b209fcbeb13de) (w 0x243435b88e3066a 0x22a433688a305aa 0x94416f8634828f 0xbec79189db085e))) (q (q (w 0x1cc46f833505ee 0x1d44fb80ed06da 0x53c33a86450362 0x32c09f80cd0dfa) (w 0x21f40a380590156 0x7740bb87d110f2 0x4c456f803d0712 0x3d0c23281c90b0a)) (q (w 0x177409e815d001e 0x2fac4f7808100aa 0x43c61e803714f2 0x33c268848309ae) (w 0x4640808001005a 0x1774080813d02ba 0x135a039c02d019e 0x40808073024e))))))) (q (q (q (q (q (q (w 0x1ce01680cf0bba 0xffc226864d0361 0x7240008c070192 0x27bc2ee8103024e) (w 0xb406782b317d6 0x134c09682a68193 0xb400780010946 0x145c301803c8203)) (q (w 0x4042fc8f231dbe 0x10041ff8445089e 0x3d0c61e85dd08ca 0xacc039800f106a) (w 0x40601680cf0192 0xe042fc8a0d1e45 0xffc03a8189089e 0x25c06580cd029e))) (q (q (w 0x19d445481c700b2 0xf428b8f170dfa 0x3d0c61e81c915be 0xacc41d80af106a) (w 0x32453c808100e6 0x5745f589ef006e 0xb406785dd027a 0x135c087800f017a)) (q (w 0x40400084d10906 0x3c00081010b0a 0x31a039c0cf0256 0x118a03ac5dd0552) (w 0x442063c6f31bb6 0x49c4038103024e 0x72479d40c9805a 0x2d4409e40cb80e6)))) (q (q (q (w 0x184c0ae80cf825a 0x42080c00f017a 0x8140698297065e 0x1cc0e481b10312) (w 0x32453c8081001e 0x32c5f589ef006e 0x34a088c101005a 0x444a7829f0d36)) (q (w 0x1cc0e483ff0286 0x20400084b71322 0x2fac01b80c914f2 0x44408481070202) (w 0x46601680cb13de 0x441ff829b033d 0x4641db820501a6 0x40408881070212))) (q (q (w 0x27bc5f58a790102 0x425b89910196 0x3c01b802d0392 0x1772007c0c900e6) (w 0x724039800f1e76 0xe9c0d7400f805a 0x5fc3254073820e 0x22c1d5815914f2)) (q (w 0x177400780370392 0x3260168beb13de 0x27bc0bf80730021 0x724007802d0bba) (w 0x1cc00a40118192 0x7240088a7902f6 0x27bc2ee800f006e 0x412008c0c9005a))))) (q (q (q (q (w 0x49c1ff8015060e 0x2040468a7902f6 0x2fac15980c90022 0xdc01685dd13de) (w 0x15fc195400f801e 0x425b89910392 0x4422486fe8023 0xb400084b71322)) (q (w 0x62008c00f006e 0xb40088a8d01fa 0xb403a800f006e 0x8c07d800e8023) (w 0x3945464015805a 0x44009800f002a 0x115a007c02d0392 0x18c62840118152))) (q (q (w 0x8e0078f21002b 0x1eb451685271bed 0x277c0fb81ed0ed6 0x1104446888908de) (w 0x314400083050c06 0x18c40780230c26 0xde0548150805b 0x3142039c0a70871)) (q (w 0x18c407861310ea 0x2224237803680eb 0x5400086130546 0x164031880f0046) (w 0xc4c50b401580ea 0x203c00a807500b2 0x2224016878d00c6 0x56031880f0c26)))) (q (q (q (w 0x65c04c88431b05 0x1a7c3c240238002 0xb63c480010876 0x1ec201bc0010ab5) (w 0x18c03040758002 0x251c000878512de 0xb43c487870f0a 0x18c4a340818002)) (q (w 0x1e1404081230193 0x2c8c2d640818002 0x32e1c485670e16 0x228c0e280730381) (w 0x110c2d685250d6e 0x1e2c25e84050196 0x1e2426f87830eea 0xe2400087790f0a))) (q (q (w 0x1df401680630efe 0x1ce0008785128e 0x57c0c188b71635 0x12f42028777182e) (w 0x1de401687890f0a 0xc3c00083050102 0x1e144a3807300ea 0x61c69a402d8002)) (q (w 0x23d40138a4a80e7 0xeb470f830d00e6 0x10ec01b80230f96 0xb427081970132) (w 0x61c11440818002 0x32e0438c17030a 0x20430c80fb87c2 0x210c01187cb006e)))))) (q (q (q (q (q (w 0xb427081970132 0x466b80818002 0x32e34c80ca81fb 0x220431d835d169d) (w 0x10dc5c58603081a 0x228c5588a830d6e 0x45c45681770972 0x137427188790fa2)) (q (w 0xc8a080c82110da 0xd6c11384cb062a 0x9ec080410586ba 0x18c41a83051ab6) (w 0x401680fd10c2 0x20443089530102 0x18443041018002 0x2204031836310da))) (q (q (w 0x407e81010c06 0x20443089530102 0x8ec10341018002 0x25c02c80d5020f) (w 0x228c0e28e5b0182 0x180c00e8b4f0d6e 0x20d46ad827b020a 0x1f4407e8063060a)) (q (w 0x1374271884b10f2 0x21840168101022e 0xb604088210002 0x202a060c00117dd) (w 0xb604080c1005a 0x356c4a9884b0195 0xc1404088610c06 0x408080fd005a)))) (q (q (q (w 0xb403185dc805b 0x204016886104fa 0x146c02c402d8002 0x219435b81b71146) (w 0x26443386b10a4a 0x1e941cd851d1086 0x27400080631062 0x1f2c040cc1702be)) (q (w 0x8c42f886b010e 0x92400080991086 0x184401680090aaa 0x296a011c00105e6) (w 0x1e2011c0230002 0x18c04ec00906a6 0x40cb80991086 0x3c6403040c18aaa))) (q (q (w 0x10c25d84b9007e 0x1554060824912fe 0xb4011851100c6 0x224063888881ab) (w 0xfc4b286e100c2 0x12ec25c866d0ce2 0x9244bf8043038a 0x7cc03185550182)) (q (w 0x1e401880d50af6 0x226011802d00c6 0xb401180c1022e 0x41416e81c4818f) (w 0x21dc40f883312fe 0x31c3e6886f108e 0x18c182873904f6 0x137427182490002))))) (q (q (q (q (w 0x8c2aa80c1022e 0x106c51040c7805a 0x10c30a84b918a2 0x2fcc2aa80c10002) (w 0x3040008117018e 0x31e01680230aaa 0x1e439c8631182d 0x24182830f0d0a)) (q (w 0x3562aa800100c6 0xc1437b87fd0e71 0x67403084b30086 0x30412480010c2a) (w 0x3f606a83630aaa 0x1554080c00117e6 0x8c01680c701aa 0x12f4044877a818f))) (q (q (w 0x1e1c00087850c2a 0x3f401680c70aaa 0xb42aa80c70f0e 0x25fc57240898046) (w 0x18c13b88170972 0x15ec28880010186 0x155409d80310392 0x2240ea8023005a)) (q (w 0x404480c304fa 0x31c06a827c818f 0x22400080c30046 0x2b943be40c7805a) (w 0x12f40ae80d512fe 0x30c01186150972 0x7242bd85110002 0x15543c380310112)))) (q (q (q (w 0x162011c02d018e 0x107a016c70b11ca 0x1adc3808b8b0c76 0x23c445182c9059a) (w 0xe2408b80a91cb6 0x31e45c80588113 0x164163823b1899 0x3561c4831f1586)) (q (w 0x8c402c82d51b15 0x21c43383731996 0x65c2ad82490012 0x3f600088430132) (w 0x219a082c61109d6 0x8c1b9823b018e 0x43088099032e 0x41442f855510c2))) (q (q (w 0x65a063c0010c22 0x156a082c0991a2e 0x3a92084c0010492 0x4240398e1f03a6) (w 0x210c04c8197075a 0x31c0878105045a 0x202039c0010c22 0x65c2ad8009010e)) (q (w 0x217c43588430132 0x41403980fb0002 0x26442180c7021e 0x430885b3032e) (w 0x4060855a80e7 0x26dc6f880588103 0x8c409a87dd049a 0xc3c56883730692)))))))) (q (q (q (q (q (q (q (w 0x32c00081970132 0x26442180810c06 0x26fa040c001032e 0x65c04c8081021e) (w 0xfa040c0730002 0x4d201fc243097e 0xe241228a9b01b2 0x12340bb80ed16b2)) (q (w 0x2434499800100c2 0x71445186b70cda 0xe2429240c1822e 0x304423881f10e6) (w 0x45c0e288a30d6e 0x205c488883a8183 0x3044198839025e 0x7143368715007e))) (q (q (w 0x924004804312fe 0x20408b8073006e 0xfbc04e8036807f 0x1cc000803f0d0a) (w 0x276182838a807f 0x222060c4291205 0x22e441387d91106 0xa3c69140c7822e)) (q (w 0x3abc66580f3026a 0x32e000862b178a 0x8c06580c700b1 0x36c3de80048197) (w 0x19d43318b4f038a 0x32ec519870b0d82 0x202002c43d022e 0x233c02c40cb8196)))) (q (q (q (w 0x32e065801c81b7 0x396c04b810700b1 0x149435b88a3038a 0x2084060838910fa) (w 0x45c03980cb1096 0x27400e85550102 0x1cc301855500d2 0x1a6410b4069807e)) (q (w 0x61428081871286 0x1a4187809d182e 0x18201fc073007e 0x180c0ce406992de) (w 0x2024000880b00d2 0x12cc03c40698c2a 0x3ce03986028197 0x226207dc0730609))) (q (q (w 0x38c0b9835d06b6 0x1c2c36d8a33000a 0x2244088c2d08de 0x1ee401187ff0712) (w 0x9ec275880b101a 0x1a4079801d1722 0x449280cb022e 0x20430a80fb00e6)) (q (w 0xae431e4005807e 0x19d40af825f038a 0x22e43858a3300b2 0x144088c2d08de) (w 0x32c40580fb1722 0x1cc0118615007e 0x10a2002c081022e 0x18ac184818d07d6))))) (q (q (q (q (w 0x1aac1548a26807f 0x1600281c90bba 0x14031800105e5 0x1a840168bf080d3) (w 0x8c31581610f36 0x18c4028001032e 0x2844795402d800a 0x30a4016407388e2)) (q (w 0xc14039875b1722 0x46b181970c2a 0x180c00e800500c6 0x65c4a9803700d2) (w 0xb600280630002 0x12cc3cd84ab150d 0x2fcc30a819d18a2 0x41248043032e))) (q (q (w 0x1554034800500c6 0x5443d402d805a 0x65c13e802c802b 0x16000800500c6) (w 0x1a6085802d80ea 0xb1c02c8c0b0ef9 0x272c27483810712 0x1c14360898f0a4a)) (q (w 0x1e3c2378c2d0e16 0x3043c686030f26 0x1e0c011862b013a 0xb4091877f0f12) (w 0x1e144a3800500d2 0x1e1406480050002 0x1dea011c001000a 0x1e0c30a806101aa)))) (q (q (q (w 0x1e4c3c380010f0a 0x1554021878d0492 0x143bf802d0046 0x1a40e4899e80d3) (w 0xb403c80310f06 0x1e140648023000a 0x1282002c001000a 0x1402480010476)) (q (w 0x21b2011c00105e6 0x3dc36b402d9162 0x43c043834880d3 0x16cc07e80991086) (w 0x9242aa80010c22 0x417980230012 0x3352004c00114b6 0x18ac108400b8016))) (q (q (w 0xe8400440238002 0xad41a340098002 0x180a039c0090476 0x2140f140758012) (w 0x21e00483048103 0x2042011ccef0045 0x1ffc3cd880f0636 0x1d400e86150113)) (q (w 0x8c174803f1d5e 0x404c8049010e 0x240df80050136 0x1cc4a9409d806e) (w 0x27400080990092 0x3abc4a94073800a 0x2740398d5b05d2 0xdc00280490136)))))) (q (q (q (q (q (w 0x1432039c0010132 0x8541fd8eab00e2 0x1d444bd8b350622 0x28dc11d889b023e) (w 0x12400480010c56 0x202038c037000a 0x1d401f87ed0002 0x8c039800900e2)) (q (w 0x2d82040c037010e 0x40c6e5409b8a22 0x26c0da81b11372 0x204430685c108de) (w 0x4315861518a2 0x22c00281eb0092 0x20417489ed006e 0xfc00080990fda))) (q (q (w 0x1d400e80050092 0x8c039800900e2 0x1c44a98037010e 0x404c80870046) (w 0x48408d401d80e6 0x19d438083248047 0x11c479580a11146 0x14fc2808992807f)) (q (w 0x1c60048217137a 0x30540388125137d 0x124004830f163a 0x1d6a038c037000a) (w 0x65c01fc615007e 0x1ce00e800100e2 0x2b46988343182d 0x97c3c88e3f05d2)))) (q (q (q (w 0x1402480090c56 0xc145c84037806e 0x201401bc0370012 0x403881970c2a) (w 0x258a039c01d00e6 0x11c403ac4bd098a 0xdc090875b072a 0x65c0398121100a)) (q (w 0x254c00e800100e2 0x400e8071032e 0x1c413e8196806f 0x7600e80370002) (w 0x18541ca8075007d 0x58c04288e1006f 0x18c0cb80050092 0x65c13e8001003a))) (q (q (w 0x76000801d00c6 0x14f42a083ef07fd 0x924018857b00ae 0x14004807903de) (w 0x12cc48a4031803a 0x26412486150d8a 0x140fd80630002 0x402002c031003a)) (q (w 0x1400e85550012 0xc2002c03100c6 0x400280c30526 0x203c4f484d28003) (w 0xaf404c40058002 0x208474888248013 0x24342a780ec803b 0xc61f288ad0cda))))) (q (q (q (q (w 0x2ae2004c1210011 0x322201fc5d9006a 0x15e02c80498002 0x2da452884870cf9) (w 0x263c35b85250706 0x28cc33888a30a2a 0x5dc19988ad1636 0xc7c721407188de)) (q (w 0x452e40738666 0x2062df816c80f3 0x21e23385230acd 0x18ec045c46d083d) (w 0x18b204dc08706b6 0x5ac100409d8002 0x286000856b092a 0x8ba056c82900b1))) (q (q (w 0x40c0850900a2 0x31ec03b89ae8183 0x12240878a2280ef 0x3260b28527178a) (w 0x157c2438323017d 0x70205fc4bd09b6 0xb540a240cb912e 0x122206ac0590152)) (q (w 0x2fb40a58bdf0a22 0x1f6444180f70f5e 0x4054815108de 0x3ce08e81c481db) (w 0x3de10482ab0fb1 0x5dc22a886f0c69 0x3f66d983cc81f7 0x40af850b015d)))) (q (q (q (w 0x20fc47686288203 0x202439f880e8207 0x250c4c08214820b 0x415d41078002) (w 0x42e4528d7c8213 0x13d2088cacf0cd9 0x145c3368965155e 0x12240e141178002)) (q (w 0x46e51687228233 0x4760008c030eb6 0x16142ca86131b5e 0x47e30586090002) (w 0x26208ec6130239 0x29d208fc611023e 0x47a091c75b0da2 0x391c0a2411f810a))) (q (q (w 0x27446d7412b924e 0x4c611d8bc51956 0x22443ec8883003d 0x46c2f6401f90e6) (w 0x1644e182a1003e 0x47200fc001010a 0x47c042801f0262 0x21f41c486a48237)) (q (w 0x208401687691102 0x46c2f1801e823b 0x47c08e86110132 0x46e30582e4803f) (w 0x4761c08ae111a1 0x17d448b851309b1 0xf341e7836b048e 0x243435b8b8b023a))))))) (q (q (q (q (q (q (w 0x9ec2e8866d1146 0x2a4233846b1c46 0x35644138a150f1e 0x47e02c846f1246) (w 0x268448685f514c9 0x2a4711841b0cda 0x47c23788271112 0x182c067811b00b2)) (q (w 0x3bc44918613191a 0x1c74140411b8002 0xd6c35b85e70c9e 0x644451872f06ba) (w 0x26ec16a83c1028a 0x9ec17280590152 0x182c0678d5b008a 0xb443c87d11042))) (q (q (w 0x21f42348d5710fa 0x184c646411b8236 0x46e08d8586823f 0x209c3be806f0841) (w 0x1612098c0a91046 0x1b8423084010c12 0x12dc0988e230ce2 0x4c600080a9019e)) (q (w 0x840a082550cb9 0x9ec3f78a4705aa 0x21bc3f9878710e6 0x2a4098881f0f9a) (w 0x86067860b0c32 0x174420a8bf91ad1 0x356c00887db05aa 0x2084436802d10fa)))) (q (q (q (w 0xb9402c80210152 0x1b42008c5870c16 0xbf405b40218c26 0x10bc1208a510916) (w 0x145424f840d0732 0x29405380b300fe 0x1be273806f09ca 0x1e6c20d854501cd)) (q (w 0x27c203fcd030fb6 0x11fc3cd840f1696 0x144c28a85190dc2 0x22b458d86710a22) (w 0x1eec13082be8167 0x2ec26b80d90b2a 0x29405380b3021e 0x3524174807f012e))) (q (q (w 0x1bc3bd860b0aee 0x3bc425b86130f72 0x203203fc0010bc6 0x29cc27c40b38c26) (w 0x135c00284830b1a 0x43c2df890709a6 0x28cc57386130e02 0x2cc2f1807f116a)) (q (w 0x1d2c0108d550002 0x46c00880e10022 0x27f43ff4005803e 0x297405486131012) (w 0x355c002805905aa 0x408d801101c2 0x3c4c51540058b0e 0x209c008c3890062))))) (q (q (q (q (w 0x7e491846f1122 0xe240188e1d0a49 0x212c436888110fa 0x259c2f640219042) (w 0x2ce16f83d080ff 0x1c144c7807f01a9 0x209c28b85670e16 0x208c3de881f1056)) (q (w 0x9cc0188f1280ff 0x2ee4398891016f 0x1e4a06ac3e51465 0x1f8406a806f019e) (w 0x5dc25b8031110e 0x388c4518c8e80df 0x1be037805905aa 0x10e404880a70389))) (q (q (w 0x37045e240d982e6 0x33c3c3846d01b2 0x2a0206cc86f0f9a 0x21c06c805905aa) (w 0x1afc45188f9116a 0x21dc1c485250d6e 0x1fc05d806f108e 0x1be010801f0b0e)) (q (w 0x1c04269890715e9 0x169c04c8567021e 0x40bb896f0a2e 0x2ee1a880fa80ff) (w 0x1d2c0e6807f1aa9 0x140378d57023e 0x1be30a8098800b 0x1bd2008c0111121)))) (q (q (q (w 0x1c0c3a38b8114a2 0x145c030867d0ace 0x208c3de882b104e 0x139c24f407f8666) (w 0x28cc58d8793110e 0x5dc087812d0b4e 0x1cc05b888c81b3 0xccc30b80d9057a)) (q (w 0x9945214073896e 0x35478940318062 0x1c404c84bd00ea 0x221c3f0885d00e6) (w 0x1fc00881770062 0x103c5528b068023 0x702018c6c7085a 0x12f4053840908aa))) (q (q (w 0xc433d832509be 0x22d42b380870a3e 0x228c4af898f11f2 0x1adc35e86bf0d82) (w 0x21dc43983890a4a 0x207c42387cd10de 0xccc010801f0022 0x28a2008c0050c06)) (q (w 0x22b422d833b0d52 0x11bc448889711b2 0x3234491828b02ee 0x861aa80b2803f) (w 0x10bc1138dc30895 0xc60b88b81086a 0x2c6a038c0a701e5 0x1c4018801d0012)))))) (q (q (q (q (q (w 0x263c3a3806b0042 0x1c0c3608675120e 0x159c38587010e0a 0x20ac41387ff0a2e) (w 0x203a00ec8230f7a 0x145c3588099057a 0x2054408838912de 0xcec2d3402182ee)) (q (w 0x9bc4894031862e 0x5241ff849b00fa 0x178c42e83090996 0x1fec575845c80d7) (w 0x16401c806b06b2 0x22b433889830dc2 0x3fa01cc0010062 0x134c26b84830802))) (q (q (w 0xe40878009111a 0xc40ce80010062 0x7401080311122 0x1c9a00ec603003e) (w 0x104c23b80a7005e 0xce423f80fb081e 0xe245a78d7f06a2 0x11dc21c840c8043)) (q (w 0x1af4451898f00e2 0x8645a80210d6e 0x19d45a780710175 0x32c010870b0d82) (w 0xb6c19085230a3e 0x21c42e087c505be 0x21cc43787cd057a 0x8625b881f0712)))) (q (q (q (w 0x21c42e0833b01f9 0x21cc40480210012 0x21dc5f9881f0712 0x14301801f003a) (w 0xcfc405401d8022 0x2084436802d1102 0x143018011003a 0x1c2c33a86ba800b)) (q (w 0x46000870112be 0x1ef44118c89011d 0x7614588270002 0x7e04e85930509) (w 0x865f681190f5d 0x2cd451780350419 0x4ac397402f8a22 0xb5454085ed110e))) (q (q (w 0x2cd401040318152 0x8644187d90a22 0x36a01cc46f0061 0xfa400980171052) (w 0x2244064805880d7 0x1ebc07687d91106 0x180c1518533005e 0x178c11d807680e3)) (q (w 0x42404b80a900b2 0x1c445f898100d2 0x415e82a30e6a 0x1c41f7806a80e3) (w 0xa8c39a82bd0c06 0xbc010406b8002 0x40c080508043 0x34c02780b5005f))))) (q (q (q (q (w 0x31c3c781eb01ae 0xc94232846b017e 0xb2404680e30e16 0x26b43b682c7059a) (w 0x397c5b283891cfa 0x2a43ec88831122 0xffc01c843300b2 0x164054802112a2)) (q (w 0x1ad404c83330092 0x7400f806b0c06 0x36a010c001000a 0xfe413c88290c0a) (w 0xfa4009801707d6 0x8400083ef001a 0x76002801d003e 0x142417a815f0e75))) (q (q (w 0x131a00fc0011286 0x6ec21c8377090e 0x8605280a702de 0x19b4528890d167d) (w 0x28cc0e08ab9090e 0x5bc08981f08073 0xd6c1ae838502e6 0x12044d683c10cba)) (q (w 0x1e2403c887b04aa 0x1645a980a905aa 0x21f443c87d11912 0x161c00e88210002) (w 0xe246d98524809f 0x21f430188811c6a 0x13c42588210d6a 0x3bc200ec005003a)))) (q (q (q (w 0x743a5404f8002 0xb845168c8e80a3 0x29741e1406b8002 0x170c3fb40718002) (w 0x2afc44f40738bbe 0x228c4af85a30382 0x464787c51366 0x1924236836080eb)) (q (w 0x2ae451982f914a2 0x1de16f8165021a 0x1eec0558595057d 0x43c26984d70932) (w 0x1e6c0b2807500ee 0x18a41c083bd0522 0x352413d82e90baa 0x14c43fb84330c16))) (q (q (w 0x1d6c40685e31cb2 0x203c3dc881100d6 0x184c13c807100e6 0x6a464740758002) (w 0x1d402c82d50152 0x32340388073101e 0x413c86131022 0x161c002801d00a2)) (q (w 0x2cd423e809480e7 0x49c28489f300a6 0x424269809701e2 0x45508ccf0932) (w 0xe24535840280a7 0x3964029880f0b82 0xc402c85e300e2 0x2044646806b0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x1cc00287ff102a 0x161c309801d009e 0x18042c685fa8063 0x74035c00500a7) (w 0x68c6b140718062 0x57c30684450072 0x20342848505140e 0x125c00082c70f72)) (q (w 0x32d43e285110a46 0xc2462880890b82 0x180c40a83891726 0x323404c87ff1022) (w 0xffc21182ee80e7 0x1d62f1898d0142 0x8401c84bd15cd 0x147c291801f0906))) (q (q (w 0x170465a87c50a22 0x1ee4406807518a2 0x204430188150712 0x25cc05480590ffe) (w 0x18540398c8d0132 0x7400280710132 0x12b42a840058062 0x134c2ba89d901ca)) (q (w 0x12dc4c8810f13d6 0x7d4072401f8002 0x12dc4c8801f133a 0xc7c75140218002) (w 0xe640487ff101e 0x1c600081fd1811 0x172448c88590245 0x120c2008a85102a)))) (q (q (q (w 0x202440284d309ae 0x184404c8a3d0f36 0x1ce00080630ffe 0x48c63984010b09) (w 0x172448c885914ee 0x19b43a380b9102a 0x264039810f133a 0x20243ff879b0c22)) (q (w 0x18c3098a3d100a 0x180c01040738002 0x134424d81328043 0x2d7a03ac00109ae) (w 0x1d543b3876b0052 0x1eb2014c46114ea 0xcf4345836f04aa 0x1640548c3b0486))) (q (q (w 0x100426884831912 0x7c021855d0052 0x176453b84650c06 0x2f42ba81fd0b8a) (w 0x1b8434a866d121a 0x185404c80210ce2 0x259475b800100e6 0x8430185c50cda)) (q (w 0x10c30a8099017a 0x10c01c800100e6 0x7e000806300e6 0x1872010c58311d5) (w 0x8c138824d0102 0x24340b28efd0722 0x2a45ef866d0e8e 0x28fc52487ff0f36))))) (q (q (q (q (w 0x16401080990c2a 0x7c0318b0f031e 0x203a014c6130047 0x1f6c20a85a31a1e) (w 0x14442df8a7708ca 0x9c430f861d049a 0x28f43cd81650722 0x10542e88bf88073)) (q (w 0x2a4c6a487111aa2 0x3224408860b00b2 0x1d6c3db86710d2a 0x1e6c0b2880500e2) (w 0x403187ff147a 0x100442c846080e7 0x43c30f84d70a22 0x1cc40a83910072))) (q (q (w 0x1d1c37086110132 0xe543db866d0ce2 0x1e6c03881650eb6 0xa451e88050ffe) (w 0x4031801f0046 0x12a42078a62803f 0x10641c785690ace 0x118422f8d47186a)) (q (w 0x2994491802c8047 0xcf4119802306de 0x5412a89ab17ba 0x1a54370870106d2) (w 0x19c4451890d0e8e 0x16464e80a90cda 0x2974000801f1912 0x24c4dd40238002)))) (q (q (q (w 0x26ac34b893311fe 0x135c2008ea30152 0xd040008015021e 0x180c00f80230012) (w 0xa2c5a188268013 0x20ac40f8517002a 0x297400f88210c06 0x2603780090002)) (q (w 0x180c4058c8d0dd5 0x58c3bd402380c6 0x96c02c82410eb6 0x203c40a831f022e) (w 0x12dc15e867d0c06 0x1ee43ff86d11012 0x25bc524402980c6 0x202440580290132))) (q (q (w 0x8c08780630ffe 0x184c004c01f0012 0x41439b89f08047 0x22ec71140299012) (w 0x32340148c8300b2 0x134c26b84830802 0xa600080631012 0x3a2016c0631919)) (q (w 0x40318c831b22 0x2a452e8d648073 0x1e6c020803900b2 0x1b840168b1b0a32) (w 0xa408788ad0ce2 0x1b443ff86110132 0x24011880b1012 0x26000801f00c6)))))) (q (q (q (q (q (w 0x10046bc85311659 0x8bc26940238002 0x14c04c40298002 0x184c00480630c2a) (w 0x144455681c28073 0x4437285670cea 0x12402c80a91cd6 0x100424c87bb084a)) (q (w 0x2c5c01484d709a6 0x40168063100a 0x2408785870083 0xe4031801f1016) (w 0x101c00d813280df 0x11fc24c86d30272 0x103c21b8a3b085a 0x12a4735845f0802))) (q (q (w 0x19c42b385690dc2 0x1640548c9d0022 0x2425b80410092 0x7c405802d101a) (w 0x161c037803900c6 0x16405489728037 0xb1404c802d1912 0x2401c880b0036)) (q (w 0x260008063003e 0x209c5e68be30eb9 0x7e0078a608037 0x18c004802d82ba) (w 0x1e8c29785068013 0x57c0bb8165108e 0xe600083eb07da 0x1060008499050d)))) (q (q (q (w 0x135a024c5970bf5 0x4268406f8002 0x1de000857880e7 0x142a03ec0010ae5) (w 0x4269407f8002 0x2260008a0a8103 0x2d22046c00113b1 0x45c4408f8002)) (q (w 0x25600087088127 0x260204bc0011889 0x477940a18002 0x29e0008950814b) (w 0x281a055c0011a11 0x44e340b38002 0x2de0008796816b 0x112205dc0010655))) (q (q (w 0x40a840bf8002 0x32600085da818f 0x29ba065c0011459 0x407a40d38002) (w 0x35e00081a081ab 0x79a02fc00100bd 0x40b440d98002 0x600086dc81b7)) (q (w 0x1d5a070c23900b1 0xa943a440e3854a 0x2de15280b681cb 0x1dba073c17900b1) (w 0xa944ad40e9854a 0x3c61528a9681db 0x84a023c04700b1 0x30a02cc00d0026))))) (q (q (q (q (w 0x33bc00540c3801e 0x3ce5298b748017 0x37cc07ac6151085 0x275c2d281be81f7) (w 0x205a000c1c90002 0x16ea028c00900a2 0x1661f783eb00b2 0x208207ec5bf0bcd)) (q (w 0x3fe0048817000a 0x3da086c98310f9 0x381c35840f78416 0x242d080350bb2) (w 0x207c4158079104a 0x3fc01080bd13ae 0xccc56f8615032e 0x3fe413881b0c26))) (q (q (w 0x28c23985a308bd 0x3fa051c9e1151e 0x2400240ff803e 0x14e1998052822f) (w 0x20cc057851701e5 0xccc4928e8900a6 0x20fc03c88390c26 0x14e004883515be)) (q (w 0xccc029800f1249 0x3ce08b80538012 0x3cc4a9806b032d 0x14c30983330012) (w 0xd645484053803e 0x312035ccb10ee2 0x1ac54c8d43112e 0x2437481ef0152)))) (q (q (q (w 0x275c301807900ae 0x8405e8a7708ca 0x14c3098df301fe 0x1ae1998615032e) (w 0x2bc079c0a90169 0x45e00488391066 0x228c0f986b71195 0x244a08c9d007e)) (q (w 0xd5c05e89d70c06 0x37cc07f8021022e 0x12c03c80570c26 0x18540cb805300d6) (w 0x132c05d403f8666 0x7e00f803e8097 0x2cc201fc3fd0fed 0x1dca029c1c511ae))) (q (q (w 0x240f4406b97be 0x46646787d281ff 0x2440080311015 0x144054031803e) (w 0x1600f80091002 0x3be00480ef0b65 0x13208dc2a30211 0x1fc1e084cf00da)) (q (w 0x30421282030202 0x42424c80ff0f86 0x14c441a80a91076 0x20bc03c803f07fe) (w 0x16cc067808f0012 0xfe0048031025e 0x2405786411065 0x7141c68110809b))))))) (q (q (q (q (q (q (w 0x21a036c0910c76 0x154036846d0022 0x33c04781190efe 0xb441658ae71292) (w 0xfc41f85c11192 0x4bc05485b3009a 0x20ec41a88391d12 0xc400487c1106e)) (q (w 0xc400e807900a2 0x46c04c40318012 0x3a240548973009a 0x7441d88351072) (w 0xc400280790012 0xd1418c400580ae 0x239a00ec3090d6a 0x2f7c3cf403199a6))) (q (q (w 0xfe00488170152 0xa4294847b14ed 0xe1c0858bde809b 0x1ffc25980a90f36) (w 0x14600f80091002 0xe0462d85bf0205 0xdb405a89990be6 0x3bc07f883906de)) (q (w 0x19b40b2890d0e2a 0x205c054803f0f3e 0xfe05f855d0012 0xd448c80fd0c51) (w 0x228c35b85250702 0x2a40a280c50e5e 0x14400487bd1046 0x2a4062405585aa)))) (q (q (q (w 0x1b66be86b71146 0x182c48c86ad11b9 0x1b41c08387006a 0x2fc0048ac700aa) (w 0x2ca02ac051007e 0x29dc623847b091e 0x2d2036c0050a52 0x2a440f88250bb2)) (q (w 0x9544518f0e80ff 0xb546be89b30d6e 0x1eb407987a6815f 0x1fc6a180af070e) (w 0x2fc01f805500da 0x184404c805700a2 0x1c8c5f1403f800a 0x243af84730196))) (q (q (w 0x1cbc00d40558132 0x22743de8823028a 0x275a00dc0a90012 0x1daa036cf3b075e) (w 0x22cc46d80790196 0x7fc5c388590e52 0x2a402a801b00da 0x264067803f113a)) (q (w 0x15c02880090c22 0x3dc015401b800a 0xb5423287291166 0x10c05e811714ee) (w 0x7c25b80210cfa 0xae00d800500ae 0x1e7a01fc6b50085 0x205c3bf80ff0e42))))) (q (q (q (q (w 0x2a403540518012 0x1adc45181db1cb6 0x180c01a80511afa 0xfc01580990012) (w 0x14600280570036 0x15600280bf0496 0x26439488a31a71 0x2a4004889d0056)) (q (w 0x1f202ac05700aa 0x1402a84650a52 0x1cbc34a80a280ab 0x209409586710dca) (w 0x2a441181db0eba 0x12e0fc804a80d7 0x2a441980031071 0xe00f8009102e))) (q (q (w 0x1405f804b00a1 0x17640e7404b8036 0x2401a807f0062 0x180c37d804b0006) (w 0x1400d803f003e 0x275a018c05500ae 0x14a01ac1ef170e 0x2a416a806b0a42)) (q (w 0x180c37d8031006a 0xc0158099003e 0x6c002803f00aa 0x12001c0570096) (w 0x23446a0401b958e 0x2405f804d17da 0x2640548827000a 0xc00d8e5f0c22)))) (q (q (q (w 0x24cc064402b80ae 0x1c7c1b286e50d2e 0x29dc232802b0eda 0x26400d8e5f0a52) (w 0x2a400280090c22 0x2fb200dc00300ae 0x39f44fd876d017e 0x180c72f88910712)) (q (w 0x20ec002801b007e 0x15c05488270012 0x2464075401b8006 0x1ebc05c88910c12) (w 0x388c3368747017e 0x10c3088099104e 0x2a46ac80b51112 0x14001887300ae))) (q (q (w 0x113c08e402b8036 0x22404988911e0a 0x22740f080f116b2 0x388c45186b70056) (w 0x15c054801b10e6 0x24001883b104e 0xe2442e4003800a 0x21443088bd90c06)) (q (w 0x2b46f9809900f2 0x2014417881b10aa 0x1400183ef07d2 0x30a001c01f0012) (w 0x6e00180058c22 0xae09480e10699 0x1aac37484b10175 0x2341ff4031817e)))))) (q (q (q (q (q (w 0x245f5807718e6 0x331a01ac0030392 0x49410a800b01ce 0x10ac0158cd5008e) (w 0x3a6c5d98eb11c86 0x57400485dd001e 0xeda005c01f0006 0x109c4d885b70a92)) (q (w 0x29e406f808304d2 0x17439c818d003a 0x177c35a8309060a 0x6c301800f0392) (w 0x242ee8a3713de 0x7c001815d006a 0x265c3918626803b 0xffc0178f431222))) (q (q (w 0xd1c09282150996 0x28dc0058c3d069a 0x180c01e801d1e46 0x177406d89ef0036) (w 0xc004801f02ba 0x1ed402f8a788057 0x16a42be8f43082a 0x1a4c38a89c51222)) (q (w 0x170401582311d96 0x28dc00e8f2304aa 0x180c01e800b187a 0x177406d89ef0036) (w 0xc004801f02ba 0x72400480350062 0x16fc02c400b8006 0x14441b38a5f10a2)))) (q (q (q (w 0x275c42e884708ca 0xe400080d300ee 0x24159863f0032 0x215440d80030392) (w 0x2c00680170026 0x262328a768007 0xa005c0870115 0xea4001401986c6)) (q (w 0x761d380028037 0xa00fc3430005 0x60c001402b830e 0xc61d18002805f) (w 0xa01ac3790005 0xe940014039861e 0xfe1d58002807b 0xa021c93d0005))) (q (q (w 0x15bc00140478a7e 0x13654f80028097 0xa028c0950005 0x28e4001405399e2) (w 0x1663a1800280ab 0xa02ec7530005 0x294001405f9b6a 0x1b6071800280d7)) (q (w 0xa03bc0ab0005 0xcdc001407d9326 0x20e4ca800280ff 0xa043c0e50005) (w 0x640304089816e 0x1861b980028033 0xa013c0270005 0x2724001408b937e))))) (q (q (q (q (w 0xee01d8002811b 0xa049c18b0005 0x1a640014095853a 0x28e07680028133) (w 0xa052ca6d0005 0x2b4400140ab95a6 0x2ce06a8002815f 0xa05ac1930005)) (q (w 0x144403b4003804a 0x12cc2644025882a 0x43c4618d62816f 0x1aac05f80648173) (w 0xfc00e8cf280cb 0x202411a879a803b 0x67400c8bf2807f 0x185401b880a8177))) (q (q (w 0x65a01bc085032e 0x30a439e40858176 0x8b419680a28177 0x8c5bc8d788147) (w 0x8e02b806f0802 0x4143dd806b0fed 0x120c07c84fd02be 0x203c03380810046)) (q (w 0x18a2011c6fd0dca 0x179c40585bf1232 0x23c44518381191e 0x1cbc011810f038a) (w 0x20343dc82d5028a 0x2044308819700ae 0x20243e4879a8047 0xffc28885350a8a)))) (q (q (q (w 0x20c14a8c25009a 0x200401e80a31722 0x184c40780570046 0x8e03c80570152) (w 0x1e6a01ec19b0561 0x149c20a851100ee 0x1c2c3728bf5145e 0x159c288806a809b)) (q (w 0x19c01480110f76 0x43c30881970932 0x4240268675193a 0xa64088057191a) (w 0x13616a839b0f89 0x1d6c16b80cb1a59 0x1194026880100e2 0x18440cb852914ee))) (q (q (w 0xa440584b30f36 0x203c40885c100ae 0x1360088e148053 0x1e6c259880b191a) (w 0x20243088235032e 0x203c40a88110052 0x184c02b80a900f2 0x164c03040238046)) (q (w 0x8e0118029813a 0x2a42378a0100c1 0x75c1a7406785aa 0x304c67982d50152) (w 0x14c04383810036 0x28200dc0630126 0x14a43e18a77047a 0x1e7c11a88330112)))))))) (q (q (q (q (q (w 0x20e402b80a9017e 0x1c8c23980ca80a7 0x23c02984c10ebe 0x20e402b801b107e) (w 0x24c181405380c6 0xe04126803480d7 0x43c01388f10cba 0xb3404d8ac4804f)) (q (w 0x1adc380800b0592 0x8dc12b82b080df 0x1de08986870122 0x2e0c34182370079) (w 0xd6c5bf403d859a 0x2c38586c1007a 0x37408982cd00ee 0x1bc45181c3193a))) (q (q (w 0x2e03788b30152 0x7240a6887f0161 0xbb44aa8d5a807b 0xf402a80a51e36) (w 0x8a01ec1c909f6 0x149c1e44005800a 0x3274087808a8047 0x4da03bc00500ae)) (q (w 0x20641a877f1d12 0x30d420085fb1065 0x1474480839cd6 0x1b8405480791072) (w 0x1dfc40081ab0ce2 0x2040cb408780ae 0x177402b8835010e 0x140418056810f)))) (q (q (q (w 0x1430140839d12 0x32346078808811f 0x203c40a880b058a 0x1400182d51306) (w 0x177403c80570152 0x26a048c08f010e 0x1974380835d049e 0x71400588a312fa)) (q (w 0x2034054877b1016 0x67462886150f72 0x23c04881971ac6 0x21c2ee805700f2) (w 0x20cc0048c348017 0x19c401086e1017a 0x200441c80a90356 0xa004c00500ae))) (q (q (w 0x21e00280571306 0x205416284b3007d 0x15c0548087101e 0x16c0478009000a) (w 0x2042004c00b00f2 0x1adc047819d0dda 0x12cc0e2879b1146 0x358c49286150152)) (q (w 0x2c02b8009032e 0x2a40414009805a 0x1dc33886e100ae 0x2c04088308017) (w 0x1e402b88351072 0x172005c5dd0012 0x15c16a82af0462 0x9c045403f800a))))) (q (q (q (w 0x1e3c43e888300de 0xfc723808f016a 0x19c434a88a30016 0x177400280a900ee) (w 0x20ea005c0570012 0x24005800f00a6 0x1a5401f402780f2 0x15c03b80a90ce2)) (q (w 0x3c0028003007f 0x6a007c009004e 0x4d404540018002 0x9e0538c468037) (w 0xa5c31080d10a22 0x9a029c0050702 0x2b5407480cd0ae2 0x254019805300b2))) (q (w 0x8fc05780ab0096 0x130400d80070076 0x643a3898f1066 0x20c403b866d0ce2) (w 0x2d42e080b3001e 0x2402b800b0002 0x1e441c883b000a 0xc00b00ca))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,106665514041408),(1,14429339760),(2,1589363),(4,106665514287256),(5,123158323003544),(7,118210520678552),(8,1589888871330742286),(10,128657894416490),(12,864759854039490592),(14,12684943517),(15,873796743262683250),(16,1013430327111598194),(17,309519165923789298673947770909),(18,120407060095051),(20,183),(21,14698111115),(22,1490977),(23,14698127515),(24,12953559197),(26,12617924778),(27,1008923976490156064),(28,12282388594),(30,15033966625),(31,873798940607651872),(32,120410952900755),(33,12953469101),(34,118207701319704),(35,124258908299378),(36,1076485120209903730),(38,532351999993977535223694622734),(39,1761475),(40,120410617757835),(42,12953297049),(43,46),(47,12953428122),(48,1499302),(49,1581239),(50,1013416581672402977),(51,824220860725862447),(52,120405785362544),(53,139103321907312),(54,1053940179675463727),(56,1013430325702303889),(57,14430126278),(58,7932991764487086325874),(60,235),(61,869293696008462390),(62,100616723710066),(63,119858848432284),(66,9298140915529011347488),(67,968380576875077664),(68,128657558495279),(69,12282151026),(70,846777345394131058),(71,2072770),(75,968389380820631698),(76,12282028146),(78,238),(86,124258102992942),(90,138550747037810),(91,8634089636477451067446),(92,986388384153747479),(93,869293696142778513),(94,121510666362994),(99,8080619713538214330382),(107,1013416581739520114),(108,990912328974418034),(122,14362894391),(125,15101091895),(131,4746643462651248569659384772214898),(132,8080619722335448203278),(134,8264573726323925966880),(141,66196621237325128859385870),(155,436896997979840537),(203,14362787926),(223,105563586183201),(282,4612167953617443332110),(293,1013430325701976209),(337,120410953375858),(354,986406528108871734),(386,1482866),(398,12323433926726932758602),(436,100954604150800158439735310),(570,4169401050506291494926),(585,130869909614858166656565265),(601,123707273224246),(602,14161436786),(613,1745010),(628,111225787599529898595065903),(633,15101091926),(637,12953493664),(665,121510733471901),(667,1017933926738837618),(745,68010010327060885093359730),(818,1734183115005916004366),(840,120410952753266),(875,80273610948720),(880,3481935),(887,117657945956491),(899,3023201),(906,3416427),(1002,8338910223695174844530),(1087,106114483224721),(1102,105562780344367),(1114,1585320401054597185),(1166,1711436585461702716),(1170,117660630564928),(1208,14362787895),(1267,309519165923789312968807014432),(1307,12282175623),(1318,123709823656093),(1339,123709823836368),(1349,1914091971287580689),(1376,986404329085616214),(1461,119857237680263),(1544,37783101309053011197304846),(1606,100062068351030),(1614,157233317150742),(1650,118209782366361),(1699,1008926170479853643),(1722,4169401060402902859798),(1748,1914098568693375073),(1802,12987070839973862924320),(1803,2398324453953180532750),(1845,183623811121199),(1860,105559626489920),(1876,873798942822842502),(1906,9298023790046486437952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574902 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x15c04586ef00d9 0x1a2003c0050072 0x64439802b0132 0x14433806b016a) (w 0x1c0058065007e 0x240008079001e 0x13a438388b48003 0x260548108800f)) (q (w 0x18c04482a3012d 0x14000807900ae 0x32746d486708017 0x2ec01a400f822a) (w 0x9343d483050062 0x21b418e85a9046a 0xda42e0800f1a8e 0x1404780030016))) (q (q (w 0x1b8433687150152 0x45402b8c9d0ce2 0x25c40008079002a 0x17a005c00100c6) (w 0x39ac200807516d6 0x29dc526846500fe 0x18c0108305017a 0x25c402b80050002)) (q (w 0x327433886e10016 0x454000806300ae 0x385408d87868017 0x15c05480050022) (w 0x4031897108de 0x3c0228970801f 0x18c00587930f1e 0x2022005c001011e)))) (q (q (q (w 0x4dc0cb82c5009a 0x3e002805708de 0x1d6c33882d71515 0x202405c8071193a) (w 0x202c259879b046a 0x203c40885c1001e 0x2c054877b102a 0x15c03c808f00c6)) (q (w 0x18c01680050002 0x3b946ba40018002 0x48456080c68017 0x140058e890152) (w 0x2e047883b00ae 0xbc002853301b1 0x2e41a800b124a 0xa8c001800900ad))) (q (q (w 0x15c0868971000a 0x35d401284748007 0x111c2a940098152 0x14dc00f810700a2) (w 0x434882a30082 0x2a007c0050996 0x243cd40038006 0x1a004c0570046)) (q (w 0x205400484bd191a 0x15c4078811011e 0x200400282c5032e 0xe03c80031016) (w 0x3a2405480110acd 0x20fc28b808500ae 0x1e00188351066 0x1c04780870109))))) (q (q (q (q (w 0x2052003c003011e 0x2004408808f13ce 0x15c03c880f1012 0xe00180071016) (w 0x3aa4126802b00f9 0x43c09482310cca 0xe4000834900c2 0x22400280570152)) (q (w 0x166404e400780ae 0x18467281250faa 0x1c01c80010692 0xe03c8003000a) (w 0x740464007805a 0x41a48061146e 0x1c01c8003037e 0x24744084003800a))) (q (q (w 0x2054249839b0e9e 0x12cc407875b0f36 0x249430a87b9101a 0x15c010824b032e) (w 0x4002808f00f2 0x174c04240078006 0x4047800503f2 0x27c60840098006)) (q (w 0x20ec004875f113a 0x15c41c883f1066 0x2e003808f00f2 0x227470b80b71011) (w 0xc03c80570152 0xb4003800b0012 0x12400740038052 0x40028055013a)))) (q (q (q (w 0x1ea003c08f0006 0x7dc27d83dd0c2a 0x1c0cb80010006 0x26001807900c6) (w 0x2e0018063006d 0x2403c803d000e 0x21fc03f40078006 0xc0fb805509f6)) (q (w 0x10a004c0070002 0x164403f8073096a 0x1404e8055060a 0x1c00580010006) (w 0x1e001803d0012 0xc00380d70001 0xe1f78001800a 0x2002c00d0001))) (q (q (w 0xfa4000400787da 0x2e00980008013 0x2006c0170001 0x2014007c0f5009e) (w 0x3c0004011815a 0x18c033882e801f 0x1b5c425800f100a 0x14005800d0002)) (q (w 0x2e07d8000800b 0x11c30884f30001 0x4002800b100a 0x400880070006) (w 0x30012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h108 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2574902 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4035,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z825 u79 79),Z1746,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z275,Z4140,Z275,Z275⟩,(R u18 Z1083 18),(R (R (R Z2062 u100 100) u103 103) u120 120),Z3496⟩,⟨(R Z484 u2 2),Z1262,Z2315,Z3758⟩,⟨Z653,Z1500,(R Z2512 u51 51),Z3926⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z894 18),Z1877,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1121 82),Z2114,Z3572⟩,⟨(R u15 Z531 15),(R u18 Z1296 18),Z2342,Z3823⟩,⟨Z701,Z1528,Z2706,Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z964 u84 84),(R u34 Z1923 34),Z3335⟩,⟨Z384,(R Z1179 u95 95),Z2185,Z3619⟩,⟨Z575,(R u59 Z1361 59),Z2370,Z3866⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1551,Z2755,Z3987⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3434⟩,⟨(R u1 Z421 1),Z1202,Z2230,Z3684⟩,⟨(R u15 Z619 15),(R Z1418 u60 60),Z2450,Z3904⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R u127 Z2847 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z833 1) 18),(R u115 Z1792 115),(R u124 (R u122 Z3003 122) 124)⟩,⟨⟨Z283,(R Z4158 u120 120),Z283,Z283⟩,(R u18 Z1093 18),Z2076,Z3517⟩,⟨Z498,Z1268,(R Z2325 u125 125),Z3763⟩,⟨(R Z665 u79 79),Z1504,(R u34 (R u18 Z2560 18) 34),Z3931⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z902 82),Z1898,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1150 u31 31),(R u34 Z2128 34),Z3589⟩,⟨Z546,(R u82 Z1319 82),Z2356,Z3829⟩,⟨Z711,Z1533,(R (R Z2724 u55 55) u61 61),Z3952⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u18 Z982 18),(R u98 Z1937 98),Z3343⟩,⟨Z392,Z1184,Z2207,Z3635⟩,⟨Z588,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2376,Z3875⟩,⟨Z777,Z1620,Z2768,Z3995⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4121,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,(R u39 Z2014 39),Z3458⟩,⟨(R u65 Z434 65),Z1211,(R Z2247 u60 60),Z3706⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z796,(R u98 (R u65 Z1689 65) 98),(R (R Z2882 u52 52) u55 55),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4046 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z293,(R Z4164 u120 120),Z293,Z293⟩,(R u82 Z1107 82),Z2093,Z3536⟩,⟨(R u15 Z513 15),Z1277,Z2329,Z3774⟩,⟨(R Z670 u79 79),Z1510,(R u116 (R u115 Z2626 115) 116),Z3937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,Z917,(R Z1904 u103 103),Z3318⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1155 u31 31) u55 55),(R u122 (R u98 Z2160 98) 122),Z3596⟩,⟨Z558,(R u122 (R u82 Z1334 82) 122),Z2361,Z3835⟩,⟨Z719,Z1538,Z2739,Z3958⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4094,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,Z1032,(R u98 Z1944 98),Z3380⟩,⟨Z402,Z1189,(R (R Z2217 u108 108) u123 123),Z3642⟩,⟨Z596,Z1395,Z2380,Z3881⟩,⟨(R u15 Z781 15),(R (R Z1631 u31 31) u64 64),Z2788,Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,(R u39 Z2020 39),Z3464⟩,⟨(R u65 Z443 65),(R (R Z1233 u84 84) u120 120),(R (R Z2297 u47 47) u61 61),Z3726⟩,⟨(R u15 Z631 15),Z1478,Z2476,Z3917⟩,⟨Z817,(R u34 Z1721 34),(R u59 Z2926 59),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4051,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z886 18),(R u39 Z1855 39),Z3177⟩,⟨(R u15 Z302 15),(R u82 Z1114 82),Z2103,Z3543⟩,⟨(R u15 Z524 15),Z1286,Z2333,Z3808⟩,⟨Z694,Z1515,(R u115 Z2633 115),Z3943⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,Z960,(R u34 Z1911 34),Z3327⟩,⟨Z361,Z1167,(R u59 Z2173 59),Z3615⟩,⟨Z565,(R u59 Z1350 59),Z2365,Z3854⟩,⟨Z723,Z1542,(R Z2750 u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4098,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1044,Z1955,Z3405⟩,⟨Z406,Z1196,(R Z2222 u123 123),Z3665⟩,⟨(R (R Z615 u92 92) u108 108),Z1402,(R u127 Z2420 127),Z3900⟩,⟨(R u15 Z785 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2801 u114 114) u120 120),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z244,Z4133,Z244,Z244⟩,Z1075,Z2031,Z3489⟩,⟨(R u65 Z450 65),Z1242,(R (R Z2302 u47 47) u61 61),Z3738⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),(R (R Z2486 u108 108) u128 128),Z3922⟩,⟨Z821,(R u98 Z1731 98),(R u122 Z2946 122),(R Z4030 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4036,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z826 u79 79),(R u39 Z1751 39),(R u124 (R u122 Z2992 122) 124)⟩,⟨⟨Z276,(R Z4145 u120 120),Z276,Z276⟩,(R u18 Z1087 18),Z2064,Z3498⟩,⟨Z486,Z1264,Z2317,Z3759⟩,⟨Z654,Z1501,(R u115 Z2525 115),Z3927⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4057,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z896 18),Z1886,(R u122 Z3220 122)⟩,⟨(R u39 Z310 39),Z1126,Z2115,Z3575⟩,⟨Z536,(R u18 Z1299 18),Z2343,Z3826⟩,⟨Z702,Z1529,Z2710,Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u34 Z1924 34),Z3337⟩,⟨Z386,(R Z1180 u95 95),(R u59 Z2186 59),Z3620⟩,⟨Z581,(R Z1362 u31 31),Z2371,Z3868⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1552,Z2757,Z3988⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3439⟩,⟨(R u1 Z423 1),Z1205,Z2232,Z3686⟩,⟨(R u15 Z620 15),Z1447,(R (R Z2456 u47 47) u64 64),Z3905⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),(R u127 (R u115 Z2850 115) 127),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1794 u100 100) u103 103),(R u124 (R u122 Z3004 122) 124)⟩,⟨⟨Z287,Z4159,Z287,Z287⟩,(R u18 Z1094 18),Z2083,Z3521⟩,⟨(R Z509 u66 66),Z1271,(R Z2326 u125 125),Z3764⟩,⟨(R Z666 u79 79),Z1506,(R u116 (R u115 Z2621 115) 116),Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),(R Z1899 u103 103),(R u127 Z3260 127)⟩,⟨Z329,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3591⟩,⟨Z547,(R u82 Z1322 82),Z2357,Z3830⟩,⟨Z713,Z1534,(R (R Z2726 u55 55) u61 61),Z3953⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4086,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z984 18),(R u98 Z1938 98),Z3352⟩,⟨Z398,Z1186,Z2209,Z3637⟩,⟨Z590,(R (R Z1391 u92 92) u123 123),Z2377,Z3877⟩,⟨(R u15 Z778 15),(R (R Z1628 u31 31) u64 64),Z2776,Z3996⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4123,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,(R u39 Z2016 39),Z3460⟩,⟨(R u65 Z437 65),Z1216,Z2276,Z3716⟩,⟨Z627,(R (R Z1470 u31 31) u61 61),Z2463,Z3913⟩,⟨Z814,(R u98 (R u65 Z1692 65) 98),(R (R Z2883 u55 55) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z296 u66 66),Z4166,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),Z2094,Z3538⟩,⟨(R u15 Z517 15),Z1280,Z2330,Z3801⟩,⟨Z671,Z1512,(R u116 (R u115 Z2627 115) 116),Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,Z922,Z1905,Z3319⟩,⟨(R (R Z351 u79 79) u103 103),Z1156,(R u98 Z2161 98),Z3604⟩,⟨(R Z559 u79 79),Z1341,Z2362,Z3841⟩,⟨Z720,Z1539,Z2742,Z3960⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4095 u120 120),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,Z1037,(R u98 Z1948 98),Z3395⟩,⟨Z403,Z1190,(R (R Z2219 u108 108) u123 123),Z3644⟩,⟨(R Z612 u92 92),Z1397,Z2381,Z3895⟩,⟨(R u15 Z782 15),Z1646,Z2789,Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4129 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,(R u39 Z2021 39),Z3465⟩,⟨(R u65 Z446 65),(R (R Z1234 u84 84) u120 120),(R Z2298 u47 47),Z3729⟩,⟨(R u15 Z632 15),Z1479,(R (R Z2482 u108 108) u128 128),Z3918⟩,⟨Z818,(R u34 Z1724 34),(R u59 Z2927 59),Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u18 Z887 18),(R u39 Z1866 39),(R (R (R Z3198 u58 58) u61 61) u64 64)⟩,⟨(R u15 Z305 15),(R u82 Z1115 82),Z2106,Z3547⟩,⟨(R u15 Z525 15),Z1288,Z2335,Z3809⟩,⟨Z695,Z1516,(R u115 Z2636 115),Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4075 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u115 Z961 115),(R u34 Z1917 34),Z3328⟩,⟨Z375,(R Z1176 u95 95),(R u59 Z2178 59),Z3616⟩,⟨Z572,(R u59 Z1351 59),Z2367,Z3855⟩,⟨(R u15 Z735 15),Z1545,(R Z2751 u125 125),Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4101,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1046,(R u39 Z1962 39),Z3420⟩,⟨(R u1 Z411 1),Z1197,Z2224,Z3670⟩,⟨(R (R Z616 u92 92) u108 108),Z1406,(R (R Z2430 u79 79) u103 103),Z3901⟩,⟨(R u15 Z786 15),(R (R Z1656 u95 95) u128 128),(R (R Z2802 u114 114) u120 120),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z249,Z4136,Z249,Z249⟩,Z1076,Z2052,Z3491⟩,⟨(R u65 Z452 65),Z1247,Z2306,Z3739⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),(R (R Z2487 u108 108) u128 128),Z3923⟩,⟨Z822,(R u98 Z1732 98),(R u122 Z2947 122),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4037,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z827 u79 79),(R u39 Z1764 39),(R u124 (R u122 Z2994 122) 124)⟩,⟨⟨Z281,Z4147,Z281,Z281⟩,(R u18 Z1088 18),Z2065,Z3500⟩,⟨Z489,Z1265,(R Z2323 u125 125),Z3761⟩,⟨Z663,Z1502,(R Z2539 u114 114),Z3929⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z898 18),Z1887,(R u122 Z3221 122)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1129,Z2117,Z3581⟩,⟨Z541,(R u18 Z1302 18),Z2344,Z3827⟩,⟨Z704,Z1530,(R (R Z2721 u55 55) u61 61),Z3950⟩⟩,⟨⟨⟨Z146,Z4083,Z146,Z146⟩,(R u18 Z972 18),(R u98 Z1932 98),Z3339⟩,⟨Z388,(R Z1181 u95 95),(R u59 Z2190 59),Z3632⟩,⟨Z585,Z1381,Z2374,Z3873⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1606,Z2762,Z3991⟩⟩,⟨⟨⟨Z218,Z4119,Z218,Z218⟩,Z1057,Z2011,Z3445⟩,⟨(R u1 Z426 1),Z1208,Z2236,Z3688⟩,⟨(R u15 Z621 15),Z1453,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2880 u52 52) u55 55) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u124 (R u122 Z3007 122) 124)⟩,⟨⟨Z288,Z4161,Z288,Z288⟩,(R u18 Z1095 18),Z2088,Z3524⟩,⟨(R Z510 u66 66),Z1273,(R Z2327 u125 125),Z3765⟩,⟨(R Z667 u79 79),Z1507,(R u116 (R u115 Z2623 115) 116),Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4065,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z910 82),(R Z1900 u103 103),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3594⟩,⟨Z548,(R u122 (R u82 Z1323 82) 122),Z2358,Z3831⟩,⟨Z715,Z1535,Z2729,Z3956⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4089,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1023,(R u98 Z1942 98),Z3359⟩,⟨Z400,Z1187,Z2211,Z3639⟩,⟨Z592,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2378,Z3878⟩,⟨(R u15 Z779 15),(R (R Z1629 u31 31) u64 64),Z2778,Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4124,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,(R u39 Z2017 39),Z3462⟩,⟨(R u65 Z440 65),Z1222,Z2281,Z3719⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2465,(R Z3914 u120 120)⟩,⟨Z815,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2884 u52 52) u55 55) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),Z1852,(R u63 (R u59 Z3037 59) 63)⟩,⟨(R Z298 u66 66),(R u82 Z1109 82),Z2096,Z3540⟩,⟨(R u15 Z518 15),Z1282,Z2331,Z3803⟩,⟨Z679,Z1513,(R u116 (R u115 Z2630 115) 116),Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,(R u34 Z1906 34),Z3321⟩,⟨(R (R Z352 u79 79) u103 103),Z1158,(R u122 (R u98 Z2163 98) 122),Z3613⟩,⟨(R Z560 u79 79),(R u59 Z1345 59),Z2363,Z3850⟩,⟨Z721,Z1540,(R Z2747 u125 125),Z3981⟩⟩,⟨⟨⟨Z194,(R Z4096 u120 120),Z194,Z194⟩,Z1038,(R u98 Z1949 98),Z3397⟩,⟨Z404,Z1191,(R (R Z2220 u108 108) u123 123),Z3651⟩,⟨(R Z613 u108 108),Z1399,(R u127 Z2411 127),Z3896⟩,⟨(R u15 Z783 15),(R (R Z1653 u92 92) u95 95),Z2799,Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1072,Z2025,Z3467⟩,⟨(R u65 Z447 65),Z1235,(R (R Z2299 u47 47) u61 61),Z3733⟩,⟨(R u15 Z633 15),Z1481,(R (R Z2484 u108 108) u128 128),Z3920⟩,⟨Z819,(R u34 Z1726 34),(R u59 Z2928 59),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z891 18),(R u39 Z1867 39),(R (R (R Z3199 u58 58) u61 61) u64 64)⟩,⟨(R u39 Z307 39),(R u82 Z1119 82),Z2109,Z3551⟩,⟨(R u15 Z529 15),(R u18 Z1290 18),Z2339,Z3813⟩,⟨Z698,Z1525,(R (R u115 Z2646 115) u123 123),Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z962 115),(R u34 Z1918 34),Z3331⟩,⟨Z377,(R Z1177 u95 95),(R u59 Z2180 59),Z3617⟩,⟨Z573,(R u59 Z1356 59),Z2368,Z3857⟩,⟨(R (R u15 Z745 15) u31 31),Z1546,(R Z2752 u125 125),Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3422⟩,⟨(R u1 Z417 1),Z1198,Z2227,Z3680⟩,⟨(R (R Z617 u92 92) u108 108),Z1411,Z2435,Z3902⟩,⟨(R u15 Z787 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2805 u114 114) u120 120),Z4011⟩⟩,⟨⟨⟨Z261,(R Z4137 u120 120),Z261,Z261⟩,(R u18 Z1077 18),(R (R (R Z2058 u100 100) u103 103) u120 120),Z3493⟩,⟨Z455,Z1254,Z2309,Z3741⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),Z2488,Z3924⟩,⟨Z823,(R u98 Z1739 98),(R u122 Z2948 122),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z828 u79 79),(R Z1770 u51 51),(R u124 (R u122 Z2995 122) 124)⟩,⟨⟨Z282,Z4151,Z282,Z282⟩,(R u18 Z1089 18),Z2070,Z3506⟩,⟨Z497,Z1267,Z2324,Z3762⟩,⟨Z664,Z1503,(R u34 (R u18 Z2551 18) 34),Z3930⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4061 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),Z1888,(R u122 Z3222 122)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1132,(R u34 Z2119 34),Z3582⟩,⟨Z542,(R u18 Z1305 18),Z2345,Z3828⟩,⟨Z707,Z1532,(R (R Z2722 u55 55) u61 61),Z3951⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,(R u18 Z981 18),(R u98 Z1936 98),Z3341⟩,⟨Z389,Z1182,(R Z2192 u47 47),Z3633⟩,⟨Z586,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2375,Z3874⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1617,Z2767,Z3992⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4120 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,(R u39 Z2013 39),Z3452⟩,⟨Z429,Z1210,Z2241,Z3697⟩,⟨(R u15 Z622 15),Z1455,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2881 u52 52) u55 55) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R u122 (R Z3016 u114 114) 122)⟩,⟨⟨Z289,(R Z4162 u120 120),Z289,Z289⟩,(R u82 Z1103 82),Z2091,Z3525⟩,⟨Z512,Z1274,(R Z2328 u125 125),Z3773⟩,⟨(R Z668 u79 79),Z1509,(R u116 (R u115 Z2624 115) 116),(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z113,Z4066,Z113,Z113⟩,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114),(R Z1901 u103 103),Z3317⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1154 u31 31) u55 55),(R u122 (R u98 Z2151 98) 122),Z3595⟩,⟨Z554,(R u122 (R u82 Z1332 82) 122),Z2359,Z3832⟩,⟨Z718,Z1536,Z2736,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,Z1027,(R u98 Z1943 98),Z3366⟩,⟨Z401,Z1188,Z2214,Z3641⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),Z2379,Z3879⟩,⟨(R u15 Z780 15),(R (R Z1630 u31 31) u64 64),Z2787,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R u39 Z2019 39),Z3463⟩,⟨(R u65 Z441 65),(R (R Z1231 u84 84) u120 120),Z2285,Z3725⟩,⟨(R u15 Z630 15),(R (R Z1473 u31 31) u61 61),Z2470,Z3915⟩,⟨Z816,(R u98 (R u65 Z1695 65) 98),Z2912,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z866 65) 82),(R u39 Z1854 39),(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨Z300,(R u82 Z1113 82),Z2102,Z3542⟩,⟨(R u15 Z519 15),Z1285,Z2332,Z3806⟩,⟨Z681,Z1514,(R u115 Z2632 115),Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z941 u51 51),(R u34 Z1910 34),Z3325⟩,⟨Z353,Z1161,Z2170,Z3614⟩,⟨(R Z564 u79 79),Z1349,Z2364,Z3852⟩,⟨Z722,Z1541,(R Z2748 u125 125),Z3982⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4097,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1039,(R u98 Z1950 98),Z3399⟩,⟨Z405,Z1192,(R (R Z2221 u108 108) u123 123),Z3663⟩,⟨(R (R Z614 u92 92) u108 108),Z1400,(R u127 Z2414 127),Z3899⟩,⟨(R u15 Z784 15),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2800 u114 114) u120 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,Z2028,Z3488⟩,⟨(R u65 Z449 65),Z1236,(R (R Z2300 u47 47) u61 61),Z3735⟩,⟨(R u15 Z634 15),Z1490,(R Z2485 u128 128),Z3921⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),(R (R Z2937 u58 58) u61 61),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z893 18),(R u39 Z1868 39),(R (R (R Z3200 u58 58) u61 61) u64 64)⟩,⟨(R u15 Z308 15),(R u82 Z1120 82),Z2112,Z3553⟩,⟨(R u15 Z530 15),(R u18 Z1293 18),Z2341,Z3816⟩,⟨Z700,Z1527,Z2700,Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z963 115),(R u34 Z1922 34),Z3333⟩,⟨Z378,Z1178,(R u59 Z2184 59),Z3618⟩,⟨Z574,(R u59 Z1357 59),Z2369,Z3861⟩,⟨(R (R u15 Z746 15) u47 47),Z1548,Z2753,Z3986⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3424⟩,⟨(R u1 Z420 1),Z1200,Z2228,Z3682⟩,⟨Z618,(R Z1416 u60 60),Z2446,Z3903⟩,⟨Z790,Z1659,(R u127 (R u115 Z2843 115) 127),Z4012⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4138,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3495⟩,⟨Z462,Z1259,Z2311,Z3756⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),(R Z2511 u51 51),Z3925⟩,⟨(R Z824 u79 79),(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u114 114),Z2958,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
