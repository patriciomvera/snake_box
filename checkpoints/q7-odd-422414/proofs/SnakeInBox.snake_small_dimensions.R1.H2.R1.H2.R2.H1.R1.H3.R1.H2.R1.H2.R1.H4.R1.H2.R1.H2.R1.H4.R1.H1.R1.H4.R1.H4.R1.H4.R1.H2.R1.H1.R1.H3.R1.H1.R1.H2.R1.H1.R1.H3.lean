import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 155655) (lf 828762948696850582) (lf 8634112179769926238370) (lf 10940039198)) (node (lf 50031738724379) (lf 680003) (lf 134156727763122) (lf 12483231802)) (node (lf 1482915) (lf 15906480331) (lf 3522871) (lf 1482915)) (node (lf 11142112670088899674126) (lf 972895731106496662) (lf 3342701) (lf 11142112670088899674126))) (node (node (lf 1171471) (lf 8120639513) (lf 127558852821158) (lf 12483584058)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 134156258083004) (lf 13825253454)) (node (lf 127005875314855) (lf 6510206993) (lf 3342661) (lf 127005875314855)) (node (lf 3288702993) (lf 66526963769369) (lf 3359103) (lf 3288702993))) (node (node (lf 792721505079378056) (lf 102816351084699) (lf 1630362445917470794) (lf 15704809578)) (node (lf 87971601793166) (lf 7047028807) (lf 3383707) (lf 827488)) (node (lf 1400875) (lf 120410953392339) (lf 3408215) (lf 1400875)) (node (lf 92484965266054652776169490) (lf 53332555817045) (lf 119856431841296) (lf 92484965266054652776169490))) (node (node (lf 30238650327047) (lf 516127) (lf 1067481769849749676) (lf 119858981978166)) (node (lf 88521357631633) (lf 120410416455883) (lf 3326245) (lf 983152)) (node (lf 3288703019) (lf 16443416787) (lf 3514795) (lf 3288703019)) (node (lf 7852236853) (lf 6376087639) (lf 10201464856) (lf 7852236853)))) (node (node (node (lf 2617368583) (lf 101167352037526) (lf 860261) (lf 113260301500446)) (node (lf 50029859659787) (lf 1728707) (lf 66528306159669) (lf 14631329882)) (node (lf 1368103) (lf 5302181903) (lf 3522875) (lf 1368103)) (node (lf 96768768688294) (lf 1777753) (lf 3391859) (lf 96768768688294))) (node (node (lf 43432789794827) (lf 101716906541208) (lf 66528037642343) (lf 13825064995)) (node (lf 18144022454287) (lf 56630687883271) (lf 3187075) (lf 13825409102)) (node (lf 1035927981128999074) (lf 7584096273) (lf 3342663) (lf 1035927981128999074)) (node (lf 7583703057) (lf 50033349713947) (lf 3473791) (lf 7583703057))) (node (node (lf 3422773267) (lf 102816283967642) (lf 130307900334283) (lf 983075)) (node (lf 2214846493) (lf 15638012103) (lf 3211543) (lf 983136)) (node (lf 32438747488267) (lf 1089988771796639938) (lf 3359067) (lf 32438747488267)) (node (lf 133602945179827) (lf 12839366271999003951132) (lf 9664593936) (lf 133602945179827))) (node (node (lf 84023517546404981246148614) (lf 4228243487) (lf 1657386792527921200) (lf 128655075131446)) (node (lf 319523) (lf 981897982156300482) (lf 3162411) (lf 319523)) (node (lf 3288702989) (lf 1761367) (lf 3359079) (lf 3288702989)) (node (lf 12685090997) (lf 6375989279) (lf 95667980976156) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 66524279136309) (lf 1908965) (lf 126454441230366)) (node (lf 120409073885339) (lf 1679555) (lf 16443662517) (lf 15436636262)) (node (lf 30239724199943) (lf 13893189830) (lf 3440961) (lf 30239724199943)) (node (lf 96218677297294) (lf 66526963769431) (lf 3342709) (lf 96218677297294))) (node (node (lf 43433863536647) (lf 33539064422427) (lf 66527500754985) (lf 14631067738)) (node (lf 86441664369572614550798350) (lf 127007486189767) (lf 3285391) (lf 14362214486)) (node (lf 7046832169) (lf 63227757764691) (lf 3293515) (lf 7046832169)) (node (lf 1466419) (lf 12765570287405265141786) (lf 86871082516496) (lf 1466419))) (node (node (lf 1237015) (lf 4094124061) (lf 129207784521898) (lf 119858445107246)) (node (lf 2214830105) (lf 1663051) (lf 3440927) (lf 917605)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 3490139) (lf 90068884478223274941366282)) (node (lf 1089973376486105250) (lf 121510733389981) (lf 95667712540696) (lf 1089973376486105250))) (node (node (lf 118209782210711) (lf 3825606689) (lf 1666395641519816786) (lf 113262180548666)) (node (lf 1368227) (lf 630859) (lf 3522863) (lf 1368227)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 3211625) (lf 12684992683)) (node (lf 31339772698647) (lf 6510288929) (lf 113260167282716) (lf 31339772698647)))) (node (node (node (lf 5033287691) (lf 66524279136297) (lf 1612345848116297766) (lf 11678277678)) (node (lf 1286173) (lf 1876181) (lf 1693419988130136120) (lf 16241942642)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3178821) (lf 88859811084653856798556166)) (node (lf 3288719401) (lf 66526963769429) (lf 3449251) (lf 3288719401))) (node (node (lf 96217938927759) (lf 11584834534455804051482) (lf 108807751456828358694338600) (lf 1876131)) (node (lf 88521357582479) (lf 1035941177416278210) (lf 3449251) (lf 126458467762266)) (node (lf 15637749927) (lf 50033618214931) (lf 3244369) (lf 15637749927)) (node (lf 32439284424723) (lf 120960977617050) (lf 100065222246416) (lf 32439284424723))) (node (node (lf 47832447000599) (lf 12685107357) (lf 13429720636300764741676) (lf 102266795671606)) (node (lf 53328528744465) (lf 58829174300683) (lf 3195173) (lf 15435956326)) (node (lf 129205167055019) (lf 5973385237) (lf 3342685) (lf 129205167055019)) (node (lf 7852171315) (lf 6510338139) (lf 113259898847256) (lf 7852171315))) (node (node (lf 7969822190145161560200) (lf 1441185969377509408) (lf 134706483585203) (lf 12483076154)) (node (lf 368681) (lf 893005) (lf 3309875) (lf 368681)) (node (lf 26941189349391) (lf 12617996332616565440534) (lf 3457387) (lf 26941189349391)) (node (lf 11437260579666835849238) (lf 106993846205060452603936802) (lf 126454307012636) (lf 11437260579666835849238))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 8929260084949279064226) (lf 100066161770526)) (node (lf 32437673615379) (lf 811075) (lf 133605831098546) (lf 13826023502)) (node (lf 1417385) (lf 13758980237) (lf 3359035) (lf 1417385)) (node (lf 11142112670088899641358) (lf 118761685926038) (lf 3285391) (lf 11142112670088899641358))) (node (node (lf 17043571204107) (lf 101717107974297) (lf 127558852591782) (lf 1597475)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 778303) (lf 126457662455886)) (node (lf 127005875364007) (lf 7583948817) (lf 3162439) (lf 127005875364007)) (node (lf 7583703085) (lf 119311441764505) (lf 3383707) (lf 7583703085))) (node (node (lf 1812127763) (lf 103366643826858) (lf 1630362445917470762) (lf 917539)) (node (lf 87971601760398) (lf 729161) (lf 3162383) (lf 15435874400)) (node (lf 32438747504683) (lf 133605092925651) (lf 3424599) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 53332555817037) (lf 9664462864) (lf 92487031301390908245950482))) (node (node (lf 47830836371463) (lf 4228341791) (lf 7584194665) (lf 12214599734)) (node (lf 88521357598865) (lf 129206509478091) (lf 3162407) (lf 88521357598865)) (node (lf 4094009387) (lf 14295916693) (lf 3162467) (lf 4094009387)) (node (lf 12416622771) (lf 6376087631) (lf 10201530392) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 100617260679318) (lf 893029) (lf 119857371365406)) (node (lf 50031738740763) (lf 1859779) (lf 13724904574675183108148) (lf 1597536)) (node (lf 30239724216359) (lf 43435743043599) (lf 3277117) (lf 30239724216359)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3424627) (lf 792729753094504590))) (node (node (lf 43433863536651) (lf 1531963) (lf 62129454243913) (lf 13825761358)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 3195139) (lf 119861129461846)) (node (lf 3288670247) (lf 12396644405983100600336) (lf 3162443) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 12765570287955625001034) (lf 3506559) (lf 91882494582086001678942224))) (node (node (lf 5570256915) (lf 1548349) (lf 129207851638955) (lf 1335416)) (node (lf 2214846489) (lf 13490512009) (lf 3522841) (lf 15435874405)) (node (lf 58827831894059) (lf 1089990970819895490) (lf 3391835) (lf 58827831894059)) (node (lf 133603213631667) (lf 14832853205) (lf 85772107743256) (lf 133603213631667))) (node (node (lf 100615985504407) (lf 4094107697) (lf 1990771) (lf 12214730806)) (node (lf 352291) (lf 1053955576194228418) (lf 3244331) (lf 352291)) (node (lf 7315267629) (lf 48934106587159) (lf 3408231) (lf 7315267629)) (node (lf 1499191) (lf 6510321753) (lf 100066027552796) (lf 1499191)))) (node (node (node (lf 109962438312073) (lf 3825655849) (lf 1941733) (lf 128653464518686)) (node (lf 120409073901723) (lf 1679561) (lf 66528305946681) (lf 15705071722)) (node (lf 56628540203047) (lf 113813011087502) (lf 3473729) (lf 56628540203047)) (node (lf 1450033) (lf 53332287348761) (lf 3252619) (lf 1450033))) (node (node (lf 43433863667727) (lf 32439015923739) (lf 66528037642313) (lf 786467)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 3293443) (lf 14362280022)) (node (lf 7046897705) (lf 63228026200147) (lf 3342667) (lf 7046897705)) (node (lf 32439284441139) (lf 120410684874907) (lf 9663963152) (lf 32439284441139))) (node (node (lf 47830433718291) (lf 4094074909) (lf 1941613) (lf 11677728814)) (node (lf 53328528777241) (lf 50033081294923) (lf 3490079) (lf 16241279077)) (node (lf 90068884532266470469812234) (lf 6241820755) (lf 3539291) (lf 90068884532266470469812234)) (node (lf 1482805) (lf 14832853149) (lf 100065759117336) (lf 1482805))) (node (node (lf 117659959230615) (lf 1441185969646010416) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 1400995) (lf 6241755211) (lf 3211569) (lf 1400995)) (node (lf 15906218155) (lf 103366625961301253300994070) (lf 3309929) (lf 15906218155)) (node (lf 30239992635415) (lf 12986944728738600517664) (lf 119857237147676) (lf 30239992635415)))) (node (node (node (lf 2885902347) (lf 66524279136281) (lf 1612345848116068390) (lf 12214255651)) (node (lf 51131384569877) (lf 1026937276964864194) (lf 1693419987324829752) (lf 1597560)) (node (lf 88859811120682653817520134) (lf 6510207053) (lf 3195205) (lf 88859811120682653817520134)) (node (lf 62125695688745) (lf 53332287332377) (lf 3187075) (lf 62125695688745))) (node (node (lf 113810124972175) (lf 11584834534455803985946) (lf 108807751488355205353373736) (lf 15435874339)) (node (lf 87421577519247) (lf 1035945575462789314) (lf 3482023) (lf 128657491050586)) (node (lf 12416589993) (lf 63227757748243) (lf 3162451) (lf 12416589993)) (node (lf 63225878470707) (lf 120960977551514) (lf 102264245534736) (lf 63225878470707))) (node (node (lf 30238650327059) (lf 516155) (lf 13429734148748914294828) (lf 13087719478)) (node (lf 6509830169) (lf 58829979607051) (lf 3227941) (lf 15436021862)) (node (lf 837765199746654370) (lf 7852499029) (lf 3318163) (lf 837765199746654370)) (node (lf 4094107701) (lf 6510338135) (lf 117657945423896) (lf 4094107701))) (node (node (lf 1269787) (lf 1597507) (lf 133605898215603) (lf 126456320278586)) (node (lf 10773348927599370633250) (lf 630797) (lf 3359031) (lf 10773348927599370633250)) (node (lf 26941189316623) (lf 119311441748167) (lf 3506539) (lf 26941189316623)) (node (lf 11437260579116744491030) (lf 106994141352965631956762658) (lf 10469900316) (lf 11437260579116744491030))))) (node (node (node (node (lf 1589410) (lf 101167352135830) (lf 8929278099347788546210) (lf 102265185058846)) (node (lf 50029859659795) (lf 1630403) (lf 2007157) (lf 14362894422)) (node (lf 1482921) (lf 1695823) (lf 3391803) (lf 1482921)) (node (lf 11142112669538808283150) (lf 118761685827734) (lf 3375473) (lf 11142112669538808283150))) (node (node (lf 43432789811215) (lf 101717107875993) (lf 127008761233574) (lf 1335363)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 25636356158) (lf 128656685744206)) (node (lf 819750800968704162) (lf 7584096333) (lf 3211591) (lf 819750800968704162)) (node (lf 3288670225) (lf 119311441666201) (lf 3408255) (lf 3288670225))) (node (node (lf 3422740499) (lf 103366643826842) (lf 1630362445917274154) (lf 1335408)) (node (lf 87421510402190) (lf 860233) (lf 3211535) (lf 15704342624)) (node (lf 58827026571307) (lf 133605361377491) (lf 3490135) (lf 58827026571307)) (node (lf 92487031319405306755432466) (lf 53332555816989) (lf 9664503824) (lf 92487031319405306755432466))) (node (node (lf 47832447049751) (lf 4228309039) (lf 62129722695729) (lf 12214640694)) (node (lf 88521223381137) (lf 129207314784459) (lf 3211559) (lf 88521223381137)) (node (lf 7315234859) (lf 16443449557) (lf 3309923) (lf 7315234859)) (node (lf 12685058227) (lf 6376087583) (lf 86871887822876) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 1515577) (lf 958565) (lf 10603986974)) (node (lf 102815008792731) (lf 11953940565911115726914) (lf 13724918087123332661300) (lf 1597541)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 3350935) (lf 56628003282983)) (node (lf 96768768688270) (lf 66526426882133) (lf 3277173) (lf 96768768688270))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 62129454243881) (lf 14362632278)) (node (lf 17044242358287) (lf 98531217785703672605851654) (lf 3227907) (lf 14362083414)) (node (lf 3825541159) (lf 1728595) (lf 3195211) (lf 3825541159)) (node (lf 97318524526737) (lf 12765570287955625000986) (lf 3539327) (lf 97318524526737))) (node (node (lf 99516339658901) (lf 4094124085) (lf 129758144512202) (lf 13087653934)) (node (lf 2214846481) (lf 15638143177) (lf 3490077) (lf 15436914790)) (node (lf 58827026554891) (lf 1089990970954113218) (lf 3440987) (lf 58827026554891)) (node (lf 837769598330101922) (lf 121510733455517) (lf 86871619387416) (lf 837769598330101922))) (node (node (lf 118208171548823) (lf 4094107681) (lf 64329148424243) (lf 12214796342)) (node (lf 417827) (lf 1053962173263995074) (lf 3309867) (lf 417827)) (node (lf 7315365933) (lf 48934106488855) (lf 3424615) (lf 7315365933)) (node (lf 31339772796967) (lf 53332555800609) (lf 102265050841116) (lf 31339772796967)))) (node (node (node (lf 1812062219) (lf 3825655833) (lf 1892455) (lf 10604118046)) (node (lf 102265185861787) (lf 1745097) (lf 1693419988130267224) (lf 917571)) (node (lf 56628003266567) (lf 13893189774) (lf 3522881) (lf 56628003266567)) (node (lf 3288719405) (lf 66526426882121) (lf 3375481) (lf 3288719405))) (node (node (lf 81605370651179753903570950) (lf 94902964506261946789871642) (lf 66528037642281) (lf 1335392)) (node (lf 86441664369572064459407374) (lf 127008023109831) (lf 3326211) (lf 14630518874)) (node (lf 11879653543) (lf 63227623530515) (lf 3457359) (lf 11879653543)) (node (lf 63225610018867) (lf 120960977617098) (lf 10939924496) (lf 63225610018867))) (node (node (lf 30238650343447) (lf 11658617006051033448476) (lf 62129722712141) (lf 11677859886)) (node (lf 6509830173) (lf 58829979639883) (lf 3522847) (lf 983141)) (node (lf 102816082665643) (lf 7852433491) (lf 3178845) (lf 102816082665643)) (node (lf 3825639475) (lf 14832803997) (lf 102264782405656) (lf 3825639475))) (node (node (lf 84628054252200188107210772) (lf 1441185969646010400) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 1466531) (lf 7315497035) (lf 3162419) (lf 1466531)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 3342697) (lf 12685025453)) (node (lf 11437260579666835947558) (lf 1859683) (lf 10469769244) (lf 11437260579666835947558)))) (node (node (node (lf 5033517067) (lf 8120639541) (lf 1612345298024710182) (lf 12215148598)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 2007277) (lf 119860592590926)) (node (lf 100617059377319) (lf 6510207049) (lf 3227973) (lf 100617059377319)) (node (lf 3288719377) (lf 66526963769417) (lf 3219847) (lf 3288719377))) (node (node (lf 113811198713999) (lf 11584834533905444192282) (lf 128108407095464) (lf 15436374118)) (node (lf 720663361889681550) (lf 598087) (lf 3514795) (lf 14630649946)) (node (lf 15637881001) (lf 102158438002440724053245970) (lf 3342675) (lf 15637881001)) (node (lf 63225610002451) (lf 120410617757850) (lf 13087408144) (lf 63225610002451))) (node (node (lf 47830836371475) (lf 516151) (lf 15906726093) (lf 113261912113206)) (node (lf 6509830161) (lf 99739700883462732043010058) (lf 3260709) (lf 15704391786)) (node (lf 1053937981860438178) (lf 14564368595) (lf 3375457) (lf 1053937981860438178)) (node (lf 3825639445) (lf 6510338127) (lf 10201333784) (lf 3825639445))) (node (node (lf 32437673631771) (lf 581699) (lf 134156727894226) (lf 128655343566906)) (node (lf 1384611) (lf 7315628109) (lf 3424567) (lf 1384611)) (node (lf 25841409253391) (lf 118211661586583) (lf 3178861) (lf 25841409253391)) (node (lf 101717107957927) (lf 106994141370980030466244642) (lf 10469965852) (lf 101717107957927))))) (node (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 827491) (lf 13087522846)) (node (lf 32437673615371) (lf 1663171) (lf 66528306159701) (lf 14630469699)) (node (lf 1026919682631073954) (lf 5302214671) (lf 3473723) (lf 1026919682631073954)) (node (lf 96218744414351) (lf 118211594469526) (lf 3482023) (lf 96218744414351))) (node (node (lf 25840603750411) (lf 101717040857256) (lf 1908841) (lf 1597603)) (node (lf 1302559) (lf 56630151012359) (lf 3162371) (lf 13825343566)) (node (lf 1035923583082487970) (lf 7584096329) (lf 3293511) (lf 1035923583082487970)) (node (lf 7583703081) (lf 1794139) (lf 3441023) (lf 7583703081))) (node (node (lf 5570224147) (lf 103366643761306) (lf 1630361895557480490) (lf 16241680498)) (node (lf 1318945) (lf 14564270279) (lf 3244303) (lf 917600)) (node (lf 58827831877675) (lf 981902380739748034) (lf 3539287) (lf 58827831877675)) (node (lf 102816619602099) (lf 12839352759550854397980) (lf 126453501706256) (lf 102816619602099))) (node (node (lf 47832446984199) (lf 4228309023) (lf 7584161841) (lf 126456051843126)) (node (lf 1335331) (lf 129207314800843) (lf 3309863) (lf 1335331)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3342691) (lf 4094042157)) (node (lf 16443154611) (lf 6376054815) (lf 10940022812) (lf 16443154611)))) (node (node (node (lf 4764917767) (lf 3825655861) (lf 1876195) (lf 10604027934)) (node (lf 120407194837147) (lf 1646787) (lf 16443662549) (lf 1876163)) (node (lf 56628540153895) (lf 113813078204559) (lf 3375425) (lf 56628540153895)) (node (lf 96768768655502) (lf 53332287348809) (lf 3309941) (lf 96768768655502))) (node (node (lf 43432789794823) (lf 33539064487963) (lf 66527500755017) (lf 14630469667)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 3260675) (lf 14362124374)) (node (lf 3825606697) (lf 50033618231379) (lf 3244363) (lf 3825606697)) (node (lf 97318524493969) (lf 12765570287955624935450) (lf 85771570872336) (lf 97318524493969))) (node (node (lf 117108525703317) (lf 4094124077) (lf 129758144512170) (lf 117659421818926)) (node (lf 6509830175) (lf 15638012041) (lf 3359007) (lf 15704342629)) (node (lf 58827831861259) (lf 1744981) (lf 3473755) (lf 58827831861259)) (node (lf 1089971177462849698) (lf 14832853197) (lf 10939990040) (lf 1089971177462849698))) (node (node (lf 118209782161559) (lf 4094042145) (lf 63228563054643) (lf 13087752250)) (node (lf 811043) (lf 1679437) (lf 3457327) (lf 811043)) (node (lf 11879686315) (lf 47834326425623) (lf 3457383) (lf 11879686315)) (node (lf 31339772796951) (lf 6510321697) (lf 13087506460) (lf 31339772796951)))) (node (node (node (lf 2885804043) (lf 8120639543) (lf 1612345848116297798) (lf 10604183582)) (node (lf 119859250970779) (lf 1745101) (lf 1693419988130267192) (lf 1597552)) (node (lf 56628540137479) (lf 13893157006) (lf 3547567) (lf 56628540137479)) (node (lf 62125695688749) (lf 66526426882073) (lf 3424633) (lf 62125695688749))) (node (node (lf 81605370723237347941498886) (lf 11584834534455804051498) (lf 108807456308923179341512744) (lf 1335397)) (node (lf 88521357615255) (lf 963883583378350274) (lf 3350935) (lf 14630559834)) (node (lf 12416524455) (lf 63228026216531) (lf 3490127) (lf 12416524455)) (node (lf 63225475784723) (lf 990912328639266970) (lf 95667175669776) (lf 63225475784723))) (node (node (lf 47830836387863) (lf 103916399665309) (lf 62129722712109) (lf 11677925422)) (node (lf 2214797329) (lf 50033081278475) (lf 3178789) (lf 128658296356966)) (node (lf 129204361732267) (lf 7852466261) (lf 3244381) (lf 129204361732267)) (node (lf 4094074931) (lf 14832738461) (lf 13087473688) (lf 4094074931))) (node (node (lf 7969822190145161576584) (lf 1441185969645944864) (lf 1666395090623021106) (lf 12483035194)) (node (lf 1859747) (lf 761933) (lf 3277107) (lf 1859747)) (node (lf 1433647) (lf 12617996333166656798742) (lf 3391851) (lf 1433647)) (node (lf 11437260579666835947542) (lf 63229100089443) (lf 10469810204) (lf 11437260579666835947542)))) (node (node (node (lf 95118293082253) (lf 8120639529) (lf 127558852821190) (lf 12482723875)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 2007229) (lf 13825212494)) (node (lf 127005338443943) (lf 7584096335) (lf 3293509) (lf 127005338443943)) (node (lf 7583703087) (lf 53332287234073) (lf 3416479) (lf 7583703087))) (node (node (lf 113811198828687) (lf 103916399583387) (lf 1925227) (lf 15704342563)) (node (lf 87971601793174) (lf 5973286983) (lf 3547567) (lf 14630715482)) (node (lf 15637749897) (lf 102158438020455122562727954) (lf 3359063) (lf 15637749897)) (node (lf 63225878437907) (lf 1810525) (lf 113259361976336) (lf 63225878437907))) (node (node (lf 47832446984211) (lf 516143) (lf 15906726061) (lf 117659958689846)) (node (lf 88521357631641) (lf 99740291179273090748661770) (lf 3309861) (lf 15704457322)) (node (lf 1053944578930204834) (lf 14832804051) (lf 3490145) (lf 1053944578930204834)) (node (lf 7852204085) (lf 6510338079) (lf 126454038577176) (lf 7852204085))) (node (node (lf 50029859676187) (lf 614467) (lf 134156727894194) (lf 12483166266)) (node (lf 1417379) (lf 14832738507) (lf 3506487) (lf 1417379)) (node (lf 11142112670088899674150) (lf 118761685926086) (lf 3244397) (lf 11142112670088899674150)) (node (lf 101717107859607) (lf 133606435250403) (lf 10603487262) (lf 101717107859607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1162371c34506fd 0x67c2db46e58816 0xc7c35445b78352 0x1ba637086c90dcf) (w 0x1bae13e8283082d 0x1bb607480ef0831 0x133a2b4c5a30ad1 0x10a436444cf8b46)) (q (w 0x168c28746ef8d86 0x1b1c1d085e08de3 0x22c05746f38dc2 0xf6406786f584c2) (w 0x1bde35f86170d02 0x145237cc03d0629 0x16642cb4515897e 0x19da37dc5110b2f))) (q (q (w 0xffc20f46fd8116 0xe961d2829a8dff 0x1292380c4290929 0x134c25e87038b56) (w 0x1292383c0b30e0b 0x1c2e26087098b42 0x168c2ca470d8b2a 0x15742d185a08e1f)) (q (w 0x15a42ca4711894a 0x140e2d185028e27 0x3ec28f855b09bd 0x126238bc28d0e2b) (w 0x12ec2b747198e1a 0x113a38dc41d0adf 0x127400280f301ee 0x1c3638687008e3b)))) (q (q (q (w 0xed2387c70f09f5 0xa2c226471f85ce 0x127624e871d050e 0xed238ec1390879) (w 0x19040024721868a 0x127624e86418d26 0x1306260825b0e11 0x1352384c2e30629)) (q (w 0x164c2bf44d5897e 0x64222cc45909b6 0x44c0bf472382b2 0x1c9e0e582428e4b) (w 0xc62394c19f04f1 0x9442fd472b853a 0x1cbe14e83168e5b 0x1cba398c03b062d))) (q (q (w 0x22c05847338042 0x1cde0a581808e6b 0x1ce606780cd0b85 0x13d239dc0f50009) (w 0x3ec0e184d70b36 0x13d603880c48387 0x11a239ec21703e9 0x143a0cdc19b086a)) (q (w 0x164c28e45038a06 0x1d0609184208e7f 0x123a1c03f0181 0x12316c6850c5a) (w 0x9da30ec65b0c3a 0x15842af465b84b6 0x14d62c385348abf 0x13f229bc5610a6d))))) (q (q (q (q (w 0x168c2a444fd8972 0x167c28245498aba 0x1a2431880048e8b 0x18d434580048c63) (w 0x19bc31080048e8f 0x169e2d384a48c43 0x1d261e782e10775 0x13ba1d2c3a30749)) (q (w 0x144c0c184bb8976 0x1d1c1ed862c8a27 0x123a6c06d0e97 0x1d3e14d86398c72) (w 0x1d4614382890769 0x7e428785a309f5 0x7e425e84fe89f7 0x16642a1475389a6))) (q (q (w 0x168e2d1853e8a87 0x16a23aac4fd09a1 0x13be25284ef0b0e 0x12fc27847578306) (w 0x1d66091820a89e3 0x19b23adc3cf0535 0x197e331865f0722 0x14fa25ec4bd09a5)) (q (w 0x85c36444d38de2 0x12c427b453f8cc6 0xa32258c4dd038a 0x12dc270475d8a32) (w 0x77438a44b781f6 0xf6431841dd851a 0x3d410544e18e8e 0x24c318471581e2)))) (q (q (q (w 0xa1414483868ebf 0x1d8e12e861c8ec3 0x3ea3b2c03f0189 0xffc227445988b2) (w 0x152e2cf854a8ecf 0xad418b45418a82 0x1dae15783168ed3 0x12e625c856d0835)) (q (w 0x64215dc2850575 0x1bc42d0476d8246 0x10922d0c4a504ee 0x106a378c2850516) (w 0x1934002476f8852 0x1c5400246198c32 0x1238ac7610c9b 0x184a315c6830c56))) (q (q (w 0xfdc362477187ee 0x18d41ef86008ee7 0x49e07881268c6b 0x9e22d5c5610b55) (w 0x144c13c4775833a 0x162a289c4a3033a 0x37c05f458b8b32 0xc423bcc06d0eef)) (q (w 0x144a3bdc285050e 0x165424d45138226 0x78c0f482448efb 0x1dfe2cd84a683d3) (w 0x1e0607d800309ae 0x16ea3c1c145029a 0x1e1633886050076 0x6123c3c59f0b11)))))) (q (q (q (q (q (w 0x167c2b547898296 0x15ae23b841d0b12 0x80608481b10401 0x129e25484a70005) (w 0x12a60fc870f0935 0x178a2c4c16f02bd 0x195a387c215042e 0xe0232bc6810296)) (q (w 0x12fc2844381853a 0x1426089841c897f 0x100e07b840f0805 0x16fa3c5c2e70629) (w 0x85c13c45bf8652 0x1e3e19486a68f1b 0xed43adc3cb0eb5 0xf2c1e7874e876b))) (q (q (w 0x1d1c1ef86068797 0x15e231ac635000a 0x5d40c645798b0e 0x4d40c6417582e2) (w 0x161e0dd8238826b 0x18aa2bbc59f0aed 0x8da1eec74707ba 0xa241de4791897e)) (q (w 0x166c29d4793850e 0x166c295453b8a32 0x1e5601f86188a57 0x195632a819d0b91) (w 0x19523cbc177033e 0x4240fc45b78b6e 0x1e6615783848cab 0x8122b6c5990ad9)))) (q (q (q (w 0xc52093c127026e 0xb1c1c14599807e 0x1e7624284968f37 0x82a3cfc03f0631) (w 0x173c0024127824e 0x1dfc28c45cf8bae 0x1e0228cc28d0006 0x123bfc1b30372)) (q (w 0xfd423f40fd81fa 0x1e8e0e5820a8f43 0x9223d2c20d0405 0x103c20047a78396) (w 0x1ea61a283828803 0xf3e1e782e50775 0xe1a3d5c2e70621 0x12c407d479b8f36))) (q (q (w 0xef417f83b88963 0x1ebe0e584828f5b 0x1692388c71107e5 0xb5c28c47b18a96) (w 0x8cc23b47b385a6 0xb2c00947b5888e 0xa3439f85388027 0xcbc28c432b8656)) (q (w 0x1fc1d7432f8672 0xad41c3453985aa 0x4d609a81908e7f 0x15261d6854907e5) (w 0xb7c25a850d0a65 0x88424d45338006 0x117622e844c8f6f 0x38c06147b985c6))))) (q (q (q (q (w 0x1ef604780c08f77 0xa323dfc75503ed 0x15123e0c521063a 0xddc2d5c4a50b56) (w 0x1c1638286f48f87 0xa322d2c5a50949 0x16a425245218a42 0x1f1606380be8b53)) (q (w 0x1f0a2a2c5610a89 0x16b23e1c06504ce 0x1f1e252823d097e 0x16b4280c5170a01) (w 0x7ea3e4c4a503ee 0x19405747cb8a02 0x147c2ad858e8f9b 0x105a3e7c28d0916))) (q (q (w 0x48421047d18852 0x147628e828c8fa7 0x1c7620f871d0849 0x1416282859f0b49) (w 0x22c11e459f8476 0x1f5e04583ae8fab 0xa3228fc51f0519 0x15842a8453b8a76)) (q (w 0x1f6603281f68aa3 0x8e21b3c04f06cd 0x1bec13a45058a0a 0x12943d883ac8fb7) (w 0x1f7615a837e8f63 0x100a012c0250161 0x3dc20044038516 0x74607a81d08803)))) (q (q (q (w 0xd1a092c0f10249 0x3dc20243478512 0xade14282b6880b 0xd2a0e7c0f5039d) (w 0x3cc0ad434b8512 0x57e079815e82b7 0xba20aec0f302b9 0xa241a442e9850e)) (q (w 0xd36144834c8693 0xae2094c0f10251 0x3d40e642b9850a 0x73614382ec81eb) (w 0xbaa176c41308c1 0x104421e42eb850e 0x10f607985888827 0x10da0a8c0eb02a1))) (q (q (w 0x103424544378812 0xb7e13f82de88c3 0x54a16ec27f05b9 0x102421c415381d6) (w 0x10ee204843a8873 0x712245c40d0919 0x3b40e041c581da 0x116e205845a8383)) (q (w 0xcf219fc281067d 0x3a408d433d8502 0x46607481188237 0xaaa156c27d0559) (w 0x3bc1fd42ab84fa 0xfe607783f887f7 0x1bd21fec0ef07f9 0x97439e448d87ca))))))) (q (q (q (q (q (q (w 0x1bd613387cc8b13 0x14ca0e1c0ed0385 0x3ac3c1453384fe 0x1e0e13f87b28e7b) (w 0x1522197c281065d 0x3fc00243d987b2 0x12ce259800281ff 0xa25ac4b50005)) (q (w 0x12b400144ab8956 0xe2578002895b 0x3ea257c4d701f5 0x136c07d44d789b2) (w 0x136e26e80fa89b3 0xa3207dc4df01f5 0x16b4252428d8a36 0x13362b084cc894b))) (q (q (w 0x158a265c5170995 0x166c29144dd8b36 0x130e2cd84c289bf 0x13a2271c59b09c5) (w 0x167429644e98b36 0x12ae2ce84aa8a2f 0xa3226bc59d09ad 0x164c256428d8b3a)) (q (w 0x13662c984d8895b 0xa28dc5930a39 0x160c26d40038b06 0x14762ad852689b7) (w 0x12ca291c55b0a61 0x156c28f44b38ab6 0x12d628684b48a3f 0x12078c0f10009)))) (q (q (q (w 0x3dc00241018202 0x39e073800481ef 0x12079c0f30009 0x18dc002450d8c4a) (w 0x14b630080048a4f 0x12298c63d0009 0x191400245498c8e 0x15862f380048ab7)) (q (w 0x122b1c64b0009 0x189c08340058b6a 0xfee14183fa820f 0xff21fcc28307f1) (w 0x101c1fd43fd8506 0xfe620383f887f7 0x18e21fec40707f9 0xa2c20045838d1e))) (q (q (w 0x101620784048803 0x39a07bc28b01ed 0x9ec28640e78c46 0x1436346852684f7) (w 0x14b2083c68f020d 0x1a4429845278c0e 0x14c634c85488a5b 0x15822a4c6970ab5)) (q (w 0x1a6c2b1455b8bde 0x162de80048ac3 0x1f0a2b1c3e70de9 0x94413a459387ce) (w 0x10bc21887168b37 0x16b6385850e8b3b 0x120a2dac4b309f1 0xc421b0c47f06c2))))) (q (q (q (q (w 0xb4418a45bd839a 0xa9414f85188bcf 0x17be2d68278853f 0x180613c86fb0935) (w 0x2ba311c1b10f41 0x9d2312c703097a 0x16b413a46278a2a 0x135c2b884368c6f)) (q (w 0x18e602880c28ae3 0x18f625a85290559 0x1916220816508b5 0xa6a19ec53b0679) (w 0x11da1ebc3d507ae 0xd0c1b3453b87ea 0x12dc2c04367891e 0x191e06d82748b03))) (q (q (w 0xe12325c34b06fd 0x88c102468d80da 0x126c0ef84608d1f 0x123c1a1847c8deb) (w 0x1bd637a8494891f 0x702248c49108fd 0x155c1e346fb83de 0xbcc22043c78a36)) (q (w 0x12dc2ba42fd85fa 0x109416484208883 0x155e04882448593 0x92412381e5039d) (w 0x196e2d6865a8f43 0x192a3d9c2a306e1 0xeea325c2950566 0xbac1dd47c385a2)))) (q (q (q (w 0xf441e6829a8f9b 0x13642758150879b 0x13ae0df847487a3 0x1f7e19d805d06f1) (w 0x11c222ec2e508b9 0x1eca3f0c5a70b16 0x1ec05f47b3866e 0x16ae2d587b28fc7)) (q (w 0x107a3d9c1cb0489 0x5cc0ad47e5856a 0x6ac26b84f282b7 0x1d7429582de8357) (w 0xdc400782ac89e7 0xac418847e786ea 0x1fae166871c8fd3 0x12da3f6c28d0a49))) (q (q (w 0x10623f7c1a3034e 0x2ca218c431021e 0xa7420b47f180ca 0x8418b47f388c6) (w 0x1fde032848c8feb 0x1fe614982af0b79 0x7023fdc2d10631 0x147c2c741c189ee)) (q (w 0x1ff60a7844689ef 0x9e23f5c7eb083d 0x165c287849b08ce 0xdd23ffc5a70e16) (w 0xe943464801866e 0x200e19b83708d1b 0x1b8a402c73b0489 0x14dc2bd4807855e)))))) (q (q (q (q (q (w 0x202619285208af7 0x125a327c3930c9d 0x9642f5480b8a7e 0xc7c32e480d878a) (w 0xbec1ac81dc901f 0x27c04e812f02d2 0x27e128865a813b 0x5a6335831f0cc5)) (q (w 0x9220eec2210cd9 0xecc18c42fb82b2 0x20c04384b486b3 0x6540cc84ae8cb7) (w 0x21404484b29023 0x6540cc80fa9027 0x91c0f28248902b 0x205e048824683cb))) (q (q (w 0x11f21ecc3c507b1 0x20661ff836506ba 0x206e09a81290321 0x64240ec0190a65) (w 0xc5a21ec18f087a 0x168c3be481f807e 0xec42a083709043 0x113c18082e89047)) (q (w 0x13dc37a482588a2 0x1bd6130870289ef 0x18060cf84290c01 0x106e24d87130835) (w 0xee2389c2b10535 0x1364297475b8eb6 0x209e27d827889b3 0x120c23e81e701e9)))) (q (q (q (w 0x85427d82749053 0xae227dc4a304a2 0x20ae1c38383058e 0x120a416c3450905) (w 0x79e1a2847d03ce 0x120a417c1630f01 0x3d61a281e701ea 0x18b20f3c1230411)) (q (w 0x3c40c8483180e2 0xa1c3cf483381e6 0xfc419479f850a 0x18d41ee88358f3e) (w 0x209e10a8826906f 0x107c21281390249 0x11440ad844c824b 0x113607a853082b7))) (q (q (w 0x20e631a80710e95 0x14b441dc2b50849 0x3dc00280f10a26 0xec01087950e96) (w 0x36c10a85138c6a 0x138405d87930e8e 0x18d41ee88390c3a 0x20e43a685ce9073)) (q (w 0x85c2b0474d8c6a 0x1d1c06e85131073 0x1d2c3b0803b000a 0x1d341ee861d0c6a) (w 0x1d363a6874b0e2a 0x20f63a680c30c69 0x156c31080d309f5 0x44c06087bd0126))))) (q (q (q (q (w 0x187421280d38a5a 0x34a27dc0f101ee 0x173c02884fb056a 0x1864038861d00da) (w 0xa14143831281a7 0xacc14d40d381a6 0x1d2c06983dc8627 0x138441b8635107a)) (q (w 0x492069c74d0e8e 0xb9c22844fb856a 0x15bc20e83f70c82 0x128c12882390a0e) (w 0x141e08981bb01ee 0x14b21acc359070d 0xd6414e82b50a0e 0x1c5430e80f50a62))) (q (q (w 0x156c07b862101e6 0x1ec049808f0c32 0x34c05b84e10ec2 0x1e0205bc635106e) (w 0x11d207ac115021a 0x13a425741158376 0x9f43f682aa86b3 0x13860cf882684fb)) (q (w 0x13d430e44e98226 0x11d2283c635016e 0x13c40bf44758f0e 0x186427485ce8e97) (w 0x20dc251805100da 0x141c31a80d3018e 0x141e0dd81f489d3 0x2dc31a84e90189)))) (q (q (q (w 0x10443f286cc89d3 0x3dc092440f881e 0x20dc27a852d056a 0x2de05b863509d2) (w 0x1e021bdc37b062d 0x1522141c283080e 0xe1205bc3dd016e 0x85c28944e98566)) (q (w 0x31c38a85610c3a 0xf7406980b90ec2 0xf6c3168635016e 0x1cec10140b78e8e) (w 0x34e1af83488173 0x11421edc1130d85 0x1c1a180c44f0602 0xf6c33143dd8066))) (q (q (w 0x144e032837487b7 0x18d6304831f0c19 0x1b620b4c1690cb9 0x18d430a46cd863e) (w 0x1d363c884a48c6b 0x6223c8c0930491 0xc7c2a447ed81e2 0x20de18f8670904f)) (q (w 0xada41ec2610a4d 0xffc21042b78592 0x210638d854e907f 0x210e0ab845f089d) (w 0x5d60aa8175048d 0x18ac00283210e8d 0x1e3e190878e908b 0x16be2fd83290b5d)))))))) (q (q (q (q (q (q (q (w 0x1e7c3c7c78f0009 0x6340d687471066 0xe43c74847907a 0x20f44238747007e) (w 0x19323c7c25f0c32 0x894111878f020e 0x193641e876300d6 0x18823c7c10701e5)) (q (w 0x55430c484784b6 0x88c12f878f108e 0x8963268763044a 0x1c52326c76101e5) (w 0xc7c35e484980e2 0xe842e5484b8d3a 0xe4002484d8bfa 0x21460388762909f))) (q (q (w 0x2144429c7150ec5 0xef43d682ea90a3 0x24c3c980f285d7 0x91e04982468f5b) (w 0x209242ac3f70ccd 0x10a4234482582b2 0x205a42cc19f10af 0x11437d481784b2)) (q (w 0x137c25746fb83aa 0x217616a83ae90b7 0xb3616682c70dfd 0x16a237fc59108c1) (w 0x158238dc3f70e36 0x176a42fc5cf072e 0x217c35986ad0742 0x1ab638a862c8bb7)))) (q (q (q (w 0xc520e8c1d10405 0xec20e6c293039a 0x128c16a83f71082 0xa4c41286928527) (w 0x1a6429683370546 0x1a0c30e87af0246 0x18b412e82890f3e 0x1d7c42980f101ee)) (q (w 0xa4e084807b0126 0x1e7c3154699818a 0x37430646b381e2 0x19722d8c7390b62) (w 0xa2c20247158066 0x1ce614480f0880b 0x144a3ebc3e50fad 0xf84400451387ce))) (q (q (w 0x14e61f185389003 0x921b3c3a306cd 0xf9439a402587d2 0x1f7e1f387de8e6b) (w 0x1bd21f3c3e70fe1 0x3bc14146f587be 0xa06140833c8507 0x16aa13fc27f09e5)) (q (w 0xf84411433d87c6 0x3d607480f489e7 0x13822cec4090b39 0x97c30044e184be) (w 0x1806083873a8b57 0x1cd21b3c3d506cd 0xf84401426384c6 0xf9e13383e687c3))))) (q (q (q (q (w 0xda0b9c17305d9 0x1be2176c4ad098e 0xcdc1ec44c785ce 0x1cd61df83b887b3) (w 0x10623f8c16d0e2d 0xae41c2480387ee 0x7360e682ba8573 0xb2420942bb903e)) (q (w 0x20841bb44218842 0x128e25182a30852 0x2fa40fc03d062d 0x110421c482180d6) (w 0x210607880b89047 0x214e36b84290dbd 0x111a15bc2b70849 0xcdc238486185aa))) (q (q (w 0x71e0e3860090c7 0x142a432c10701e1 0x10a424b450b89b6 0x21a61a2847c90cf) (w 0x1cd2101c1230405 0x1642544735865a 0x7da254c21b072e 0x4f405c486b8376)) (q (w 0x1c0c29b830c90db 0x21c603e85f290df 0x21ce34f82d50d69 0x19a2438c08b10e1) (w 0x18c243ac6590296 0x21de2ad8747078a 0x1792283c25b0a0d 0x1292040c0810116)))) (q (q (q (w 0x44c36d474b8e96 0xbdc28c48798cda 0x21ee03281f88a33 0x60c0bf8017105d) (w 0x141612d850490fb 0x162420c84850c45 0x165c27e856d092e 0x21fe0cf82768c47)) (q (w 0x3ea440c1b903f5 0x77e206812d03be 0x452441c0330d3d 0x32c3084115866e) (w 0x85c2f748858bbe 0x221e05b870a8bdf 0x23440248898a1e 0x223600b81529117))) (q (q (w 0x60a05cc1230171 0x1622446c17f111a 0x2408d488f8216 0x9e2448c17f0302) (w 0x3408c48899112 0x86410884b69127 0x48c43684208423 0x843c542198e82)) (q (w 0x12bc27188908e83 0x224601e843c90db 0x842f348958246 0x12bc27181188bcf) (w 0x20263f78808912f 0x1a6244cc5790885 0x21c2534187830e 0xf7c06786368d33)))))) (q (q (q (q (q (w 0x120c1b0834687bf 0x18de03084a686c3 0x840c5c1410315 0x122e1aa848a9137) (w 0xfe244ec4e3095d 0x96c2c3489f8ace 0x2286173815a8b0f 0x106420e82c10875)) (q (w 0x1a660418698883b 0x16c31b48a3895e 0x96c0a5874c8c6f 0x229628782728e9b) (w 0x122e239848b08ed 0x12dc26e859107f2 0x9c25948a7895e 0x50c0bf48a9805a))) (q (q (w 0x11a416284389157 0x1bfa21cc16702da 0xada37fc4b706ae 0xfdc23b48ad87fe) (w 0x22c610f8458915f 0x81a3e9c13d0fa5 0x72424842078212 0xd5c23048b387fe)) (q (w 0x116a45ac4970936 0x15dc22345818b02 0x98a45bc3f70b4a 0x22a440a48b98066) (w 0x179e2f384449177 0x71245ec2170bd5 0x63c30c41c58b6a 0x84084817b0b6b)))) (q (q (q (w 0x1240e248bf8326 0x69413c41c581da 0x158a461c2131183 0x9523dfc0650f7e) (w 0x142e0eb82558a16 0x1a94462c31f0db9 0x23261518508918f 0x632465c20f095d)) (q (w 0x1c54301418d835a 0x1c3c0ee85d2835b 0x174612f85d083bb 0x4760d7811d031d) (w 0xeb22e9c19f0b41 0x14ca387c55106d6 0x44c3ab471585e6 0x1c0c38786248eaf))) (q (q (w 0xc7c370470f8e22 0x233e12f8652919b 0x1c3a468c25f0c31 0x4840e8470f8116) (w 0x1034204849483a3 0x424106820891a7 0x198246ac18304f2 0x107a355c6ab00ca)) (q (w 0xab246bc28b050a 0xbc41d748d9857e 0xbc61e185a50a96 0x1b7a46dc08b0cb1) (w 0x132403446578cae 0x13260cf85ee80d3 0x237640884e30235 0x1412052c0970149))))) (q (q (q (q (w 0xc7c33f48df8376 0x85c1c8849a91c3 0x22f645e85fc91c7 0x239632e82170d51) (w 0x19c2473c8390c39 0x3542f848e191c2 0x23ae06a809e91d3 0x1adc31786870e2d)) (q (w 0x1b4434a87168d0f 0xc7c31546958c86 0xa8c1fb856a8e2f 0x1f560a587d48ad7) (w 0xec21e2c3c50a71 0x1e3a16dc08905b6 0xf142f6416f82de 0x44c40143c58cfa))) (q (q (w 0x19fc43386808a73 0x18041b048678cf6 0x19fc0a586dc8c03 0x33c06d85cc91db) (w 0x180607b86008b9b 0x1aa2477c2a30db1 0xc7c478c5d90742 0xe8434046f38de6)) (q (w 0x1bcc1f948f38baa 0x1b3636686a28de7 0x1f7247ac35b09ed 0xad420787eb0e72) (w 0x1b82207c421082a 0x4140e846e78dce 0x746208841e820b 0x10a4208c70b0ef9)))) (q (q (q (w 0xc9419388f4883f 0x1c2c388870d0b2a 0x3cc228477d8852 0x10a412d84108fbb) (w 0x14b42b086210a92 0x23de05d852691eb 0x173a47cc06d0b9d 0x3a40ef48fb80d6)) (q (w 0x8e612d823883bf 0x8f211dc25b0475 0x96c11a423d84b6 0x8de12d8236846b) (w 0xb6a39bc25b0e6d 0x1c429342db87ca 0x1dd612f877487cb 0x208a461c25d1185))) (q (q (w 0x99c3df48238812 0x1d5e13287568f7f 0x1602264c2650991 0x96c3e345818816) (w 0x17be12e85ee8f8f 0x1dfa07cc0f90871 0xfa41ee443981da 0xfa612d859e87bb)) (q (w 0x21ba04fc25b013d 0x234c27b459f87c6 0x1dfe133887a89ef 0x1ca2435c25b10d5) (w 0x99c3ec472984be 0xf8e1f1885c8fb3 0xf7a3eac25b0fa9 0x9a41ee43df84c2))))))) (q (q (q (q (q (q (w 0xd7c14b87cc84d3 0x1af21a4c2eb0692 0xa2423e435f90ae 0x1f36091842087bb) (w 0x19ce33983910ced 0x2e2001c0030381 0x9f20e0c1230de2 0x17d213ec4190022)) (q (w 0x4e4207484d909a 0x8e209cc7e51076 0x13c439b440f80fa 0x1394000811a8fcb) (w 0x217607684d70386 0xd7e35c835f0d7d 0x1b8435883910d8d 0x21be33986808d63))) (q (q (w 0x16aa0aac1550f1d 0x15242e785ab8442 0x67c0bf487b8a5a 0x23fe06e884e91fb) (w 0x30a480c0db0b9d 0x240e063806b11fe 0x149a482c06f0d59 0xe43dd4907819e)) (q (w 0x18ac3cf88328f77 0x149c194884f063e 0x240c480479f84c2 0x15243cf88d09207) (w 0x216422984a08f3f 0x161424283bf0496 0x1c2c38687110b42 0x1862485c19f1213)))) (q (q (q (w 0x1d2414d487b90f6 0xe842e7490d855e 0x964445487b90f6 0x17342e585d71117) (w 0x172e43d80d501b6 0x14b22ebc20d1081 0x1e7c30c819f1212 0x1ab4037862c90f7)) (q (w 0x1be2e5887b0722 0x179430382591009 0x35406385cb1042 0x149a2e5c06f019e) (w 0x2342ad46ad80d6 0x33c2e5852710f7 0x1be2a4806f01aa 0x87c10e840b0fe1))) (q (q (w 0x216419286eb0dda 0x143c2c2856d0e52 0x10a438585a70ba6 0x18644858399073a) (w 0x2fa2e5c79f0a5a 0x36c2e785270d5a 0x1fc62e580c7019e 0x8e2356c6ad0b9d)) (q (w 0x12fc3c281830402 0x834136831f09e2 0x3740cf841f094a 0x30c2968021019e) (w 0x36c35680c700f6 0x18641f88527019e 0x1bc3f885cb019e 0x215a037c5490f3e))))) (q (q (q (q (w 0x1fbc25b85a102da 0x87c10e835b0a42 0x1bac376841f0e1a 0x169c2b685850852) (w 0xc9c385859511a6 0x173a100c711064a 0xe441d0862d120a 0x8063cf852d0402)) (q (w 0xc54168872f09e5 0x35406785e48743 0x13ce067860887e3 0x18422e5c3d30771) (w 0x240c03745e5819e 0x152410089070402 0x93c25b406f8ac2 0x1bae1e985fc8d5b))) (q (q (w 0x16b612f85ad0ee9 0xd2c14a835d0571 0xa742de42b99056 0x3b4077847686bb) (w 0x1c2e19b88ae8b7b 0x92422882870e75 0x87c460470d82b2 0x1f763a887dc8f3f)) (q (w 0x156a3f8c0d510f5 0xfdc43048af81aa 0x64409d81549183 0xa141bf4155831e) (w 0x1ac11449038512 0x3c439d88410416 0x1faa420c10101fa 0x3dc41d41d183a2)))) (q (q (q (w 0x67c23447eb81e2 0x4163e981049077 0x1eea3e9c9030fd5 0x3f4210490580da) (w 0x242e07b80f11213 0xc4e37189030625 0x243e14582891051 0x1b12279c4f30d3d)) (q (w 0x1140e14911819e 0x182e067860a9227 0x19da488c9110c25 0x13bc0c24915863e) (w 0x1ad2277c0b70226 0x212c35a460b8c16 0x1ad445c860c922f 0x17d4064860c9173))) (q (q (w 0x1d4c05743f187e2 0x8742574753816e 0x246e06a85f29233 0x9e248ec19f04e5) (w 0x97c43f491f83ba 0xe06196838090ff 0x1de200fc01f02b9 0x245433f415d811a)) (q (w 0x2312490c6710ef3 0x3cc12148c585aa 0x231418649238e76 0x2dc03748c5816e) (w 0x24960c987ec80df 0x19aa311c2170c45 0x9e2493c6d90226 0x13243634925924a)))))) (q (q (q (q (q (w 0x185a494c0b70d92 0x248a495c6c9019e 0x2dc3d8492384b2 0x2be05b80ae8f63) (w 0xdc2059c0b70165 0x2dc1f94371816e 0x2c605b80b087e7 0xeba05ac0b70169)) (q (w 0x2dc1d643af816e 0xeae05b83aa875b 0xde21bbc0b706ed 0x2dc1ba4379816e) (w 0xec605b83b086eb 0xc321b9c0b706e5 0x2dc383430d816e 0x1c4605b87108e0f))) (q (q (w 0x1c623e4c0b70f91 0x2dc2524719816e 0x169e05b85a6894b 0x1c0a2d2c0b70b49) (w 0x2dc2d44703816e 0x1f1e05b87c68b53 0x1302312c0b70c49 0x2dc3f344c1816e)) (q (w 0x1c6e05b871a8fcf 0x27a3f0c0b70fc1 0x2dc282409f816e 0x17be05b85ee8a0b) (w 0x16823a6c0b70e99 0x2dc45b45a1816e 0x1d2e05b874a916f 0x1d5a387c0b70e1d)))) (q (q (q (w 0x2dc1784757816e 0xfa605b83e885e3 0x23aa379c0b70de5 0x2dc26448eb816e) (w 0x174e05b85d28993 0x1df246fc0b711bd 0x2dc20f477d816e 0x23d605b88f4883f)) (q (w 0x16b2208c0b70821 0x2dc10045ad816e 0x1ffe05b87fe8403 0x1c0a05bc0b70e09) (w 0xa2c1ee47058aa2 0x24b604a879287bb 0xe6e1cd839f0a41 0x83405cc0b90c31))) (q (q (w 0x24be43f8275073f 0x20ba498c12d02fd 0x10c00d800d025a 0x2cc05881830302) (w 0x20be0ed84d509e2 0x208a372c14b0dc9 0x24c443648238266 0x9e441782769263)) (q (w 0x13c446a482f8a2a 0x93413948d58a2a 0x52425980fb041e 0x60408581110286) (w 0x97428a84f10306 0x24ce25e870284e7 0x221c4524935816a 0x174e12f85d2914b))))) (q (q (q (q (w 0x1eaa49bc14b0f8d 0x152c1d842c7858e 0x24e607882088a97 0x1ec249dc1230849) (w 0xcdc1d8493d866e 0x25060dd867e927f 0xde21d6c3370759 0x166c2fa4943866e)) (q (w 0x35c2d649458cee 0x16b60ac892481af 0xde20abc1570319 0xdbc186418d8a8a) (w 0x16924a3c537016a 0xcc05a447588ea 0x2d418583789293 0x189c252430b8762))) (q (q (w 0x252e18f868a8c4f 0x1c4a4a6c5790b51 0x1c4e18a831705c2 0x12c23d5c2b10f55) (w 0x4c42b844b183ae 0x7b60f6841c8ae3 0x45220ec2d50761 0x194289886b0926)) (q (w 0x162c2a185530a02 0x1e0208ac3370a9a 0x8ec00b8007028e 0x1c0c25e86250162) (w 0x8ee12d85a50e8a 0x124e1c5838f0a41 0x9d40d081a51231 0x2541dc41a184ee)))) (q (q (q (w 0x20f4064859a812b 0x20f42d241a5814e 0x1e062a287028aa7 0x1a02223c94d088d) (w 0x22c33f494d842e 0x1f2c252494f8d7a 0x25460dd87c68f97 0x1da24a9c24d0fdd)) (q (w 0xd4419f4955807a 0x3ea19fc37706f2 0x228c0584351849a 0x1841078213049e) (w 0x1c1c44485a109aa 0x93425748a3894a 0x255e05686370472 0x18943e486991195))) (q (q (w 0x129425f843912ae 0x84c014802f1197 0x9dc13c88a3049e 0x9d2451c8870a1e) (w 0x4ac09781f5045a 0x2566133852692af 0xc324adc0c70185 0x32c306495d8066)) (q (w 0x1b0a065c5cd0bba 0x1cd41ba45cd8ee6 0x1cd62d385430e22 0x18523b9c2a31285) (w 0x97c3274943833e 0x1c0a327c5d1119e 0x67c35348cf84be 0x258615a862c92bf))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a131c93304c5 0xb1441149638ef6 0x7a43c7482388d2 0x256449a478f826e) (w 0x20d42934935814e 0x20f24acc62b11a2 0xdc24acc959014e 0x5c43c74965865a)) (q (w 0x127c23f41718f4e 0xa243d7478f8396 0x1c9c3d3c0f301ee 0x1ebc07b878e8f5f) (w 0x82c0b887b28f1f 0x1fb20b8c1cb040a 0xe44380423f847e 0x1ece1c883f28f5f))) (q (q (w 0xa5614a83410eb5 0x155a3f6c19f11d9 0x994392455784b2 0x166e12d859a8e4b) (w 0xa5247ec25f11f9 0xa4c41e42958532 0xa6625189588527 0x2da251c25b11d5)) (q (w 0xa1448640b784b6 0x99e133875291d7 0xf42083c1071065 0x10242b843d181d6) (w 0xaee01f82ba8ae3 0x1b92387c25b0e1d 0x984417416582ca 0x1b9612f88d484c3)))) (q (q (q (w 0x1dda277c26509dd 0x85c3014753811e 0x5400481c48eef 0x158c3bf87d904a6) (w 0x1354280827507ce 0x22fc3bf42538a2a 0x23560108768905f 0x24361d8846f10c1)) (q (w 0x259e2ea82210d01 0x182434e808b0ce1 0x1076045841c8c13 0x25a64a7831f0c11) (w 0x202a4b5c1d50389 0x202e36386c90dde 0x19624b6c7770c2d 0x85c370494d929a))) (q (q (w 0x157c381496f8cd6 0x220c306455f8de6 0x1aa447885aa8de7 0x220e35186a70bb2) (w 0x15ee430857b0619 0x23c630a80330d4d 0xdc204bc0970145 0x34c1de40a38546)) (q (w 0x8427740d38776 0x11dc0d88758877b 0x25c623583f50806 0x1a9a359c6b30e45) (w 0x19430848ef91de 0xb0c04e49738cce 0xb0e39d82fa813b 0xbee334878d0dbd))))) (q (q (q (q (w 0x1f421f1c70507c5 0x17b23c6c2a307ee 0x21c433a807f0102 0x21c612885f08103) (w 0xfa24a3c4bd128d 0x236c33049758296 0xa96152833e91b7 0x154c46789470a95)) (q (w 0xcfe019883d05aa 0x114213ec27d082d 0x152e0ac828b050e 0x84c40888ab095d) (w 0xac27748ab841e 0x17c44049778292 0xd0c1d183829103 0xe8e06885f48687))) (q (q (w 0x25e633e83f70cf5 0x206a42ac8550cd1 0x52c392497b807e 0x25fe276815292fb) (w 0x7e24c0c9330161 0x159c108841106da 0x16a42b7841907fa 0xa6a108c4a50a02)) (q (w 0x24da14dc819059a 0xec2166c07b0362 0xde21b6c3370116 0x136416e472b8e56) (w 0x136620582f502da 0x1adc36988630d5d 0x2222357c40d080e 0x16ac2ee45b78b6e)))) (q (q (q (w 0x56e171815a8b57 0x3ca369c1cb06c1 0x67c444481992c6 0xb3c09f841290c7) (w 0x9e441783e6827f 0xb3e28a84d50a02 0x20be21483910821 0xb3e16785470a25)) (q (w 0x124b0c961062d 0x1da206cc8f901b2 0x48c15b403f807e 0x61e0c3824892c7) (w 0x18fa4c1c2930415 0x261607580ef10c2 0x198c2ee84a90d91 0x1b141f1869e8953))) (q (q (w 0x8841cb829887c7 0x1c1c2bc85e68533 0xf043e045e78b52 0xe6e18d839b0e22) (w 0x21431280470761 0x11623e0c7030aa2 0x17418542f985f2 0x78c3ac430b8672)) (q (w 0xce60f3806e83c7 0x1ba22cc2c50ae1 0x8bc3e449878246 0x1cda4c4c6250c4e) (w 0xb443da498b8f2e 0x172c1e9832d0776 0x6dc19a84768f6b 0x15f42bf84a70a36)))))) (q (q (q (q (q (w 0x4c4232845b0b02 0xb0400c800b02d6 0x13c440181850e96 0x1e1c2d4856f094a) (w 0xfdc22382f50b4a 0xfa4137874a836f 0xf041e1875c866b 0x1196416853088b7)) (q (w 0x1b0c36384290951 0x34a254c6c907b6 0x120c29840d38126 0x146e46b86908907) (w 0xeba2bfc58b114d 0x4f403c43af860e 0xa9203cc13f0826 0xcc4c040018002))) (q (q (w 0x4fe02c85ce827b 0x1b72152c0cd0b8d 0xb5c1d8458190a6 0x21418542d78112) (w 0x19fc3e8867a8617 0x6ec0be87ca905b 0x14c2132c26512a2 0xd1429847678ece)) (q (w 0x7260e48530868b 0x14c223fc47f0a61 0x1204298447d88fa 0xffe1ff85308903) (w 0x14c2202c46b0809 0x11ac0e7447b88f6 0xd2e235834a839f 0x14c21a6c46b0699)))) (q (q (q (w 0x72c298447988f2 0x100e23584028397 0x14c23d1c7a30a61 0xd9c298448f891e) (w 0x192e235864a86cf 0x14c2371c6e30a61 0x21a429847cb900e 0x1c9e3938530900f)) (q (w 0x14c2248c4910a61 0x1ea429848299052 0x214e45985308f53 0xae21b0c3610a61) (w 0x11ac08242b988d6 0x1c863908530820b 0x14c2189c3130a61 0x243c29846238c46))) (q (q (w 0xd26235834890d3 0x14c2300c6010a61 0x20fc29843dd87ba 0x1e3e3c78530907f) (w 0x14c23d3c7a70a61 0x11ac3d0417182e2 0xa6e14d85308f43 0x14c2357c46b0d5d)) (q (w 0x1b4c29843438686 0x14c645685308da7 0x9da069c46b01a5 0x12bc127823502c2) (w 0x1454109820f03de 0x1cb433f4235897e 0x1aec0a588fc88d7 0x11fa396c6750d7a))))) (q (q (q (q (w 0x243224fc0f7093e 0x1c141d848ad85aa 0x21242418763065a 0x1d7c31582d500f6) (w 0x24c41a88250c82 0x189a382c73b01ee 0x18743b1821501a2 0x29c15c83e511f2)) (q (w 0x1c14049883510f6 0x3f407b84210496 0x3cc39d824301e2 0x2ee05d876087cb) (w 0x2ec40d81d11205 0x21241f2828501ee 0x74610a87c88177 0x1f242a885791159))) (q (q (w 0x23e410a87030b52 0x9043b0848300a2 0x18ac03d80bb0282 0x20d441286410ebe) (w 0xf9414480f70126 0x2ee424861d04ba 0x14b410a86550849 0x1d841fb805111f2)) (q (w 0x5040798447050a 0x7ac05d82d50f42 0x18ac2d384fd01ee 0x1e82120c25d106a) (w 0x2ec12086310f5a 0x74447c424183d6 0x6c439d876100a2 0x120c14480f283a3)))) (q (q (q (w 0x2ec12081d10492 0xb0a0e8c0f704ba 0x2ec0e886410a96 0x74610b86e88177) (w 0x2ee05d88490c39 0x2262120c9051089 0x19ea1f2c5a907ee 0x200a212c67d0e36)) (q (w 0x1cb430c46558852 0x1962382c1090246 0x1cb633e867b0a72 0x1d1a3d6c3271011) (w 0x163424548039202 0x206e0dd87c89013 0x2d243dc1bb126d 0x1e044004899805e))) (q (q (w 0x200600c893e8f03 0x11f2240c1b10901 0x764001447d865a 0x17b406a86768007) (w 0x1a044be86da8bdb 0x1dfc2838604915b 0x15d40f6848a9167 0x84c26d84b70b1a)) (q (w 0x14fc4a241ed841e 0x85c3ed849691af 0x7dc44981f48fb7 0x198413186029127) (w 0x241c34549038cb2 0x9961328934921b 0xe8e2e780db0745 0x243e36180d50bf1))))))) (q (q (q (q (q (q (w 0x1f82240c4850901 0x1f9a4a2c33106b6 0x23fc3a34981866e 0xa3c209851a91ff) (w 0x1406e87468827 0xade07b82b68a37 0x862269c4d30ee9 0x1e5415b498d81ee)) (q (w 0x101448442b78e46 0xade30c86f1056e 0xadc08f841301e1 0x18aa08fc619082a) (w 0x1d7c49f864105aa 0x85c13a42b780f6 0x6360c6870284eb 0x1ffa209c0510f89))) (q (q (w 0x1d1a484c2170722 0x218c33f498f920e 0x25643fa87069323 0x149c0288993860a) (w 0x265e0678746932b 0x6324cac527132a 0x18b24ccc30512b2 0xcb44cc499b86f2)) (q (w 0xdf414e80510c5a 0x218a4cac9951333 0x26524cec61512da 0xa740c6499f9062) (w 0x104070855a9343 0x1d40c980050136 0xfcc13c86470eea 0x168c28a84cb0aba)))) (q (q (q (w 0x4c18783730a8e 0x1ac1968051053a 0x256441a861901fa 0x36c4cf8393060a) (w 0x23ec144873b0f4a 0x12009c9950e72 0x1864009873101ae 0xa2439d87a5106a)) (q (w 0x4e4ca873911f6 0xa7400284d306e5 0x4c18a83110076 0x20d430c832d00a2) (w 0x1e9406d899f0726 0x1ce447d82890e76 0x1cc009c747132a 0x186408984e08083))) (q (q (w 0x23e441a861d0a5a 0xa2402885490fd6 0x10602089950026 0x1ce14b82e1068d) (w 0x3fc07e81010c01 0x1b414482e7069a 0x63203ac9950082 0xcb4182895906ba)) (q (w 0x1b4039862d00a2 0x1ce03a89950082 0x8401d898b0c41 0x186406087910137) (w 0x67404f40d7906a 0x35c31080e3000a 0xecc30c80f30f22 0x20d432084a509e2))))) (q (q (q (q (w 0x1cc03a82890e76 0xc144ac89950082 0x156c06f80d6800b 0x190425284f1000a) (w 0x1cc1d980f30e76 0xc144ac804100ea 0x266a002c9950512 0xcb4028829d06fa)) (q (w 0x1ce0a584ee8083 0x1600289990621 0x1ec04688770f61 0x1d63c882490c62) (w 0x4bc0c682a90871 0x1d5c31681610292 0x1cc401080d909de 0x1040fc81fb062e))) (q (q (w 0x1c0c2d3854509fa 0x14408980750c42 0x4c002861d065a 0x3cc13d87470e76) (w 0x20d430c850d0512 0x161828959132a 0xc144ac89a10249 0x13ec316832d00a2)) (q (w 0x265441a80050a5a 0xdfc002c01301ee 0x1062c183a48027 0xf3203ac5830e39) (w 0x160c346409f8b06 0x3662c183d681af 0x1d6a071c5830769 0x160c47540ff8b06)))) (q (q (q (w 0x6762c18312824b 0xa6a170c5830e25 0x1eac04f429b8b06 0xc4e0f88888813f) (w 0x1f2a1a3c4270f39 0xd1417380e3058e 0xd361ff8218858f 0x3c21aec251081d)) (q (w 0xb8c3a743738a96 0x2c2158c2850562 0x1282171c0290112 0x22221b2c36507aa) (w 0x11da1bec1a9019a 0x1d3a1bfc4170702 0x544b54381891e 0x158c1f381fb0efe))) (q (q (w 0xe4e13d84d50a02 0x1eb21bbc30906ed 0x9341cc83a584f6 0xf0c1e087ce8767) (w 0x164c31643b584f6 0x11fa15ac29d056a 0xa6c2744347868e 0xc021e6c7610e9e)) (q (w 0xffc24783cd0c9a 0x21fc4b786268603 0xf3612f88870a1e 0xf5635388e510c5) (w 0xf5e30e84c90dd1 0x9ec018802b094d 0x8b4121867e8057 0x204401581850282)))))) (q (q (q (q (q (w 0x17bc0d8804503ae 0x1b844b781f903ea 0x1b44321866b124e 0x169c27e83d507ae) (w 0xf3412585a90976 0xb40bd83928057 0x97c38384a51112 0x2c31e403180ca)) (q (w 0x6341c78015010a 0xcdc3c087070c4a 0xafc24a408584f6 0x19da0ebc42f082e) (w 0x704468439380de 0x2ee05d86188383 0x103e423825f107a 0xbac2b583370d11))) (q (q (w 0x6c40e586410526 0x1a14348854b0212 0x24e410482050512 0x103c0e08959060a) (w 0x1522149c84711a2 0x20c447d852d0532 0xa4c02881c10ac2 0x150415b41c1907a)) (q (w 0x1d7c39186d30ee6 0x1440ff88f701ee 0x21440538959060a 0x20f442380930382) (w 0x5c02980028527 0xde43858471000e 0x150c2c5830d10c2 0x153c2a685350af2)))) (q (q (q (w 0xadc19b82d507ee 0x1d7c07385cf0c82 0x211c12e830504b6 0x9ec4ac82a3107a) (w 0x8941828403104a 0x20f442380930382 0x260a001c959082a 0x211c14980030396)) (q (w 0x97c1ec86528007 0x2144327405381a2 0x3460e08225107a 0xe12f80030c31) (w 0x19442f480d100a5 0x704112825f0ba2 0x211c046809300f6 0x258c2964053907a))) (q (q (w 0x21444ac830501ee 0xe0018053107a 0x214400180f70da5 0x18b441e88470126) (w 0x18b2001c83d10a2 0x211a029c83d10a2 0xb542bd40d18f4e 0xfdc15182eb0c62)) (q (w 0x3cc320852d0512 0x14c0018959060a 0x97c010811f0282 0x211c0ac883d10a2) (w 0x7a442340d181a2 0x3440aa80030382 0x1e32068c1c1108e 0x126c0b885950ad2))))) (q (q (q (q (w 0x256414c842900a2 0xc0e0820d108e 0x2342029c053072e 0x14c34d40d181a2) (w 0x152c34989630a5a 0x152439d85cf01ee 0x21444ac83050492 0x3440e08225107a)) (q (w 0x14e4688003108e 0x7fc0fe81871079 0xc42381c100a6 0x11fa001c76311a2) (w 0x5428c4053890a 0x1e0c2cf83ab0762 0x9ec19b8395071a 0xc49940d18006))) (q (q (w 0xb8c31b845a81cf 0x1c0c38884bd063a 0xa7a08fc00304f6 0x1d54057415584f6) (w 0xb3a0b8c00303ee 0x189a0c3c003019e 0x49a0e0c00308d6 0x33c363412782ee)) (q (w 0x1c6c0f9837883d3 0xc3c21e41fd8006 0x1d2a0ffc93b0246 0x16a425d87891176) (w 0x1692112c00304f6 0xfdc36e425b8006 0x97e001888684bb 0x24f2144c0030e21)))) (q (q (q (w 0xcb429d42938006 0x8a624882288533 0x5c214fc0030e31 0xade33f894f0376) (w 0xb3e16a864510c1 0xfcc0ec82c50769 0x165c2ae84990936 0x2bc0b884d1099e)) (q (w 0xc0c1430d8006 0x60600181808307 0x6120bfc00302fd 0xc13c41858006) (w 0x9de001827684f3 0x2ca057c003015d 0xc05840b38006 0x2d600180b48163))) (q (q (w 0x7e20fbc00303ed 0xc0fa41f98006 0x7ee00181fa83eb 0x1cf2187c0030e0d) (w 0xc3e443ab84f6 0xf6600184a4876b 0x1c0a1f9c0030b4d 0xc2d4440f8006)) (q (w 0x10be13d84ac882f 0x12d2235c27b0965 0x9ec1e3447184f6 0x124613d851e878f) (w 0x148224ac27b0eb9 0x9ec146449b84f6 0x129613d84a6851b 0x1892253c27b0955)))))))) (q (q (q (q (q (q (q (w 0xc01244ab8006 0xcf6001833c804b 0x196a256c27b1025 0x9ec27b44b384f6) (w 0x3d613d80f4896b 0x1c6a265c27b0b39 0xc3f044cf8006 0x1386001888c89a7)) (q (w 0x13a6001827b10f9 0x22a227bc0030b41 0x9ec31b450d84f6 0x10e613d84388a33) (w 0x22da28fc27b0d31 0xc3a545218006 0xbc600182f08a77 0x1df20e2c27b0389))) (q (q (w 0x107a2a0c27b0006 0xc436441f8006 0x104600184108a8f 0x247a2a5c0030ffd) (w 0xc492454d8006 0x15a600187b08a9f 0x24c2130c27b04c1 0xc497456b8006)) (q (w 0x15ee00188888af3 0x8ea139c27b04e5 0x9ec465423b84f6 0xc3cf45838006) (w 0x68600181a08b27 0x167613d80031145 0x255a195c27b0655 0x9ec249459f8006)))) (q (q (q (w 0x111e00184468927 0x1cd22d0c0030b59 0x9ec17645a38006 0x9ec001825285db) (w 0x11d6001847484a7 0x189a2afc0030abd 0x9ec04e45a58006 0x169e0018880813b)) (q (w 0x251a131c00304c5 0xc17d45a98006 0x16b600188aa85f7 0x218a1f1c00307c5) (w 0xc2db45d18006 0x9ec001839a8b6f 0x179e00185e68737 0x8422f4c0030f81))) (q (q (w 0xc19a42118006 0x9ec00181b6866b 0x4f6001813c836f 0x116a11ac0030469) (w 0xc254427b84f6 0x12a6001898888b7 0x2472185c0030615 0xc4ce46258006)) (q (w 0x18de00189088c4f 0x9d231ec0030fb5 0xc41742758006 0x191e00189028c8b) (w 0x206a0c6c0030319 0xc3c0464d8006 0x194600189488c9f 0xf92329c0031131))))) (q (q (q (q (w 0xc3c443e58006 0x109600184248cb7 0x224a342c0031149 0xc4a2468d8006) (w 0x1a4e00189908d23 0xb8a189c0030625 0xc1be42e38006 0x1a6600188d686fb)) (q (w 0xaa1eac00307a9 0xc042402b8006 0xf6428081f88007 0x19ac30c8927010b) (w 0x18640c9818e8e07 0xa7c24083b48e0f 0x20605380808903 0x602388c7f1120d))) (q (q (w 0x9de13b87138462 0x12f428a84f10162 0x63238cc8cf07b2 0x1f41f4471b865a) (w 0x40e08181288e3b 0x1f72094c1bd03f5 0x59c2b8472381ee 0xf7c2bd831d03c2)) (q (w 0x1cc6067829f0822 0x186239ac3450771 0x9841ec4739887a 0x126423681f68e7b) (w 0x121423e474b842e 0x1ff223ec7010146 0x6c11c42d985b2 0x7bc2554701846e)))) (q (q (q (w 0x162c0f641ef8a0a 0x15ec1fb824f0ade 0x17bc27b841707e6 0x7b632186d10dba) (w 0x19fc0dd87bf12c1 0x5c1e84755929e 0x53c2cf858287a3 0x2544131850f0a02)) (q (w 0x7b42cfc4c107b2 0x1b7432186d10db2 0x1a9c2cf859c8eb7 0x190c368875b0272) (w 0x16922cfc4050dba 0x18435e859f049e 0x253c3df862d056e 0x12ba2cfc67f0376))) (q (q (w 0xb9c391475b894a 0xa3c14280748e47 0xa3e1ff882880eb 0x8da3aec0cf0c09) (w 0x13f425f886b04da 0x1d8e0dd83f307b2 0x1d1a0dbc1b707c9 0xc7c34b477380de)) (q (w 0x57c081843c8eeb 0x3cc3ba88188207 0x24b20afc0f30d16 0x6323a8c75107a6) (w 0x250433543a98752 0x86c02a81708eeb 0x78e0f181e68437 0x9d210dc1bb0435)))))) (q (q (q (q (q (w 0x272281c5870a06 0xa241ef84f7099a 0x2314425409d8dea 0x1a62538068899b) (w 0x146408f83990929 0x1bd620784bd05c6 0x934127812b0355 0x6ae13a85ef0b12)) (q (w 0x10e2027c04f0e9d 0x8e41f481430292 0x14920a4c3d9097e 0xcb42414239894e) (w 0xfb61f6829e87d3 0x1d3a3bec3db0a75 0x1f941ec47818566 0x15a23c1c6c50cee))) (q (q (w 0x1b0a1f4c0f707d2 0x1d7433b45698bca 0x64409d816e8bcb 0x23e43a9413b831e) (w 0x263c3a380db0b9e 0x5bc457874682df 0x63e1c487d282df 0x173c30c887b0685)) (q (w 0x188406d88ff0c82 0x31c05f80c300f6 0x36e3a388490c3a 0x11422e7c06d1201) (w 0xba407b875382be 0x5bc2e780db052e 0x173c3a340db8e8e 0x31c06d803b0186)))) (q (q (q (w 0x173c01d895a81b7 0x239c1f683e8852f 0x18c442480530ac2 0x14e148873b01ee) (w 0x5bc02984210571 0xa4407e80f101ee 0x173c06387e3052e 0x1d843cd874e80a7)) (q (w 0xb2c113807681e3 0x1d3c08080fd0082 0x31c480876101ae 0x14c06d85cf1092) (w 0x1932029c51b0e8e 0x12ba03bc8df04da 0xf430c40d7834e 0x3f625b849a81b7))) (q (q (w 0x282029c053131d 0x2fa026c04d04ae 0xe8c03687470e22 0x1b6029898f018e) (w 0x263c036815d1005 0x854042405380a6 0x14b402888f90226 0xec27d86190186)) (q (w 0x1b607b861d106a 0x1b4042c8270c55 0x1b63a3884901c2 0xe1a050c19f0e79) (w 0xfca05fc38506f6 0x1bd2080c2110972 0xab20aec0b70636 0x168a0b7c49509be))))) (q (q (q (q (w 0x119c36e421180f6 0xe9436e4215892e 0xe6417d82150912 0x143c0f586cf0c7e) (w 0x133a10ac25f0b2a 0x7ea113c0090016 0x4b40bf42578376 0x5d430c412d825e)) (q (w 0x5d6127856a825f 0x1344186859711a5 0x1862148c48d0116 0x15141bb42978a9e) (w 0xdd2165c40f061e 0x165c27e85430e96 0x260426f827a85d3 0xa242a283e1057a))) (q (q (w 0x1bf435a430d881e 0x24fc40e80b086ef 0x103c2a884bd05e2 0x41608287cc86f7) (w 0x95a1c3c6370d79 0xa1c3a9425780ca 0x25b42a5861487c3 0x18c23843e98c2e)) (q (w 0xc178849300ba 0x12440ef430d861a 0x3ac074818483bf 0xc34400826287db) (w 0x1544331865911b6 0x96c3c385bd081e 0xc1bb4421866e 0x16f421080650ac6)))) (q (q (q (w 0x96c25e87870d5e 0x10863168337081e 0x15020f3c13b03cd 0x150433644678722) (w 0x2392246c6670cca 0x1ecc3544493863e 0x227434644b9863e 0xff4238856689bf)) (q (w 0x6143f681828a9f 0x173e138877e8acf 0x79a315c8d30da9 0x840f1c12303c6) (w 0x12f425580b100a2 0xc7437a41e7881e 0xc6c33c86810cb2 0x19b41f5811e8dfb))) (q (q (w 0xb3c36743eb8daa 0x6aa167c57d080e 0x18f408d43218642 0x139421b8487049a) (w 0x129c2ba849b1022 0x6640068471094a 0x15d637e8676886f 0xb5431ec5e90949)) (q (w 0xb8c3328669092a 0xb3a37ec40f097a 0xc7437e815d0a32 0xc6c1d783eb0782) (w 0xbc25582e3130a 0xb3e20784bd0162 0x14403283010c59 0x24fc2de871485c7))))))) (q (q (q (q (q (q (w 0x18b419b829300ba 0x84013802d0ed2 0x2dc13185510f0e 0x22c053840f0aa6) (w 0x4ac0a78582875f 0x25442838061049e 0x2dc13185030bde 0x1aa4352865d11ca)) (q (w 0x1a8431486710c12 0xfae1ec8501014e 0x98a0c7c18f0c59 0x93c1a846fd91aa) (w 0x129423581a10b26 0xd4601089608343 0x79a38ac0510eb1 0x4f430c473d8116))) (q (q (w 0x17a23a5c08b0e7a 0x14ac3a9c14b05be 0xc34257856b00d2 0x87410f824f09e2) (w 0xbc4013802d0442 0x17442e980b707b2 0x1cf430c819f0142 0x1a9c35086290d52)) (q (w 0x22c0f584150e96 0x1cf610e81748a57 0x1d6609e81e70c31 0x245c045852b0d3e) (w 0x1464257452b9242 0x93400b81a70ebb 0x167413180b7049e 0x1b840dd85050f8e)))) (q (q (q (w 0x22c36a86490cda 0x5741ce811e8f13 0xd2c1b18096823f 0xada04bc0e50706) (w 0x190c368896f023e 0x57618f87890cd6 0x192c06c80970b7d 0x21c4316838900a2)) (q (w 0x152c0b885d90496 0x6ec10d85030c6e 0x1a0c354865d11ca 0x22c053815d0d4e) (w 0x160a04bc52b1242 0x98c2f78029034e 0x140c0b8824f00c2 0x1b0436486c70376))) (q (q (w 0x1a7c331853f0c66 0x14ac490808b012e 0xc1a84097922e 0x187c1828415061e) (w 0x186401e81e28007 0xc02880ad0142 0xca42dd861f0cf2 0x1da4186862c8007)) (q (w 0x36630c8021004e 0x12f400181e70162 0x19e41828415081e 0x1f4c43740038c3e) (w 0xc33b415d8712 0x112c3b640038cfe 0x25c001867482e3 0x98c0f380d88007))))) (q (q (q (q (w 0x3660458305082a 0x78e36a86490d92 0x1b1c32186d101b1 0x52c076856a81b3) (w 0x87412786af126e 0x21fc3b4819f075e 0x1e1c01086190e52 0x98c0f3851509e2)) (q (w 0x105405383d90aa6 0x3b604581eb060a 0xe241c887d30c59 0x3b406c421b8a96) (w 0x366001809703c6 0xac2076c0f70209 0x1a1c35d81e3869e 0xc9c0a58317062a))) (q (q (w 0x8410f856b064a 0x186405085d1033e 0x15e4127824d01da 0x10541ec851509e2) (w 0x18bc00181eb012e 0x1af435f86890d6e 0x98a001c0d90d6a 0x19fc4b787550042)) (q (w 0x36600180970cd6 0x3b6340894d0a95 0x10843e983890dfa 0xc04b8305082a) (w 0x57407640d981b2 0x85c0c7854a8563 0x1af435a86610c6e 0xc04b80d90d7e)))) (q (q (q (w 0x81a04bc1e90007 0x1bcc328818300a2 0x14140d882030c32 0x29c106826d04e2) (w 0xf6426a84f1019e 0x1440aa818c81b3 0x4141fa89710d22 0x11da0aac0530c5a)) (q (w 0x18c1168471113e 0x67c32886250302 0x3640aa86190de6 0x18cc3168415014e) (w 0x13c428a80cf0d82 0x36602983d909aa 0x36430e806500ed 0xec420e82d705a6))) (q (q (w 0x15142a887870616 0x103c2a9829309aa 0x182c1bb833707b2 0x18b405384f30bca) (w 0x25c0018053019e 0x2c00c84a4812f 0x6fc0c680b50aaa 0x1a4423b80510792)) (q (w 0x135408283f512e2 0xec417985bd07b2 0xa4c19b840f0aa2 0xe340b740d98116) (w 0x193c05a82bf0016 0xf6426a8651031a 0x103c2a883b105e6 0x14ca005c293066e)))))) (q (q (q (q (q (w 0x17439b8181003a 0x67c00580ab00c6 0xec406c82f30c32 0xa4c27885510f0e) (w 0x29c1ec840f0aa6 0xcdc06480cf082a 0x179418280530c5a 0x1b0431980a71256)) (q (w 0x1caa005c0cf0d8e 0x18641688545007a 0x21ac13283b109fe 0x187429f8065022a) (w 0x16c41bb83370016 0x29c2f2892b0c16 0xc02980cf0c5a 0x1944b04003812e))) (q (q (w 0x2e13180b70042 0x19ac00ec11f016d 0x19fc35386c70eb2 0x1b8435e86d10c86) (w 0x254c24d4097929e 0x1aa43a586808157 0x3663a58914816b 0x151c29187530a19)) (q (w 0x87410f824f01f6 0x17442e9819f004e 0xf64178861909e2 0x182434f826303ce) (w 0x36435086290ce2 0x7ac20a80a7016a 0x93406b40b5922e 0x16942bd8519049e)))) (q (q (q (w 0x18cc360853f0cc6 0x98c05b8029063e 0x35e04b80b5122a 0x154435282db05d9) (w 0x1c171805b0502 0x2dc178840f06fa 0x19c431486a104c6 0x18dc2a5839d0732)) (q (w 0x1a7c32e83d511ca 0x29c06b86090d52 0x245c0018097016a 0x9ec13f863c812f) (w 0x9c19283270782 0x18640508289005a 0x187c33b815d069a 0x10fc182866f0cf2))) (q (q (w 0x48c378834c816b 0xbc42be816481af 0x1b24411856b094a 0x76c0cf86d50c92) (w 0x13c42e9824f0ba2 0x36612f858507b2 0x70c19780eb0479 0xe44193862b0742)) (q (w 0x16541ec84bf05e2 0x1b043ad411584be 0x87c08ac1150c66 0xc04316805d01b2) (w 0x84016802700a2 0x98c05b81db049e 0x35c30c85d10ba6 0x7ac20a80b50116))))) (q (q (q (q (w 0xfec0b18442816b 0x15e426e84b708c6 0x15dc24a849b096a 0xc9c1e085150b2a) (w 0x154c10e821f064a 0x152c14483d904be 0x1a0433b815d0cfa 0x105433786790c3e)) (q (w 0x93c126885c81b3 0x1f540cf853b025a 0x186432b85790e52 0x79c28a84f1097e) (w 0x1b5434d86df07b2 0x4b604581eb082a 0x1da4316805d0229 0x87410f824f0042))) (q (q (w 0x1c640168027016e 0x18642e885d3033e 0x364045812d03ce 0xc0538549016a) (w 0x11a205ac09703d6 0x1a1a06cc4090816 0xc9c18b831503c6 0x87c1278021064a)) (q (w 0x174c0cf8719043a 0x1afc06b86190ba2 0x52c2b541158d7a 0x18642e8819f025b) (w 0x93c126889102ab 0xca42bc87050b82 0x1aec1ec851509e2 0x7ac0018415022a)))) (q (q (q (w 0x1a2435b862f012e 0x1ad405a86bd0cea 0xac433f40b5816a 0x57605a8097022b) (w 0x1414883010d61 0x19ac4b7882905c6 0x2d404b86e10d8e 0x5960ae800307fe)) (q (w 0x2d433682e3016d 0x18720b7c15d0006 0x6360b780b5042e 0xd1a0c7c65f0a95) (w 0x13440d8883f0b2e 0x99c3fb87bf0212 0x22c1ff818f05c6 0x5bc09c818d0c5a))) (q (q (w 0xc1ff815d02ca 0x1f620aec0b5012e 0x1da42f4862d0962 0x16ec37c803d05a2) (w 0x186428081a3034e 0xf642f785a506fa 0x19644a6867f0992 0xc33c861f0d02)) (q (w 0x19b20b2c0b5012e 0x1ab411d400b8016 0xf04193805d0936 0x19a438780b705e2) (w 0x87410f86650c36 0x5be04582170a7e 0x5bc0c78065016d 0x152400586fd0c5a)))))))))) (q (q (q (q (q (q (w 0x5940ae80b5012e 0x57631b862c8017 0x186435589550b81 0x85c26484a906fa) (w 0x19d435f86bd0cc2 0x2e04b80b50016 0x25e00580a70bc9 0x60c05ac1090a61)) (q (w 0x67c01983d909e2 0x35c27986c70c32 0x5960678053014e 0x48c0b7c0210879) (w 0xcfc20e86190b52 0x29c279891105aa 0x154404580530c5a 0xc04b8165081e))) (q (q (w 0x2c053860b0016 0x140405a877e812f 0x1874001853f07b2 0x2d600580530c5a) (w 0x15641e483fb05f9 0x11ac23883530aca 0x24d4329841d0052 0x18cc48883e30616)) (q (w 0x26427985e506ee 0x18b430e806507e2 0x15442a283d909aa 0x29c2a98577081e) (w 0x2d4001841500a6 0x182c00580cf012e 0x1e204bc00b014e 0xffc41f82c9009e)))) (q (q (q (w 0x117c3b3404f8536 0x48447e88650282 0x1e602788530212 0x18641ec84f102b6) (w 0x35c065890d0d8e 0x29c1f880c707fe 0x25c00580cf0006 0xe541c6832a816b)) (q (w 0x10d40cd841108aa 0x9b4127824d10ba 0x52c49b8975066a 0x97c2c288950c32) (w 0x1b1c1bb86c11222 0x10542f2892b0b62 0xc05380530c5a 0xc1400580cd019e))) (q (q (w 0x2d605a809703d6 0x1c243bf8109009d 0x24d41ec80210a02 0x24341bb853f00ca) (w 0x29c1f880c70196 0x187404b80cf0006 0x2c029862d016a 0x42c12784388007)) (q (w 0x5bc30c8625004e 0x14043bf81090012 0x24d41ec83b50a2a 0x1b1c1bb86c10a7e) (w 0x19406780a70bca 0xc029862d0c3a 0x13b2001c00b016a 0x5c4082400b88d6))))) (q (q (q (q (w 0x13e01080330c32 0x12ac023848709d5 0x12dc28f84a50936 0x9c1278787095e) (w 0x87c1928327005a 0x2842e98553043a 0x186204bc0a70ba2 0x13c1fa80a1020a)) (q (w 0xf4c19683bb08ee 0x1ec11785f50b96 0x1a2c2bc875904a2 0x130428786c10c66) (w 0x69c26f404f8d8e 0x167405ac24f049a 0x14fc0dd84c904ea 0x14043c3804f0cc6))) (q (q (w 0x13041ec85530a1e 0x18cc36086c90d3e 0x29c49080850d8e 0x2462027c003082a) (w 0x18ac1f687310a3e 0x6640ca859509e2 0x1c6412f83d900c6 0xe4401982cb027a)) (q (w 0x336247819c810b 0x18b4042c31f0109 0x1d4422e829b019a 0xc1ff8415014e) (w 0x13c46680d70c32 0xbc2c140cd8ef2 0xc3c0d181a70052 0xcb40c341218b3a)))) (q (q (q (w 0xe44335896f051e 0xc1ff844d0c5a 0x13c06688cd063e 0x56e29f85a4819b) (w 0x35c30c80330141 0x59636386c10c66 0x59433182e30241 0x33431986c10d8e)) (q (w 0x1e2066c04f0ef2 0x13c422e85d901ca 0x13dc1ec822110e2 0x1aa41ff88450af6) (w 0x1a9c06b8619033e 0x33433880030d06 0x11340ae4079809e 0x1a7c35380790cba))) (q (q (w 0x13c1ff80cd0d52 0xf2c391404f8006 0x3361df872280f3 0xb9c3f4877b00f1) (w 0xba2027c04f0006 0x8342bd407980ca 0x57610b84a881af 0x187429f80650c99)) (q (w 0x13e4cb804e82cb 0x5be3d984b90dc1 0x19b42fe81bb06b9 0x10dc32d41718d02) (w 0x20c0cf86d10dba 0x1c641f6831b010e 0xcc3ac8269063a 0x20e1ec84f1082a)))))) (q (q (q (q (w 0x1a8431480970d4d 0x1bcc05040838106 0x18cc36086c7010f 0x186437489210106) (w 0x13c20280a7020a 0x147c09e868c8107 0x18409584af09c6 0x12a4283824f049a)) (q (w 0x25bc3ba85ef04ea 0x1a9c32186d10cd6 0xfcc27e825f0a1e 0x63620a831f030f) (w 0xf7c13c81bb0169 0x18a4472865d07aa 0x97c287818d0d42 0x10540c383f309fa))) (q (q (w 0x2d605a8274831b 0x14fc26485ef0376 0x63431986c10cc6 0x13f43748921030e) (w 0x20c12f83f30a1e 0x5943164083882a 0x59602980a70bca 0xcc0c3c19f0f05)) (q (w 0x59436381050c32 0x29c04184f3019e 0x46a041c04f080a 0xb428684e909ce) (w 0xeda08dc71909ee 0x7fc14e807b12ca 0x103c2a2893b03ce 0x46c46e822482cb)))) (w 0x6360a5821f043a 0x1924340865702e9 0x5d60ed86190daa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,127008224264223),(2,14161666199),(5,1346594981489491974),(9,972895730905170071),(14,20106601917395091343323788918999220255),(15,8633859946850014077069),(18,10551893412126692425745),(21,1035941176207073312),(24,282276625233717865230715060255),(31,1040449725315539103),(32,977399330331181209),(38,56523960509000859153277068),(39,129208119935007),(41,1761313),(52,212942008510136900825406062598),(54,118208171581585),(55,15436537953),(57,3948067134974747598862),(58,15503999171),(59,4243016879569996300310),(60,127243907144467899847467039),(64,981886983817388059),(65,1040444776103436319),(66,2454424131129527553814089085222943),(67,4178567601560502472799423016730655),(74,8117553796211801309340),(75,20106906193155948122689232095680921631),(77,91281537170707969907449903),(78,2028481148540296019733353320390682),(79,71032915293537445892079773),(80,34155843964615892427595790),(81,12618036865563303231567),(82,544759510679549847462653173900),(85,2292159898610742275260147975987234),(87,1288047087694594070),(88,1288047087694594062),(89,1288047087694561294),(90,239480746203867329453168216946160261824185872664510496),(91,409860003831472150),(92,1040438178900009006),(93,118210050646062),(95,968387732626915470),(101,10604445729),(102,129207314800733),(104,3858193635121068443402515334027711944998404102),(105,8080637785668265959539),(107,12415533088),(108,202317723639856),(109,113809185431598),(113,986403780672684226),(115,287),(118,6863008512680447655968),(120,968390482211733654),(121,1589419),(122,255045873156951779398740230154),(123,227),(124,111234457600773039487164461),(125,14905419600110310195234),(126,247613398103517349159771635746),(127,986403780538417306),(128,164715609238867092016240209018022726516770),(129,70730646787499311108546702),(130,8523413677836462317683),(131,810744151738220686),(138,8523328109443474210848),(140,10847144907794660253702),(141,27586980878748668563097947549184147535118196793362),(142,824254950418817166),(143,164713282907300588284508478824441612328983),(144,2292159897098957734867316498489366),(146,8080642294766793973914),(147,1035928531555762223),(148,11437499269896189689875),(150,3367558182780851589346452151154772564425146402),(151,842268248410013742),(154,96218677321870),(156,127008761372879),(157,833264898855452814),(158,355810211233259546),(159,83568722632727),(164,247606143921333798935885725702),(168,10994736874783114616842),(169,10994736881380184383498),(170,3367649380283016978401984738065277657075171360),(171,1058442131310518414),(173,100062001070112),(174,4464377808454443851798),(175,171),(178,21377037489686703374474460809114508728507855798303),(180,13825916982),(183,12987435622747251335200),(184,94907539848284712310038559),(185,130307833036971),(186,50183103385294116007990597205172338736),(191,1360113478899417126),(192,1360113478899417102),(193,1360113478899384334),(194,1360112928808026126),(195,8633913958155610873870),(197,792729752825872427),(198,225994282970014567721284310525274518045967447499096070),(199,64684246509223172200906784),(208,53171574250564517535711672885842100230),(210,1441184320109928477),(213,3568541202006726980068712615176941253043683344),(214,7600878300365559554063),(219,2332742054721878693805620354924578),(224,837755300114530336),(226,34456525915544701768908806),(227,842273747646120104),(228,100617462112370),(229,102816619585650),(230,70730646931632093518160014),(231,100067639189619),(232,13824892983),(235,113652235457531251960594505),(238,12215058489),(239,289708195437664667596891717671),(242,102816485294234),(243,8523220016995036815386),(246,579390699135406464953406062624),(247,18136064266755552825303066),(250,1396146674501828646),(251,1396146674501828630),(252,1396146674501730326),(253,1396146124410372118),(254,6936868843000473018281953585455155),(256,8486326499166240120864),(264,66192267688615845080293398),(266,4746383463504526401792493467656224),(268,1040455771757142191),(269,69823103579789034422468640),(274,17780452830676257372643791779796344850),(275,517972787932028935),(276,8338761585115591278706),(282,71952335094390630085134960507564015639),(283,1414163272303001642),(284,1472695771055865862),(287,7158187983745028841627),(288,968387181327671449),(291,986391685037899935),(297,8782565635006407011434389515264029),(298,247606446115881701997610811420),(299,93695994163116321102151711),(301,416),(302,1053905542240329827),(303,413),(304,1072086298937728802744458010638),(305,409860003831472142),(308,355810211233259542),(313,8782530964222715566986650928168974),(314,1441218405239021600),(315,792372901218956279758641651726),(316,175925618933792),(318,59485062437019639940397353020015870024),(321,29922832695026112912244742),(324,53332488683552),(326,1769969634775760968),(329,517964540790104090),(330,986406530189901978),(331,11806789998964069744672),(332,1666456670857748530),(335,66528238829624),(338,1035907085977788447),(341,12027664488512367419398),(342,12027736546106405347334),(346,8523328116583991533599),(348,8486484176836486152307),(349,70730646931632093517963423),(353,1058452577610752154),(355,8670956121173276508274),(358,806229552631603247),(359,4036905870613471920035940812973628471053115418),(364,13355924648407215857675),(365,12765628834200420605963),(366,12175256455500821782538),(367,12175328513094859710474),(368,8523382166934332653710),(372,127243907144467899847467030),(373,1053962723422486682),(374,193132550029904561722414415878),(376,53332421484570),(380,32947139744630824428175394),(381,11806970149549589790752),(382,1630361895557636173),(391,17594266599438),(393,247724370401951767),(400,29233489526839107420816984440402191268121686589472),(412,828762948495392865),(414,4243215057748501389391),(417,968391028141899890),(418,120410953375858),(420,8634062632476034154611),(428,11031603344631304355874),(431,13577839586018541125680),(432,1017933376915914866),(434,1062968823366779037),(435,968391028410359922),(438,104576326557677776622018591),(440,1540279456911474758),(441,129205167055015),(442,1540279456911474710),(443,981886979790856219),(444,1540278906820018198),(445,1282437144757820672137991676139454007936696326),(446,62126165319697),(447,61484056442545548688442607980019204146),(448,8338896707400211382386),(451,65890921717961775450087456),(457,126456320942138),(461,123314123386406114666217497),(463,1040438178831867950),(465,10470228001),(466,34155844189823362929139746),(468,3357699275819103510550),(469,264949393471234821048244518918),(470,12765664863547799822362),(472,1558295504352788506),(473,2454451366717455176809679528796194),(474,30790016974870),(478,644071375254183978),(482,7018293135022669957784852675117087),(483,30226576990133590396829724),(485,121510733349058),(486,100059585044512),(487,129207314784410),(488,262473513392659557448776220687),(490,927841584031326240),(491,927841586380136480),(492,432),(493,1035927976296177703),(494,16376160370),(495,53330340937759),(496,15772434627),(497,8634004020802041372698),(498,517973337956999210),(499,10551929453568162258958),(500,819741999505866782),(501,38884340952089903297910337349481660447),(502,166029410197518),(504,10604478497),(505,420),(508,194620672491619),(510,194621209395299),(512,15705358563),(513,15436898419),(514,15705333875),(519,428),(520,66527433523256),(521,87421509443607),(523,424),(525,36573843430029008950460454),(526,104576031409769848825667615),(527,544997684231733304),(530,70730646787462470421659686),(535,1787947744971800582),(536,13208413748962376736809),(540,247605841542286926641138581510),(541,13282196226605859799080),(544,13318999609771288756258),(547,58830449360938),(550,8338914727845095194738),(556,33853797224860848480419874),(557,8486322012607902048303),(560,1675403390463148084),(562,1017933926738837618),(563,299615948062349129859136675872),(565,1823976541990764550),(568,1841990940500246534),(570,63779392602162),(572,134704335839346),(573,124808731189362),(574,62480652945560966867165760774480781391),(575,134155586650226),(576,63473070155292609173970966),(577,124258908258418),(581,112443752355270242096021554),(582,569507428402434000976936878112),(583,124259244089458),(584,1824012830304206920),(585,927841586380546105),(586,1747451636638908488),(590,2007146),(591,12685033586),(593,53330273763357),(594,1751918947952836614),(595,1769933346462318598),(596,2176968032515577339926),(597,17594266632214),(598,14942272545964605792262),(599,14315123789751604543522),(601,15089702383366206349318),(603,15089887040847405711394),(605,3481903),(606,3514655),(607,3547451),(608,3383355),(609,3186959),(611,1058466322848276625),(612,544997681010171936),(613,299613227610234533879222730786),(614,827014676446789690431554240526),(615,517972787932479526),(617,63779392733266),(618,3547423),(619,14499591230488700059682),(620,2211005499581924213504224828604426),(621,14794739135668052885538),(622,3187043),(623,421967084667289578646179748031015021772834),(624,747805852612901954708832616486),(625,3186983),(628,411077715827796721407849408258558233034758),(631,463901001343385614),(632,3547439),(633,113260301500449),(634,968374535870169230),(635,4026925088),(637,8523413693780991590574),(638,3449143),(640,3547447),(642,32989308665882),(643,11437499272096421175334),(644,13208332681418425950255),(645,247606446115877198397983440924),(646,14942074387581001416719),(649,12617969311018801094687),(650,3547457),(651,3219787),(652,14351814606019314769930),(653,1179681),(654,3318087),(655,14351832620417824284678),(656,517972787932512298),(659,1294366),(662,1884262),(666,3481935),(667,3514703),(668,108203104088588605979025455),(669,26391433527334),(671,12214599737),(672,299615948062349129859136684064),(673,3449175),(674,3514711),(676,112),(677,544997683224838176),(678,1441251946517626912),(679,34458297014635613919461382),(680,3514715),(681,3408030),(683,120409074057373),(685,1277980),(687,927825092632346656),(688,120),(689,10551929453568162258970),(691,11142887365091109683214),(692,126454441230369),(694,3449191),(695,3481959),(696,277330306866150144393750085666),(698,3772978823959487820298184087035927),(699,3416427),(700,96722588838731328396951584),(701,3758489632),(703,573055446647536724749984978595671617896482),(704,128658296356969),(705,136122750940485778154724214206602305159174),(707,11585073225236054728730),(708,1396182408629731366),(709,3449203),(713,1441218403963764753),(716,113813010899103),(717,1441184320109936669),(718,247611886318976968973818789919),(719,4746623645330913172654670922121247),(720,96722736412686121257336864),(721,66194370657973198062354454),(722,4026990624),(723,11437373171306787553299),(725,376370346118227030304310550560),(726,7870322672225898957079418149060642),(727,85771571437596),(728,10604380193),(730,96768164479022),(731,95667175751712),(741,120410617389210),(742,1053968764360220768),(743,93694961001327506592374815),(744,62126165450784),(745,62126433886240),(747,13020618809),(749,14362542169),(754,102265185058849),(755,62565896143685233074757654),(756,409868250168680467),(758,102265050841121),(759,66524144861216),(768,8043744285425212391538),(780,1425454),(782,1490998),(784,1523770),(785,127243907139973097386860582),(786,1441214007192518703),(787,819741996754403358),(789,25233760344),(790,1753174),(792,1785946),(794,13825720350),(795,4464621025927757226016),(796,87971601694743),(800,1917034),(802,4464621029226963460152),(803,65893320177534707198853134),(809,10551893411576601034759),(810,108203325485551235583762470),(815,117659958714422),(825,963872582959571002),(834,4026990640),(839,824258249557745814),(841,837701420286599200),(842,33853022344527157685223464),(844,11806753976770831843360),(856,14362214489),(857,8670811983991746445390),(870,126457662455905),(873,8338910223695779127410),(881,986407080079966322),(882,130872972157180921396854798),(883,13825409121),(884,1687672),(885,121510732693532),(886,196819561537571),(887,126451421356128),(888,15503745190),(889,927828391099752463),(890,1349331213576606419231832020547063060069867543),(891,86446239720618523519361046),(893,1378133375638200343),(895,289712427268387664956875931682),(896,1414163272303001611),(897,8486322024703603441686),(899,91268994965550),(900,129206509478030),(901,111829881547431942942285874),(902,1058470169796796570),(904,102814739865633),(905,91276150149420264703877134),(906,1040432131183337495),(907,13825351777),(908,2176931999320511864846),(909,116004315774998),(910,270248416054075421),(911,1058466873409683663),(912,990912328974811250),(913,129207382008015),(914,11142297321521979711530),(915,846779546565165170),(916,1441214006924009504),(918,7261682063565781206096727329161263),(919,13892698183),(921,13892116495),(922,990912328974418034),(923,11142315338119512449038),(924,1053944578527313966),(925,1589427),(926,3367577238593399166852770830873588799140872226),(927,1040449725517127830),(928,129207314800655),(929,932341340871843994),(930,3416379),(931,96),(932,120410416455834),(934,481918149437308975),(935,116561924391106),(936,120409610993822),(939,463901001410535438),(941,247603725516224686323537100806),(942,2028377149487147582856308617043978),(943,102815008776282),(944,14430003350),(945,4243016879570600337430),(946,932341340804694166),(948,127008023109774),(949,118211393167502),(951,13208413754460270542886),(952,8633787858466026315806),(953,1884343),(955,819742001720664094),(957,1695939),(958,8486321981818354917418),(959,11437373169657520111647),(960,8523364152535621886146),(962,6862832853051513225232),(964,450646446317627866892478971935),(965,129207314800782),(967,12550856818),(968,986391134678106271),(969,14698438810),(970,113810124955694),(971,9664077871),(972,972895730905194646),(973,118211594494102),(976,842273197286178931),(977,842273746773524594),(980,986407080079573106),(983,113643491678320666228826199),(985,12987052816778924843040),(986,61484137579594074254026127533993844763),(987,1693419987324829721),(988,129207784562893),(989,788217356233130129),(990,986376289995956366),(993,120960977158219),(994,87421510402081),(995,32438948806682),(997,8080646800015688802418),(1000,13208413754460270772294),(1001,127008090284239),(1003,12765561280205473407007),(1004,11437373169657520209951),(1007,12618090908207934595091),(1011,846849518089030855946956030024),(1013,127008023109826),(1015,15089945614031377539106),(1017,13208765035231608365154),(1018,13893156879),(1020,1053962174002225353),(1021,113812742193227),(1025,1245217),(1026,106665245892762),(1027,1099002568590942322),(1028,120906233092572646318964786),(1029,1693479915943264352),(1030,57128644878783260614418486),(1031,927841586380546102),(1032,14315123789751940145186),(1034,14905419600110645796898),(1035,120409073991837),(1038,262466865186225991416331493382),(1039,113812742463633),(1040,824246703410593945),(1042,8670987648019868377263),(1045,1035946125889749142),(1046,108207347195519275251580986),(1049,13020553358),(1050,13892968607),(1051,927843785403801658),(1052,466999),(1053,1657386792527921199),(1056,13020618911),(1057,129207784300717),(1058,1687696),(1060,14429905055),(1062,85772108242972),(1063,96217938911248),(1066,8634112154473641828406),(1067,13577348635934797389872),(1068,13577348635934797389871),(1069,12064621012759039246370),(1071,10201276503),(1075,13872987473606244515896),(1076,107214867447922),(1077,11437499272096421175318),(1079,117660227149882),(1080,927827290380279867),(1081,981897975645864011),(1082,8633913996085943459883),(1083,14631010397),(1084,1035927977906790439),(1085,4243233054552609906714),(1087,1441214007192444960),(1089,69520835371000020790009888),(1090,1035914785915191329),(1093,106665178554525),(1095,11437526291494759424041),(1098,70730683775565250262589585),(1099,2069053383298060412922936460328966),(1101,792729752825061391),(1104,8670987648569691291822),(1107,503637843795665278203456558679590902759458),(1110,747785303825726813419417763887),(1112,2454441465010640245104871706296354),(1113,767579045237236939775961128998),(1114,113652751966364216383176756),(1116,708167594758010030823435526176),(1118,100066027577372),(1119,3288653839),(1120,109412029908202684592807978),(1121,1441182120080048145),(1123,128656685744225),(1124,108202661326189092844003375),(1127,3506223),(1130,127008023109647),(1132,12027736552154121953286),(1133,8043618185727237677083),(1135,517946946456313882),(1136,113262180704314),(1137,13872496536165609562167),(1138,113261912113209),(1140,927827291655487521),(1142,1053944574902657067),(1143,1035941171509780551),(1144,927828392173494287),(1145,837753100084912186),(1146,126456320163896),(1149,100615985487896),(1150,1360149213027319846),(1151,96217938911265),(1152,10201341985),(1154,968370137823649937),(1155,10603995169),(1157,1892546),(1158,13087522849),(1159,126454307012641),(1161,282280554095039643588122443799),(1165,981870487184031777),(1168,13825949754),(1169,13020651677),(1171,1035927977369919527),(1172,52780249505824),(1173,10604183585),(1178,247715023680618510),(1179,481917599077490714),(1183,12765664862997775466522),(1185,86864707313694),(1189,13087154255),(1190,102266795671609),(1191,981886980864598043),(1192,517946396431958042),(1198,12322780866295170981919),(1199,113254932553775),(1203,102264782405689),(1204,65894058065312056976072731),(1206,100066161795102),(1207,12214730809),(1209,8486322015906839584791),(1210,481918149437284378),(1211,3800385095994014294027),(1212,8634112156672665083962),(1213,8486434619096563007647),(1214,91277847448039477437923375),(1215,14905446625006609326090),(1219,100617059360865),(1221,11142481997694742421518),(1222,127006613627055),(1223,1294369),(1225,932353976664580118),(1227,270367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c14e833106e1 0xc94193862b062e 0x16542ae87b30722 0x66e207854504be) (w 0x1b1431986c10259 0x93c12880210336 0x76c0ba86210e32 0x18642e8819f0ba6)) (q (w 0x10540f581050a92 0x13c43168003074e 0x1014041813907b2 0xab41bc4105809e) (w 0x168c294832d071e 0x2403d84b30b96 0x19412b856307ce 0x1924364866d02e2))) (q (q (w 0x13f42078545097a 0x261ec84bf07e6 0xd3c1d284a30335 0xe4431583a705c2) (w 0x4b63bd825f0b2a 0x8401e80a10c31 0xca410e85b9025a 0x1e430d866b031e)) (q (w 0x16541f983910c56 0x6ec3ec407984be 0x2403c86630a7e 0xfcc27e8105022a) (w 0xc20a81390c5a 0x20c182804f080a 0x692004c0a7131e 0x143c03e825103de)))) (q (q (q (w 0x1ec39a407984be 0x14414484ab077e 0x1f4c1a283890e7e 0x168c23d87148107) (w 0x79c1df807b0772 0x1d444c641058512 0x3dc2324115814e 0x29c3a8812d8e76)) (q (w 0x174c39e85d082eb 0x1a9c278814b033e 0xf6435086290d4a 0x18640ba862d010a) (w 0x13c0018415022a 0x24842b0800903d6 0xf4c3e18446810b 0x1f42bc85f50462))) (q (q (w 0x97c0f3850f00f6 0x1a2c362821907ea 0x29c04341158d8e 0x1862043c6c10c66) (w 0x2143638087022a 0x21602780031242 0x263430c86f3030d 0x21448680cf0d8e)) (q (w 0x1042042c04f014e 0x1940ae40878ae2 0x4b6434812c82bb 0x4b4316815d02d1) (w 0x1584004800311c2 0xfd416c4175810a 0x93407d844d08d6 0x18402d862d0aee))))) (q (q (q (q (w 0x154c2d281a3034e 0x1b1c2ce812102ba 0x1b0434f86630a7e 0x5d436286770c66) (w 0x240278003014e 0x22d20bac0850ac2 0x11c421c8591086a 0x8bc49a86530052)) (q (w 0x12f412f8595049e 0xed40d981b9081e 0x43128118830f 0x1fbc257853d09c6) (w 0x143c34281a3034e 0x61c207854504be 0x13f40d9877f0d8e 0x1b0429f83f3076a))) (q (q (w 0x33c30e80650c66 0x14c31685e509e6 0x1054053808502ea 0x15840048003074e) (w 0x21610884aa8003 0xa241df810502c9 0x87c10e811a820b 0x1b7431f854b033e)) (q (w 0x116208dc3d909e2 0x6342bd84110a96 0x93412783d909e2 0x3a447e864282cb) (w 0x6340b283de82eb 0x186408d814b02ea 0x18c3158621020a 0x2142ca84f100ba)))) (q (q (q (w 0x18b41c8825f07b2 0xc02784150fd6 0x4053875103d6 0x4162b080030012) (w 0x93c126811502a9 0xf6428784f10af2 0x18cc36086c704be 0x105408286c50cee)) (q (w 0x29c3a881eb009e 0x416053898f0006 0x85c39f80510901 0x1f4c30e83450712) (w 0x4540ae862c822b 0x187208ac6770cc6 0xe44042411b820a 0x18b408d8065010b))) (q (q (w 0x242b08105025a 0x41400081150006 0x265c00180090ac2 0xfb428f88108003) (w 0x19da001c0b104ee 0x2633a8671078a 0x1c72082c3e30d69 0x17dc00e411584a2)) (q (w 0x1e443880eb0be6 0x1a640b8858712a2 0x143c0f580810012 0x12fc207855104be) (w 0x584285400987b2 0x9d44608431076a 0x19ec4bc85750bde 0x19c4340867d129a)))))) (q (q (q (q (q (w 0x7ac33a86790c3e 0xfcc2b6825f0a1e 0x405385530aee 0xb3a004c0090132) (w 0x7620785510116 0x18bc35b83210d7d 0x97c28781eb003a 0x2060dd83f309fa)) (q (w 0x1ca04cc3eb0d39 0x20435c86bb0066 0x6aa00ec1eb003a 0x1b0436488b9004a) (w 0x26400e83770c66 0x143c0f580090376 0x13f420784bd04be 0x29c2a9857707e6))) (q (q (w 0x62c30c40098002 0x1f437583ba803b 0x1ed42fa402580f6 0xe92039c07b00fa) (w 0x17bc43383990912 0x20632c894d01da 0x19fc12f85950402 0x19e430f86810cee)) (q (w 0x29c4b4411b8002 0x40378168825b 0x1afc3c486a882ab 0x2c444d895082bb) (w 0x16240c98109025a 0xac30c815d0bde 0x12f40aa81eb0376 0x41f984fd081e)))) (q (q (q (w 0x28c15180d0825b 0x18b2051c05d066e 0xbc02880a30572 0x1b0c34f8263016e) (w 0x1ad431986c10d92 0x103c2a88545025a 0x1741bd402f8002 0x8d439481508147)) (q (w 0x93c23584a509da 0x254446f805b002e 0x98c003806f0cda 0x1afc37086f70116) (w 0xf6405386d50c92 0x103c25e825f0a1e 0x11b40eb827c81a3 0xec43e383c108de))) (q (q (w 0x165400c80170fae 0x15b4207855104be 0x145c16f412d87e6 0xbb401b85e9098a) (w 0x93412788b082a3 0x5441e685d110b2 0xca400380a3025a 0x10a413180b705e2)) (q (w 0x186c33088db0cd6 0x97c2c286670cca 0x1adc25740a38002 0x72096c08b0a3e) (w 0x2c44a8802102f6 0x3a4006812b025a 0x12a4126824f0212 0x85c13a85890326))))) (q (q (q (q (w 0x1bc05181bb0bde 0x12f412f850f01a2 0x41f984fd081e 0x35c104400d860a) (w 0xa743b78109117e 0x841f9856d017e 0x174179881c803b 0x28e003829306da)) (q (w 0x12240d181a707a1 0x202c2f789510992 0x28c316801d0cc6 0x1b1c13180b700a2) (w 0x18cc36086c90d86 0xc1400686b506ee 0x103c2ca8551005e 0x46c21f800104be))) (q (q (w 0x943a080b0801b 0x103c25e86e705ce 0x16ea012c6810d92 0x23844508329098e) (w 0x400684030cfe 0x1a843148096805f 0x93444b4097863e 0x16240d181a700c2)) (q (w 0x6ec2f7812104ea 0x1a8c365863b0cce 0xfcc27e84c10a1e 0x9d41d9854a8147) (w 0x1a8432e88e50bde 0x28c21486ed063e 0x942a4809700de 0x15b4260850f001a)))) (q (q (q (w 0x96000802f07e6 0x1c8c01e83d30b5d 0x11440a081150f16 0xbc01288a105ce) (w 0x1d1c000800d0806 0x96000806e801b 0xc7c00680090cd5 0x2600680250132)) (q (w 0x187c34080810cfd 0xbe12f85950cf2 0x53c17688c30b05 0x16c43d8951028e) (w 0x19b4045826300c2 0x192435f86df0dee 0x97c28780a70daa 0x19aa01ec40f097a))) (q (q (w 0x1f42040c96f0b3e 0x199c42a86470e66 0x2041f9856d014e 0xc14012802f007a) (w 0x25e000800d0012 0x2544058814f05d9 0x18402d8215025a 0x69c2a5824d01d2)) (q (w 0x9d42c481f70346 0x6ec2f782170992 0xf40408329012e 0x241828025005e) (w 0x103c25e825f0a1e 0x400683f309fa 0x129419984948013 0x107415082fd0bd2))))))) (q (q (q (q (q (q (w 0x1a7c082887305b2 0x1b1435a840f0aa2 0x443fa86c10c66 0x1f441318655053a) (w 0x19dc36486c30d8e 0x173435a83770d8a 0x15dc1f9856d0012 0x400680a70aa6)) (q (w 0x8541fb837e8013 0x152c31680510712 0x85c31b81f7007b 0x28c214880f0376) (w 0xac49086e90a92 0x162c2b684fd004a 0x206000800d07e6 0x68c0f0885b0555))) (q (q (w 0x18dc433839d0022 0x195421885ef04ea 0x19644a680ed105a 0x19f433f867b12f2) (w 0x143c33c861f0d02 0xfcc2b6825f0b2a 0x85c26480b48023 0x18ec33381bb0bde)) (q (w 0x97c28786d90d96 0x136204bc3f309fa 0x434223824d004e 0xf3405088590133) (w 0xa7440f861910ea 0x16e442a86550fa2 0xc142c286690cca 0x10a4376825f0652)))) (q (q (q (w 0x41f9856d012e 0x18dc01e84a88147 0x10a405181bb042e 0x442b080970a92) (w 0x15b40408305004a 0x400683f30b16 0x1a7a008c009074e 0x2642e9403d8612)) (q (w 0x97c2c288590296 0x8401e83050e72 0x1f4432a80b10212 0x1b2436186c700e6) (w 0x173436286770c66 0x15dc00483a70022 0x154c25e856d0b16 0x29c006840f07e6))) (q (q (w 0x3d411240098002 0x51c0b58442801b 0x215c0b682f88023 0xf610e821f04d6) (w 0x9d443381e10749 0x1bc32c894d0bde 0x19e44a785410732 0x143c33d86810c3e)) (q (w 0x4004825f0b2a 0x43c2c440738cee 0x9341178061025a 0x85c13a84a902ce) (w 0x143c045862f0bde 0x2061f984fd04be 0x1ae4040806f11b5 0x1742040c08b0d7e))))) (q (q (q (q (w 0x1864045c5d3007a 0x1cc04083768133 0x49441b40738002 0xe2443786e3052a) (w 0x1a0433c87930a82 0x433d867f0cee 0x19425440818012 0x17c2051c53f0cc6)) (q (w 0xa2418f83890f96 0x172c07f83bf0bf6 0x2d63c983450e6a 0x186419c848d12dd) (w 0xa7c106821d0006 0xdc415e83c706b6 0x19403183b9065a 0xefc17b8051015a))) (q (q (w 0xe443d9862b0b46 0x1f41d380b50c5a 0x97c2ca855d0a1e 0x13c42078545097a) (w 0x1ec040856107b2 0x1d1c000800900e6 0x68c0f086fe8007 0x169420f8867034e)) (q (w 0xe4c32c894d0bde 0x2412f85950cfe 0x19ec340861f0cf2 0x1dac3a740738002) (w 0x1ca4311851080fb 0x12dc2c888b48103 0x69c0d18582816b 0x8d205bc59d0052)))) (q (q (q (w 0xf641be80230a32 0x11400640d18956 0x24dc013824d049e 0x18a4058814b12ea) (w 0x12f435186a50d42 0x3620784ab027a 0xec2011c0230341 0x1ad434f832d060e)) (q (w 0xf206bc06f1056 0x1ca435186a10c52 0x29c478813d10fe 0x3b612f85850a1e) (w 0x144207855101ad 0x35e07380af0162 0x39e19c89870275 0x35e001800101ad))) (q (q (w 0x261c07381c90415 0xa42a787d081cf 0x1b0c34f86330546 0x3b430c80e70d8e) (w 0x1441f9856d087e 0x84255805d00c6 0xa620784bd0162 0x1ad420e836b08f9)) (q (w 0x1b1436386c30d3e 0x3430c80e70802 0x14405880210052 0x165425e85450aa2) (w 0x18b412f840f0956 0x1584004800101ae 0x19aa006c00300e6 0x190c36886bd023e)))))) (q (q (q (q (q (w 0xe740554029863e 0xbc42d2857b0732 0x239435086290a82 0xa435386a30d3a) (w 0x1b0405b40298956 0x1b1c36184290dda 0x2c400383f30ada 0x1a7c255840f097a)) (q (w 0x400680290cc6 0xc03985610012 0x7600e86c2801b 0x72014c21f1225) (w 0x1a3a00ec6c700a2 0x47430040638392 0x170c031809902ae 0x18cc36085dd0046))) (q (q (w 0x97c2c2850f0d86 0x144363843f0042 0x18b402e8057000e 0x103c25e80b1003a) (w 0x7343fa40238956 0x103c25e80b10042 0x2c4012801d0046 0x420784ab097a)) (q (w 0xc03985610012 0xd0c03e401d801a 0x199c02a87090bbe 0xe02011c0510ec2) (w 0x8c3e883f50f72 0x2fc14e82af0a92 0x2c401083f30ada 0x1443b0840f097a)))) (q (q (q (w 0x39405240238956 0x177c125830305fe 0x15413a83150bf2 0x29c33385c700f2) (w 0x18c2012c25f0a1e 0x13141fe803705b6 0x1244146832d0aca 0xe241cc839d0706)) (q (w 0x943e884070a82 0x2fc3a7829d05de 0x154418281770ff2 0x841f9856d081e) (w 0xca40288761000e 0x93c01487c6804b 0x21d42e88665049a 0x9430c84c9079a))) (q (q (w 0x8c200848f0a92 0x3403985610012 0x103c25e80b10956 0x8e0018001003a) (w 0x961c8848d0cd5 0x24011862d0ac6 0x103c25e80030ac2 0x1f1a011c001003a)) (q (w 0x3440f982ed002e 0x1f44203866300b6 0x5dc05f829d0ede 0x1c0108051060a) (w 0x2c42a484290dda 0x15b4255840f097a 0x1324331402987e6 0x152436180290c32))))) (q (q (q (q (w 0xa4051862c8053 0x4006801d0046 0x362b080730006 0x1dca00ec73b08c9) (w 0xe2420f40238002 0x19431687a90cfe 0x1a0433d8659129a 0xa602880090002)) (q (w 0x1c8407882e50801 0xf4c1b38345089a 0x1542fe862d0bc6 0x144336807900ca) (w 0x11241b280f0806f 0x38c125809505ca 0x1e6c13a84010796 0xd1430e844d0f52))) (q (q (w 0x119c33140578ea2 0x158c4b986650cd6 0xa401b80570c5a 0x143c004800d014e) (w 0x103c25e805104be 0xc00080230956 0x2606687b28007 0x3602087990e9d)) (q (w 0x982001c9970005 0x9e2011c4f107da 0x2572014c213034e 0x4740834037854e) (w 0xf2c3e1405782ae 0x17614e82b312ba 0xe0c1c283410f01 0x1ce15a899280c7)))) (q (q (q (w 0x120a031c04100c5 0x1d2002c0050e76 0x1cdc32040758516 0x1f6054871280f3) (w 0xaaa04ac0ef0a9d 0x194030805b0472 0x6f40da83aa8133 0x13f418781fb005a)) (q (w 0x7540e240a387e6 0x6dc15483aa814b 0x109421681bd036a 0x19e4089872d03f6) (w 0x19f432c867b0c3e 0x2a61f9856d09fa 0xb40fd80a503f1 0x25fa052c0150226))) (q (q (w 0x1d5c00d816108d6 0x16c03080ad09de 0x104009800c8037 0x2ca006c74f055e) (w 0x135428080af014a 0xd425384c48027 0x540218041800e 0x2ae120855e814b)) (q (w 0xf0c1e0832704f9 0x1a9c35483f70852 0x15b435186a10d3a 0x166445040af87e6) (w 0x1441bf40b385ce 0x14043b881bb10d6 0xfcc2c5856d07b2 0x2560338094816f)))))))) (q (q (q (q (q (q (q (w 0x186205fc1590c31 0x64430c40cd8312 0x35e091861881a3 0x186201cc0390c31) (w 0x4d430c40e3835e 0x39e419861881cb 0x1862076c17709f5 0x213c30c40ef904a)) (q (w 0x3d63b2861881e3 0x228207fc2bb0c31 0x1c3430c410582ee 0x7e0bb801e821b) (w 0x1862083c1070c31 0x1d0c30c410f9086 0x46e2d08618822b 0x186208ec9050c31))) (q (q (w 0x1eec30c411f847e 0x48e41a86188243 0x16da092c6b30c31 0x25ec30c412d82ee) (w 0x4ee1618618826b 0x186201fc03f0c31 0xdcc30c414791fe 0x5460bb8702829f)) (q (w 0x1862081c1030c31 0x15c30c40ab8156 0x55644a861880af 0xf820abc0530c59) (w 0x25dc04a41598516 0xa6438f40959192 0x10204fc09f020a 0x78407d40198032)))) (q (q (q (w 0x9d419284910346 0xe7413c8029092e 0x143c2ca81570732 0x18142608645083e) (w 0x1854214860f0bfe 0x185c30881eb12da 0x18b2082c0030c1a 0x100c05940098012)) (q (w 0xbe01786768167 0x42408987950b69 0x25c28081930b12 0x6ec0f583d90bde) (w 0xbe08281eb005e 0x19dc33d86450cfd 0xb4449f835e82bb 0x9bc227845108a6))) (q (q (w 0x1ec4a885870282 0x154425f80510f8a 0x103c1ec83b50b0a 0x55c10b84030982) (w 0x55c0ae81618376 0x4140598217005e 0x15ec0848706805f 0x2ce1ec85010a0e)) (q (w 0x5c26183290069 0x1c940fd85ad000e 0x67c39481130eae 0x143c0dd83050246) (w 0xf6428084f10982 0x169c00b8040806b 0x44c3ab872503f6 0x55c06e8123033e))))) (q (q (q (q (w 0xf642788501006a 0x1b5437086db0376 0xbc34086c90c92 0xbe0828003060a) (w 0x2cc01ac0391089 0x10610b81eb0056 0x1f120b2c1210a35 0x594089890f011e)) (q (w 0x1440208157027e 0x14042c48217076a 0x10209fc1bb07b2 0x414490813f02c2) (w 0xbe01786e9005e 0x23cc264811d0b75 0x107c0ab862d0652 0x19fc33d867702ba))) (q (q (w 0x1060f5894d0d02 0x20209fc1230209 0x1a0421481eb129a 0x1cbc20d40818226) (w 0x14c06e86730f0a 0x10a409f81130102 0x19ec33f8681129a 0xbc00181eb0cee)) (q (w 0x65c0bf4081860a 0xf6408084f10286 0x2d2080c1130852 0x16540d381a3049a) (w 0x85c12f85ef0b4a 0x18e20aec6ef016b 0x7040a8803b01c2 0x85c0f584c9025a)))) (q (q (q (w 0x4b609f810501c3 0x149423083550fcd 0x93426d84d70b1a 0x10d4312863b049e) (w 0x10241c886450866 0x1514287854902c3 0x233c12f8411053e 0x85c0ab8391060a)) (q (w 0x1b0c08086c682cb 0x594080c6330d82 0x10fc09f812d02ae 0x2062b08081005e) (w 0x3c619480f101cd 0x3c2096c2510ab5 0x572078c10502b2 0x19dc09fc6330d82))) (q (q (w 0x3c62a4802f01e2 0x23d2073c14701cd 0x85c3a381570722 0x3c604086e901e2) (w 0x3c404081eb0055 0x58618f816082bb 0x1a9c0a885a70129 0x15b40b086d9124e)) (q (w 0xa7c2a2850f0a02 0x97c1ec83f30822 0x85c0f58041119e 0x5740ab81050722) (w 0x10fc017808101e2 0x10408086768083 0xbc21f815d02ae 0xbe04086e901e2)))))) (q (q (q (q (q (w 0x1ec11983bd0179 0x7e402880670292 0xf6428081130b12 0x10610b86850332) (w 0x1752040c10901a1 0x7e402880590242 0x6a42da85bb0212 0xf64280857b0326)) (q (w 0x1034203847280b3 0x54c022800a812b 0x5c00380eb02c6 0x1c9428381f503f2) (w 0x229a005c1130eae 0x93c283824d0216 0x2c33d863b0376 0x189200bc19f0c4a))) (q (q (w 0x16ea005c19f0016 0x15ec02c81a90072 0x7ec00384a480b3 0x12bc08987570b4e) (w 0x8dc0758143114e 0x9b4109820f0e02 0x2540ab819f002e 0xe441f440178376)) (q (w 0xfa205ec6170c1a 0xfe3e98389007e 0x2f2068c3870d7d 0xbc027862d0246) (w 0x13c0f5803f03d6 0x13c31a403f805e 0x6a42bd40f1805e 0x4740ee80b28203)))) (q (q (q (w 0x248407888450072 0x2112078c03f03d6 0x7440594105807e 0x248405e81050072) (w 0xbc027803f03d6 0x137a01cc0f10c5a 0x93c126812b01d2 0x14042d2857b0a0e)) (q (w 0xfcc2c5809507b2 0x93c380403f8376 0x46427284a709ae 0x17c21a84891166) (w 0xa7c3a2850100ce 0x154c1ec83b50822 0x1834059c3910376 0x1ddc01c8157082a))) (q (q (w 0x181430a81eb0c2e 0xbc027860f0bfe 0xe60ac803901ce 0x5f4235801512a1) (w 0x141c447827301f6 0x19c02f824f049a 0xed40ab86850a02 0x17440cf81bb07b2)) (q (w 0x185430285ff0c1e 0x39e0f586170eee 0x3c634084c90cfd 0x13242a441058072) (w 0x15fa095c0390233 0xfcc109820f049e 0x1b5437085d10ba6 0x105421f812b0c92))))) (q (q (q (q (w 0x4140dd8039005e 0x27c1498674820b 0x60433883ef014a 0x13a40b181f3063e) (w 0x10d4033805f04aa 0x13c42c582e903c2 0xfcc342829f0822 0x67c06e80d507b2)) (q (w 0x19fc43786770bda 0xbc027861f0cf2 0x4140ab80530072 0x5f4139409f842e) (w 0x1ec282895104de 0x141c04a80e90f8a 0x14042c5805100be 0x55c1ec83f3076a))) (q (q (w 0x39c04f80a58376 0x414017804f0072 0xcec23b409f842e 0x137408883f908d6) (w 0x104c07d84af03f6 0x8dc380807b0286 0x140425f858b0a0a 0xfcc1368213041e)) (q (w 0x1b540dd80a507b2 0x55c04f86810c92 0x105421f80e7020a 0xe601c802f009e) (w 0x13e033811103f5 0x242a01cc1590071 0x7ac017809f90d2 0x934043402f8072)))) (q (q (q (w 0x169432186b1032a 0xe610b85d10bde 0xe435882c50821 0x2da01cc2170ba2) (w 0x185431683890852 0x18144b680bd07d2 0x7ac00186170c22 0x191430a4087805e)) (q (w 0xc495896d0c1a 0x7ac04381570ad2 0xc5c3f983e4810f 0x24843ca81350282) (w 0x19ec1f9856d03d6 0x19fc043867d12f2 0x4b446f40a5805e 0x4d2047c07b011e))) (q (q (w 0xbc0f587950206 0x39e46386c4816f 0x18b2047c08f0771 0x23a081c0ab02de) (w 0xfcc2c58477065a 0x25c36d408f8376 0xf4c0818698812f 0x25c1fb808f077e)) (q (w 0x157428781eb01ce 0x21c05280b704be 0x9343ad408f805e 0x3a408b80470346) (w 0x141c435857b0b4a 0x6ec04a83d90a02 0x143c01483f30b16 0xc7c05740e984be))))))) (q (q (q (q (q (q (w 0x2bc31b86e6815f 0xc740088694815f 0x7b435384310912 0x40c17e80af0dc2) (w 0x15dc2b6825f0aba 0x11cc23b835504b6 0x162c0f5809707ee 0x3a2008c1bb07e6)) (q (w 0x14fc363869f05b2 0x25c1fb84770022 0xfcc2c581eb01ce 0x23c0dd825b0aee) (w 0x294043802f016e 0x1ec02880768023 0xd406380c30182 0x4431080358246))) (q (q (w 0x97436c4011810e 0x136c0de880880ef 0x58c11380878756 0x21fc107856711fa) (w 0x1a4c0898429085a 0x25e4396867d0cfe 0x7ac30f86790cf6 0xf64278825f0a1e)) (q (w 0xbc1f9858b0ada 0x132436f408f8022 0x29601780110dba 0x44c4be826b0a0d) (w 0x25c057c1bb0e9a 0x13c40f5808f014a 0x23e00883d90a02 0xeac23b81d909a5)))) (q (q (q (w 0x19c02f88fd06de 0x2a40898509085a 0x25e4396867d0cfe 0x13c40f586790cf6) (w 0xfcc2c5856d07b2 0x2a04bc011005e 0x1b7436b8017042e 0x1404278825f0a1e)) (q (w 0xfcc2c583d9097e 0x55c04b8011005e 0x104c4b94017811e 0x21ec057876300f6) (w 0x55c04b80170296 0x140427881eb011e 0x2482008c01107b2 0x181402c862d0272))) (q (q (w 0x10140f58001129a 0x5e33f8011005e 0x5c20a8839007d 0x2cc30a40178022) (w 0x24ac4b6860d0bfe 0x4420a81eb0002 0x18840dd809502ae 0xd41f9858b002e)) (q (w 0x189a00bc0170c42 0x7ac00880170002 0xd607581748003 0xbea01fc0f1002d) (w 0x30202cc6dd033e 0x153445e802101be 0x143c0cf87290e6e 0x9441ec84f104be))))) (q (q (q (q (w 0x1e5a047c1eb079a 0x1b842f7803900da 0x21ec03d808f0bf6 0x7ac1e6825100b2) (w 0x4412f850f082a 0xfc000802f002e 0x111418f80188003 0x9541d584570302)) (q (w 0x10d4244806700be 0x238c312849905d2 0x7ac340894d10de 0x97c2ca850f07e6) (w 0x96c2bb83d909e2 0x67c017867d0cf2 0x29c06a80dd0cee 0x55c02985e50cee))) (q (q (w 0x13c401a80010cfe 0x1d6a008c01707b2 0x934127805f0216 0x1d3400a876311fa) (w 0x190403c814b10f6 0xfcc2c5809509e2 0xf6428081bb009e 0x560cf8157005e)) (q (w 0x9bc03e84130c29 0x21ec3a6876300f6 0x6ec00a86dd11da 0xf6427880350022) (w 0x6000802f002e 0x183c008c4290169 0x5630886170bfe 0x18fc2c080b50dbd)))) (q (q (q (w 0x16cc00840178d9e 0x17bc0d485c70b8a 0x21342fb85408023 0x47403685f90bea) (w 0x143c10b859b0022 0x18b405b86e904be 0x43108003002a 0xc09180148023)) (q (w 0x4fa00ac0010c42 0x4400a86e90c6e 0x1a52008c0010c42 0xf042e4831d0b26) (w 0x1b435e86a70786 0x422680b70156 0x70430a86c70802 0x17bc0b381eb12de))) (q (q (w 0x143c3708275049a 0x1884001802f04be 0xd6c26540158022 0x1ecc471829f05ee) (w 0x93400a862d0d62 0x25bc2f7827502ce 0x190c36c86c70dc2 0x143c31081eb0022)) (q (w 0x4612f85950aba 0x132400b819f1159 0xf6427886210002 0xaa00ac011005e) (w 0x189c00a86e101c2 0x4600181eb0022 0x1844495896d0c89 0x202a00ac1570c1a)))))) (q (q (q (q (q (w 0x1ef4242890f0f5e 0xed40d8836108fe 0x16542008001042e 0xbc0ab805304be) (w 0x31c0a380c300a2 0x1ba40f58003002a 0xc0f580150246 0x185200bc5490022)) (q (w 0x58414f4015802a 0x22b44718391042e 0x40f5819f0efa 0x13c412f85950a1e) (w 0x55c207854507b2 0x190431080170296 0x25f200cc02f0022 0x1b64370804104de))) (q (q (w 0x5c00a80190da2 0x4406381570c82 0x18840f583d909e2 0x7ac04f802f0006) (w 0x110421d40018002 0x5140ca87248023 0x5e037860c802b 0x6600180010c06)) (q (w 0xbe00087730c39 0x86a01cc0010c39 0x185c303860d073e 0xc00086030c2a) (w 0x2e201fc123005e 0x32c06d80570446 0x48c06b86f10b62 0x1040aa85b08083)))) (q (q (q (w 0x1ce2027c0010c3a 0x35c020804f028e 0x401f861d005e 0x16ec4b38100805f) (w 0x161401e403f8cfe 0x1061e685d104be 0xe400c81591081 0x1b7404586d6809f)) (q (w 0xd412f85850d9e 0x49a02bc3d909e2 0x1c427a805f859a 0x17e02f80c480cf) (w 0x1b6010803b1315 0x16aa02bc0570dbd 0x19c36386c30bb6 0x1bc33b805f00d6))) (q (q (w 0x64017804f00ae 0xe403786c90072 0xfc03586e480bf 0x8401d806d0f2e) (w 0x641ec84f100be 0xbc027803900ae 0x15841cb88f48033 0x18844ba826d11f6)) (q (w 0x31c06180c100f6 0xc00b864102ae 0x13c01c8019005e 0xf6427886410136) (w 0xc0278039002e 0xc2934017805e 0x5c03a890a8007 0x3dc39d847e802f))))) (q (q (q (q (w 0x1ac090401987ba 0x217c3db85dc805f 0xc8c37785c3005e 0xc7c441402f8d92) (w 0xbc424862c8073 0xa017c25f0b2a 0x6000861d1082 0x5c341894b0d2d)) (q (w 0xe11580018002 0x25bc472831f0a7d 0x97c287811b002f 0x205c17383f10002) (w 0x405f840308a2 0xb1c0048560807f 0x46c4b7853f0926 0x143c05f881707e2))) (q (q (w 0x26000825f0aba 0x2440c983f109ed 0x90c124824b023e 0x22027c001017e) (w 0x38c4224009807e 0xb9c000804f038e 0x53c228810f019a 0x400480bf0806)) (q (w 0x1c9c0e5849e807f 0x405f8009007e 0xfe09d80008013 0x16e432a80db0101) (w 0x85c19486670cd2 0x158414b896f0a7e 0x105c2b7825f0a1e 0x5c14b404f87e2)))) (q (q (q (w 0x57c40b83f1009e 0x4004825f0a1e 0x13e0488000802f 0x202bc0930001) (w 0x90c000405f811a 0x1ae122800080cf 0x2036c2590001 0x1d7c00040758396)) (q (w 0x1f63d1800080f3 0x2040c80d0001 0x2014000408b848e 0x23e0778000811b) (w 0x2048c0030df5 0x205c0004093825e 0x26e00184e0812f 0x204fc10d0001))) (q (q (w 0x155c00040a58f1e 0x2a60018252814f 0x2055c7a10001 0x1b4c00040af824a) (w 0x2d60f280008167 0x205bc0d30001 0x1e4400040b99116 0x30e3888000817f)) (q (w 0x2062c9230001 0xc01840bb8176 0x602680008063 0x4a00dc0030035) (w 0x39408340038006 0x11c42a84768027 0x4a022c05b008a 0x1ec01080b50126))))))))) (q (q (q (q (q (q (q (w 0x1282009c56307ce 0x1d242e5817308f2 0x13c03680a707a6 0x2a4403862c809b) (w 0x14fc40585f5090a 0x4c01240938cc6 0x13542b080bd0126 0x18b412f83d90b2a)) (q (w 0x242008097003a 0x9d2009c15f002e 0x13404b40258496 0x24009801707e2) (w 0xbac032871a802f 0x13cc02785270546 0x18740ab83f10ad2 0x1dcc00b80130012))) (q (q (w 0x20403f809c8013 0x186c33286610bd6 0x92c03682750a4e 0xfc2009c3d90a2a) (w 0x1cec0334017818a 0x3cc2b080090026 0x23a004c747120e 0x1dcc00440138806)) (q (w 0x13607b808e8013 0x1582027c057013d 0x1442d1807f8722 0x2ec02b862d01ea) (w 0x13c02b83490012 0x20600484030176 0x22c16881410a41 0x1b140ad824b016e)))) (q (q (q (w 0x2ec02780810d86 0xd22040c0090806 0x13c04080c7022a 0x2405d840300ae) (w 0xc143ca80ae809f 0x3fc009c0130103 0x22e00480bb009e 0x344366833d0d4d)) (q (w 0x1b9c0b483910c6e 0x7f2047c0bb0c5a 0x1a7c151870b066e 0x1b0c35a86c50127) (w 0x150c2c5808f0cc6 0x4c316808b07e6 0x22e00480bb009e 0xcf2047c0bb01fd))) (q (q (w 0x243c474891b0722 0x18b400480b90dce 0x2ec009808b011e 0x1ad2045c009009e) (w 0x162c04586c30126 0x187404783f30a86 0x18b402780130c82 0x3d2009c0090176)) (q (w 0x15c01f8401000a 0x23ba002c0090026 0xcb437483710c6e 0x5bc1df83b900fe) (w 0x15c05d862d02d2 0xfcc12f85430aba 0x232002c009000a 0x15c002815b0496))))) (q (q (q (q (w 0x51c06040058012 0x2402b8005018e 0x1340408008800b 0x24002808f000a) (w 0x23401285608027 0x4c0b4825f0a1e 0x158443b87b28027 0x97c2ae801300be)) (q (w 0x2400280bb0c5a 0x30c3a340058e8e 0x31c0a380c10027 0x1a7a002c009000a) (w 0x48c2a4806f005e 0xeb2002c0050012 0x17c03d807910ee 0x2c400384aa8013))) (q (q (w 0x12003c40f097a 0xfc41e680059216 0x12012c24b00da 0x104333402f8056) (w 0x174406c8879042e 0x16140cf88fd006a 0xfe20b84bb04be 0x1854493896f0efd)) (q (w 0x940e7806a8083 0x6e00d80b0804b 0xc3a01fc03f0a91 0x14fc005401b8036) (w 0x187400280cf0d86 0x185c3bb800a809b 0x12ec27e804d0c22 0x97c20b83f30a1e)))) (q (q (q (w 0x26a005c61d000a 0x7d2026c16306b2 0x6a027c1b5041e 0x12ec20784bd07da) (w 0x14640fc401b882e 0x18a402785ef1022 0xfcc27e88e50d42 0x42035c0270066)) (q (w 0x1d5c2778131028a 0x140bc803e8023 0x50405a403f887e 0x9401f853b00db) (w 0x1421f801b0226 0xd436a84e88037 0x1b6426486da807f 0x23f200dc0050036))) (q (q (w 0x174c3948213009a 0x1854089804d833e 0x6c2ff860f0c22 0x97c287802503a6) (w 0x10fc00284170976 0xf601e866c8037 0x174c39486650c36 0x10fc00d86670cd6)) (q (w 0x1412f85850a1e 0x1be16080988037 0x28c29c84cf029a 0x23f4135830501b2) (w 0x1ca401a821300b2 0x143c1e6802b0a92 0x15bc25d825f0b0a 0x1b6a015c113082e)))))) (q (q (q (q (q (w 0xac36c8729042e 0x11da015c25f0a1e 0xeac0de81fb008e 0x67c47e8757044e) (w 0x1dc40898539085a 0x183c30886150c26 0x15bc25d81d30056 0xfcc2c584fd082e)) (q (w 0xa743fd84468057 0x15bc32a87d102fa 0x19b4023c021082e 0x215433480a1035a) (w 0x199433386030cd6 0x1400d802b0c36 0x44c29d401b804a 0x105c25d81808057))) (q (q (w 0x1fe02d812880f3 0x102015c06d0055 0x10fc30e81570016 0x141f984fd0036) (w 0x400f80aa8017 0xa9406488850ab6 0x6c063800b0c22 0x1872000c005004a)) (q (w 0x400280250056 0x18742e781568017 0x2c4a183f309fa 0x6c30e80010226) (w 0x7c42744001800a 0x67c005c029041e 0x1b2c36c872910fe 0xa401f401b8c76)))) (q (q (q (w 0xf3402784c9033e 0x1c00d81130a92 0x105c25d825f0a1e 0x12ac02d83f309fa) (w 0x1e000807b000a 0x13f4027804d0c29 0x105c1f9850f0976 0x183c2ff843f04be)) (q (w 0x1400386110226 0x174401e85d2800f 0x186c21f825f0b0a 0x19ac00286670cca) (w 0x10ac04c4007800e 0x106200dc539099e 0x190c03b850900de 0x7e08984170ade))) (q (q (w 0x6a012c1b7099d 0x13c026401b8226 0x7c01a801b0d9e 0x2c4013852d0226) (w 0x143c03d84ab027a 0x140426a84f104be 0x141f9856d07b2 0x15ec09980868037)) (q (w 0x162c11381790bde 0x5141f9856d0a72 0x1404089804f004a 0x3c235401f87b2) (w 0x85c2c481f9037a 0x60c0cf88150022 0x1404278804f003e 0xb04012814d07b2))))) (q (q (q (q (w 0x133c1f9856d0a72 0x183c30987710226 0x400d86110bfe 0x122a007c007000a) (w 0x174c04881db008e 0x162c12f850f0e52 0x199c42a866b07e6 0x13e409e865d0cd2)) (q (w 0x12ac022850d0b1e 0x1ec05883f30b16 0x141ec84d50002 0x3c301861b000e) (w 0x1ca400585d28003 0x1da435086a712be 0x12ac2b1805b0c5a 0x143c019802d0042))) (q (q (w 0x13c401a84d504be 0x364274400787b2 0x143c2e98029033e 0xf64278825f0b0a) (w 0x1fc0fd81f903aa 0x13c401a8501005a 0xa741d4400b87b2 0xb4417a831905ba)) (q (w 0x96c2bb84470886 0x6d410783b4801f 0x10bc297800f0506 0xcc01680270042) (w 0x14085817d015a 0xd5c15f81de801f 0x1f7c1da837508ea 0x115400780490096)))) (q (q (q (w 0x5f406c85e708ae 0x97c2c2800b02f6 0x13c401a840f0a8a 0x1524056800507b2) (w 0x1c01087690c5a 0x3ea005c0050002 0xf52007c57301f2 0x12b400740118066)) (q (w 0x4400580588037 0x2e12f850f000a 0x1aa4035817b0bdd 0x3b400240118066) (w 0x13c3688814803f 0x60c0a6846b033e 0x18402d8501030a 0xf6427883ed061e))) (q (q (w 0x1742664025800a 0x1ba2015c005053a 0xe1421383890822 0x257c363802b0846) (w 0x7c404a80230e52 0x143c012810903e6 0x162c207853704be 0x2c403d805107e6)) (q (w 0x18b400f83d909aa 0x1014002830f00ca 0x1b7436780a0803f 0xf6427883ed003e) (w 0xc4c0c1401f800a 0x4005801e8047 0x2e30e80050c4e 0x18a00fc6270009))))))) (q (q (q (q (q (w 0xc7437a86bd079e 0x1b842f086c70636 0x18b40cf807b0da2 0x194011813d07da) (w 0xf54278805100aa 0x2c00283d9061e 0x7c008801f0002 0x2364289400b800a)) (q (w 0x1474286833b0fbe 0x161401a80d9001e 0x84c107854509e2 0x174c20783d904be) (w 0x46016819f0ba2 0xc3c1ec84f10045 0x1446a8549033e 0x8e005801f0002))) (q (q (w 0x8c3168065061d 0x13240084025803e 0x105400280250a92 0x2c182801f0002) (w 0x630e80230c5a 0x224238839b00d1 0x175c394400b8086 0x15241ec8515000a)) (q (w 0x20ec36840018002 0x19a008c4090816 0x142e9824b01e6 0x263c000401f8e76) (w 0x1e40a080aa8003 0x31c0608021033e 0x8600080050a92 0x15c20785510011)))) (q (q (q (w 0xf5c2a4400982ae 0x46430e4023800a 0x1522012c0050ac2 0x24010401f803e) (w 0x200a010c001003e 0x2401080c71042 0x146a000c01f0002 0x2606380c10076)) (q (w 0x405240138026 0xe00183d8803f 0x8a010c5d10009 0x2fa011c01f0196) (w 0xae000807501e6 0x1b0c36486ef0c45 0x4002866307b6 0x1ca4288890b0072))) (q (q (w 0x774002854900a6 0x116c480802e8067 0xcc31680051216 0xce2e8866a805f) (w 0xae017802b0045 0x81407b81370451 0x1d4011807100fa 0x2ca011c001005e)) (q (w 0x4017802301ee 0x77401040238056 0x862a48001014a 0x400e402b8196) (w 0x2402f83a2803b 0x26011802b0042 0xe00080030009 0x862a487170e8d))))) (q (q (q (q (w 0x10fc000849d0031 0xd4248800e8033 0x12ec1c7838b0022 0x84c1078585064a) (w 0x174c12f841700e6 0x3e03284150ba2 0x142a4808307ad 0x3c1ea40238002)) (q (w 0xc4042826912de 0x14011862d00ca 0x3e00289290002 0x83c016801b000d) (w 0x174405080290d7e 0x143c1e684150992 0xd412f85850022 0x142a484170976))) (q (q (w 0x72003c61d001e 0x3e00c80070802 0x19404280030db5 0x6c00186c28037) (w 0x1c007862d00ca 0x197c2a0866a801f 0x3e007861c8037 0x9c00180150eb9)) (q (w 0x28401486db041e 0x4401a84c90ba2 0x1614287854900b2 0x1420b84bb04be) (w 0x2a001c0070032 0x2c418782d5006e 0x199430d81ad0cba 0x3f2005c4170a6a)))) (q (q (q (w 0x123442c839908ae 0xbbc10f821d064e 0x2c00680330a92 0x240008369091e) (w 0x19a4332861b0802 0x161433386610cda 0x12f400d800504be 0x198c3368667119e)) (q (w 0x1400080030cca 0x189c00780070032 0x600b801f000a 0x401280130041) (w 0xa14000c0011082 0x614380008007 0xc00083110041 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h40 h55 h59 h61 h67 h69 h73 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1388 u95 95),Z2537,Z3962⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4063 u124 124)⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3579,(R u82 Z903 82)⟩,⟨(R Z1153 u55 55),(R Z2218 u111 111),Z3817,(R Z1153 u55 55)⟩⟩,⟨⟨Z300,(R u32 Z1413 32),(R (R Z2642 u119 119) u123 123),Z3986⟩,⟨Z718,Z1752,(R u126 (R Z3228 u125 125) 126),Z4106⟩,⟨Z952,(R u40 Z2020 40),Z3641,Z952⟩,⟨(R u32 Z1196 32),Z2242,Z3880,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z404 u104 104),Z1490,(R (R Z2721 u55 55) u61 61),Z4008⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1802 34),Z3341,(R Z4133 u112 112)⟩,⟨Z1023,Z2091,Z3718,Z1023⟩,⟨Z1256,Z2330,Z3908,Z1256⟩⟩,⟨⟨Z529,(R u63 (R u32 Z1563 32) 63),(R Z2802 u120 120),Z4040⟩,⟨Z805,Z1880,Z3496,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3763,(R u18 Z1077 18)⟩,⟨(R u18 Z1306 18),(R u63 Z2394 63),(R Z3936 u120 120),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3969⟩,⟨Z633,(R u98 (R u65 Z1694 65) 98),Z2969,Z4084⟩,⟨Z917,(R u40 Z1965 40),Z3596,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3835,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R (R Z1446 u96 96) u124 124),Z2652,Z3993⟩,⟨Z726,Z1766,Z3318,(R Z4112 u124 124)⟩,⟨(R Z967 u67 67),(R u40 Z2031 40),Z3651,(R Z967 u67 67)⟩,⟨(R u32 Z1202 32),Z2294,Z3884,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),Z2732,(R Z4013 u124 124)⟩,⟨(R u32 Z780 32),(R u98 Z1828 98),Z3424,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1037,(R Z2114 u73 73),Z3733,Z1037⟩,⟨Z1265,(R Z2355 u62 62),(R Z3914 u120 120),Z1265⟩⟩,⟨⟨Z536,(R u63 Z1573 63),(R (R Z2881 u55 55) u64 64),Z4045⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u69 69),Z3517,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1088 18),Z2170,Z3784,(R u18 Z1088 18)⟩,⟨(R u82 Z1325 82),(R u63 Z2402 63),Z3943,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1398,(R u98 (R u82 Z2583 82) 98),Z3975⟩,⟨Z654,(R u98 Z1731 98),(R u126 Z2998 126),Z4092⟩,⟨Z934,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3616,Z934⟩,⟨(R (R Z1181 u95 95) u119 119),Z2229,Z3849,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1455,Z2656,Z3998⟩,⟨Z748,Z1778,Z3324,(R Z4120 u120 120)⟩,⟨(R u18 Z983 18),Z2067,Z3668,(R u18 Z983 18)⟩,⟨Z1235,(R Z2302 u61 61),Z3897,Z1235⟩⟩,⟨⟨Z512,(R u32 Z1503 32),(R (R Z2752 u119 119) u125 125),Z4024⟩,⟨(R u32 Z789 32),Z1852,Z3463,(R Z4145 u120 120)⟩,⟨Z1046,(R u34 Z2119 34),Z3739,Z1046⟩,⟨(R Z1286 u73 73),Z2364,Z3922,(R Z1286 u73 73)⟩⟩,⟨⟨Z557,(R u32 Z1623 32),(R (R Z2933 u59 59) u61 61),Z4053⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1906 34) 40),Z3543,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1107 82),(R Z2191 u59 59),Z3794,(R u82 Z1107 82)⟩,⟨Z1349,(R u40 Z2453 40),Z3949,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1403,(R (R Z2616 u55 55) u59 59),Z3982⟩,⟨Z671,(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),Z4098⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),Z3632,Z940⟩,⟨(R u32 Z1187 32),Z2235,Z3861,(R u32 Z1187 32)⟩⟩,⟨⟨Z334,(R Z1470 u61 61),Z2671,Z4004⟩,⟨Z755,(R Z1795 u67 67),Z3333,Z4127⟩,⟨(R u82 Z1000 82),Z2077,Z3691,(R u82 Z1000 82)⟩,⟨Z1247,(R (R Z2325 u111 111) u125 125),Z3901,Z1247⟩⟩,⟨⟨Z522,(R u126 Z1536 126),(R Z2778 u62 62),Z4034⟩,⟨Z795,Z1868,Z3489,(R Z4154 u120 120)⟩,⟨Z1064,(R u34 Z2132 34),Z3749,Z1064⟩,⟨(R u18 Z1297 18),(R u63 Z2385 63),Z3928,(R u18 Z1297 18)⟩⟩,⟨⟨Z617,(R (R u32 Z1631 32) u64 64),Z2948,Z4057⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1917 34) 40),Z3560,(R u18 Z890 18)⟩,⟨Z1132,(R Z2196 u59 59),Z3806,Z1132⟩,⟨(R Z1366 u59 59),Z2511,Z3955,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),Z2538,Z3964⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4080⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3589,(R u82 Z906 82)⟩,⟨(R Z1154 u55 55),(R (R Z2219 u111 111) u123 123),Z3823,(R Z1154 u55 55)⟩⟩,⟨⟨Z302,Z1423,(R (R Z2645 u119 119) u123 123),Z3990⟩,⟨Z720,Z1763,(R u63 Z3246 63),Z4108⟩,⟨Z961,(R u40 Z2021 40),Z3642,Z961⟩,⟨(R u32 Z1197 32),Z2253,Z3881,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z4009 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),Z3382,(R Z4135 u112 112)⟩,⟨Z1025,Z2093,Z3719,Z1025⟩,⟨Z1259,Z2331,(R Z3909 u112 112),Z1259⟩⟩,⟨⟨Z530,(R u63 Z1569 63),(R u40 Z2871 40),(R Z4041 u112 112)⟩,⟨Z808,Z1881,Z3498,Z808⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3765,(R u18 Z1081 18)⟩,⟨(R u82 Z1316 82),(R u63 Z2396 63),(R Z3938 u124 124),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3971⟩,⟨Z634,(R u98 (R u65 Z1695 65) 98),(R Z2990 u62 62),(R Z4086 u112 112)⟩,⟨Z922,Z1971,Z3602,Z922⟩,⟨(R Z1178 u119 119),Z2224,Z3837,(R Z1178 u119 119)⟩⟩,⟨⟨Z316,Z1447,Z2653,Z3994⟩,⟨Z729,Z1768,Z3319,Z4114⟩,⟨(R u18 Z971 18),(R u40 Z2033 40),Z3661,(R u18 Z971 18)⟩,⟨Z1205,(R Z2297 u61 61),Z3885,Z1205⟩⟩,⟨⟨(R u1 Z424 1),Z1500,Z2745,(R Z4014 u124 124)⟩,⟨(R u32 Z783 32),(R u98 Z1829 98),Z3439,Z4141⟩,⟨Z1038,(R Z2115 u73 73),Z3735,Z1038⟩,⟨Z1274,(R u126 Z2361 126),Z3918,Z1274⟩⟩,⟨⟨Z544,(R u32 Z1617 32),Z2912,(R Z4046 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u69 69),Z3521,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1089 18),Z2174,Z3786,(R u18 Z1089 18)⟩,⟨Z1341,(R u40 Z2446 40),Z3944,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1399 32),(R u98 (R u82 Z2586 82) 98),Z3976⟩,⟨Z660,(R u98 Z1735 98),Z3087,Z4094⟩,⟨Z935,(R (R Z2006 u104 104) u111 111),Z3617,Z935⟩,⟨Z1182,Z2230,Z3854,Z1182⟩⟩,⟨⟨Z320,Z1464,Z2664,(R Z3999 u112 112)⟩,⟨Z749,Z1780,Z3325,(R Z4122 u124 124)⟩,⟨(R u18 Z985 18),Z2070,Z3670,(R u18 Z985 18)⟩,⟨Z1236,Z2320,Z3898,Z1236⟩⟩,⟨⟨Z516,(R u32 Z1512 32),Z2753,(R Z4025 u112 112)⟩,⟨Z790,Z1854,Z3465,Z4147⟩,⟨Z1048,(R u34 Z2122 34),Z3741,Z1048⟩,⟨Z1288,(R u126 Z2365 126),Z3923,Z1288⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R u32 Z1628 32) u64 64),(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3546,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),Z2192,Z3799,(R u82 Z1109 82)⟩,⟨Z1355,(R Z2458 u64 64),Z3951,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1404,(R (R Z2619 u55 55) u59 59),Z3983⟩,⟨Z690,(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),(R Z4100 u124 124)⟩,⟨Z941,(R u40 Z2013 40),Z3633,Z941⟩,⟨Z1189,Z2236,Z3866,Z1189⟩⟩,⟨⟨Z335,(R Z1471 u61 61),Z2673,Z4005⟩,⟨Z761,(R Z1796 u67 67),Z3335,Z4128⟩,⟨(R u82 Z1007 82),Z2080,Z3697,(R u82 Z1007 82)⟩,⟨Z1248,(R (R Z2326 u111 111) u125 125),Z3902,Z1248⟩⟩,⟨⟨Z524,(R u63 (R u32 Z1557 32) 63),(R Z2779 u62 62),Z4037⟩,⟨(R u32 Z796 32),Z1872,Z3491,(R Z4156 u124 124)⟩,⟨(R Z1070 u69 69),(R u34 Z2134 34),Z3756,(R Z1070 u69 69)⟩,⟨(R u18 Z1299 18),(R u63 Z2388 63),Z3929,(R u18 Z1299 18)⟩⟩,⟨⟨Z618,Z1659,Z2958,Z4059⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1918 34) 40),Z3572,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1135,Z2198,Z3808,Z1135⟩,⟨(R Z1367 u59 59),Z2512,(R Z3957 u120 120),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R Z1390 u95 95) u123 123),Z2539,Z3965⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),Z2965,Z4082⟩,⟨(R u82 Z907 82),Z1958,Z3591,(R u82 Z907 82)⟩,⟨(R Z1155 u55 55),(R (R Z2221 u111 111) u123 123),Z3826,(R Z1155 u55 55)⟩⟩,⟨⟨Z309,Z1428,(R (R Z2646 u119 119) u123 123),Z3991⟩,⟨Z721,Z1764,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4109⟩,⟨(R Z964 u67 67),(R u40 Z2025 40),Z3644,(R Z964 u67 67)⟩,⟨(R u32 Z1199 32),Z2258,Z3882,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z4010 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),Z3384,(R Z4136 u112 112)⟩,⟨Z1027,Z2102,Z3722,Z1027⟩,⟨Z1260,Z2333,Z3910,Z1260⟩⟩,⟨⟨Z531,(R u63 Z1571 63),Z2872,Z4042⟩,⟨Z814,Z1886,Z3500,Z814⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3773,(R u18 Z1083 18)⟩,⟨(R u82 Z1319 82),(R u63 Z2398 63),Z3940,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1394,(R u34 (R u18 Z2561 18) 34),(R Z3972 u112 112)⟩,⟨Z647,(R u34 (R Z1729 u2 2) 34),(R Z2991 u62 62),Z4089⟩,⟨Z924,(R Z1984 u55 55),Z3613,Z924⟩,⟨(R (R Z1179 u95 95) u119 119),Z2226,Z3847,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1452,Z2654,Z3996⟩,⟨Z735,Z1769,Z3321,(R Z4115 u112 112)⟩,⟨(R u18 Z972 18),Z2064,Z3663,(R u18 Z972 18)⟩,⟨Z1211,(R Z2299 u61 61),Z3886,Z1211⟩⟩,⟨⟨Z497,(R u32 Z1501 32),(R (R Z2747 u119 119) u125 125),Z4021⟩,⟨(R u32 Z785 32),(R u98 Z1839 98),Z3456,Z4142⟩,⟨Z1039,(R Z2116 u73 73),Z3737,Z1039⟩,⟨(R Z1282 u73 73),Z2362,Z3919,(R Z1282 u73 73)⟩⟩,⟨⟨Z545,(R u32 Z1618 32),Z2922,(R Z4048 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u69 69),Z3524,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1094 18),Z2179,Z3787,(R u18 Z1094 18)⟩,⟨Z1343,Z2448,Z3945,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1400 32),Z2594,(R Z3977 u120 120)⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1736 98),(R (R Z3092 u59 59) u64 64),(R Z4095 u120 120)⟩,⟨Z936,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3619,Z936⟩,⟨(R u32 Z1184 32),Z2231,Z3858,(R u32 Z1184 32)⟩⟩,⟨⟨Z322,Z1468,Z2665,(R Z4000 u112 112)⟩,⟨Z750,Z1789,Z3327,(R Z4124 u112 112)⟩,⟨(R u82 Z997 82),Z2074,Z3684,(R u82 Z997 82)⟩,⟨Z1239,(R (R Z2323 u111 111) u125 125),Z3899,Z1239⟩⟩,⟨⟨Z518,(R Z1525 u62 62),Z2756,(R Z4030 u120 120)⟩,⟨(R u32 Z793 32),Z1866,Z3467,(R Z4149 u124 124)⟩,⟨Z1051,(R u34 Z2125 34),Z3742,Z1051⟩,⟨(R u18 Z1290 18),(R u126 Z2374 126),Z3924,(R u18 Z1290 18)⟩⟩,⟨⟨Z588,(R (R u32 Z1629 32) u64 64),(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3553,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),Z3800,(R u82 Z1113 82)⟩,⟨(R Z1363 u59 59),Z2488,(R Z3952 u112 112),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u32 Z1407 32),(R (R Z2620 u55 55) u59 59),Z3984⟩,⟨Z694,Z1746,(R u128 (R u126 Z3214 126) 128),Z4104⟩,⟨Z948,(R u40 Z2016 40),Z3635,Z948⟩,⟨(R u32 Z1190 32),Z2240,Z3868,(R u32 Z1190 32)⟩⟩,⟨⟨Z336,(R Z1473 u61 61),(R (R Z2699 u120 120) u124 124),Z4006⟩,⟨(R Z772 u111 111),(R u40 (R u34 Z1800 34) 40),Z3337,(R Z4129 u120 120)⟩,⟨(R u82 Z1011 82),Z2088,Z3706,(R u82 Z1011 82)⟩,⟨Z1251,(R (R Z2328 u111 111) u125 125),Z3905,Z1251⟩⟩,⟨⟨Z525,(R u63 (R u32 Z1560 32) 63),(R u126 Z2787 126),Z4038⟩,⟨(R u32 Z797 32),Z1874,Z3493,(R Z4158 u120 120)⟩,⟨(R Z1072 u69 69),(R u98 Z2145 98),Z3758,(R Z1072 u69 69)⟩,⟨(R u18 Z1302 18),(R u63 Z2390 63),(R Z3931 u112 112),(R u18 Z1302 18)⟩⟩,⟨⟨Z621,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4060⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3575,(R u82 Z901 82)⟩,⟨Z1141,Z2211,Z3810,Z1141⟩,⟨Z1369,Z2513,(R Z3959 u124 124),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3968⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),Z2968,Z4083⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 Z1962 40),Z3594,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1167,(R (R Z2222 u111 111) u123 123),Z3830,Z1167⟩⟩,⟨⟨Z314,(R (R Z1442 u96 96) u124 124),Z2647,Z3992⟩,⟨Z724,Z1765,Z3317,(R Z4110 u120 120)⟩,⟨(R Z966 u67 67),(R u40 Z2028 40),Z3649,(R Z966 u67 67)⟩,⟨(R u32 Z1200 32),Z2276,Z3883,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4012⟩,⟨Z777,(R u98 Z1827 98),Z3385,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1032,(R Z2112 u73 73),Z3724,Z1032⟩,⟨Z1262,(R Z2354 u62 62),Z3912,Z1262⟩⟩,⟨⟨Z532,(R u63 Z1572 63),(R u40 Z2878 40),Z4044⟩,⟨Z830,Z1892,Z3505,Z830⟩,⟨(R u18 Z1087 18),Z2166,Z3774,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),(R u63 Z2401 63),Z3942,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1395 32),(R u98 (R u82 Z2577 82) 98),Z3973⟩,⟨Z648,(R u98 Z1730 98),(R u126 Z2997 126),Z4090⟩,⟨Z926,Z1997,Z3614,Z926⟩,⟨(R (R Z1180 u95 95) u119 119),Z2228,Z3848,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1453,Z2655,Z3997⟩,⟨Z747,Z1777,Z3323,Z4116⟩,⟨(R u18 Z981 18),Z2065,Z3665,(R u18 Z981 18)⟩,⟨Z1214,(R Z2300 u61 61),Z3896,Z1214⟩⟩,⟨⟨Z498,(R u32 Z1502 32),(R (R Z2748 u119 119) u125 125),Z4023⟩,⟨(R u32 Z787 32),(R u98 Z1841 98),Z3460,Z4143⟩,⟨Z1043,Z2117,Z3738,Z1043⟩,⟨(R Z1285 u73 73),(R u126 Z2363 126),Z3921,(R Z1285 u73 73)⟩⟩,⟨⟨Z548,(R u32 Z1620 32),Z2932,Z4052⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3540,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),Z2185,Z3789,(R u82 Z1103 82)⟩,⟨Z1344,(R u40 Z2450 40),Z3948,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1401 32),(R (R Z2615 u55 55) u59 59),(R Z3979 u124 124)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),(R Z4096 u120 120)⟩,⟨Z937,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3620,Z937⟩,⟨Z1186,Z2233,Z3860,Z1186⟩⟩,⟨⟨Z323,(R Z1469 u61 61),Z2670,Z4003⟩,⟨Z751,(R Z1794 u67 67),Z3328,Z4125⟩,⟨(R u82 Z998 82),Z2076,Z3686,(R u82 Z998 82)⟩,⟨Z1245,(R Z2324 u111 111),Z3900,Z1245⟩⟩,⟨⟨Z519,Z1532,Z2757,(R Z4032 u124 124)⟩,⟨(R u32 Z794 32),Z1867,Z3488,Z4153⟩,⟨Z1053,(R u34 Z2131 34),Z3745,Z1053⟩,⟨(R u18 Z1293 18),(R u126 Z2375 126),Z3927,(R u18 Z1293 18)⟩⟩,⟨⟨Z616,(R (R u32 Z1630 32) u64 64),(R (R Z2938 u59 59) u61 61),(R Z4056 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1916 34) 40),Z3559,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,(R Z2195 u59 59),Z3803,Z1129⟩,⟨(R Z1364 u59 59),Z2499,Z3953,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨Z287,(R u32 Z1412 32),(R (R Z2641 u119 119) u123 123),Z3985⟩,⟨Z695,Z1751,(R u128 (R u126 Z3216 126) 128),(R Z4105 u112 112)⟩,⟨Z950,(R u40 Z2019 40),Z3639,Z950⟩,⟨(R u32 Z1191 32),Z2241,Z3875,(R u32 Z1191 32)⟩⟩,⟨⟨Z346,Z1481,Z2700,Z4007⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1801 34),Z3339,(R Z4131 u124 124)⟩,⟨(R u82 Z1012 82),Z2089,Z3716,(R u82 Z1012 82)⟩,⟨Z1254,Z2329,Z3906,Z1254⟩⟩,⟨⟨Z528,(R u63 (R u32 Z1562 32) 63),(R u126 Z2788 126),Z4039⟩,⟨Z804,Z1875,Z3495,(R Z4160 u124 124)⟩,⟨(R Z1074 u69 69),(R u98 Z2148 98),Z3762,(R Z1074 u69 69)⟩,⟨(R u18 Z1303 18),(R u63 Z2392 63),Z3934,(R u18 Z1303 18)⟩⟩,⟨⟨Z622,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4061 u120 120)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),Z3578,(R u82 Z902 82)⟩,⟨(R Z1151 u55 55),(R (R Z2217 u111 111) u123 123),Z3813,(R Z1151 u55 55)⟩,⟨Z1375,Z2525,Z3961,Z1375⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
