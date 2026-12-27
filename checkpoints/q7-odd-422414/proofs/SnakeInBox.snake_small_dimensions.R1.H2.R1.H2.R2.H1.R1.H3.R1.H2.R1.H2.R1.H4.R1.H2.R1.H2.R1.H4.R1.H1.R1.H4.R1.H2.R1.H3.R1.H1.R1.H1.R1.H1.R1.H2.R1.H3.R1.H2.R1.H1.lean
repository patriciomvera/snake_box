import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2395708 : Store4 := (node (node (node (node (node (lf 90119) (lf 132504104607913) (lf 123709622395033) (lf 3482023)) (node (lf 11879456911) (lf 68723570860061) (lf 129207851638955) (lf 128653330300956)) (node (lf 10671579283) (lf 14027399305) (lf 1990871) (lf 113261912113206)) (node (lf 1026919682631073954) (lf 8855446076609906966728) (lf 3326247) (lf 126458870415456))) (node (node (lf 4764852231) (lf 7852171315) (lf 193520556802136) (lf 3416479)) (node (lf 14161207443) (lf 1441187618913452080) (lf 8855504637150434525356) (lf 126454441230366)) (node (lf 1288046537603203086) (lf 1053955576194228362) (lf 1024107) (lf 827450)) (node (lf 7046897705) (lf 1089988771796639890) (lf 3522881) (lf 128658296356966))) (node (node (lf 1812062219) (lf 1396146674501730326) (lf 1941733) (lf 128652524994576)) (node (lf 47830836371475) (lf 1745101) (lf 132506722107568) (lf 14362632278)) (node (lf 12953313425) (lf 114363102478534) (lf 139104597409980) (lf 133053792796736)) (node (lf 4094042157) (lf 1761367) (lf 3539279) (lf 4094042157))) (node (node (lf 43432789794827) (lf 106115288604825) (lf 1908841) (lf 15369175064)) (node (lf 7896026202252887867526) (lf 1035945575462789254) (lf 66528306159701) (lf 12886327360)) (node (lf 417827) (lf 62128917192721) (lf 3522833) (lf 128656685744206)) (node (lf 1450033) (lf 66526426882073) (lf 3490145) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1466419) (lf 9150562459341049888920) (lf 3309941)) (node (lf 7674638247921714299016) (lf 68723839311901) (lf 129207784521898) (lf 138548935098396)) (node (lf 33537051025429) (lf 8560262142083443769480) (lf 1761463) (lf 15369420854)) (node (lf 10846928731713944436742) (lf 8855446076609906933904) (lf 3326259) (lf 136354475212896))) (node (node (lf 11208351879) (lf 12685058227) (lf 15101264080) (lf 86871082516496)) (node (lf 29139004497941) (lf 12953559225) (lf 1657386792527921232) (lf 136350046027806)) (node (lf 1288046537603203086) (lf 7315529805) (lf 876603) (lf 16107044922)) (node (lf 15637749927) (lf 7852433491) (lf 3227973) (lf 138553901154406))) (node (node (lf 13624270987) (lf 35737953558569) (lf 1612345848116297798) (lf 138548129792016)) (node (lf 47832447049751) (lf 47834058006599) (lf 7852679219) (lf 15704342563)) (node (lf 12953297049) (lf 1712209) (lf 3227907) (lf 14362001475)) (node (lf 15906218155) (lf 1540278906820018198) (lf 3342675) (lf 15906218155))) (node (node (lf 96217938927759) (lf 9150418326558640242840) (lf 136905372803273) (lf 133051108442136)) (node (lf 10330573028832560988168) (lf 4899528713) (lf 139104664576213) (lf 15033811040)) (node (lf 1466531) (lf 123709085573321) (lf 3391773) (lf 138552290541646)) (node (lf 62126769446953) (lf 103971162662587912732344344) (lf 3309923) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 63225610002451) (lf 1654938) (lf 3424633)) (node (lf 5570207763) (lf 139101174472861) (lf 139104396091627) (lf 100066161770526)) (node (lf 51131384569877) (lf 13893214411) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 127005338443943) (lf 63227757748243) (lf 3522871) (lf 15705350250))) (node (node (lf 13356032135) (lf 12685058197) (lf 1053968771944571042) (lf 9664151568)) (node (lf 954862087519248530) (lf 581699) (lf 132507057856721) (lf 12214255651)) (node (lf 87421510402190) (lf 15906513101) (lf 8389566525) (lf 12885450816)) (node (lf 8560118009301034123400) (lf 6241820693) (lf 3162439) (lf 138554169589866))) (node (node (lf 15944059559947) (lf 66524816023605) (lf 128108608643271) (lf 11678187544)) (node (lf 100615985504407) (lf 98531217821732469624815622) (lf 16443662547) (lf 16241279011)) (node (lf 15101075613) (lf 62127843434569) (lf 3326211) (lf 16107044931)) (node (lf 15906218125) (lf 972895731106496662) (lf 3490135) (lf 15906218125))) (node (node (lf 113811198697611) (lf 4094124059) (lf 9150666052579048063144) (lf 11678220316)) (node (lf 17044376608779) (lf 7047159881) (lf 139104664330421) (lf 15704899690)) (node (lf 1417379) (lf 123709085573265) (lf 3490079) (lf 126458199326806)) (node (lf 106114751783081) (lf 123709622509769) (lf 3457383) (lf 106114751783081)))) (node (node (node (lf 2617319431) (lf 1089970077883973778) (lf 68725987057693) (lf 3539321)) (node (lf 5570453523) (lf 1135011022027194524) (lf 139104127639725) (lf 113260301500446)) (node (lf 12684861589) (lf 15772278987) (lf 136905641238745) (lf 548922)) (node (lf 8486322021408760414342) (lf 14295916691) (lf 3408193) (lf 16643981413))) (node (node (lf 110511187370119) (lf 1499191) (lf 893029) (lf 117657408552976)) (node (lf 47830836387863) (lf 696397) (lf 132506990739664) (lf 12885426211)) (node (lf 15100797085) (lf 1504246261309063182) (lf 139104597409980) (lf 15369502784)) (node (lf 129204361715851) (lf 14295916693) (lf 3359055) (lf 136355683172466))) (node (node (lf 1171471) (lf 106115288719529) (lf 15504007367) (lf 10201096216)) (node (lf 100615985488007) (lf 127008023109831) (lf 16309182643) (lf 16912449571)) (node (lf 15101075601) (lf 62128917192781) (lf 3514795) (lf 117661569302606)) (node (lf 792729753094504590) (lf 53332287348809) (lf 3318163) (lf 792729753094504590))) (node (node (lf 113811198828687) (lf 35738222026805) (lf 1925227) (lf 113260167282716)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 2040039) (lf 16912859260)) (node (lf 1876137) (lf 132505178579089) (lf 3309861) (lf 136353804124246)) (node (lf 132504104607919) (lf 136904298930389) (lf 3285391) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 132503030800529) (lf 136903761928345) (lf 3506545)) (node (lf 14026940559) (lf 35738221977629) (lf 129758144512202) (lf 131951865233436)) (node (lf 10671579275) (lf 15638143177) (lf 1990839) (lf 117659958689846)) (node (lf 1368103) (lf 8265082710607389065360) (lf 3162419) (lf 128657893703776))) (node (node (lf 9597689991) (lf 7852204085) (lf 193520556802128) (lf 3383707)) (node (lf 12013756563) (lf 175926223011896) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 157232243359766) (lf 6241755211) (lf 1024059) (lf 1876026)) (node (lf 11879653543) (lf 1744981) (lf 3547567) (lf 131956831289446))) (node (node (lf 5033287691) (lf 1396146124410372118) (lf 2007269) (lf 131951059927056)) (node (lf 47832446984211) (lf 1876173) (lf 1990771) (lf 15033720928)) (node (lf 15100797073) (lf 114363102478478) (lf 3162371) (lf 136352327729216)) (node (lf 7315267629) (lf 1540279456911474758) (lf 3162451) (lf 7315267629))) (node (node (lf 43432789794823) (lf 136902151184553) (lf 66528037642343) (lf 126454038577176)) (node (lf 1253401) (lf 1646665) (lf 68727597867093) (lf 1425475)) (node (lf 811043) (lf 123709085573325) (lf 3490073) (lf 131955220676686)) (node (lf 35737416605713) (lf 66526963769429) (lf 3514795) (lf 35737416605713)))) (node (node (node (lf 1335431) (lf 32439284441139) (lf 14161633435) (lf 3342709)) (node (lf 1204243) (lf 106115557138589) (lf 1941613) (lf 10603487262)) (node (lf 51129237069845) (lf 1663051) (lf 1117025763931635894) (lf 126456051843126)) (node (lf 10847144904496058220550) (lf 8855446076609772716176) (lf 3359031) (lf 138553498501216))) (node (node (lf 13355835527) (lf 16443154611) (lf 1859683) (lf 10939924496)) (node (lf 46731190542357) (lf 12953559217) (lf 1657386792527921200) (lf 138549069316126)) (node (lf 10671579287) (lf 7315628109) (lf 1702428836518248506) (lf 16241279034)) (node (lf 12416589993) (lf 6241853525) (lf 3260741) (lf 131957099724906))) (node (node (lf 11476885643) (lf 35737953558553) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 47832446984199) (lf 56630687948871) (lf 7718330451) (lf 15704809578)) (node (lf 15100780697) (lf 62127843434573) (lf 3260675) (lf 15033172035)) (node (lf 12685025453) (lf 14564384979) (lf 3359063) (lf 12685025453))) (node (node (lf 113811198713999) (lf 33539064487963) (lf 136905372803241) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 139104664576181) (lf 1425509)) (node (lf 1859747) (lf 132505178595529) (lf 3359007) (lf 123159664394326)) (node (lf 62126769446929) (lf 123709622509781) (lf 3342691) (lf 62126769446929)))) (node (node (node (lf 89070240874630) (lf 92487031301390908245950482) (lf 14094516378) (lf 3449251)) (node (lf 5570224147) (lf 139100905971869) (lf 132507057873101) (lf 10603675678)) (node (lf 10478020865789331144716) (lf 129206509478091) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 100617059360903) (lf 12470512450370236071954) (lf 3522875) (lf 16108003440))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 1089997568963535010) (lf 105562780467216)) (node (lf 1237015) (lf 614467) (lf 132507057856689) (lf 12215148598)) (node (lf 10671595673) (lf 15906480269) (lf 8389369917) (lf 113262583201856)) (node (lf 1400875) (lf 7852433429) (lf 3162443) (lf 133057014022256))) (node (node (lf 24740957921293) (lf 66524816023593) (lf 128108608643239) (lf 100065759117336)) (node (lf 100615582834823) (lf 118211393167559) (lf 134706483716307) (lf 16241680498)) (node (lf 12953264273) (lf 62128917192783) (lf 3350935) (lf 16241279043)) (node (lf 97318524510351) (lf 1777753) (lf 3539287) (lf 97318524510351))) (node (node (lf 96217938911367) (lf 3959840795) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 32437673631771) (lf 7047028745) (lf 9298276040563618513076) (lf 16107552880)) (node (lf 1482915) (lf 132505178595473) (lf 3522847) (lf 128657222615126)) (node (lf 97318524493969) (lf 136904298930391) (lf 3506535) (lf 97318524493969)))) (node (node (node (lf 4764803079) (lf 1482805) (lf 12839492372788570325020) (lf 3187075)) (node (lf 10403094675) (lf 1581121) (lf 139104396091597) (lf 117658348077086)) (node (lf 846763051944411276) (lf 13893197963) (lf 136905641238713) (lf 13825065018)) (node (lf 8486322024707295297670) (lf 16309215443) (lf 3440961) (lf 16644874360))) (node (node (lf 110512261243017) (lf 31339772796951) (lf 958565) (lf 123154966773776)) (node (lf 47830433718279) (lf 11953940565911115726914) (lf 132506990739632) (lf 12886237248)) (node (lf 10671562897) (lf 1504246261309030414) (lf 16980541628) (lf 126456722931776)) (node (lf 783720904639398026) (lf 16443449557) (lf 3440975) (lf 138554706460786))) (node (node (lf 17043571204107) (lf 106115288719513) (lf 15504007335) (lf 113259898847256)) (node (lf 118208171532423) (lf 118211393151111) (lf 1099011914909499570) (lf 16912769148)) (node (lf 1008893188419813520) (lf 53331750395921) (lf 3547567) (lf 123159127523406)) (node (lf 96768768688270) (lf 66526963769431) (lf 3375457) (lf 96768768688270))) (node (node (lf 7600770206283894702214) (lf 35738222026797) (lf 7315742819) (lf 117658213859356)) (node (lf 10671595675) (lf 13490512009) (lf 2040023) (lf 12214288438)) (node (lf 1482925) (lf 132506252353737) (lf 3326245) (lf 138552827412566)) (node (lf 132503030849681) (lf 123709622493337) (lf 3375473) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607889) (lf 9150593986187843240136) (lf 3539313)) (node (lf 11879456905) (lf 35738221912093) (lf 129758144512170) (lf 133051376877596)) (node (lf 711654513434574986) (lf 14564270217) (lf 1892567) (lf 123157516910646)) (node (lf 56628540153895) (lf 8855378520966094717072) (lf 3277107) (lf 131956428636256))) (node (node (lf 11208302727) (lf 4094074901) (lf 193520556769360) (lf 83572547584016)) (node (lf 14161240211) (lf 175926223011888) (lf 1974385) (lf 131951999451166)) (node (lf 157232243359758) (lf 7315497035) (lf 942187) (lf 15435874362)) (node (lf 12416524455) (lf 5973385299) (lf 3178821) (lf 133056342933606))) (node (node (lf 10403045515) (lf 828762948696850582) (lf 1892455) (lf 133050571571216)) (node (lf 30238650327047) (lf 125358554317000) (lf 7852679267) (lf 15435874339)) (node (lf 15101075615) (lf 114363102445710) (lf 3187075) (lf 138551351017536)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3277139) (lf 11879686315))) (node (node (lf 96216999387275) (lf 136901614182553) (lf 132506789404841) (lf 128653061865496)) (node (lf 48929945329673) (lf 5436416071) (lf 112434676543674628493180980) (lf 13825851470)) (node (lf 1368227) (lf 132505178595533) (lf 3522841) (lf 133054732320846)) (node (lf 62126769446957) (lf 66526963769417) (lf 3539297) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 1720522) (lf 3252619)) (node (lf 1812111379) (lf 139101174472885) (lf 68727060930637) (lf 10940039198)) (node (lf 33537051025421) (lf 43435877294091) (lf 2039929) (lf 128655075131446)) (node (lf 100617059377319) (lf 1728595) (lf 3424567) (lf 15436914790))) (node (node (lf 11208417415) (lf 12685090997) (lf 106994141370980030466244642) (lf 11678122000)) (node (lf 954848893111279762) (lf 12953526449) (lf 1657386792527724592) (lf 1425443)) (node (lf 10671579279) (lf 14027432139) (lf 2072701) (lf 16643981370)) (node (lf 15637815465) (lf 7852466261) (lf 3293509) (lf 133056611369066))) (node (node (lf 13624369291) (lf 66524816023607) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 118207768879251) (lf 47834057990151) (lf 7718199347) (lf 16107044899)) (node (lf 12953297041) (lf 44535523155985) (lf 3285391) (lf 15435874371)) (node (lf 15906250925) (lf 14430134471) (lf 3424599) (lf 15906250925))) (node (node (lf 96217938911371) (lf 4094124083) (lf 132506789159081) (lf 138548666662936)) (node (lf 1269787) (lf 7047094345) (lf 139104933028053) (lf 1876142)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 3440927) (lf 14362124374)) (node (lf 106114751783085) (lf 136903762043093) (lf 3359079) (lf 106114751783085)))) (node (node (node (lf 1105927) (lf 92487031319405306755432466) (lf 53332555767837) (lf 3473785)) (node (lf 3422773267) (lf 139100905906333) (lf 132507057873069) (lf 105563719991326)) (node (lf 10537361557) (lf 15772262603) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 127005875364007) (lf 14430150867) (lf 3350935) (lf 16241279077))) (node (node (lf 84122371432583) (lf 16443154581) (lf 827491) (lf 9664225296)) (node (lf 17044108140563) (lf 680003) (lf 132507057660081) (lf 475171)) (node (lf 10671595665) (lf 1695823) (lf 139104664527037) (lf 117660629778496)) (node (lf 96218878664843) (lf 14564368595) (lf 3293515) (lf 136355548954736))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 15638257863) (lf 10201022488)) (node (lf 118207768879239) (lf 113812943986823) (lf 134706483585203) (lf 16643981347)) (node (lf 15100747921) (lf 53331750412305) (lf 3449251) (lf 16643981379)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3211609) (lf 792729753094504590))) (node (node (lf 113810124955783) (lf 11584825526706189451290) (lf 9150634525732254580904) (lf 10469457948)) (node (lf 32437673615379) (lf 14027399367) (lf 9150688575524852891828) (lf 16241770610)) (node (lf 1417385) (lf 132506252353741) (lf 3178789) (lf 131955757547606)) (node (lf 132503030849705) (lf 136903762043081) (lf 3539303) (lf 132503030849705)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 1843297) (lf 3219847)) (node (lf 14161191059) (lf 35738222010417) (lf 139104396091565) (lf 123155906297886)) (node (lf 1302559) (lf 129206509461643) (lf 1121530463204868280) (lf 14362001466)) (node (lf 3288670247) (lf 14430134419) (lf 3473729) (lf 16912449637))) (node (node (lf 900803498022609030) (lf 1396146674501828646) (lf 1876195) (lf 15369109520)) (node (lf 47832447000599) (lf 1679561) (lf 1085497268139327664) (lf 13825761358)) (node (lf 12953313433) (lf 1504245711217672206) (lf 16980476092) (lf 128655746220096)) (node (lf 1053937981860438178) (lf 16443416725) (lf 3457359) (lf 138555109113976))) (node (node (lf 17043571204103) (lf 106115288703129) (lf 15503777959) (lf 117657945423896)) (node (lf 118209782210711) (lf 127007486173319) (lf 2007157) (lf 12215238710)) (node (lf 1008911880251736208) (lf 62128917192777) (lf 3383707) (lf 15369617486)) (node (lf 96768768655502) (lf 53332287348761) (lf 3440993) (lf 96768768655502))) (node (node (lf 10035389090457605750796) (lf 35738222026781) (lf 130307900334283) (lf 123155772080156)) (node (lf 10537361555) (lf 14564335817) (lf 2039991) (lf 105565330604086)) (node (lf 1876141) (lf 123709085524113) (lf 3211559) (lf 15033213024)) (node (lf 132504104607917) (lf 136903762026649) (lf 3441009) (lf 132504104607917))))) (node (node (node (node (lf 1138823) (lf 8855301943827363070096) (lf 8265118743802991411352) (lf 3277173)) (node (lf 14027202705) (lf 68723839311917) (lf 129758144315562) (lf 136349911810076)) (node (lf 1286173) (lf 15638012041) (lf 1892535) (lf 12214640694)) (node (lf 56628540137479) (lf 8855446076609906966672) (lf 3309875) (lf 133055940280416))) (node (node (lf 10134610055) (lf 12416622771) (lf 15101272273) (lf 85771570872336)) (node (lf 14161436819) (lf 175926222979120) (lf 62129454063665) (lf 133051511095326)) (node (lf 157232243326990) (lf 6241787981) (lf 942139) (lf 15704342586)) (node (lf 11342766217) (lf 6241820755) (lf 3195205) (lf 136354877866086))) (node (node (lf 11476787339) (lf 1515577) (lf 57731273252903) (lf 136349106503696)) (node (lf 47830836371463) (lf 1630279) (lf 7852679251) (lf 15436374118)) (node (lf 10537345169) (lf 113813011087502) (lf 3195139) (lf 13825065027)) (node (lf 12684992683) (lf 1540279456911376406) (lf 3293523) (lf 12684992683))) (node (node (lf 96216999387271) (lf 9150449853405433594024) (lf 136904835915977) (lf 131951596797976)) (node (lf 10330573028832560988180) (lf 7047028807) (lf 139104933028083) (lf 14362722390)) (node (lf 1400995) (lf 114912858316945) (lf 3244315) (lf 136353267253326)) (node (lf 35737416572945) (lf 66526963769369) (lf 3162467) (lf 35737416572945)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 1720474) (lf 3375481)) (node (lf 3422724115) (lf 139101174472877) (lf 110016824868412175078228012) (lf 11678236702)) (node (lf 51131384569883) (lf 12175328511995280900106) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 96218610196615) (lf 47834460741651) (lf 3506487) (lf 15704342629))) (node (node (lf 13355901063) (lf 16443187381) (lf 133606435250403) (lf 100065222246416)) (node (lf 954862087250813074) (lf 106115490054320) (lf 1657386792259289136) (lf 1425571)) (node (lf 10671546511) (lf 15906480331) (lf 8389566557) (lf 16912449594)) (node (lf 15637881001) (lf 7852499029) (lf 3342661) (lf 136355146301546))) (node (node (lf 13624500363) (lf 66524279136281) (lf 1612345298024710182) (lf 10939990040)) (node (lf 87421443301511) (lf 56630151012359) (lf 16443662563) (lf 16107462768)) (node (lf 15100780689) (lf 53331750412361) (lf 3293443) (lf 15704342595)) (node (lf 15906349229) (lf 14430134423) (lf 3473751) (lf 15906349229))) (node (node (lf 113810124955787) (lf 4094124075) (lf 136904835670185) (lf 86871887822876)) (node (lf 17044376608787) (lf 5436416009) (lf 139104933028021) (lf 15436464230)) (node (lf 1384611) (lf 132506252353743) (lf 3473695) (lf 15369683030)) (node (lf 132503030849709) (lf 119311441764505) (lf 3424615) (lf 132503030849709)))) (node (node (node (lf 1006706695) (lf 819754100241744018) (lf 53332555702301) (lf 3506553)) (node (lf 5570256915) (lf 864795044384964764) (lf 139104127639757) (lf 10603749406)) (node (lf 12684861595) (lf 13758980235) (lf 16712114361) (lf 12885426234)) (node (lf 127005338427527) (lf 16309199059) (lf 3375425) (lf 16242221170))) (node (node (lf 92919001325703) (lf 9002857885867424759956) (lf 860261) (lf 113259361976336)) (node (lf 30238650343447) (lf 811075) (lf 132506789224625) (lf 1335354)) (node (lf 12953313437) (lf 1504246261309063238) (lf 16980541676) (lf 123158187999296)) (node (lf 129204361732267) (lf 16443416787) (lf 3342667) (lf 138554572243056))) (node (node (lf 918828892453707914) (lf 106115288719541) (lf 128108608413863) (lf 105563317338136)) (node (lf 100615985488019) (lf 118210990497927) (lf 16309313747) (lf 16644333688)) (node (lf 15101075609) (lf 62127843434513) (lf 3482023) (lf 16912449603)) (node (lf 96768768688294) (lf 66526426882133) (lf 3244381) (lf 96768768688294))) (node (node (lf 113811198697607) (lf 1548349) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 32437673615371) (lf 14564270279) (lf 2040051) (lf 16644423800)) (node (lf 1482921) (lf 123709085556881) (lf 3260709) (lf 133055269191766)) (node (lf 106114751783057) (lf 119311441666201) (lf 3244397) (lf 106114751783057)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 1585320401323098192) (lf 3342715)) (node (lf 10403111059) (lf 1441187618913452080) (lf 139104127393965) (lf 15369224222)) (node (lf 17044242358287) (lf 15772246155) (lf 1024115) (lf 15033172026)) (node (lf 3825541159) (lf 16309182611) (lf 3506497) (lf 16913309820))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 1908965) (lf 126453501706256)) (node (lf 30238650327059) (lf 1745097) (lf 132506990543024) (lf 14362001443)) (node (lf 15100797081) (lf 114912858300559) (lf 139104597409980) (lf 131954281152576)) (node (lf 1053936882281627786) (lf 1098997070630109332) (lf 3490127) (lf 1053936882281627786))) (node (node (lf 43432789811215) (lf 136902151184565) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 118209782145159) (lf 1035941177416278150) (lf 68727597867123) (lf 1425466)) (node (lf 319523) (lf 53331750363153) (lf 3457297) (lf 126457662455886)) (node (lf 96218677297294) (lf 66526426882121) (lf 3473761) (lf 96218677297294))) (node (node (lf 10035389090457605734408) (lf 68723839311931) (lf 130307900137643) (lf 126454307012636)) (node (lf 10537361547) (lf 15638077641) (lf 1990887) (lf 12214362166)) (node (lf 1876149) (lf 132505178546321) (lf 3309863) (lf 15369764960)) (node (lf 132503030833297) (lf 136904298930377) (lf 3457393) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efe31681eb0dc1 0x11223e0c353066d 0x112a3e1c2b1056e 0xb123e2c15f02c6) (w 0xbd41a147c785fa 0x1efc25747c9868e 0x1f3631185ec8f97 0x165c2b5c6230ad5)) (q (w 0x1e223e8c1230f9f 0x165a3e9c78108c6 0xf9c33347d58c46 0x16823ebc7b50f0a) (w 0x1f6615385a18ab6 0x15c415385590b3d 0x1f7630986108fb7 0x1f8628887df8b36))) (q (q (w 0x18443f1c6130bf9 0x144c2ad86188fcb 0xfdc16247e78ae6 0x184430985dc87ef) (w 0x144c3f5c4250fd3 0x1fbe231850e8fdb 0x183a3f8c56b0bb5 0x188c2ed47f38c46)) (q (w 0x1fde3e6860e8feb 0x1fe635283610c51 0x162a2f8c5570be1 0xc6420647fb8fe6) (w 0x1f1e19687c68ffb 0xb123ffc6230bf5 0x15ca1b3c36706da 0x18342fb436d8ab6)))) (q (q (q (w 0x123e15d848f0b52 0x10342b9c4d30905 0x200616383468bef 0x1092401c27d0d05) (w 0x118c3e5480586c2 0x15d430d85828f97 0x4c2109c16d0426 0x93411e40dd81ba)) (q (w 0xbe422b84748b07 0x17b63ff85ec88af 0x12424348078952 0x2dc093480983b6) (w 0x203624884b89017 0x49a407c4910905 0x1c5a408c2a50f9e 0x4a409c72f0522))) (q (q (w 0x1e438048158d82 0x178c2f048178dba 0x16f240dc59f1033 0x178c2df481d8c02) (w 0x15562aa858c8b7f 0x4a2c6c7f10845 0x1adc40fc0fd01fe 0x1aee35d80129043)) (q (w 0x4a361c6c30025 0xfbc1fb46b78d6e 0xfde1b182c487df 0x162a411c7390e66) (w 0x1f7c28948258c46 0x20a64128596904f 0x18742d3482b8482 0xfa61f482bb0baa))))) (q (q (q (q (w 0x15c412085590b1d 0x110422185368b4f 0x20b630985cc8bab 0x20c61e3882f8ada) (w 0x183c419c6230b95 0x20de2aa856c906b 0x1de2359c6b30025 0x20e639a8703049a)) (q (w 0x1c1438183db0e25 0x20f641985da9077 0x172a2acc5590ae1 0x9343c445718faa) (w 0x4823eac7050e6e 0x15342c241219062 0x6022a6c577042a 0xaea360c76f0d82))) (q (q (w 0x1b6c0c0483f8b4a 0x154c2bd46db8f3e 0x284207455382da 0x1e7e03681308af7) (w 0xaba420c0790261 0x10bc242484383f2 0x21160808012885f 0x176c423c6230b71)) (q (w 0x15ba425c33b1093 0x213e19d884d903a 0x49a428c5f10b9d 0x213e34786e5109e) (w 0x1b9c429c831024d 0xc6c20648558d1e 0x21660ca81de90af 0x9fe13f827d0d11)))) (q (q (q (w 0x216e392827d0cfd 0x2176342827d0e55 0x217e33882890df1 0x49a430c4630899) (w 0x1abc00947db8fb6 0x1af635e801290c7 0x12fc25d82ff08e9 0x6340f881dc90cb)) (q (w 0x1a84079867e90cf 0xc0c26048698e4a 0x155c2ff486b85fa 0x1b9c1ed86f690db) (w 0x71c0e7848690df 0xafc160838a90e3 0x21d616e834490e7 0x21de0ba817b04d1))) (q (q (w 0x21e6185838d0825 0xd1a43dc3950589 0x14043d2487d85b6 0x13fc3bb487f8a0a) (w 0x150a43fc87f0ee2 0x142ba88818c36 0x1184288488382da 0x13862708512910b)) (q (w 0x1dda443c3e70a25 0x1de2444c4f709f6 0x222e44487b90a02 0x223638185030eed) (w 0x223428485010e21 0x15142a18004911b 0x151617a82e08a87 0x15762ae858b047d)))))) (q (q (q (q (q (w 0xd12447c1f90981 0x15ec0984891805e 0xd0a449c1010af7 0x6fa2a2c3470a8a) (w 0x22560ef81dd038a 0x225e0b2816703bd 0x9343354895912a 0xa6415748998496)) (q (w 0xa660ba81770402 0x226e36e824d0dc1 0x11c40f80770375 0x22761b582c4903f) (w 0x144a2adc55b0b25 0xc642414593849e 0x221e1278886913f 0x22860b5843d0865))) (q (q (w 0x228e025804d0911 0x1f54127813d0cbd 0xd1a452c7890472 0xc6420848a78632) (w 0x12fc17f83829153 0x12424448ab8976 0x118c28a48ad808e 0x22c62488484915f)) (q (w 0x16723ffc7ff0b71 0x137429b45578aae 0x22d601881dc9167 0xa9c2abc5570bfd) (w 0x137413b853a8bff 0x22e62488536916f 0x10ca45dc24d0d29 0x10ca45ec4f909ee)))) (q (q (q (w 0xe2a45fc5030a0e 0x23061a3834305a6 0x230e023806b0375 0x8fa462c3bb09e9) (w 0x231e15188299052 0x3361f780cd07a1 0x14ea464c48b1165 0x8cc29b48cb89ba)) (q (w 0x7340ed48cd8a7a 0x72c0ed48cf8392 0x233c29e88d1838e 0x234e0d181da919f) (w 0x1aba46ac04b03bd 0x14e244bc013112e 0x197246bc48b09ba 0x8e441c824f027a))) (q (q (w 0x236e1cb840c91b3 0xcc420684d10a6d 0x85a46dc8db058a 0x140c29d84db0452) (w 0x237e1db83a091bb 0xd12470c259055d 0x64422f48e386d6 0x2396245853c8323)) (q (w 0x16942e1c61b0b85 0x23a626e851291cf 0x10a22d9c61b0b65 0x1e443148eb86de) (w 0x13b429d48ed80ea 0x23c60f084ac91df 0x4c2479c24f0e85 0x4c2016c075005a))))) (q (q (q (q (w 0x184c2f748f58816 0xb6616c83468bdf 0x208e39983691045 0xd0a140c2810ced) (w 0xc41a348f780f2 0x1fce3f985b891f3 0x40409848fb8a26 0x23fe0bd820691fb)) (q (w 0x12e425f81ad08e9 0xfac1f882c49203 0x24160e582969207 0x1b82483c3ff0589) (w 0xf84289490980e6 0x243626e85109217 0xfda487c1b903bd 0x1e41a343f786d2))) (q (q (w 0x193e32780129223 0x1692489c555047d 0x220615d80051102 0xb120b7c16f0025) (w 0xeec29b491586f6 0x10c621e8430922f 0x104248cc5e30c05 0xc641a0491b862a)) (q (w 0x13242a6816c923b 0x20bc1e2454d8442 0x2e4091491f8246 0x140428284329243) (w 0x103402683208867 0x20dc0934923881e 0x209c1514925847e 0x10a40a78384904f)))) (q (q (q (w 0x12ea493c2c1057e 0x20f421249298402 0xb12496c3c71257 0x1302497c40107f6) (w 0xa9c28a81e108c2 0xfe4483493184aa 0x24561ba8914920f 0x494499c7f10849)) (q (w 0x24de02f8355126b 0x145249cc0f30245 0x1fae23183e70fd6 0xd0a469c8d303bd) (w 0x120a49dc04d008a 0x24642f0493d892e 0x246618f84888bc3 0x24fe2128849066d))) (q (q (w 0x8fa4a0c84d024d 0x250e0918837906e 0x12a24a2c9330245 0x20c4091494786a6) (w 0x10924a4c0c91063 0x148c36f494b869e 0x16be2d782ba929b 0x14524a7c2550dc1)) (q (w 0x1bcc23184490fee 0x1fd42c549518dde 0x1fd640384488b17 0x1742403c0bd1259) (w 0x32442749538bc6 0xd24316868f00be 0x1b942148155027e 0x16462d1859092ab))))))) (q (q (q (q (q (q (w 0x19424abc9310dc1 0xf84374895592aa 0x136a4acc3d310de 0x1be4274840f0146) (w 0x11f418f8013129a 0xd024adc6af081a 0x1be24aec3430056 0x257e274894d929a)) (q (w 0x25524b0c36f12b9 0x128a4aac3d307c2 0x1abc10b88dd02f6 0x136c28182c10dda) (w 0x1abc248894c8d5f 0x244af840d08fa 0x257417046af92b6 0x3244a248dd8682))) (q (q (w 0xcbc206495b81da 0x1abe37686af058a 0x19424afc0c90245 0x186c2d2496382aa) (w 0x138c21682bb0bce 0x12a43f7844906a2 0x178c2fd860f0be6 0xf0c2e585d10c46)) (q (w 0x18221a8c2cb08c6 0xaec27285ad0bb2 0x172e1cb82c48b4b 0x12a22e8c4630891) (w 0xf0c1a585cd0fc6 0xd4623182cb06a2 0xaea2e6c4930b95 0x25641a845a98b52)))) (q (q (q (w 0x237437c86e50596 0x1b8c19784970662 0x122c23c86eb0d5a 0x1bcc37b86e70dde) (w 0x93c0ab865086a3 0x172a2f3c6dd1136 0xe3426186ed06a2 0x140c36e84ff0d5e)) (q (w 0x1abc2e684f70a02 0x139c29b43518dda 0xc4e18988dc8b9b 0x1942357c3150819) (w 0xaea3f1c3c70172 0x95415145ad8b5a 0x70e0e1848e9137 0x108a247c7e90a1d))) (q (q (w 0xd5402f83391092 0x18042b7812492b3 0x17c19d85bd8b7a 0xe4c47382ba92cb) (w 0x212e425842491cf 0x8fa4b3c0b91259 0x1fcc3f749698192 0x174437947f38f82)) (q (w 0x1f7c151496b8dde 0x13a429b496d8a2a 0xd4429b894c92df 0x25ce35782c492e3) (w 0x1ff437282cb066d 0x144430886130b76 0xeec21483490bce 0x1bbc379846309ba))))) (q (q (q (q (w 0x1b9c28186ed12e6 0x120c18584f70dee 0xd442808971099e 0x255447d833692e7) (w 0xdbc37282cb0bce 0x1bb44b989010692 0x1b9c28186dd0dde 0xc2c26e84f70dee)) (q (w 0x14044b884cf0906 0xb2c3e048fb86a2 0x25cc18c86e492e7 0x1fbc30886130b76) (w 0x107a308c30b09ba 0x3ec2ed86710832 0x256c2dc868f0c46 0x1b94165840f066e))) (q (q (w 0x13a437c83190616 0x24041a4832d058a 0x1ba443786110de6 0x25c4267848311f6) (w 0x1b7437783510dda 0x13dc37b86e70a06 0x112a2dcc4ff0a02 0x17c09246118306)) (q (w 0x10c60b584308c27 0x66a10cc1690431 0x110c27a419b82ca 0x6ee0b381ba89eb) (w 0x6fa0dec1670379 0x5940cc41bf82ce 0x115e21f84568333 0x85a279c44309e5)))) (q (q (q (w 0x1104250416982d2 0x11c621f8470842f 0x11da239c43f08e5 0x11042514477887e) (w 0x11d621f84748943 0x2312037c06f11d9 0x5ac45e44a38886 0x19c60b588be8c47)) (q (w 0x1392219c16b0865 0xac416844e58876 0xc3e159830e85a3 0x62210ac1610429) (w 0xad41c9418982be 0x62e0af818a8727 0x243a216c1630859 0x23643bc48bd80da))) (q (q (w 0x211636b8844917f 0x207a109c1610425 0x10ec2a6481f82ce 0x230e0b388c28a9b) (w 0x12462c3dd100d 0x1544002454f8a9e 0x151e2a380048aa3 0x122a4c5490009)) (q (w 0x15d40b640058a96 0x15d62bb816c8a97 0xaea0b6c57902d9 0x187c29542bb8b56) (w 0x15a631085688a57 0x158a2afc6010abd 0x168c2b045638bc6 0x15962d185648ac3)))))) (q (q (q (q (q (w 0x151a2bbc61b0b61 0x18342a445478c3a 0x15e630685a88a93 0x15d2002c5f90009) (w 0x17e415d45758bf2 0x168e2ec85b48577 0x153a2d4c5d90b8d 0x17642d6454f8bb2)) (q (w 0x16062ca85808b57 0x15422c4c5950b11 0x59400945518b2a 0x5ce0b9801282cb) (w 0x4a0b5c16b0025 0x5c4009416782ce 0x1656346801282e3 0x4a2d6c6c70025))) (q (q (w 0x1b3c00945b18da6 0x171e36b80128b6b 0x4a2ecc6cb0025 0x2c0c040138c56) (w 0x3e00781808017 0x10b2008c0110301 0x115a0c0c435056e 0x5842a6442d8352)) (q (w 0x16e437685ca88af 0xf7c1eb85aa8a9b 0xf7e18a848287af 0x16e41a8854d09ae) (w 0xa7614e851086a3 0xa9a2e5c27d0545 0x126c48045e384aa 0xa942ab84ac8bf3)))) (q (q (q (w 0x183602f88548c03 0xf1230dc54f0b0d 0x237230ec513106a 0x1f7428a461f8622) (w 0x194449083e10ada 0x18860a281570d1e 0x1b843e587bf0bfd 0x1bcc23185e70c42)) (q (w 0x1bbc1a4836f06e2 0x1bdc28086e70a06 0x255c379462189ee 0x14543478463028a) (w 0x15642cd860f1242 0x8fc2c78555104a 0x194426d80bd0412 0x179c1e983fb0776))) (q (q (w 0x10c437786210852 0x13dc37b85010dce 0x103c07683511246 0x1b7437682c5072e) (w 0x148437c46218a06 0x1bc4376832d11b6 0x324306435186a2 0x4fc0aa868f0c5a)) (q (w 0x1b941e984090596 0xb041a8861f0852 0x13dc36e86e70c42 0xd4637785030a02) (w 0x1a3a310c5bd0679 0x13fc1a8462b824a 0x1efc42f82a486a3 0x1b1e12a896c8d1b))))) (q (q (q (q (w 0x1452365c86d0959 0x78423082a70fbe 0x218a367c4bf0972 0x1b4e00780110016) (w 0xd5c2dec5bd0671 0xe3420746d780be 0xf1446dc0ed11b3 0x2e448f48ed9242)) (q (w 0x187605e861c91f7 0x1bb412f82630da5 0x255e3e782a2921f 0x256e25487ff066d) (w 0x120a478c48b11e1 0xedc29d49718916 0x250e107894292eb 0x120c24481c90941))) (q (q (w 0x25de05e83c48943 0x14dc4bcc48b0951 0x25f6014816492f7 0x144a30ec24f0c39) (w 0x183c4bfc2a3116e 0x174c41985a11303 0xb2c02f81209307 0x261629286f08243)) (q (w 0x1f7411f84c90a21 0xb1c45349878aaa 0x24ec4ae88629313 0x147c37a48638816) (w 0x263642686129317 0x263e37a85270dbd 0x3b4207499186a2 0x265607684109327)))) (q (q (q (w 0x10324cbc4ed0a6d 0x12824ccc38d0616 0x228c0dd44a18632 0x12ba4cdc4110912) (w 0x19424cec2a70aae 0x52c37087bf0bc6 0x8cc29e45e382a2 0x268611984f4933f)) (q (w 0x14f22f1c14f0bc5 0x1b4a4d0c5371342 0x268e0e586d38dda 0x26824d2c02105a1) (w 0xbfc25d49a7922e 0x269419b49a9897e 0x88c27249a58672 0xcda111c50f0a2a))) (q (q (w 0x15424d5c3270646 0xcec19b8043003a 0xf1c0498392803b 0x742e449ad8786) (w 0xf0c1e380930726 0xc8619783208127 0x17142dc82e30575 0x1bac1e189ad071a)) (q (w 0x106a2dcc6f50dc6 0xf7a20dc5790bae 0x10c18743df8926 0x70a2bcc33b066e) (w 0x118c25484af0656 0xa8c40d84208387 0x14f40e381ba8baf 0x26c601f8542935f)))))))) (q (q (q (q (q (q (q (w 0x16da4d9c4c70fdd 0x48a4dac579003a 0x13fc4c749b786da 0x26bc26784849373) (w 0x103418f84911172 0x1fcc464895a935f 0x26bc379835308c6 0x1fce377840d0616)) (q (w 0x26a4275846d1345 0x124445c880d0a7a 0x268e1a483530de6 0x14a437c87f30de1) (w 0x1bbc16586df0a46 0x1b9c437898f1372 0xea43f747f38dee 0x20cc3ee80930786))) (q (q (w 0x107c2ed85dd108e 0x108220fc2cb06a6 0x268c19b49af8832 0x104448d830b0a9a) (w 0x15cc45c454d8596 0x168c2bc45738922 0x107c0c089ab0bd2 0x15cc379896b06a6)) (q (w 0x1b8c378854d0816 0x17c440e84c30d5a 0xb2c1c683c30b9e 0x14a436f441f8dde) (w 0x12a220fc41f0a9b 0x107c4a6457392e2 0x21bc3f9898f0dee 0x109220fc6e71372)))) (q (q (q (w 0x12a430186ad9032 0x107c280898e8dbf 0x16362c68122883f 0xc0e17e83031019) (w 0xa8a3f9c24f0fd5 0x2941d047e18fc2 0xc5435789a38822 0x10043f149b98582)) (q (w 0xe341e147e387a6 0x1a3634686e09377 0x1a344b1885f1135 0xf1a2f1c5e30dc2) (w 0x78405e82a70ae2 0x2554200886b0ca2 0xd4419a837b0852 0x140c37b85e70dba))) (q (q (w 0x15c620f86e90dea 0x18b406483e10c19 0x55c0ac868f0ca2 0xb2c2b886e1028a) (w 0x140c36e84ff0dde 0x147c37a86e70dee 0x15c620f86e90df2 0x12361a5848d0951)) (q (w 0xf5c2dc84e30fdd 0x25ac0c085e9091a 0x13fc37782cb08c6 0x20cc3e687dd10da) (w 0x178c2cb859b0b3a 0x1b9c37b86e30dd6 0x147c37a85210de2 0x1bcc20f86e90df2))))) (q (q (q (q (w 0x13fc377448d8ae2 0xd5c42782cb09c7 0x194431680b900be 0x5140ab81590d1e) (w 0x1bd42b886f3091a 0x1ba419a86e70a3e 0x2642246c6f9083e 0x1be22b8c42906f6)) (q (w 0x123624685011316 0x7a405e80bb0311 0xa9c1e3844d0b02 0x168441987cd0bd6) (w 0x254430c860f0302 0x1bbc23182550a2a 0xa8a05dc3e10de6 0x153437845b9916e))) (q (q (w 0x12342b883030a9b 0x107c374898f06a2 0x194405d86e08ae3 0x1f2a05dc13f028a) (w 0x211c32885fb02ae 0x17c427833b0172 0x1bbc16580bb0d1e 0x1bdc19a847909fe)) (q (w 0xd242b886f30986 0x263c1a8837d0c5a 0x10a42a6841f0dd2 0x1b9a05dc41f0dd2) (w 0x2ee4c780bb0a02 0x21b428988c90959 0xa9c2cd859d0fba 0x1b843df835704aa)))) (q (q (q (w 0x178e0a181450c5a 0x18b428a8159129d 0x2154419805f0c1e 0x2e423182cb0fc6) (w 0x1bcc1e985e30d1e 0x1b9c37b848d0ae2 0x2ec200865107e2 0x107c374898f06a2)) (q (w 0x20fa05dc98f09c6 0x20321a8c5790b66 0x126c29b440188d2 0xe4406083c8883f) (w 0xfd41f682c48723 0x100c1fe82c487db 0xff64c9895e87eb 0x124c25c448d871a))) (q (q (w 0x15c64d1840c89c7 0x178e24c88710a79 0x24f22f3c0fd081d 0x15442db460d862a) (w 0xcec2bc806100c6 0x1f6a1c8c2cb0722 0xc2c4b8462d80be 0x1a3614a853c8ca3)) (q (w 0xafc4c846eb8932 0x1bc648a880c8ddf 0x12fa271c91509c5 0x73c29d46f38692) (w 0x1be605b81228def 0xd423dfc49d0a71 0x13dc4c747cb908e 0xed43fe40bb8176)))))) (q (q (q (q (q (w 0x164037862a8fc7 0xc46188857080df 0x14e2315c1c90375 0xedc3fe484f8932) (w 0x217e1ee897690ab 0xb12188c2c10621 0x178425648b7932e 0xb1424b89a0929f)) (q (w 0x1044052886292a3 0x2002431c3190ffa 0x3b405283c300de 0xc643fe8411071a) (w 0x1fa63f4842080df 0x154a400c491113d 0x49a2a9c1e503d2 0xbe41a0489f8192))) (q (q (w 0x22761b2889c92ab 0xb12189c2bd0625 0x258e2488303122e 0x13023ecc7d90bc9) (w 0x1194494496b8356 0x25de2d5860892e3 0xd1a4c5c3db0849 0x20cc037498f85ba)) (q (w 0x10942f285db06da 0x1b9443183490dd2 0xe64207406f8176 0x179e1cf85e69323) (w 0x2682247c48f0849 0x21ba4c9c2c10936 0x1b9c374806f09f2 0x265e37a89850a0a)))) (q (q (q (w 0x1b9418c85e31335 0x265c450894d0176 0xb122f1c6f5130a 0x16c2a1494d8662) (w 0x265e28085e2930b 0x265c373806f0a99 0x20142f084ae80df 0x13dc437499b86c2)) (q (w 0x1ba42f1899700de 0x178e26e897a80df 0x1bbc1fb88630a99 0x2ec372806f0dda) (w 0x2ee275853a80df 0x126c29b85190971 0xd844a788048a33 0x1b960c084488a9b))) (q (q (w 0x11ee262847b0301 0x1c4a262c5230df5 0x9542eb46e984aa 0xd5431745d787ce) (w 0x1bbe0fc81d68ddb 0x76a431c06703b9 0x2284244486f83f6 0x25ee0f781da929f)) (q (w 0x77a4cbc071068d 0x6e44d1c8d30332 0x26fe114853a937b 0x10324e0c03103bd) (w 0x75a4e1c411014a 0x2e442949c5837e 0x271e0fd81dc90a7 0x142a4e4c0790689))))) (q (q (q (q (w 0xce2218c43109b6 0x25dc11149cb9092 0x25de03581dc8447 0x11324e6c45d0331) (w 0x118c3fbc5150fee 0x27460d48198939f 0x1bb24e9c1cb097d 0x1bb636e881700d2)) (q (w 0x205e26883b709e9 0x182410a852309c9 0x12a22c3c2210b0e 0x16fc1a58337064a) (w 0xd2e3e685fb0be6 0x21922f6c5ed0895 0xe0a304c17503de 0x20ac15349d5865a))) (q (q (w 0x6640ba81be9057 0x14424ebc8951346 0x77a4ecc5fd0fba 0x20aa4edc16702ca) (w 0x9f4152482b8496 0x1224315848293bb 0x277e18c84888c57 0x278608080a10261)) (q (w 0x12b24f1c0fb0821 0x3407049e58692 0xb5447140e1800e 0xb141cb840e85ab) (w 0x25d64ba840e91c7 0xb824f3c0590261 0x8a410c42e185f2 0x144029888293d3)))) (q (q (q (w 0x14e23484b880a3 0x1a4c4b2c35712c9 0x12ba4f5c71b0c62 0xd4c36f49ed86ae) (w 0x272e4e584248dbf 0x3241e249ef86a6 0x27ce220848293e3 0x1c6c34c80f30cf1)) (q (w 0x1a9407986828cf3 0x148c3c549f58e52 0x125424249f78e3e 0x27ee064892493f3) (w 0x1d024fec3530671 0x16c24ffc64503ee 0x28063cb800f0016 0x280e0f881ed0015))) (q (q (w 0x3c005816703ad 0x2816007800b02ca 0x1c8c007800b0d6d 0x75c022897c940f) (w 0x44503497d83b6 0x28160088a04940f 0x1a7c005800f0b29 0x1aea2cac69f0022)) (q (w 0x1ce4005800f0022 0x6d403981668d3f 0x6d60f781d703ba 0x1cd23f4c7e90a25) (w 0x75a504c73b0596 0x14da505c1ab034a 0x6dc44a46f78dee 0x12743044a0d83be))))))) (q (q (q (q (q (q (w 0x6dc24c8484941f 0x13ce29e84f29423 0x284e1aa83610ec5 0x12ea50ac3610fd5) (w 0x1b40094a178922 0x103a50cc07300d2 0xb2c3804a1b873a 0x287e117853a943b)) (q (w 0x1532218c4ff0861 0x65c0ee4a2187ce 0x28960c788629447 0x289e0c7806703a9) (w 0xdf41624a2983e6 0x7bc2ca437786ee 0x3fc2084a2b83ea 0xaf41c44a2d863e))) (q (q (w 0xd4c2114387870e 0x77402381be8713 0x6ac0d281751416 0x28be23184aa834b) (w 0x267e248899f1171 0x27e4229c45303ad 0x25aa4fcc4bb038e 0x28ac347496b88d6)) (q (w 0x28c648a84288d1f 0x14e2519c5270d4d 0x12c429b45398922 0x28d61b989228963) (w 0x14ea1bfc37f0589 0xf8430e4a378526 0x28e618c83428c3b 0x28ee34985230d55)))) (q (q (q (w 0x28f639683e10ca9 0x28fe38983e10ca5 0x197a23bc2ff08ed 0x1e22520c3db07c2) (w 0x290e520866b07ba 0x29163b583e70cb9 0x291e15f82c10709 0x2926080810302c9)) (q (w 0x290e5218a450ef1 0x292e3c183dd0cc9 0x293633483dd0f0d 0x293e0f6828f055d) (w 0x2022023c04703ad 0x11c0ee48098372 0x294627f86a6808f 0x294e0d681a903b9))) (q (q (w 0x295638783530e01 0x188a52bc2970a79 0x10f43384623887a 0x10ce21e84328ce3) (w 0x29124e6c0311399 0x13242c34a419482 0x14e1b580528b0f 0x25ea507c17d141d)) (q (w 0xf744b3497b836e 0x187e15e861e92cf 0x281a304c17d0c11 0x240824a078e46) (w 0x13fc3854a45800e 0x95c14682ae94b3 0x7260e481be94b7 0x113252ec47f009e))))) (q (q (q (q (w 0x11c0e44a5f8f9a 0x95c15741c983ae 0x60c0ee4a61940a 0x297e2308a5e94c7) (w 0x299621f84410975 0x299e3b482cb0f51 0x9c122850313d1 0x13c2a240278012)) (q (w 0xb041c2842893d3 0x13c0dd4a69857e 0xb52535c4850906 0xd5c3ad407580ea) (w 0x1dc4484a6d8c76 0x29be18c87c89123 0x29c63d284630f71 0x29ce3d084630f5d))) (q (q (w 0x171a4edc01113b5 0x1e6c005800f0022 0x1c18e85448f37 0xdcc1b7815a94eb) (w 0xcce199805694ef 0x10b60ee842d0689 0x29e625f833f0905 0x1efa470c20111c1)) (q (w 0x1fb253dc49d09e6 0x440b546f38de6 0x29f621e800b001e 0x29fe32283570ec9) (w 0x22d603b88b5068d 0x147421482ff08e5 0x28fe51f87029503 0x255623982ff12a9)))) (q (q (q (w 0x263a541c4630a21 0x3bc2a8498f80ee 0x19c0ef4a8581e2 0x2a261b087ec950f) (w 0x1a6253bca770981 0xb2c0494a8b8596 0x2a36107823e8127 0x193a547c08300f5)) (q (w 0x2c330800f0022 0x2c2ec464f8cc2 0x19863c88011001e 0x1e46008800b02cd) (w 0x44007800b0d79 0x63c0eb46bd8eba 0x130424d83828ebb 0x210c0374a918976))) (q (q (w 0x59c37786d29527 0x2a56146828f02ca 0x2c54bc2ab14c9 0x2a66549828f051a) (w 0xa3454a85d5001d 0x2a5654c8a93051e 0xa3c54a8a970021 0x275a54aca93051a)) (q (w 0xf40d8819b00f2 0x2450b8a9102b6 0xb141da8a35001a 0x1474435842707ea) (w 0x12ec26085350936 0x5e414884fd09f2 0x804549846b142e 0x14d4494403d952a)))))) (q (q (q (q (q (w 0x14742018a908337 0x2a4c148815b0336 0x6c654a846b0402 0x12ec29a83f50a39) (w 0x56c0d884c106ca 0x80454981790522 0x1ba0d8ca9508d6 0x103c0df840392fa)) (q (w 0x13ec20383b510ae 0xdac25d85350a3a 0xf450b828f0982 0x2a4c23581b1027a) (w 0x2a4201eca950402 0xf40cd851d10d6 0x2a5423582011526 0x11ac0cd8a92807b))) (q (q (w 0xed4491419b952a 0x21ac53b849b080e 0xa4428e84fb0976 0xf40a08153142e) (w 0x2a4c54a820108d6 0x109c28e403d8336 0xf425d84c10a6a 0x2a4c54a820108d6)) (q (w 0x59c377890e807b 0x3c008800b02ca 0x98c12f8441093a 0x29945024165807a) (w 0x98c12f86d303f2 0x146c3df419b807a 0xa3c0fe803d0976 0x103a01ec1650336)))) (q (q (q (w 0x14943934165814e 0x2dc32e419b8a4e 0x2c36141b18192 0x76a0fec00f0022) (w 0x8060038029037e 0x195434980b90e39 0x194c05c870286d7 0x3c00944078362)) (q (w 0x7f63bf81fc8027 0x3c008800b0b59 0x4450044278f1a 0x1c7406486fa8937) (w 0x1be228dc5010a06 0x32412045ad8fce 0x1b4e07986f88d87 0x182a377c24b0545))) (q (q (w 0x1a443745898b12 0x1dfe165833a8c17 0x1e3638184071285 0xa823dfc18f03b9) (w 0x108a3efc5150fbe 0xf944a547e78386 0x21be0358a3890d7 0xd4c1b087590c72)) (q (w 0x6e40ed490f8692 0x252e18c89c29287 0x7724ebc0771129 0x2572500c0770326) (w 0x1cc40a4a358632 0x258618c8960902b 0x27b253bc2f91239 0x148c38e4a9183d6))))) (q (q (q (q (w 0x2a560dc84889527 0x75254bc3630c3d 0x2a220eac0590306 0x20e254cc76b1486) (w 0x20a43774a9b89ee 0x1c0c32e84070496 0x2a7606285429053 0x89e11482271085)) (q (w 0x2a7e14982950d81 0x2a8639a8a9b0545 0x106a551c465142d 0x12b41d583e50656) (w 0xd843bc8423100a 0x1dd427b886d1032 0xa940fa859d0b3e 0x1db43a48277153e))) (q (q (w 0x2a960f081070ef6 0x7bc0fa80bb0d81 0x21b447284ac8177 0x2a6c15348e58b3a) (w 0x1dd454dc36111ca 0x1dec0f08aa50176 0x2212553c7351526 0x12ec3bc883909ba)) (q (w 0x1dca2e6c5cd0a6e 0x2aa624888858a52 0x2a4c3bd871d0b9a 0xbc41d5841a9557) (w 0x12b425784230656 0x1dd40f58361100a 0x1f7443688191556 0x2a842cd859d0b3e)))) (q (q (q (w 0x2a4c3b6874904ee 0x14f2178c735020e 0x1dec38e832b9552 0x18e455382f11526) (w 0x2aa60a5876b028e 0x2aa43ba81eb1535 0x1dac31c8aa705e2 0x1dec39a814b028e)) (q (w 0x118c43f42f19526 0x21b43b9890f0952 0x20e4151859d0a52 0x2a6e39a84c30ef2) (w 0x12a2553c4c310fd 0x144430a886d121e 0x1dac2458aa708c6 0x2a9e4cf88848c2b))) (q (q (w 0xf4c212890f1109 0x206449c80b301d6 0x1dac2cb859f0ad6 0x81c0aa8085054a) (w 0x8b41188aa70eea 0x9f40e5829702ee 0x1c7434d867b0e6a 0x13fc3b8408583c2)) (q (w 0x122c3bc84ab08c6 0x78429d853d09ce 0x1dd4152859d10da 0x2a4c3bd80850176) (w 0xbc433d873504fa 0x2212042c1e10e3a 0x2a4c3bd80bb9172 0x20c4684aa98e3a))))))))) (q (q (q (q (q (q (q (q (w 0x13ac29a8297097e 0x2a4c3bd815d1552 0x14d448a84be82bb 0x1dec5548aab89d2) (w 0x5760ae876f1526 0x14dc24584f71535 0x19ec13e8a930ef6 0x2a6e3ba87350e3a)) (q (w 0x10bc48787e70ee1 0x167c3b9886d1032 0x14a41f283e30b3a 0xa5c41382a3038e) (w 0x13ac29a87791072 0x1db43a484dd09ce 0x19ec13e8a930ef6 0x2a6c3b587350e3a))) (q (q (w 0x2140ae87750ed6 0xbac1f447e785e2 0x12ac25783ad0652 0x118c41c85110fbe) (w 0x13fc3b884f71116 0x166c2ce87dd10da 0x55431c81eb054a 0x5743ba87e7083a)) (q (w 0x38c261876d0e92 0xbc433d827d010a 0x1dca071c71d0e6a 0x1de441c85290c2a) (w 0x14ec29e84dd09ce 0x27420aec32b0eea 0x12440e482eb8052 0x13dc26084bf085a)))) (q (q (q (w 0x2a821d6c4ff06de 0x1d64309856b0b2e 0x18e4549877b075a 0x235c25543ad82aa) (w 0x222c23188390a22 0x21b427f877109ee 0x2a842cd859d0fba 0x18e41d6877503d6)) (q (w 0x130c071815d02aa 0x1cd413e8a930ef6 0x1a6c178867b01e6 0xa5a042c0850e3a) (w 0x2a9431c40e3933e 0x1dac3bd8a9f03e6 0x139c443877882bb 0x5760ae853b09ba))) (q (q (w 0x118c28888c90955 0x15ac139812285e3 0xa8c2cb8829075b 0x1974125869b080e) (w 0x9b448943e98e06 0x9c4216c1230ada 0x101c381824b07d2 0x1cd4042865d0d36)) (q (w 0xcac3ba40858e3a 0x18561fb842887d3 0x1c743efc5270eed 0x1c7404287de8fcf) (w 0x1daa414c133010b 0x1f7409c877b02ba 0x197412582a30b36 0x22e4231877482bb))))) (q (q (q (q (w 0x222c52184d10a2a 0x3ec27b840f10fe 0x4e43bb85290ee6 0x92c151859b0fba) (w 0x1c7410788290cba 0x1cd4549877b0e06 0x2a4c0ae420f810a 0x1cd43818829010a)) (q (w 0x7720aec71d0fbe 0x1dcc45e85e7102a 0x1c7411e81830a52 0x20940ae87df0e06) (w 0x197412582a30b2e 0x1c0c38e820f1052 0x1dd20aec0850e6a 0x14a43b98491121e))) (q (q (w 0x4e43b58a430fda 0x14f426e84e70ef2 0x2a4c3bd871d0a76 0x205626e88b8841f) (w 0x1974125820f0fbd 0x9dc04287031052 0x57638e873502ba 0x5dc11980bb040d)) (q (w 0x2a4c3bd81cb052e 0x12b2107c71d02ba 0x14f43ba848b06c2 0x1dec107876b0656) (w 0x27742ce886d1526 0x4fc0f0813b0c72 0x19ec39a871d010a 0x7ec107432b82ba)))) (q (q (q (w 0x122c3bc8a2f0eea 0x13fc29b84f70ee2 0x16744368a930ef6 0x20a60fa8774841f) (w 0x1c0c125820f053d 0x19ec13e832b0cba 0x8cc39a81e10e3a 0x1f7c0e5815d052e)) (q (w 0x28bc414420f8e3a 0x122c0e687790d82 0x14f43b884e709d6 0x1f7c0f084ff0a76) (w 0x21b4549877b041e 0x1c0c125829f0b3a 0x19ec13e832b0cba 0x1cd40f0871d02ba))) (q (q (w 0x12bc231888a841f 0x7ac152859d10da 0xa5a14fc27d06c2 0x1dd427b8a0f154e) (w 0x130c27f8771053e 0x57433d8a930ef6 0x4fc3b587350e3a 0x1f7c042813b0c72)) (q (w 0x5dc0cc429f8e3a 0x73c0e48201052e 0x2a4c3bd85cd0922 0x222a0e4c20f02ba) (w 0x14a43b9890f0fd6 0x1de20e7c4c30ed6 0x18e40f582f109ee 0x7243ba81cf0286)))))) (q (q (q (q (q (w 0x2a4c3bd84ff0ee2 0x21b42cd87dd010a 0x197412582a30b3a 0x19ec13e8703053e) (w 0x1f7c39a871d02ba 0x118c1f440858e3a 0xa8c2cd87dd0a22 0x137427387791072)) (q (w 0x1dec27f853b0ee2 0x57433d827d1526 0x1f7c04287350e3a 0x149c44440858e3a) (w 0x14ec27587de82bb 0x7b40f886c1051a 0x93c0ab865c8393 0x1dec0e4871c839f))) (q (q (w 0x6920e4c0851526 0x2a620d2c1af142e 0x6be0d287751196 0x21dc31c8a1f0d82) (w 0x524157814d048e 0x1de4549877b0522 0x287c157420f810a 0x2ec38e429f851a)) (q (w 0xcfc04188aa8177 0x12fc2068a53065a 0x2ec29a88171252 0x18e205dc28f0d82) (w 0xf940a9883f130a 0x101c0628417082a 0x4942118425017e 0x180c1b688190246)))) (q (q (q (w 0x1afc3b687490c0a 0x18e2178c76b0e06 0xc2c3ac81530dae 0x123c20687fd1486) (w 0x122c29b84dd102e 0x243c23182f10952 0x14a4293877310fe 0x1de43b580f3053e)) (q (w 0x19ec14f80bb0eea 0x1dec04281c9041e 0x221205dc71d1526 0x16b2178c6c10932) (w 0xbc4130865d1486 0x1c0c29d853d09ba 0x19ec079829f0ef2 0x1c74549877b041e))) (q (q (w 0x2ec04282af048e 0x14d437940bb8392 0x22fc5218aa909ba 0x2143bc876b027a) (w 0x83e3818a930ef6 0x197450a852710fd 0x50409e88bf0c72 0x1dd4381876b0ef2)) (q (w 0xcae1a987ea85e3 0x1a6c38e820f05e1 0x83e04281c90176 0x22fc31c81af04d1) (w 0x83c1578141027a 0x1c0c05d869b053e 0x1de40428a930ef6 0x22e40df40bb8392))))) (q (q (q (q (w 0x6be0eb80471556 0x10a429b834912f1 0x1444107c3d309ba 0x6bc3ba84630a2a) (w 0x21b43b882410306 0x15bc27f87dd0aaa 0x1e3437c87770ada 0x101c38e80f30ede)) (q (w 0x197412782910cf6 0x2a4c3bd828f02ae 0x1de404280bb0392 0x2a0a0d7c69b0e06) (w 0x14ec3b8877509ba 0x15b427f81a50fba 0xa7c37c877704d2 0xabc549877b0f1a))) (q (q (w 0x19743818779039e 0x54433d80f302ae 0x2ec04281c9035e 0x2ec0a2871d0d36) (w 0x21638e815d010a 0x1b9a05dc0bf1539 0x13b444e4085810a 0x57630384e4817f)) (q (w 0x1a6a0d2c491097d 0x2ec2a541af880e 0x122402584108393 0x9a61bc837e839f) (w 0x63414fc0471389 0xde6293888c85e3 0x1c721bfc3df116d 0x140c3ef43e9910a)))) (q (q (q (w 0xb12273c0850e3a 0xa74517446d88da 0x934151429d88c6 0x173612686728b5b) (w 0x209a301c61b0429 0x227c37e452f8a5e 0x15242b380f88c0f 0xac415a83c881f3)) (q (w 0x159e0ee806e8a93 0x180a30dc0590306 0x130204ac161012a 0x1dc511416188d6) (w 0x18e60f382a68c07 0x20dc4af465d8492 0x7cc3df467b8192 0x18403180f88d7f))) (q (q (w 0xf641a7892c8d83 0x1dc0ef42c98592 0x18dc1a98642869f 0x162c11f46439426) (w 0x92c05e88c68b17 0x226437486528dcf 0x226447986568dd3 0x101c05e864c8de7)) (q (w 0x6340ee47038782 0x3c3c8475983e6 0x1dbe13280ea8edb 0x149424dc7970935) (w 0x191c126862e8ef3 0x1b2e365856e8f1b 0x13e027847f0641 0x251a190c31f090d))))))) (q (q (q (q (q (q (w 0x2c22f0c3890bc2 0x16ba1dec09b077a 0x115a3c8c417082a 0x10dc28744578132) (w 0x14cc297443b8876 0x2c00880128a5f 0x1edc29187288027 0x20a629387648a67)) (q (w 0x24e42388330125 0x20e612683db0a29 0x1a1a227c2cb089d 0x9343b345cd8b9a) (w 0xa4c50348778e02 0x442da4885852a 0x1c5a444c00f0016 0x7143b648bf8a4e))) (q (q (w 0x281c29486608edb 0x1cac29487ac91af 0x14943b947ad8336 0xa3c53d48f38eee) (w 0x1c6c2948760921f 0x1ca4541872c9227 0x14a43d749298e4a 0x14a434949798e5a)) (q (w 0xa3429d49858d46 0x27462918726938b 0x148629485210e5d 0x284e37d85290e19) (w 0x1b6e50385230db5 0x287e29385230f75 0x287c397851f0e55 0x288e18f816e943f)))) (q (q (q (w 0x22224b8c49112e1 0xb2c3d148898f26 0x2a661f3872c9527 0x1952009c63d0025) (w 0xc1c94a999532 0x1d8c50a875e8007 0x18de32d87670c6e 0x1ca24e8c52113a1)) (q (w 0x23b254dc7ab0a52 0x1864307836d1066 0x2e429d84dd1216 0x243e0bd890e953b) (w 0x29d254fc49114d5 0x27443d848ad915a 0x14a43d045218a42 0xd543224a758e4a))) (q (q (w 0x148c3de4aa18eca 0x213a553c72d154b 0xa3c24c84f3051e 0x126c2938a06851f) (w 0x213e18c862a89e7 0x190a554c1670911 0x1dca555c349068a 0xf7438e4a4b9496)) (q (w 0x7441994aad8caa 0xcce11a83bc83a3 0x1c0a1dec52d13a1 0xf448747038472) (w 0xa3e0bd828e921f 0x9a271c2c309c5 0x299443240278052 0x27460bd8a7a90cb))))) (q (q (q (q (w 0x88a534c3b514d1 0xd5419c42238876 0x126024841094f7 0x35e06c80d702cd) (w 0x1a8206cc4631335 0xf843124a8b9516 0x1c94165871a8c4b 0x10a442a8a46955f)) (q (w 0x128e29d84a309ea 0x1914558c5270c61 0x1c944d983c49567 0x149c51e872d0e52) (w 0x2ad63fe87649367 0x149c32a4ab7871a 0x195255dc6691573 0x1dfa55ec6650a52))) (q (q (w 0x28f438e4abf903a 0x2b0e1ab877e9583 0x19922a4c5490e91 0x1fba562c77307c2) (w 0x9123f2ca2f0fca 0xf6c38f40d381a6 0xf843314ac78e3a 0x4bc1224ac98ee2)) (q (w 0x270c2d8412f83ba 0x2b3602f88529597 0x2b3e3c583db0ef5 0xa7a568c503143d) (w 0xe6c2064ad38352 0x2b5e079896495ab 0x23840fc8a0f14c1 0x28e4439857091c3)))) (q (q (q (w 0x1c92530c0790632 0x366396872901b2 0x149c3d98a711335 0x20a438d40d981b2) (w 0x104c1858a7b1053 0x1640968219014e 0x13cc0c68867025e 0x3640f082af051a)) (q (w 0x109455985db108e 0x1eb45278a610c86 0x50409e8a4315a2 0x1e1a097c06f028a) (w 0x4bc10cc71f0a4e 0x18f2097c503028a 0x281421381fd142a 0xa3c32788890f36))) (q (q (w 0x91c0378ad10f5a 0x51412c825b04ae 0x140c09782ad0282 0x7f60f882f0825f) (w 0x1d92178ca330d25 0xb2c3ee882d1366 0x16409388530ada 0x7dc0c6886712ee)) (q (w 0x1c92213cabb0172 0x193e3d2863d8a4e 0xbc427987e7084e 0x7dc157828d1486) (w 0x4bc3d6828f02b6 0x862213cad100de 0xabc0f08ab301b2 0x290c213814d0522)))))) (q (q (q (q (q (w 0x964279442795a2 0x1eb4147842704ae 0xc644ca425795a2 0x9c03d8125084f) (w 0x634433804700b2 0xabc1b6828d09e6 0x36440281e10bca 0x3661788ab3051e)) (q (w 0x1ecc444c5270e51 0x1bc10c80d91337 0x95c0a9825b025e 0x1e1206ccad10f5a) (w 0x95e3da877507b6 0x1ee412dc5270e59 0xf6c3ef8ac69367 0x3643efc2191366))) (q (q (w 0x14f424587e481b3 0x784155853b09ba 0x1ec4a5816e9467 0x6344338047004e) (w 0x1c8c157828d140a 0x91c1548a9c94c3 0x1c945198a60953b 0x2ada519c1590a4e)) (q (w 0x1a14079891f0242 0x2a7451987a50e56 0x55c55d81510172 0x266c17881591566) (w 0x4bc03789b30fce 0x36456887ad051e 0x26cc1f087e68243 0x3640ab81211576)))) (q (q (q (w 0xb2c1a9892c81b3 0x4be38f871b0243 0x14a43b081210f05 0x2b1c3964121825e) (w 0x25e42948ac4825f 0x140c06c4a339582 0x14a43c140d98a12 0x1ea54ec71f14c3)) (q (w 0x20c1968383028a 0x69453c84831352 0x7f402380270922 0x228412c818d10ce) (w 0x296c2818a0511c2 0x1bc0fc8a0f14ca 0x9e2838ad101b2 0x139a023c0651285))) (q (q (w 0x3661ed80658a12 0xc7c18d812114e9 0x34452184e70822 0x1b409880dd0166) (w 0x1e42068c06f083a 0x1d0206ec3890aa6 0x63638b85270a06 0x104418f831b0241)) (q (w 0x140c1784121883a 0x112c23d8a2e83fb 0x15f42f5818903ca 0x154412982510a96) (w 0x1fbc28a85430a8e 0x1f743e187c50876 0x177c2ee87cd10da 0x244a0c4c4630bb6))))) (q (q (q (q (w 0xd4c208831f0636 0x3040c44259884a 0x96401f8121018e 0x1e9201fc23900ca) (w 0x19639285270a06 0xfe0c681fd007e 0xfa090c1b91231 0xfe01380d101b2)) (q (w 0xd241a9893b0ebd 0x36628187ac81a3 0x122c21585ed0955 0x60c06c84870912) (w 0x118c4be81df03c2 0x12c022804d001a 0x18020c4c06f007e 0x25f4245885b03c2))) (q (q (w 0x29d4068848701fe 0x13402581890e76 0x1bc013800d007e 0x149c28185b0801b) (w 0x14943a0403f8d6e 0x1494334404d8e7a 0x194449f40d18cca 0x3fe1a982cb0dbe)) (q (w 0x20a20c4c5270e35 0x140c450894b01fe 0x118c27383db01b2 0x3401f850900ca) (w 0x149c28187b2801b 0x36006803f8e52 0x26ca032c39f081d 0x18e2006c00d0a06)))) (q (q (q (w 0x17e416240ff84a6 0x22c40e389d083fb 0x12543044253953e 0x22c40e38a9e84b3) (w 0x12561f780ea88f7 0x205a115c22b137d 0x3aa255c8b9133e 0x1cca17dc2f705f6)) (q (w 0x7d426045479412 0x1eb4255840e8afb 0x235a255c00d143e 0x12aa0b8c17102de) (w 0x148c55744ab8a06 0x14942ec45ed94ce 0x8b414b45f98b62 0x14f407e82968c73))) (q (q (w 0x228c3048167133e 0x1eb424888b104a6 0x3401388a1143e 0x1da2255c5030956) (w 0xc2c31046098a46 0x1f1608b853a8f87 0x103240bc19313ad 0x4044c84317862e)) (q (w 0x10fc22084b890cf 0xc6c49d8410887f 0xc5e18b89228883 0x12e6491831f0819) (w 0x1aba470c48b0c01 0x6ba48cc9030796 0x11c418441af8e06 0x240c1cd86ae8e07)))))))) (q (q (q (q (q (q (q (w 0x1abe1f585d512a2 0x172a49dc3e10cb5 0x1e4c16249438b42 0xa862ab82a08f27) (w 0x27ca057c09d015d 0x1bcc37e443d887a 0x2dc125862c8aaf 0x1c5c32a863103d6)) (q (w 0x18b60a8814b029e 0x1f424c8c1fb0c65 0x48a4dfc6ef016e 0x12444d445a78b4e) (w 0x1a641a986a493af 0x2826128854a93e7 0x1ba52dc1fb00dd 0x200c39f4a6583ea))) (q (q (w 0x2abe37482a29007 0x281a431c19710c5 0x1efa0ffc1ff0406 0x10ac31547bf83ea) (w 0x17c0f587da8857 0x18de31b875a8c57 0x255a3edc4910a79 0x7840ea495784aa)) (q (w 0x164415381270482 0x241a0eac5a106da 0x6bc34845198a32 0x20bc1e441af880e) (w 0xac0118308880f 0x76c01481988047 0x98c12f8a048053 0x75c17581da84bf)))) (q (q (q (w 0x17c4a0877e85d7 0x1ecc3b287a514fe 0xc2635386450eee 0x20423bfc05f024d) (w 0x10924a0c05f03d6 0x1f3c0924ab79036 0x27f23e7c0f313ba 0x3cc0924ac5909a)) (q (w 0x2b6e035864495b3 0xec61d8808d1101 0x48a440c49d13a5 0x23605a80e7011a) (w 0x2d63d6831f13c5 0x274e130825d0935 0xa4449089570e81 0x19a43dc877704ee))) (q (q (w 0xfec1fc83eb0a76 0x2dc44643eb8776 0x1e921fdc92107f3 0x1ddc0198973032e) (w 0xfec33483ef006a 0x2cc163836d108e 0x251449f85e50bb6 0xd4c02c806f084a)) (q (w 0x19141f5878713de 0xc643d987650dae 0x1eb42d886a71172 0x3f418580ed01f6) (w 0xf4c3cb840d081e 0xed450f83bb0582 0x46c09a8054876b 0x2741e583a087d7))))) (q (q (q (q (w 0x2ada1fdc6eb07d6 0x1e1c3dc889b06a6 0xfbc48183ed0cd2 0x27ba4abc3d30f2e) (w 0x28409c878713ce 0xa443a089570742 0x258c3d983fb04ee 0xc2c18a840f0eca)) (q (w 0x1eb44f180fb0632 0xed41e98797143e 0x1c4424689f087f7 0xdb441987a50a0e) (w 0x24fc2f285db0596 0x258c3d98353084a 0x1eb418c83150eca 0x1a9c18583d30f2e))) (q (q (w 0x287c3c3877707f6 0x2b761b68126891b 0x1ecc49885190f71 0x20742cb833914fe) (w 0x15b42b7856b0fba 0x1e5c3b2805f0efe 0x146605c864507a6 0x1f742cb85b91215)) (q (w 0x16e612a856d0ad6 0x9542dc898311d9 0x146418889070f72 0x52c3a086690172) (w 0x123450f814f02a2 0xfec35383d30eee 0xed43cb87c70616 0xfcc19789a6891b)))) (q (q (q (w 0x103a28cc7971206 0x1f1e09180ed0796 0x15ac3ee859712fd 0x165c4c048ed8ada) (w 0x23b41fc87c692ff 0xfec35383d304aa 0xfbc33487b90782 0x12343cb89a7065e)) (q (w 0x5c02083b087f3 0x202c09180e701d2 0x1864193836d0aca 0x2dc28987ed0fd2) (w 0x14ec38884dd049e 0xfe43a08291004e 0xb141f782e30cd2 0x1e5c3dc89a7065e))) (q (q (w 0xf4c36887530f2a 0x1e1c1fd86a7076a 0x1eb21f7c48d0a32 0x1e5c1f783ed062a) (w 0x10321f6ca1f091a 0xed41f685710796 0xed451687ac876b 0xcdc32884ac876b)) (q (w 0x165c2ce884710da 0x191453f81eb13ba 0x24f416243ed8eca 0xfbe3cb840d072a) (w 0x255c1fcc4290f0d 0x13b448043fb8f82 0xfec3d988b90922 0xb1418583370692)))))) (q (q (q (q (q (w 0x228450f83ef062a 0x21921fdc7970f5a 0x72c24284bb08a2 0x14f414b81c702ea) (w 0x22e4248899f09da 0x168409d8aae88a3 0x29142e0850909f6 0x228416f83fb07da)) (q (w 0x217422887b30a0a 0x103c39582c70d0a 0x287c3d687fd0eca 0xa6c3cb82c5072a) (w 0x126c278853687db 0x7740ef81f308fe 0xc402f86450dea 0x1a9c2d886210056))) (q (q (w 0xb1c37580fb01fa 0x1d9420780ed081a 0x287c3d687fd0972 0xfee3cb82c5072a) (w 0x50455083e7127d 0x51409e87870cd2 0x103418583fb148a 0x1032228c335058e)) (q (w 0x1144445448d8f86 0x114619a82df0782 0x103418583fb07d9 0xfe21f6c4510e82) (w 0x212a1fcc34906a6 0x162410a43fb86a6 0xbdc48e445189ca 0x1ffc19c42f785fa)))) (q (q (q (w 0x139630882448973 0x242a28cc4ff0e75 0x101c09444df89be 0x138c23281fc8253) (w 0x7f615e82c106ea 0x1b821bac46d0de1 0x8b429d446d9322 0x16264f083a089c7)) (q (w 0x257a308c07900dd 0xc2c0768337109a 0x276a328c40d081e 0x25ec007c00f0016) (w 0x1c03889e88dc3 0x1ba0dec1bd037e 0xa40eb46f185d6 0x1f0e42c806e8053))) (q (q (w 0x11ae235896b0a39 0x1ba16ac02305a9 0x19c421847c783be 0x1ba42ab443189b6) (w 0x155e27784e289b7 0x16f2338c98d0671 0x1034207830b01da 0xf244cc833c8dd3)) (q (w 0x15b42b7882d103a 0xdfa3ffc89f0192 0x1274346437f8922 0x13bc271851c8d1b) (w 0x10a41a4833889c7 0x12c428e480b903a 0x10a429d822d0963 0x1de4330484b89de))))) (q (q (q (q (w 0x213643382c48ef3 0x1bc2029c053116d 0x8b40df851d0966 0x14ec248843f0016) (w 0x12ce24e84ed08d6 0x8c40b98399077d 0x11ac259877902e7 0xb1418d84ed0a76)) (q (w 0x13f424884f711ba 0x13ec30f8053093a 0x299400843bf887e 0x13dc21f84410bf2) (w 0x138c260849d0922 0x14c1df846905aa 0x10fc27c84fb0c3e 0x1e1c29287828023))) (q (q (w 0x2fe22180be80a7 0xf7406882650ef1 0xa8c2cf8819084a 0x14c123804d11e6) (w 0xd2437b84f709f6 0x8b413b88b906de 0x4405f853b0962 0x4427b88288023)) (q (w 0x1362f185108023 0x1cca029c1ad08e1 0x2e41e240bf90ee 0x12dc22940d187c2) (w 0xefe27e802685ab 0x145415384a70849 0x15ac3ee85970bb6 0xd8421144538ada)))) (q (q (q (w 0x118c486853a88d7 0x129e1a9842488e3 0x10a2258c6230909 0x13b41fb44b38692) (w 0xd3a271c4290a76 0x122c14e4511832e 0x11741a3429d89ba 0x187e01888a68bf3)) (q (w 0x1c2a338c05f0ce1 0x24c2378c713115e 0x26b23bcc5970c1e 0x17241e183a9098e) (w 0x219e293871090b3 0x229c44a487789fe 0x1e4420802d005e 0x294c23b48ed800e))) (q (q (w 0x117e27c845f096e 0x13dc1cb83f71075 0xe341e185270e22 0x27742cb840d1066) (w 0x11de04287090dfa 0x2b426884d9046d 0xab4439840d0b12 0xaac0a2813d1406)) (q (w 0xb6c043847703f2 0x229c51c8673058e 0x78437d831901f6 0x23b4004870903ba) (w 0x284c03c861f00f2 0x268c22e81de815b 0x2b403c88a700f2 0x40435942379426))))))) (q (q (q (q (q (q (w 0x284c11b81b908ef 0x2b650988a9015a 0x172a11bc45505c1 0x2962170c13f09b6) (w 0x1bc222ac7110596 0x13fc27b8a3f09b6 0x149c3ee87110a02 0x1bec0f589dd0b36)) (q (w 0x267c52b44b78dfa 0x233c25b870f0922 0x131438a44b78ce6 0x4fc50984b709b3) (w 0x12de0a281430c5e 0x12dc039806d08ed 0x187e291871488ef 0xf0a359c5270df5))) (q (q (w 0x211c419833d10f2 0x13dc1708a3f0b2e 0x1c2c16585270e22 0x2140a286fd027e) (w 0xb8602c870110ee 0x1bec17083c106f1 0x2b433984b708ee 0x12444d042e18272)) (q (w 0x20ec496870486f3 0xb2c170850109ee 0x1c0438884ff0e16 0x11de359888d015a) (w 0x18bc38781fb0349 0x11dc1a4835506a6 0x1c0450985230e2a 0x1bec1708705015a)))) (q (q (q (w 0x1de40c18a5e88ef 0x194c37e81dd0982 0x1c3c09d814103f6 0x1bb41aa83530c5e) (w 0x20ec38987050692 0xb2c170850109ee 0x1c0438884ff0e16 0x12de359888d015a)) (q (w 0xf0c15c838f1369 0x14a442388330126 0xe3e16584250bb6 0x20ec37d8477096e) (w 0x140427f84f70e16 0x1c143598711111a 0x1bfc056870105c2 0x79c50440ad8d62))) (q (q (w 0x78e15282a303c6 0xb861ad835f107d 0x1aba1adc5e90dc9 0x1f44151435f87e2) (w 0x1cb4126871688ef 0x1c4444f86a6896f 0x5d424e88648d5f 0x1bb64b180108dcb)) (q (w 0xe4a378ca390f59 0x1c261e383c9074a 0x5b23e8c5050eed 0x3243e8487384f2) (w 0xc7618e8a9490ef 0x21e644e88551171 0x110401589c302dd 0xae48e8a390632))))) (q (q (q (q (w 0x92403081c90245 0xce4138827b04f2 0xdb442382a5054e 0x12b430285fb0b42) (w 0x73e18c81ce8393 0x92602f814d0c89 0x1eb213cc4b90959 0x12e63cb82c51236)) (q (w 0x2e4467c92b0789 0x15ba476c669149a 0x19a405c877f1016 0xed4322805f0296) (w 0x22e418c89269017 0x23ce1db87ad0822 0x19140f5805f04f1 0x1d0427986f51452))) (q (q (w 0x122c23f82910526 0xc2c29b853b0dd6 0xc643b288b90f66 0x1ecc3b28353121b) (w 0x1eb41db88b90632 0x1e1c20883990b62 0x1eb2479c3b511e6 0x12e420888f3063e)) (q (w 0x12641f548f3943e 0x63c0ef492b8a7e 0x14dc23f86f500e6 0x24ac149829509e6) (w 0x21341dc85b10f5a 0x23cc35389e30582 0x1e5c20784b9076e 0x103c47986a7016a)))) (q (q (q (w 0x237c282894e816b 0x1f143d6840d1386 0x237c3e242958822 0xee620889c3081a) (w 0x3aa25cc81f068d 0x2dc4db481f8072 0x207c25486690c0a 0x8bc25c876507f2)) (q (w 0x223429d84f514e2 0x45c08a83cf09f6 0xb5c24584910f66 0xed445083ef0906) (w 0x104407689e30d4e 0x1bac1e089c30b62 0xa5420683b9072a 0x4561dc85050f5a))) (q (q (w 0x5343c38a7b0c89 0x26fc3a081510492 0x155440e823f04da 0x93c091856d0ade) (w 0xb5c1f64249816e 0x92433480d507a2 0x1a9c282888b111a 0xed407680fb0816)) (q (w 0x27fa124c3c10616 0x1bd40ed81e10392 0x16409886a700be 0x12a42fd88470672) (w 0x11fc3d983f914e2 0x22344d083790916 0x1b4428283cf09f6 0xed439587950ea6)))))) (q (q (q (q (q (w 0x1eb418c87650616 0x92420783950782 0xc643b283150e56 0x286a098c7ad022a) (w 0x4c609885b101fa 0x293453d88490849 0x4d409986451542 0x162409c80590f0e)) (q (w 0x2d415f87770eca 0x13f43ef41c9881e 0xdb42ed86af084a 0x1ddc19c85c1108e) (w 0x51c47642498f0e 0x92214ac14f0f0e 0xa54322880b00be 0x103c1c687770eca))) (q (q (w 0xc6409881c90d4e 0x72608a830b0f5a 0xfe43d9840106f1 0xafc0e482498692) (w 0xc643b283b5016a 0x92205ac7ad022a 0xb2c32841c9857e 0x13f43d287110493)) (q (w 0x654388429589f2 0xb2c06481df0f4a 0x268449f894508fe 0x53c3c382950fbe) (w 0x19c402c86450dea 0xc2c1da81c90b7a 0x1ddc3d683190eca 0x1afc27941c9857e)))) (q (q (q (w 0x16427886450dea 0xc2c374890d0ce2 0xb1437583190eca 0xa563d683150f2e) (w 0x694550820309e5 0x10a43d98787133e 0x1bac14a834907f2 0x102c35385b10392)) (q (w 0x2d407680fb01fa 0x45418c87650262 0x69205ac7ad076a 0xd4c394899f03fe) (w 0xd243d6814f0432 0x1ca44b18428822b 0x2acc1aa83570432 0xd2439187ad022a))) (q (q (w 0x18342198570822b 0x14ea098c2c1062a 0x1c6c42a802b110a 0x4c41628349022a) (w 0x104208ac7230f5a 0xb1418c88550f8a 0x24820e4c7230262 0x53c52342038b72)) (q (w 0x4c416288b90702 0xa563d681c90e46 0xb061db8117081d 0x1eb409882c5052a) (w 0x249c1c043158e46 0xce418a87da8673 0x4c416282950776 0xa563d681c90e46))))) (q (q (q (w 0xc560d281ad1019 0x2aec54c82550fd9 0xed647085368673 0x14b440982770582) (w 0x7843d683150e52 0x1d7403742c1910a 0xe6429b86b708fe 0x45c2078411076e)) (q (w 0x4c416288850582 0xa543d681150e46 0x1f1a14ac0b50a4e 0x7840d1827900b2) (w 0x1ca4185847f0806 0x124407e840d09e6 0x25d41db84f10916 0x1c6c14a853b0a7a))) (q (q (w 0x4c416281150392 0x149c39187ad0dd6 0x63c0ec40fd816a 0x68e4df86fa822b) (w 0x240e4c4fb0741 0x1d640d141d9857e 0xa5627e86fa8347 0xfd43b742c1937e)) (q (w 0x2841608abb0076 0x4644d081d902de 0x3f415f82bd0e46 0x2214296881304ee) (w 0x2d42938117081e 0x233 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(2,14794586003383372562438),(5,1026919682631073927),(6,9150666050926625734753),(7,8412526041763293757582),(8,9335174030109896605774),(9,810742502202146832),(14,8296332496021207130562548075782162),(17,8560262142083443318919),(19,16644579511),(20,8486322025807343861928),(21,129206576603305),(22,932336942758183047),(30,139104932995265),(31,16107626608),(35,1058442681200550027),(36,10335936651),(38,931042140052608011589546278968),(39,130305953980587),(40,16616688715103144019930474951534026758),(41,1117024664621465777),(50,16308715667),(55,174),(58,1085481323139948679),(66,14362787926),(70,86448526675474818955157523),(73,68623707732133345900019043124610875426),(74,282270278373146871828672757766),(86,100067303481398),(87,954879131560116373),(90,1139543757168918642),(93,117570471175457090184601610),(95,9150512907648506642489),(102,68916704763853643288092819),(104,12618117929806504124441),(105,6789226075724599992455),(107,824252750724522122),(108,1917111),(110,3925084979188555473755063791743508976400351261),(112,963870386017198219),(113,76473450479720301537362076),(124,163425615864559321056148537350),(126,1139543760054755466),(127,1441218405574451217),(138,6494042137350382928007),(140,626470808598203573605432025114),(144,129207784300683),(148,26297162157915291007500302),(151,1117015867252219962),(152,139104463184077),(174,14757953769650516557876),(176,1121528812326486185),(178,12013748371),(179,94018043199622),(180,100067639189650),(181,124804368777350),(182,14905419600110310195234),(183,92918531571846),(184,1053941278650220678),(185,73752444949302858809950342),(192,194621209395299),(196,13825368142),(197,1324114368224616454),(198,12886401088),(200,8560329705973257461929),(204,1035927981128999046),(205,1917043),(209,29080290494063582509776003033349701657),(210,1139543212648169648),(215,963870386419859479),(216,963853886832238615),(218,8892118868581690892434),(221,95669055742090),(222,8634112172072002486443),(223,128654404575370),(225,4103505916690493054526937070523963172245274690),(228,1121529362351022226),(231,129207784562827),(232,130302598029450),(234,1072108970797933207916078424086),(241,960738189015586725194300145681),(254,626472622171607640907651326121),(255,1085466478122246202),(256,8633868956249298886791),(257,76469022594540036801380377),(263,111230510470421426278826073),(265,282280554095039643588122443794),(266,11289920815357093109778),(267,1080994218401956012),(268,16242180192),(273,62476231120297846563851675032787419202),(275,1085473625216540847),(277,16980025523),(283,128107467563142),(292,63472405950904369188102175),(297,76473708765689471985008814),(299,9150666047630171045977),(300,9150670557278186627245),(301,16643981427),(303,75264044855604722401665196),(308,1085492868750647441),(316,34156139261164601313984526),(319,1134992872366907451),(320,7084252354570109820987),(327,9335169527061300125869),(330,16710582326),(332,9298244486775031799964),(334,7627097208897392872371151748735037),(335,1053939081573400742),(336,1661864000654606384),(349,14794739153262386675778),(356,436896997912944662),(360,12027736550504451858438),(362,72846377854976078946623658),(364,1040449725315760270),(368,117269494288329120636485649),(373,8597218666330316988586),(376,16241639454),(379,129207180583113),(381,7416487435122425118868),(385,1139543212648243401),(388,4908937404823691987260305946066966),(391,1486246156249423882),(392,133055269953741),(393,8671005660219488985293),(395,128656954998923),(398,1058470171138973835),(400,129758144053387),(405,36574175471427284128694297),(409,134700644655253),(412,5030636790628274169084604303548474),(421,13245271208861257801798),(423,932341341542989959),(424,55497419007051623021921723318199173186),(429,122114716163302961300955206),(431,9335169523212338536663),(435,1026937277300465809),(437,963857191876902935),(438,3547423),(442,626470506330030859574549512361),(443,1026944424327389329),(444,9335169527061703123156),(447,76473745654670720772096200),(451,1080987069898670224),(452,1585329197751697487),(455,155185875094005305429377127046689518272535),(456,3813882065300745560857892824355396323750723615),(457,1522279351851835410),(470,1860019085119840278),(472,16617236399593237087901235419493253126),(474,76473560610684008281899056),(478,1917053),(479,1581239),(491,122408203798455938494070850),(495,132506923581645),(500,15705227350),(501,505136361888353159748890296458),(503,626470808561476750534359187570),(506,1121521666105114777),(507,1026944424327389391),(508,8929196971874681757775),(509,4169401058206027399182),(510,1288144947987800095),(515,1292580927314640918),(525,307039356319737415769300418588),(527,139104597450957),(531,15772278811),(533,1058456974784544867),(534,18438295717155610424459286),(535,1094504467595583658),(536,74962403921718345767469234),(537,1859799),(541,206716307021912),(542,15772459210),(543,16175112400),(544,13960339595),(551,13208332681419566997542),(552,307044495029234019142147137554),(553,86744892178375571109584952),(554,6715128301021855014966),(555,4316911943906366947368),(559,571996610170284746407102693518),(565,1585329197751697425),(566,1085473075191349264),(568,113648361943019697438777400),(569,1080992019110232232),(570,1117020816129196200),(571,2398346976348290105366),(573,9335137998015013822638),(582,7747988333813561507854),(583,4464634540575601393744),(586,564565645204038020199781400712),(589,1089970077414260850),(592,9298240006267967496396),(593,5132063721132225748185070303608976),(595,1585329197751664719),(597,1117019163707097185),(600,136905037275306),(601,15101263953),(603,1116998264596930615),(610,12214837302),(620,16912924726),(621,1116998272919207993),(623,113643639274792352479641625),(624,13872496542212319518776),(625,76473745596118427252678844),(626,886420685468344603951529517154),(627,1753174),(633,133052987965608),(634,1117027414004367540),(648,1040445325121503367),(652,133603548512320),(653,133594555342871),(656,2064618),(661,1837536825339363386),(663,4612231005115496538168),(665,16913399920),(668,1139544862318485692),(673,14351864145614343323654),(674,8486466158039661658246),(675,8486466157489234174016),(676,188030850195478),(677,14315123789751604543522),(678,4169450602750334599185),(679,14942159955973048975366),(680,15089733908562725388294),(681,123616834470152191827386402),(682,3449143),(683,139104932536501),(684,3514655),(685,3547451),(686,1860017436120989718),(687,3481873),(688,3547409),(689,3514649),(690,3547417),(691,11812520078),(692,3416349),(693,3383583),(696,133055269994698),(697,111229846392185101606518864),(698,14794739135668052885538),(699,3187015),(700,100957481266335730660638790),(701,87421510377614),(702,1085495067505189033),(704,3350823),(705,11437526296992653131814),(707,1819518576525467666),(709,1589801458478759958),(710,3579082725447916797974),(712,3547447),(713,13872496542762075086873),(714,810742502202261534),(720,3547457),(721,3318091),(722,2515308503280075497729613917339700),(723,2066283055127776673814),(724,3318099),(725,14942313105852063088706),(726,1441218405574606903),(727,15052993570294320398402),(728,1089951383434608754),(729,3187019),(730,1080944184179867760),(732,10589570575541299847193),(734,2951834876848101343246),(735,3514703),(737,3187027),(739,1116972981198831736),(741,1441187618846343197),(742,9150404801458388541468),(744,13208413754460270772294),(746,2072805),(747,4464548965583463874585),(748,1053922586415644778),(752,4169450606599229636687),(753,13577943113284969103440),(755,16308740243),(758,1135033563759697991),(759,3449191),(760,3481959),(763,1103515515208163530),(764,1040445326933418126),(767,202864257859632),(768,4169450593402942357552),(769,1040445325188653191),(771,86445280471873255691771918),(772,138552290164795),(773,1085463728873529489),(774,139103993348301),(776,13892837519),(777,1288072926217846801),(778,1026944424595849423),(781,11811479567),(782,4464634531228745654297),(783,138550679396406),(784,2914918868503522131982),(785,2040035),(786,5608458783280471924752),(789,34155069282441684479819793),(790,68007870139912228371357727),(795,5030631862445970944682165109637176),(796,864795044720509084),(798,15435980902),(801,1080977169931051089),(807,16242229350),(814,1441187618577784849),(816,1053941280395296874),(828,927828395126538267),(829,3209985700644520189978),(838,139104395567261),(839,1085466478122352670),(847,864790096045736000),(854,235851754438736),(855,86447125146319662665621518),(857,12214755382),(859,80273610948666),(861,864771402066083904),(862,927840490828922958),(864,1602473784304346536324238242103311),(865,11437373169657520111647),(867,4464580488581832212505),(869,1292595222710714416),(871,72846488431799447537066040),(873,10551803352778528759833),(875,4169319985712931749905),(877,138550546104488),(879,4169450606599229603919),(880,72846451628415734097707150),(882,9335169526511208628397),(883,3210026235790281293849),(884,945799907514769422),(885,139103992914077),(886,626472924403062544563535609934),(887,1441187618913443865),(888,133054867300494),(889,1116998270905163831),(891,16980541613),(892,1288059732078313497),(897,5030631862445675805811126671048840),(900,103375628089502813068115986),(940,824254950418817166),(950,1026919682966642856),(956,124528251687765581851271193),(959,1288072926217814033),(966,9150404794861318774800),(968,123314123386407213708361757),(969,1080980472493310064),(973,1116991675178483832),(975,788217356300238987),(982,1982698),(991,1085463728806281351),(992,12322934001327489499206),(993,127005875323022),(994,139104596762779),(996,113813011112078),(997,68623545465427667266846818038467575874),(998,3383655),(999,2398342468350616248334),(1000,133056410042454),(1001,9150621011627119288416),(1002,9150593972441799458873),(1003,9150666047626010296409),(1004,194068164837424),(1005,139104396075196),(1006,3449209),(1007,1117025763528982617),(1008,4464634540573453680696),(1009,129207180632271),(1010,36574286196933771584536624),(1011,16242098262),(1012,4464634536726975152184),(1013,36574175471427284195803161),(1014,4464634536726706651192),(1015,13872496542763753201752),(1016,2892063),(1017,36574175471427284195794969),(1018,34156139369264188121284678),(1019,36573843430029008950460454),(1020,8855148803293056737310),(1021,3088695),(1022,15772303567),(1023,3210089291682622464014),(1024,1139543212648317135),(1025,8855301932278463569979),(1026,1585329197751664657),(1027,29319698144468883112124441),(1028,1062978716488294539),(1030,1139543212648366288),(1031,1139543212648317130),(1032,2398346971950243561486),(1033,851266649557827642),(1034,139104396075125),(1035,8634008572235994972295),(1036,3514721),(1037,2892097),(1038,3481935),(1039,65289410679054060817121415),(1040,86322065752122),(1041,8301989711202151415872),(1042,3383607),(1043,4464634531777360658488),(1044,16242032718),(1045,2398324453952576495638),(1046,3449175),(1047,2810143),(1048,3247018808625449877526),(1049,3383639),(1050,3088727),(1051,1292563883072307222),(1052,113643491624268673533354039),(1053,9150593984536427307062),(1054,2892119),(1055,14315123807345938333762),(1056,932341340804694166),(1057,1085473625686343855),(1058,9150301218122102784120),(1059,3383631),(1061,9335174030110500782261),(1063,1058470171138965642),(1064,2941271),(1065,3247018808625449869326),(1066,134705946730703),(1067,14094557323),(1068,15054083459546891345990),(1069,1035913683047817277),(1070,1089956879381569597),(1071,12618009843415447429145),(1072,13208413754460270542886),(1073,1040428282691068039),(1074,9150670557827942449320),(1075,133053121257526),(1076,1035914786183626779),(1077,1585333595798102089),(1078,3481969),(1079,1058460275534323857),(1080,129206173802669),(1081,1000285777286429109445917474850),(1082,1040445877024571527),(1083,8929264525865199591447),(1084,9335137998015148204239),(1085,1026938926702100680),(1086,968387732895285383),(1087,7651246166),(1088,1139543210836074669),(1089,2028404384168011861222355525255174),(1090,1139514620849135674),(1091,13872496542762679066649),(1092,16107069552),(1093,8053997654),(1094,7651115062),(1095,1085495067505336495),(1096,936862533691826311),(1097,10671513742),(1098,1053938531213361290),(1099,80273879416966),(1100,1116976274834137143),(1101,1441218405574606873),(1102,1085492868750647503),(1103,1288077325875011598),(1104,16242229475),(1105,129207784136843),(1106,9150593954294085918775),(1107,129206509420686),(1108,15772278938),(1109,72846488503903778604712080),(1110,8671005666816961405067),(1111,13872496541113814548536),(1112,1139543212648317098),(1113,16980476021),(1114,932356185352691847),(1115,9335174027361922941128),(1116,139104597450987),(1117,7084261359569871495198),(1118,1058442130840871051),(1119,12885844032),(1120,594278926635913260167079264398),(1121,932339692342485135),(1122,3579060207452397428761),(1123,2398346976349900914710),(1124,16979501165),(1125,16980082805),(1126,16980476085),(1127,3579064714901121007638),(1128,103915594293390),(1129,96218677321870),(1130,788221204657979531),(1131,128654941454504),(1132,1261651),(1133,679963),(1134,8486466158589753508040),(1135,1103514963975757970),(1136,8744265641681048010800),(1137,1094500067468443802),(1138,11843949209388933840944),(1139,282280555201983913344918634514),(1140,1693488158186602552),(1141,132506252411087),(1143,139104932765884),(1144,1657454966879428688),(1146,950371132476932238),(1147,936862535503962271),(1148,932356184748441735),(1149,3247018815222519644185),(1150,87421241942158),(1151,8855301946026721869968),(1152,74962293209726508034818248),(1153,1026944424662982860),(1154,864795044385005724),(1155,1121521666642092236),(1156,864778549227216960),(1157,13872496542762007986201),(1159,1139543762806513837),(1160,932356186829086879),(1161,15705161806),(1162,1085492869623087313),(1163,139104060383445),(1164,1058471271858905303),(1165,15772262554),(1166,129206576603334),(1167,3247018815222519644182),(1168,1288077324264357913),(1169,128656954998988),(1170,2066283061724846407694),(1172,113648177709826064551198776),(1174,3579064714900986707990),(1175,1026944424662892697),(1177,157786428866640),(1178,3579064711049407315982),(1179,3579064710499651502097),(1180,1288061931101593622),(1181,7600743172038122463310),(1183,3579064711052628934726),(1184,34155069282443883503075345),(1185,1950094376739209245),(1186,3579064711049407315990),(1187,13577312604388730871887),(1188,3247018808627060531226),(1189,15772278931),(1190,1067478470241165512),(1192,76473708765686172980248776),(1193,3514711),(1194,8855486620551492485288),(1196,3579082724901046706193),(1197,34156139369251542462447686),(1198,114363102478471),(1199,1288077325875011610),(1200,1085496717913743495),(1201,9335137998015148269772),(1202,4169319983513908494353),(1203,3579060207452397232153),(1204,11437373169657520209951),(1206,4464580488581832212536),(1207,139104530301141),(1208,9335137998015349399721),(1209,100949475365906288218857546),(1211,932341891634348177),(1212,16644915320),(1214,792729753094414482),(1215,15201256593968754860088),(1217,12655605911796836737080),(1218,15704768542),(1219,127243907144476693860114454),(1220,129206508961863),(1221,1585333595798167632),(1223,1040445326933483655),(1225,1139547061408899277),(1226,1654811),(1227,932356186829086859),(1228,680011),(1229,16242311280),(1230,4169432579004432842800),(1231,139104396075189),(1232,1139547061408858324),(1233,8486322025257252274310),(1234,827042477460455760500823244872),(1235,1139547061408858329),(1236,132506990485680),(1237,1504253408134668358),(1239,1585335794821431325),(1240,14352192925980401221638),(1241,16644980856),(1244,133056679297229),(1245,1540347076943732806),(1246,71032878224384719387189382),(1247,2398346975798534291481),(1248,896312544523829383),(1249,1654931),(1250,139104597057717),(1251,1085463728604979342),(1252,936862535235526815),(1253,3579064711052628934670),(1254,109413622153383),(1255,36574175471422335722389542),(1256,9335169527061702738093),(1257,8929093428119875035250),(1258,8265082710607321956496),(1259,1139543212648112304),(1260,1661894790738673720),(1262,1441187618846277661),(1263,129207784562858),(1264,116009148244110),(1265,13557293213),(1266,1657439569421631536),(1267,87421510402063),(1269,62265509529861168162095130),(1270,13577312602188029493265),(1271,4169401058206027431950),(1272,12617969311018801094687),(1273,8855364983771751915550),(1274,1080950782457413659),(1275,16913268832),(1276,596758434229920705695758803117),(1277,3209985700644520189966),(1278,12322934001327489499150),(1279,8929021365024385925136),(1280,932345739992227975),(1282,8412526042313250930856),(1283,98967590600762),(1285,101716571013289),(1286,788225053686874250),(1287,9335169526511208620205),(1288,1139539913509036205),(1289,15704965174),(1290,36574175471427282584936465),(1291,1139543212648366256),(1292,788217355763310608),(1294,7600878270131204579382),(1295,2064626),(1296,36574175493945280184918033),(1297,1058457524204880006),(1298,792729753027223687),(1299,6494042137350382952583),(1300,788223404620783751),(1301,8892141388779454971934),(1302,15771869323),(1303,13577348635934797389872),(1304,1085492869623120084),(1305,1117021364810874969),(1306,129206576603271),(1307,139104596959389),(1308,129206576603278),(1309,16912728094),(1310,1116976276444995642),(1312,1008923974476701785),(1313,1117015867252736089),(1314,86871888846983),(1316,91819892498566),(1317,8634085150470546735193),(1318,8929233021562488823895),(1319,1139516820946280621),(1320,127004197142558),(1321,128104850071694),(1322,8855364996965891448886),(1325,16174686353),(1326,15906463915),(1328,128657893621819),(1329,96768768458791),(1330,16174686377),(1331,9298194954321929101383),(1332,8855450582408893153424),(1333,1062978719843729580),(1334,8265069165717538734161),(1335,129206509445262),(1336,9150675058121249792105),(1337,9150639029324163661929),(1338,15705358438),(1339,1058474019497042121),(1340,72846488553454369823391887),(1341,12322861933837510909966),(1342,124806650757288),(1343,8929151952371149840465),(1344,616567892894588976283856076968),(1345,13872496542763753201720),(1346,123615100178952994481725446),(1347,788223404419457159),(1348,36574286196927723263688721),(1349,8486430102296889712670),(1350,11437499272096421175318),(1351,7711666851204847190150),(1352,13577312602188029632529),(1353,8855473044873370263623),(1355,1035951623716331725),(1356,1116976276981882938),(1357,16108044400),(1358,15705309280),(1359,9335137998015013699756),(1360,8929151952371149709393),(1361,9335137998015349260457),(1362,138555109081147),(1363,16913465464),(1364,8670987639219748421766),(1365,8855328947281171587153),(1366,963853889651286074),(1368,9664618512),(1369,16241524752),(1370,1090000316533719118),(1371,176478126538832),(1372,10201489432),(1373,16241590296),(1374,15704719384),(1375,15680196381248863199246),(1376,1117010365533331514),(1377,100949475365900790123339790),(1378,10588940058398791647246),(1379,1008923972396064826),(1380,8486466127797655748697),(1381,1089982169760186482),(1382,26599578120813522855338001),(1383,9298167937122211668057),(1384,2064567),(1385,8634125661978016186537),(1386,16309215434),(1387,34155069304961331884171281),(1388,1288061931101593614),(1389,8929156473015153606672),(1390,238046347968526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395708,get4 s2395708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe84050809d01d5 0xec1fa826509f6 0x49a04ec2bf057a 0x231c2b582110d82) (w 0x1bbc05b824b0b2e 0x2aec14a81d98a4e 0x1c6439189a1013a 0x99615f85270d6a)) (q (w 0x2aec54c8ab71135 0x99408c42c19366 0x204c13b80fd020e 0x1c6c20788850a5a) (w 0x1eb408b84110632 0x268208cc0b50a4e 0x99615f8723013a 0x23120e4c2bf0391))) (q (q (w 0x86416589d70c86 0x29ac24281d3026a 0x224c09c87250df6 0x1f9c27c84fd0c46) (w 0x1bac4d081c9073a 0x104418c871b057e 0xbc41328abb0f5a 0x221408b840f0232)) (q (w 0x46605a852701fa 0xce20e4c0fb07d5 0x15438d814706a6 0x1eb4208811b0632) (w 0xce44d942659366 0x46608c853c862b 0x51e49b81471565 0xf4c3ef80d501d5)))) (q (q (q (w 0xc6417e895c8673 0x51c059871b103e 0x1c6a0a3c7ad128a 0x51c1a48353146a) (w 0x3b441080390672 0xbc43d6841d04ca 0x1c5a0a3c2bd0392 0x52c10c81470292)) (q (w 0x1eb424887290dd6 0x14d426e80b50a4e 0x13d411a822f0232 0x29ba0a3c0fd057e) (w 0xd4c092871b00b2 0x95418a80ed08a6 0x2a644d987ad04ca 0xaf40e482f11576))) (q (q (w 0x2acc1278a88845f 0x1c5c013814d0df6 0x12443948a99045e 0x26cc26e80b50a4e) (w 0x46429a84f5046a 0x3f43d682bf0dd6 0x1c72013c1471576 0x1f7449089290a0a)) (q (w 0x3b42cb859b0ad6 0x7ac08d8255054e 0x54455980550e2e 0x2aec0138219029e) (w 0x8d40e482f1028e 0x1bac15e89b309ea 0x124439480fd057e 0x137405a85270f5a))))) (q (q (q (q (w 0x1bea013c1190a6a 0x13f438d82f10c5a 0x1c8c48384e30272 0x13e43924055857a) (w 0x13ec3f389670596 0xc6427d85708237 0xd4c08d4147857e 0x149c3d684910e52)) (q (w 0x8640a3871b1576 0x3f429a802700aa 0x1eb408c84910e52 0x103a08dc0b50a4e) (w 0xbc407d81c9015e 0xafc37582bd0236 0x46429a87ad01fa 0xbc2057c02709de))) (q (q (w 0x1c9437d87e70492 0x13e427e84fb01f6 0xd4c057809d081e 0x15410c81470e36) (w 0x14d401384ef09e6 0x1ca407e86eb0e46 0x149c3d681190922 0x15629d8027816a)) (q (w 0x118c16381910e49 0xd4c36f893f08c2 0x14c1c38022815f 0x14140eb80331452) (w 0x1adc0c780d505ae 0x2bc1e987df073a 0x11f44d9871b00de 0x274185831908fe)))) (q (q (q (w 0x86408b840f0822 0x154442803b0296 0x1ca424580fd0e46 0x149c3d681190922) (w 0xc9c20d4023816a 0x2a642eb82c109c2 0x1f7429387190e42 0x26cc12a82a30b36)) (q (w 0x7ac4f240539576 0x53c1f88ab30852 0x167443680530432 0x13ec4d982550546) (w 0x14e55d82e3020e 0x1d6449081d90df5 0x1642cb806f0ad6 0x1ad438c8811054a))) (q (q (w 0x68a057c5270e36 0x1ad438c80590d82 0x26cc37782948237 0x49c2b585b90b2e) (w 0x289c0b7808b0236 0x2acc05781e100de 0xc6423f871b1282 0x14c3f3857106d6)) (q (w 0x41c13b8813110a 0x122c07e82bf0a5a 0x1eb408c84910e52 0x2aec08e80b50a4e) (w 0x8e013853b0046 0x16455981eb04f1 0xd4c03788d300d2 0x204c44281390432)))))) (q (q (q (q (q (w 0xc6423f871b00aa 0x8c17889e30616 0x46424584910e52 0x14b43d680b50a4e) (w 0x9e03c86ae8047 0x12ba029c459132d 0x133430e405594e2 0x101c44f40af8992)) (q (w 0x29b43c240b58192 0x148c3d440fd8c86 0x6dc03741078e4a 0x46e05e83c68233) (w 0x182438d414787ba 0x5be0c9806e829b 0x3320c8c33f0821 0x240c51840cd873a))) (q (q (w 0x7261ed87ee8347 0x13020ecc3db0841 0xe54207422f83f6 0x92616587fe846b) (w 0x9962b687dd1215 0x44607381110545 0x1f9213cc8cb0a25 0x1b2c309429583d6)) (q (w 0x1dc03742c183d6 0x1c5c294873c85af 0xf6c530812e862b 0x3e219cc50d09ce) (w 0x42435a836b8e32 0x39c1388041002e 0xa8c093808d01d2 0x174c2d0836d0aca)))) (q (q (q (w 0x42605c891f078a 0xee631885290c81 0xfa454e8339119d 0xf3e27f8a748777) (w 0x1eb21f4c3c30596 0x140421843eb89ee 0x14843d684e9072e 0x19d4294868087db)) (q (w 0x4601e80108803 0x240218bc857062d 0x5e41ba4403887e 0x7f616181fc86eb) (w 0x272161c03d0dd9 0x8cc0b9409d82f2 0xb061ab82c082e7 0xd7a20dc50d0955))) (q (q (w 0x1404042435f87e6 0x90c223818a87e7 0x16042e283930132 0x105c1d387910576) (w 0x144a173c2e70842 0x2a21fc3c508ae 0x227a005c26104ba 0x2d207cc0f90082)) (q (w 0x1eb212ec2cb00be 0x23c22842618a02 0x39c11f82210766 0xf8405e824f0b26) (w 0x183c2e985910aca 0xf4c13c43b39066 0x33c00480b101d6 0x4cc14b42798266))))) (q (q (q (q (w 0xa9c2cd87dd04f2 0x25e414d81e10356 0x1cc08a41ab82ea 0x5d40df81ab00de) (w 0x9341f680070a42 0x45606c8a1312f2 0x283c16589cf1535 0x60c0cb891314ea)) (q (w 0xbec17e80331392 0x2c419c80eb080a 0xf040398133027e 0x1bc4bc80cf0012) (w 0x148408a826711ae 0x25e412683ed0536 0x144a067c0d91426 0x4562cd87dd1166))) (q (q (w 0x2a6a0d5c13f0671 0xa9c03781eb036a 0x5f4162849f022a 0xd401b83b911ae) (w 0x2406780250072 0x364509824d07da 0x14841e089790356 0x9dc08a82a2806b)) (q (w 0xde3d684eb0a7e 0x1bc09d820712f9 0x107c01b832f0822 0x934004829b058a) (w 0x5fc0bb80d91426 0x6fc29087ad09d6 0xfa201bc00702f6 0x1eb41e081ab1306)))) (q (q (q (w 0x5ec10b80751226 0x13ac29b4075857a 0x16ac2c340cf8f5a 0xdc03a80ce822b) (w 0xd42758431071a 0x25e41f6824d0356 0x284c1e085210f5a 0x15d201ac3eb01b2)) (q (w 0x8542d085850cba 0xa1413e86190e42 0x100448588270506 0x57c04c80fb09ba) (w 0x90411f840f0862 0xf1441283b9071a 0x130c4c1897f0286 0x92c05e85210f5a))) (q (q (w 0x25e406c8a13157a 0xf0401a83eb1466 0x44407d8400806f 0xe342d08565081e) (w 0x242c30e87e90c32 0x8fa03ac24b017a 0x16842c882a304da 0xe341e285d30766)) (q (w 0x2a7403a84dd0862 0xfac4bc8a33006e 0xd455e80bd0496 0x148429687ad0986) (w 0xd606c8a130782 0xbb40b687190b55 0x9b410f8327075e 0x144c28a815f033a))))))) (q (q (q (q (q (q (w 0x90411f84210876 0x20cc2c885db0c1e 0xf041dd83c50ba6 0xde0e083db083a) (w 0x1adc03ac9b10a95 0x1d42ec40cf8d6a 0x1d606785290d92 0x33e0f3813b0771)) (q (w 0x44614181330801 0x5b63c785290e41 0x16841518037054d 0xf6c12683c50ba6) (w 0x1d3c2948718806f 0xc9c1d785a482f7 0x144c210842505ca 0x20cc3ee88190786))) (q (q (w 0xf6c2cb859b0b3e 0x70406780748357 0x130c0d582a3054e 0x1d60bd816d0f5a) (w 0xf0c28a8447079d 0x209441987dd047a 0x209c2cb859b0442 0x2af403a81110546)) (q (w 0xdc05e80c30196 0x14b43d6838d073e 0x1ada03ac3db049a 0x3ec080840104fa) (w 0x13744138317081e 0x1eb41ed80750862 0x93401a83c10a42 0x1d606c8a1312f2)))) (q (q (q (w 0xc5c275810102e1 0x14843d68431081e 0x32e4c183c48187 0x4fc55e8a33017a) (w 0x1d454e80c3071a 0xf042908979049a 0x13dc01a80d91426 0x23c08a40358f5a)) (q (w 0x39c11f83af05da 0x25e4127861d0a2a 0x1084212832707d6 0x15942c885db0c1e) (w 0x5b442f85d31066 0x36450980bd02f6 0x23c473407587ba 0x39c11f814705d2))) (q (q (w 0x15942c8883301d2 0xc9c1d386190c1e 0x13743f687e90a26 0x130c4bc8431049e) (w 0x5ec0b683c10f5a 0xf7406c8a13017a 0x1eb403a84f7071a 0x1d409e8abc80eb)) (q (w 0x2a72047c035062a 0xd418a808f028a 0x23e27589c4806b 0x144c0d0800305cd) (w 0x109420a82e10b86 0x143c4f883c70842 0x1f742aa882d0bb6 0x10041fe856d0ad6))))) (q (q (q (q (w 0x130c0a981490772 0x3240bd816d0f5a 0x150c170400387b6 0x1084212805d082a) (w 0x1ad41b685db113e 0x3c407785d31066 0x32448f83c501e6 0x10c426e800280bb)) (q (w 0xee4200805d071a 0x1d455e81530292 0x284c1e087ad07b6 0x26140bd816d01b2) (w 0xe1f58979006a 0x10c41fe84dd04c9 0xd44c283c10f5a 0x2a740ab8abd049e))) (q (q (w 0x284c1f589790006 0x3cc1d9405d81b2 0x1741c6891f078a 0x54455e8a330802) (w 0x25e40018a9d02ae 0x284c4c280c907d6 0x14b43d684c301b2 0xe01a83c10a42)) (q (w 0x244a02ec3e10211 0x10a454d83f70c56 0xee406583d31462 0x175402e8abd02aa) (w 0xe341cb8037153a 0x261406485210f5a 0x364509824d006a 0x248a01bc003062a)))) (q (q (q (w 0x1034214832d07ee 0x13a422183d30672 0x14341e080370862 0x220a03ac7ad0a42) (w 0x104010815f043e 0xf1c0e0819d012e 0x227c120823f13e2 0x164441982a712be)) (q (w 0x186430785a106da 0x137403a88270a26 0x143412680370862 0x5ec0b683c10f5a) (w 0x26140648003062a 0xe06c8a13006a 0x1eb400184f712f1 0xd656281268007))) (q (q (w 0x76201bc8bb0d21 0x7c04a40759036 0x1b0c4b482830082 0x1644151889f12be) (w 0xfca00fc5a106da 0xe3d680d90006 0x30e3e4894d0685 0x1652067c3950345)) (q (w 0x1cb2009c01300be 0xa2084c65504aa 0x87404a4111836e 0xde01b86a8822b) (w 0xaba0b8c4b70df5 0x1faa0cec53d11e2 0x93c50a41a184aa 0x193435286290347)))))) (q (q (q (q (q (w 0x1a7435086910d52 0x1a940f58628836b 0x706127832a837f 0x9fc33a82890e5d) (w 0x8562758a3683cf 0x231a10bc2cb0785 0x40435d421d849a 0x224447a42218206)) (q (w 0x225211ec0790686 0x1e44f086bb005a 0x102c47c8894805b 0x1e44f086bb005a) (w 0x9962918744805b 0xb2133c7fd0629 0x1aec420802f114e 0xb6133807913c2))) (q (q (w 0x228414b853b0941 0x81c1cb83b702ee 0x1ce44b083f706c6 0x134c29f826484f3) (w 0xcc40bb8483052e 0x1c5c1c582070622 0x120c1cb88a084ff 0x9e413f84b5113a)) (q (w 0x77444a8a0d010e 0xd1c16d82dd0062 0x99c205823d0f92 0x1ce407d82210206) (w 0xc6c208423d80f2 0x1d8a016c23d005a 0x324350423d9526 0xaa431c42678e16)))) (q (q (q (w 0xf1c05e8aba84f3 0xa5a13fc3d307ea 0x98e11684f304c6 0x266a144c8670df5) (w 0x173c10c881d0f82 0x287c13f8963120e 0xb2c18582891372 0x2143d683191052)) (q (w 0x13e432784fd09f6 0x5e40be84f284ff 0xd4c40342a982fe 0x241c1fa82191576) (w 0x26e41e9872905c3 0x9fc24184910512 0x1eb450f86230552 0x13f427d80850596))) (q (q (w 0x1eca173c4f90c9e 0xb2c173852705c2 0x1eb43f1857085c3 0xb9e154827f09f6) (w 0x124417382e11051 0x193c14480850906 0x188c27d827f1372 0x287c3d684f909fa)) (q (w 0x8a13fc3d30552 0xb8650f87ad145a 0xb9e3d68131143d 0x90c2bf819f0315) (w 0xb342c8854f12d2 0x3dc13980f50596 0x10944a2892d0bca 0x149c36887530192))))) (q (q (q (q (w 0x287c277853a81eb 0x4418c89548317 0x9fc50f87ad1052 0xdfa008c4f902ee) (w 0xc94300419f88d2 0x168c4b985530af2 0x11240c085e90bd6 0xd4c16588470f9a)) (q (w 0x176c06e82a4859b 0x1a1416680dd8b2e 0x1d4c36887950e82 0x1122166c7ad08f2) (w 0x20cc3e683c90996 0x2aec07580b301ba 0x1c8433a8717118a 0xb3429386b50e32))) (q (q (w 0x11cc1a982e3060e 0x44165819f1336 0x8c4116851d08c2 0x1eb40c58277051a) (w 0x86c0bb82e10552 0x287c27e828909de 0x13e4327862304fe 0x2a02008c4fb0fce)) (q (w 0x4410c85571096 0x287c0bb84ef09f2 0x109c490401184fe 0xbc41c28abb0fce) (w 0x5640ab84fb06da 0x12a414b8605028a 0x22dc477848b0932 0x10a41a482ff058a)))) (q (q (q (w 0x9fc1548a1f0f5a 0x266c00882e105ce 0x25dc42740dd88c2 0x62e1c0838b115a) (w 0xc8c15984350f95 0x256c3fa83d90bf6 0xd4c36f89470bc2 0x62c01588290596)) (q (w 0x188c27d864f0fce 0x13cc27c81a9035a 0x22dc1d1848b0932 0x287c3d68479058a) (w 0x266c00882e70552 0xae06e821908c2 0x22842798a1100dd 0x1eb4015846708de))) (q (q (w 0x13ca015c011143e 0x3763d680110232 0x25cc19b84b30431 0xc6441482cb0616) (w 0x149c3a0418b8f5a 0x374258419f8e2e 0x287c3d684f30932 0x145c29d40dd8022)) (q (w 0x287c170817504c6 0x4ac17841a981ba 0x3b4199895f01d6 0xb8404e803b081e) (w 0x15c40c585c106da 0xa2415482e7058a 0x147427680dd09fa 0x13ec3f384f90c9e)))))))) (q (q (q (q (q (q (q (w 0x9fc4cd802b0352 0x63c037403b943e 0x4ac0968a230066 0x2acc3bf82f10202) (w 0xdf4207830105ea 0xf2410c838d0852 0xec55d80bd028e 0x16ec165836d105a)) (q (w 0xc640c588290b82 0x193c3f382c50ae2 0x147427c84fb09da 0x37427e82890352) (w 0x287c3d6899b0056 0xae173827f0552 0x1db40e281f5153d 0x22dc4d486230962))) (q (q (w 0xb9c008802b0922 0x463d68a1f0552 0xf1438580bd0cc5 0x148c32a402b842e) (w 0x148c39040338cda 0xd4c399403b8f3a 0xd4c394409d8e7e 0x3ae0fa816081bb)) (q (w 0x4ae31885230c91 0x58633a85230d11 0xcdc19182b306a1 0x4627b80108317) (w 0x99a0d4c1ab0545 0xf141e189f1143a 0x85a0d5c3c31516 0x29ba0d6c4a7107a)))) (q (q (q (w 0x140427341c580ee 0x4c35e421787b6 0x8c61f087788027 0x98e248896f06e9) (w 0x12b2133c1f51545 0x2464214427f8542 0x17c55f856e8513 0x258a150c77f06aa)) (q (w 0xbdc16242a99326 0xbbc1d842cd8fc6 0xbb6219848885d3 0x1ba034c06900dd) (w 0x99438b42ef80e6 0x12403286ba85ef 0x882032c9090093 0x1cd2032c06505de))) (q (q (w 0x140c37e42218a02 0x140c30340b5816a 0xc2c19e85c106da 0x140439a80590826) (w 0xbec076848c85f7 0x151c34a8059071a 0x242416b87330a02 0xb5c2a380b509fe)) (q (w 0x1cd4484869500b2 0x12405ac4ff0a02 0x188418589c28093 0x1a5402c87330a8e) (w 0x1ff435d84450782 0x3b402286bb073e 0x146403280b50092 0x271c03740498442))))) (q (q (q (q (w 0xb6016806e80cb 0x63205ac3970ff9 0x2484334418d877e 0x1ba110c6a70eee) (w 0x262c3c042d79402 0x1e1a17dc7710f4e 0x205a17ec6a7128a 0x21e456842ff800e)) (q (w 0x36418c895d087a 0xbfe17f806e81b3 0x21b425781e105ad 0x1ba16bc4250bbe) (w 0x134c29b41c5838a 0xe5c162860d092e 0xbfc18c81c5081a 0x14dc13b88e0838b))) (q (q (w 0x2acc1db81eb0a76 0xd241b883f70ffa 0x118c283864e8603 0x3644cd87df05ae) (w 0x142410c80111366 0x7144cd819f0602 0xbfc06c83bf0692 0x36656882ff146a)) (q (w 0xbfc06c83190879 0x67e283841a81b3 0x1eb418c89c302cd 0x228206cc50301b2) (w 0x1eb418c84890a0e 0xf0a06cc0d90a06 0x1143e141c59066 0x73c45084110096)))) (q (q (q (w 0x140c06c831b0f5a 0x3660bb88fe808b 0x118c16bc1eb1339 0x69c20d819885ff) (w 0x217c2734025804a 0x161c2d483928603 0x217c11f8099060f 0x20cc2f28591017a)) (q (w 0x20c52940998bb6 0x22ac0d28a1710ca 0xc7c18c81bb03f2 0xa3c24888b10906) (w 0xf7c28284fb143e 0x1ba20ddc7ad0866 0xa243b2834900be 0x1a9c32288eb019e))) (q (q (w 0x6ec0a281591232 0x1eb43cb843307be 0x1f74436804c819f 0x2dc093856d0ade) (w 0xa243348349049e 0xefc388879702ae 0x13ec53883c11116 0x1eb428280cf0f66)) (q (w 0xdb44ca8124809b 0x120c24584a90c0a 0x17ec0e141bb86c2 0x256442383e507c6) (w 0xc643b289fd13de 0x1d4c1b081bb0616 0x6ee3d684790f2a 0x1d944ef88c31471)))))) (q (q (q (q (q (w 0x10cc3d6834906a6 0x54c3f98668862f 0x29c40dd8645062e 0x1eb4067828f0f66) (w 0x141443f888d09f6 0x14b421983c11116 0xc5e00887b8851f 0x1ce039806d0b61)) (q (w 0x20da192c3db135d 0xcb605b86f9049e 0x1ddc42f83a90131 0x1e942ed85051066) (w 0xd4c0e084a70fda 0x213a04cc24f07ce 0xc64565432f839e 0xd243b28a350882))) (q (q (w 0x2b2a198c425094e 0xf1a199c319146a 0x21721b1c2cb07b6 0xdd63a0837185c2) (w 0x8c42e437f827a 0x384451879e8047 0xefc4d1850508b6 0x1b40dc88bd000e)) (q (w 0x8c1bf86f506ea 0x26604c87b88047 0x273445380110eca 0xdfc33481df11a6) (w 0x1ecc1df87110dea 0x8c3a081450f0e 0x104418589ee81c3 0x103c1ce8777149a)))) (q (q (q (w 0x1e4039812d0eca 0xdfc37a80e100b2 0x1d043d981450f0e 0x97c04c40738046) (w 0x1e40e98765055e 0xefc38886f50f2e 0x266008809881c3 0xe2a12fc7870cd2)) (q (w 0x1d9451c8a6f0262 0x3841df871104be 0x5143c38073036e 0x19a401187410282) (w 0x1bd413b87b306fe 0x5c13580948047 0x2561ed87d080e7 0x21d41a3848108bd))) (q (q (w 0x180c16e81970a22 0x89403940e180ee 0x39c074823f0082 0x15942c886af12be) (w 0x1c44064875306da 0x21743a040738d4e 0x2512098c1570296 0x1912112c787084e)) (q (w 0x8941a4836110de 0x1ee40988787012a 0x4c606486f509f2 0x2514112c2710e55) (w 0x18aa12fc3db06a6 0x19140ab8741049a 0x1d9412f878702aa 0x13e43dc80c90262))))) (q (q (q (q (w 0x97e28387108263 0x8c35387b30262 0x232c48541318fa2 0x93c1f080730c32) (w 0x9dc1df871110fe 0x1ee4098866906ea 0x1ce011844509f2 0x17c3b283191181)) (q (w 0xa3c4ff81f700b2 0x55c4e98787055e 0x1ee4285832d0cd2 0x1cac008827104da) (w 0xdc43a083bf0e22 0x8c35382770c1a 0x1bd403988a11422 0x4c615287408047))) (q (q (w 0x902135c1fb0f65 0x27c20742af849e 0x7840fc813085bb 0x46e1f0811a8263) (w 0x1ecc517848b1199 0x443dc81e10f4a 0xa942ce886d1172 0xaac48287410466)) (q (w 0x45c50f827703c2 0x604272871086eb 0x1ee453885eb049a 0xa8c15280110aa6) (w 0x15b42b585ef0b2e 0x1a9c0828ad9013e 0x1e543688059025a 0x1cac08b868504ee)))) (q (q (q (w 0x22c2d8437f8f4a 0x93438882130326 0x16842ad82a304ea 0x17ac0c0844b0bea) (w 0x1b442a981e503d2 0x7960c186f50f2a 0xe8c1fc830512a1 0x1d9453f85ab0112)) (q (w 0xd2419488a70bd2 0x12bc16382e50302 0x21b4430844b145e 0xa942cb859d0f9a) (w 0x443dc8a7103ca 0x76c0ee81b30306 0x1d0445c87b306fe 0x86c14682330452))) (q (q (w 0x11e43cb87950ea6 0x1e94395827701da 0x228c306805704f2 0x287c37a88a11422) (w 0x1e1a02bc375022e 0xf440308919051e 0xb2c16787770a9e 0x60445385e90eca)) (q (w 0x1b44430844b058e 0x1e9423c87970ea6 0x19a424a87768303 0x17d41b686d312be) (w 0x26c30686a70302 0x22c080809f014a 0x60c0c781a70b62 0x1c440ee87b914e2))))))) (q (q (q (q (q (q (w 0xa5c1df82ab0022 0x1a1407687970936 0x284413c88a30e56 0x45c50f86f51142) (w 0xaac50b409b8f66 0x126c14b809b14a6 0x1bd44508a1100ae 0x2a3a02bc117143e)) (q (w 0x74c52281a514f2 0x228c24888b1025a 0x26c02b853c8137 0x26e45086f50922) (w 0x124404d81170a79 0x27e43b81228137 0x2b4a08bc1310de9 0x26c207413182ea))) (q (q (w 0x285c487849b08ca 0xb1445c83b7133e 0xa5a0c0c79713ae 0xb520c7c17505c2) (w 0x219424d8a11038e 0x1f6c4cf8181031e 0x124437a8a17034a 0x63e00889930f5a)) (q (w 0x7bc0fa899f0935 0x1bd43d6818f034f 0x7be29187bb03cb 0x2332109c06b0de1) (w 0x7bc3d9802311c2 0x8ce29187bb0e82 0x50c3bb85b90441 0x55417389030cd2)))) (q (q (q (w 0x8cc1a987870852 0x1bd43cb82130eca 0x7bc3d985230f76 0x88600887b90e82) (w 0x1eb411083490465 0x7840f782070936 0x72c0e6853c8443 0x73629187bb0442)) (q (w 0xd8447280230549 0xb8448242218f66 0x7843c382210467 0x7cc32281770e82) (w 0x8cc25142218dea 0x148c3dd80110442 0x7340f9817703de 0x11c20e6c7ad0dea))) (q (q (w 0x1e9409182750476 0x4f428286a70046 0x1ddc1b6855b0fba 0xf6c30285fd0cd2) (w 0x7842a684ad1442 0x1ecc1b083bf0e22 0x122c14d89ff03de 0x14ec27787b9119a)) (q (w 0x7b424d87ad051a 0x1eec37a81cd03e2 0x1852110c7870a46 0xb9c29d82cd09e2) (w 0xcb2119c28d0f2e 0x67435385fb075a 0x8cc53f82ad028a 0x13e443f87b9017a))))) (q (q (q (q (w 0x7dc0f787b3088a 0x1eb414683bf0e22 0x7b424d81570cd2 0x73411086f503e2) (w 0x27620cec5230f76 0x15453884dd049e 0x156008853b0f72 0x7bc3d98a7f0f66)) (q (w 0xefc38881f703c2 0x126c0ab8669051a 0x88437a81f103da 0x67429187bb039a) (w 0x1541a483328467 0x8cc37a88a1063a 0x8840ab8669033a 0x1c4424d828d0f5a))) (q (q (w 0x7341df81ed03e2 0x148c3dd86f503c2 0x29ba02ac1ef0f66 0xfbc1278a1515b6) (w 0x4418c87b90a16 0x22843d286f50f5a 0x32412f419d8e22 0x106a0e6c11d05fa)) (q (w 0x13020cac193032a 0x287a110c91d046e 0x33c45a822110f2 0x1eb418c86f50f2e) (w 0x1bd402c80268443 0x142c2fc81dc804f 0x10942f2836d004e 0x1bd420e87770fbe)))) (q (q (q (w 0x9e00887ad0632 0x19a42d882f50199 0x10cc0ce812107de 0x1e5c1a480270a0a) (w 0x1eb418c88b5143e 0x9a066c2e70dea 0x1643538361051e 0x84c37888f70c8a)) (q (w 0x8843d98a1f019a 0xefc3d686f50632 0x19a409e86a6804f 0x443ef809901ea) (w 0x10743d983530e56 0x9c3b283bf0e22 0xb9c0c040f58eee 0x6ea0c0c7ad143e))) (q (q (w 0x4f432286a700be 0x10cc231866902a6 0x148c3dc887f0132 0x3d439580110782) (w 0x9c3b281810f66 0xc3a013c3bf0e22 0x16cc16889a50002 0x70c41f83510aee)) (q (w 0x108c43583e3082e 0x211c4368819084a 0xd4c2cb859d0b3e 0x172c126888c8003) (w 0xb4c1f740f58782 0xc640668433123a 0x3d40008765008a 0x4429186850f72)))))) (q (q (q (q (q (w 0x1d4c39582e1143e 0x1d043d684790f2a 0x287a066c3c1004e 0x33606687b3031e) (w 0xc2c18c89ef0ec9 0x1eb4468887100b2 0x6b43d240f58dea 0x1c4402285070eca)) (q (w 0x1e543a981a9049a 0x67a0cec8d90303 0x19a4388819501a6 0x1bd42e5889b049a) (w 0x67e2538ab481a7 0xe34069859f1032 0x86c114822d0302 0x63c3d980f5052e))) (q (q (w 0x1d041b887770f5a 0x1cac2918a1f004e 0x1f7c3dc82e10d0a 0x3d620e80cd0022) (w 0x25f20cfc19f0f59 0x82405182750366 0x17942d0855b01a6 0x1ecc0c0838d033e)) (q (w 0xdc437a80ed031e 0x1a143958523143e 0x34e00887b905c2 0x1cac06985230339) (w 0x34e00887b906e2 0x167c1c68819033d 0x34c12382a30352 0x148c1b887950ea6)))) (q (q (q (w 0x34e00887b90e56 0xa8c2cf88190661 0x1f6c3d980d304a2 0x443dc87df01ea) (w 0x1eb420e8371143e 0x3343bb80270e82 0x2a841a9826a804f 0xd1a066c3350dea)) (q (w 0x34e18c82db00ee 0x1d044ff805f051d 0x3d650f80270dea 0x25140e6838f0f49) (w 0x10743a986d101e6 0x33417086850e56 0x443dc83db004e 0x26409e86688303))) (q (q (w 0x1d043d983bf0e22 0x9c0f082a5022e 0x41bc87b28133 0x10943ef83db046a) (w 0x89404c859f1032 0x10743ca875301da 0x148c50f87ad08f2 0x1ee417086850e56)) (q (w 0x45e01380cd0022 0xf6c00081a70f65 0x1d4c2cf8819084a 0x1eb423c86f50f2a) (w 0x1a143958523143e 0x33400887b905c2 0x9bc02a40cd804e 0x1cac01381170132))))) (q (q (q (q (w 0xa9407a4099819a 0x60402a877704de 0x33404c86a701e6 0x1a14395802703c2) (w 0xa944ff409985c2 0x1ecc2b5854d0b2e 0x122c248809f012a 0x9bc24484871142)) (q (w 0x1bd407980550366 0x287c395802703c2 0x443dc82e10d0a 0x11438887ad0632) (w 0xd3a04ac0990eca 0x1542d881b30062 0x22a421381030202 0xc6404a86a71222))) (q (q (w 0x9c39580990eca 0x9fa013c6f50f5a 0x1d040f588271192 0x50c3228a7f028a) (w 0x4fc33483e1049e 0x15601387870f72 0x2564df82730dcd 0x3cc36b899911f5)) (q (w 0x5440ac86850c8a 0x1e1c1f080950e82 0x25043a04095804e 0x19a40aa81570c8a) (w 0x3240138787012a 0x1cac3b280550d4e 0x14c0e740558f72 0x38418c89c30b62)))) (q (q (q (w 0x141c039871100aa 0x1f4437a84f9143e 0x14e39581ef0f66 0x1eb202ac5c90e11) (w 0x122c4d0405380a6 0x8c0f586010022 0xc22039c7b30e82 0x19a402f80b7009a)) (q (w 0x1cc0a281570d4e 0x1d9402980270f0e 0xdf43d68645143e 0x1e1c1a4837b06d2) (w 0x28c2026c2bf004e 0x142a039c2bf0606 0x1e1c21483f107fe 0x13411c8053004e))) (q (q (w 0x1d040ab8668809b 0x9c3c3824d049e 0xe141ca87fc812b 0x287c0ac89510c1a) (w 0x142c48c80cf0852 0x1e1c3cb80531142 0x15c29d4099804e 0xe14541808309ba)) (q (w 0xa242cd87fd0fba 0x142c1518235072a 0x1e9401189510c1a 0x1e5c28680531142) (w 0x1ecc3a080270f0e 0x26c50f4057943e 0xb142858395081e 0x25404c805707be))))))))) (q (q (q (q (q (q (q (q (w 0x14c45087970a1a 0xc5c02687ad0472 0x1cc27e8402809b 0x11438840578922) (w 0x24c4bf4073809a 0x554334825507c2 0x1b4416283850746 0x14c3d287970ea6)) (q (w 0x1cc3b283bf0e82 0x13f43dc888d0692 0x9c3c389b903ca 0x13438885090f5a) (w 0x122c185895a8107 0x20c15f89a10ae2 0x223416585090692 0x29c403987650f4a))) (q (q (w 0x13f402981e50f66 0x1b1a039c04d0e22 0x19a43d9802308c6 0x24bc02b87b907a6) (w 0x1eb430684fd0852 0x9c3c3879700e6 0x1d0402988a10f4a 0x287c0268711077e)) (q (w 0x9e07c81228047 0x149c026c5010045 0x102202bc65500a7 0x1ce2488303122e) (w 0x8a041c4ff0045 0x17c380409389ee 0x17c3b340958c5e 0xd5449640998c8e)))) (q (q (q (w 0x28c0b2409b8596 0x27e001822b02d2 0x189a02bc0b700ad 0x15c0d840cd82b2) (w 0x33e267802280af 0x267207ac05f1585 0xb243c840f986ae 0x45e031811f150a)) (q (w 0x8a0b2ca730f55 0xe6c0114181885e 0x6762818022831f 0x8a0cfc4eb0045) (w 0x134c01141a789ae 0x6c61cb80228353 0x8a0d9c4c30741 0x135401141bb873e))) (q (q (w 0x736261850a8387 0x237a0e7c4d10045 0x130c45041e58986 0x84e4b7802283df) (w 0x269a10dc4c31341 0x179c01142218986 0x8a64718022844b 0x8a116c4c313a1)) (q (w 0x130c18842338a36 0x8ee2618a1e846f 0x94a10cc4c30431 0x130c4c942518986) (w 0x95626182f084a7 0x8a12fc4c30fbd 0x130c378426b95aa 0x9d626182e684df))))) (q (q (q (q (w 0x8a131c2630045 0x854011408f811e 0x9e62fb8022842b 0x8a13fc4c305c1) (w 0x1240114217842e 0x8e05a80228093 0x18ca05ac4c30551 0x1e41c142898f1a)) (q (w 0x63e0c7840e851f 0x1b6003806d1379 0x24fa14dc15700ad 0x4fc26d42a986a6) (w 0x17434842ab828a 0xc643fe89e3071a 0x54437e84db013e 0x136404286530e26))) (q (q (w 0xab4359804c855b 0xb3e05686dc855b 0xab6008814b0559 0x194c0d785b90efd) (w 0x1c0438983c10296 0x1a44156814f0c5e 0x1c540a886fd0272 0x132156c011098a)) (q (w 0xab6156808504fe 0x123a168ca0f00dd 0x9ac4bc8a9d0672 0x9a448a89d508c2) (w 0x220425d8349113a 0x137416881811352 0x14f437b81cb038e 0x24c24e821302fa)))) (q (q (q (w 0x71e00882d08303 0x27e2169c19b0301 0x72c16981c7093a 0x1bc0c08011045a) (w 0x71e305806e8303 0x18ba0e5c24d0fc1 0xab40aa867315ae 0xb4e008883a845b)) (q (w 0x24c2ed883b0389 0xae419183930712 0x10c2db85c9061e 0x1ac43e0833b003a) (w 0x11e402680850dfe 0x129a021c353083a 0x10c42385db05a6 0x1b72021c41d009a))) (q (q (w 0xd540d2862f03f6 0x24c41d838f0692 0x1c3c041870b09b2 0x1bfc358841d0086) (w 0x13404280c10df6 0x24c37280e28087 0x187c248853d0106 0x25437e87cf03c2)) (q (w 0x6bc19a815502ae 0xab4339804d023a 0x8b438740958df6 0x1bec0218705012a) (w 0x1154026811d035e 0x3a021c04d010a 0x2f4546409594a6 0x1ada071c7050e3e)))))) (q (q (q (q (q (w 0x1d12081c1010206 0x1b6a0e2c1e70502 0x17540bf817d02f2 0x14c403a85ac82f3) (w 0x5f641a851480eb 0x2b3c3de417f878a 0x7140f38716845b 0x14841158168838b)) (q (w 0x5e4162422b8006 0xae60bc887a8503 0x8a2162c17912c5 0x5e41bb422982f2) (w 0xb560bc8a3085a7 0x281216dc1791139 0x5e437042e182f2 0x9a60bc826885cb))) (q (q (w 0xd9a007c179001d 0x5e443c42e782f2 0xb0e0bc82c285e3 0x2a061c1790185) (w 0x5e430a400b82f2 0xb360bc82cc85eb 0x25205ac1790169 0x2f4157409582f2)) (q (w 0x39c17480e882f3 0x28ac0d242af864e 0x1aac1a487f9133e 0xba61ed8325084a) (w 0xbf63a480c90a91 0xc162d682770fb5 0x118413b88150395 0x72e24884bb0fb6)))) (q (q (q (w 0x1d2a184c5270105 0x1c62187c659027e 0xa9c39843098612 0x118426081e103f2) (w 0x183c21285150692 0x174c41985a10bb6 0xad415883db0786 0x46c41982308623)) (q (w 0xdbc0a286590e62 0x1d54188874b027e 0x48a118c2b10126 0x174c1b680c9084e) (w 0x8c434b80c90a92 0x8bc31a42318e92 0x112402f834908c2 0x20742f8833d066e))) (q (q (w 0xac406485490b9e 0x1d343a482b70566 0x148c3ab422f8612 0x118440687190623) (w 0x17c419b84490692 0x152418bc5cf103a 0x1d3415b82b30562 0xac418b43238612)) (q (w 0x1d52159c2b70566 0x4fc3a583db0126 0xac415a82b30786 0x1a5c19180bd0cb2) (w 0x1d241188747045e 0x1d52118c3090e9a 0x13411842b38022 0x1c62118c7190a4e))))) (q (q (q (q (w 0x8c437143178a4e 0x11a427d88dc8463 0x12fc260802914ba 0x11d2075c0eb03f2) (w 0x13040a4829914ee 0x93439881f9034a 0x91c18480110eaa 0xc42191c7470462)) (q (w 0xc460fc82e1051a 0x52418882f10531 0x96412687311086 0x8c412383090eaa) (w 0x1d1c19180110e32 0x7744e688a68623 0xb84145815b00f2 0x1d22014c029036e))) (q (q (w 0x4dc27d869712ce 0xdbc3a580290532 0x1964158834906e6 0xb0c07581f91086) (w 0x93c12587550e62 0xc2411c83110cb2 0xa63a38231048e 0xd9424980110805)) (q (w 0xc243a38029057a 0x3ae12682b28053 0x1964117813d0d2d 0x149c3aa824f009a) (w 0xa407587310022 0x5ec37187190462 0xf6c18786968053 0xac41e182fd0236)))) (q (q (q (w 0x17444288749056a 0xadc15880110eaa 0x1343a680290ea2 0x1bfa014c309062e) (w 0xb52014c029033a 0xa2075c2bf0606 0x55410c4029862e 0xe4449083530caa)) (q (w 0x1ad40768a4904aa 0x17d41b6834b0a4e 0x2ac42f989530b7e 0x11343e685fb1522) (w 0x96c23181830596 0x9520adc0290022 0x50c32a838d01a2 0x96c2938155081e))) (q (q (w 0x7442c417b8022 0x97c1a981c906c6 0x2ac40ad817b0432 0x254c2fd860f1522) (w 0x11342f987cd0b7e 0x96c27384630596 0x62438b808b0a12 0x64c35a86b70022)) (q (w 0xefc29384790306 0xa422281ef0242 0x6b4263848e803b 0x1294006821882b7) (w 0x81a006c011088a 0x77c0eb8a0b0102 0x29c122821b14ba 0x103c4e180a10732))))))) (q (q (q (q (q (q (w 0xefc25285270d6e 0x2a1a040c23b0022 0x6cc29b8a6914ba 0x103c208850903ca) (w 0x118c0ad40098012 0x96c10c825f06a6 0xb5a050c4e70022 0x2ac408480a786ae)) (q (w 0x9fc5228143027e 0x7425280a10012 0x149c1df87170312 0x1424008825b08c6) (w 0x80c32a40098476 0x40412a89eb02aa 0x1adc040800d01da 0x142427382cb0012))) (q (q (w 0x62438b825b1422 0xefc29380110476 0x7422281ef0242 0x362a880548013) (w 0x1ca200ec269097d 0x114293819b0012 0x13242c540558c7a 0x93c05b87e90842)) (q (w 0x18f40e08ab88103 0x18c40cb813b0143 0xa9c0f081eb03ba 0x142435988bf02e2) (w 0x1c8413f86750002 0x96c28f83c10a4e 0x34c0c485250022 0x2820adc0290336)))) (q (q (q (w 0x96c0ad8505027a 0x62428486b30022 0x18f2050c19b01a6 0x2ac445f834905fe) (w 0x51415584290a0a 0x28438f835f0286 0x96c11d85270336 0xb92050c5090022)) (q (w 0x1ca424887bf119a 0x279c081806f0142 0x16411d85270336 0x285c52988648143) (w 0x62402f863103f6 0x1414219880f0632 0x16411d85270922 0xf42069c19b0022))) (q (q (w 0x86c11082bf05be 0x7cc51286b7073a 0xc6428280110a4e 0x66c11d84330906) (w 0x56c466800e82b7 0xc640c4805f0c62 0x10cc50880590906 0x284349819b0476)) (q (w 0x2914208415b8a4e 0x76c0ee8a5d0332 0x5c42ff417b84fe 0x7840fb8a2f117e) (w 0x149c008825b02f6 0x10320bdc48b0c7a 0x64e18c8347079a 0x76c35b8a5d1385))))) (q (q (q (q (w 0x18c40bd81f3144a 0x56c0c9818900be 0x66c02c85090a0a 0x28434980d31112) (w 0x270c08240a18a4e 0x28403740d38822 0x2061f380808143 0x149c35b839d05b9)) (q (w 0xb4c21441058142 0x1544108832c82b7 0x2020bdc029150a 0x56a0cbc0290f22) (w 0x5ec0cb871f06be 0x184140863105c6 0x19d411a891b00be 0x1acc3498ab90312))) (q (q (w 0x1ad4390827f148a 0x354453801104b6 0x5406f80db005e 0x149c0cd80a1020a) (w 0xbb200ac0590476 0x5418f806f0372 0x5d408840158336 0x1b0c0208114805f)) (q (w 0x16444af889f0486 0x11aa050c02906da 0x113c36240d58fb2 0x1aca06dc15f02c6) (w 0xf7421240df8a0e 0x184031800c820b 0x20b43fe8763047a 0x3244af856d0006)))) (q (q (q (w 0x1b34045804d0eea 0x1a9405280a301da 0x222401f870f0202 0x9243b1400d8052) (w 0x1343ba408b8ffa 0x28c00680030116 0x1e8c08086a5014a 0x36444803f0e1e)) (q (w 0x103c00688890105 0xba006c8890376 0xa41eb402f83da 0x160148004807f) (w 0xaea045c0290a9d 0xa42d740a58052 0x45601485428223 0x88a0adc02906a1))) (q (q (w 0xa4028415f8052 0x58e0148a8480a3 0x1e4205dc0290175 0xa41c7417b8052) (w 0x7e014801e832f 0x9a000c0290001 0xa408b40278052 0xa601482ae822f)) (q (w 0xa7a0ccc0710b69 0x12c4d141b38402 0x1c418d82d9000e 0x12e18d8411008a) (w 0x265c22e88d50821 0x1c038804b0a8a 0x101c4af40078636 0x1c037404b8192)))))) (q (q (q (q (q (w 0x1c4a58aa8800f 0x1c64e1800702d6 0xa20b5c1970135 0x441164029849e) (w 0x1cbc293816b083a 0x5ae3bd83550db2 0xf12033c067138d 0x6de2cb883311b2)) (q (w 0x2341e3801b004d 0x158c2ac895301d2 0x6e05b89690b1e 0x3a4046801706d5) (w 0x93c32d40178082 0xc6403840278ece 0xd4c374408d946a 0x75e1ed89328393))) (q (q (w 0x776333823d0235 0x1ba0dcc1b90641 0x52434041df9432 0x91c47441e58832) (w 0x1ebc52786f707b6 0x66c04780930cc2 0x1a0449c856d0fba 0x7943d887270292)) (q (w 0x1c3413087730192 0x79609e86a3077e 0xf6c2be88050f55 0x24c4d187af067e) (w 0x6f406981310366 0x1e841508761000e 0x7c40a986410106 0x176c0cd81e502ea)))) (q (q (q (w 0x52434089390ad6 0x9843b980c90e4e 0x4f435183bf0e1a 0x24c3d7413180de) (w 0x1fbc3d5417587b6 0x24c1a287af05b6 0x6ce16382cb0ec2 0x1f740d980830f41)) (q (w 0xea41d180590bba 0x10400285c50726 0xf1c44f80210d92 0xdb44af80970336) (w 0x176c41983c50bca 0x1c3406481310842 0x1dcc09e86a3077e 0x1dcc0cd817504c2))) (q (q (w 0x13ec525400584c2 0x19941f387af083a 0x223c0b24021800a 0x41428a834908c2) (w 0x163c41288190c1e 0x1343b980bd047e 0xfac3d7824f0042 0xefc38680050cca)) (q (w 0x20c00182090336 0x572002c06f0336 0x2a41798327014a 0x26bc2c985150156) (w 0x39c07484250842 0x20942b188190c1e 0x66c104823f0b1e 0x861f3824f0006))))) (q (q (q (q (w 0x2492020c2c70235 0x93c00d832d022e 0x1ad439080af0102 0x8640c486b304aa) (w 0xd24367401b8a4e 0x25e0cb892c8103 0x90421080190051 0x15942c885db01d2)) (q (w 0x259c2e9883301ee 0x25fa00cc1471292 0x42c21040298aba 0x15942ed80e7002e) (w 0x642e9883306da 0x93c0a3894910a6 0x66417811a802f 0xba002c0050f05))) (q (q (w 0xa4c29c402f877e 0x7ec00e40a5833e 0x3240218700803b 0xa8c0f582888087) (w 0x7643b340a9854a 0xa841dc40ab8712 0x1dfa074c91314ea 0x44207bc35503ae)) (q (w 0x15ac3bf410587c6 0x139a085c5970c62 0x45e0648111809a 0x1ccc3b383050e01) (w 0x3fc13d88728263 0x22e08a808b03c6 0x1a7a07fc24d0cf5 0x1dc0cc415d8d1a)))) (q (q (q (w 0x22e41db840e82eb 0x66612989d70502 0x99c0c0899f140d 0x149c11d819f80de) (w 0x7fc5518a068367 0x1e6a0ebc181133e 0x20644c541e384ce 0x61a9859f0002)) (q (w 0x4542f2806315b9 0x3c407783890176 0xf940bd40f1821e 0x412087c58d128a) (w 0x16f449a830d07ca 0x3c408780bb00c2 0xa0c0f485530a96 0x1862d682a7050a))) (q (q (w 0x5c413f86750002 0x11e429685070df6 0xd4c39686b50e42 0x6cc394871b0e3e) (w 0x2ee04185270476 0x1ba078c2f10119 0x41618c8071131e 0x2ee04188bf0176)) (q (w 0x2a940c0899f03c5 0x42a087c72d00de 0x32411d830503ae 0x43c273871b0df6) (w 0x42e29385070a0a 0x32c05788db0659 0x3240aa8a3d0caa 0x32431586310476)))))))) (q (q (q (q (q (w 0x1c6c39486fb02e2 0x96c28284e70a4e 0x20c05d85070216 0x34c42a87c48177) (w 0x1c18c82f50822 0x22fc08280ba8197 0x2ac3da40bb8106 0x10e44a340ab83b2)) (q (w 0x2ec0cd4105886e 0x314093410b8106 0x43e04f8520818b 0x4bc02f83551395) (w 0x65403385090c62 0x1cb438f86fb0836 0x120c18585270e36 0x42c0f7849104a2))) (q (q (w 0x5cc14b40678336 0x1f6c4558269148a 0x2d424881a50332 0x18c402f8a7a822b) (w 0x211c13f811503f6 0x1cb438f83050b2e 0x604306811d0e36 0xc2c12881b900ce)) (q (w 0x42c0f784910906 0x2002033c19b0a4e 0x66c033810b03de 0x15602a806e80cf) (w 0x15437d817100c1 0xd4c13f86750002 0x96c23c852d0e36 0x19c39486b50e42)))) (q (q (q (w 0x7ac06a40618216 0xc6413f80d280cf 0x18608e8061000e 0xb1c27382571375) (w 0x16d4453887d081a 0xc64003800d02ea 0x864293806081ab 0x32a030c23b0336)) (q (w 0x1b9414b40cb859a 0x4564cf87db120a 0x34c02b804f03a9 0x1bc00481210d66) (w 0x7bc08489290c32 0x9d4065827f0a4e 0x18f4444811d0336 0x8ec29d84dd0a7a))) (q (q (w 0x4342b0807c8013 0x27b4160805f0c0a 0x554318835703d6 0x9dc29e848b0012) (w 0x32c38d827f0cea 0x4740cd823b04ea 0x18f444484630a4e 0x2a0c10785148013)) (q (w 0x166c2ce87dd10da 0x5c2027c4630546 0x2224004804f00aa 0x9fc31e823b022a) (w 0x42c12d819b0a4e 0x7d434f400980c2 0x2600488be80af 0x14ea030c1fd04c5))))) (q (q (q (q (w 0x1f613b853d053a 0x24b2084c0090339 0xf6c1a983fb023e 0x14ec0e1840e821b) (w 0xc142d6800304ee 0x47e06483db036e 0x6c448d82c505a9 0x47c38f840f013e)) (q (w 0x47e37d84e70e5a 0x3241ed88d902fd 0x55412e863082e7 0xc6402e871b0caa) (w 0x103c04f838d0822 0x1ca423181730e3e 0x42437d8171023e 0x1cbc392804d09ce))) (q (q (w 0x3b4004810b0e5a 0x246c4eb8228823f 0x14f40d4847a82e7 0x4320bac4911172) (w 0x21a433c86830596 0x45c463417b823a 0x6662e68673032b 0x7d40fd80131021)) (q (w 0x5cc0ba804303c2 0x894273822b0632 0x854208818f0d1a 0x652009c11d081e) (w 0x6563de84d9049a 0x173c3c4881d12e5 0xb2c32383c902aa 0x3243b3866b1282)))) (q (q (w 0x1ed438983190dce 0x6a618587a712f2 0x176c2d68a551315 0x6ac2e988330b42) (w 0x9344b641ab87b6 0x6ac18c870d02ca 0xab4382416587b6 0x8ac18c8043043a)) (q (w 0xe3427381a902ca 0x4c208818f044a 0x4240cc8195081e 0x14a4079827304e2) (w 0x42c08e80ed023e 0x138012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510960528476104465334976132014109),(1,1917106),(2,128657894416490),(3,1695883),(4,136352327688223),(5,869296444452053127),(6,16107331696),(7,810744151738220686),(8,249),(9,9150449819862475989019),(10,14429347855),(11,164713282907293163062530234141672109973526),(12,10588976081697648336921),(13,37222562509013928019797156916506075158),(14,1085497266796880017),(15,8782565635006665274859172003045405),(16,579392512081387005329606385686),(17,129206912147570),(18,1035919732711039073),(19,9150512885651294593079),(20,626434233131365483370168860694),(21,846820506821127387566534443087),(22,113812339679296),(23,1058472369222705325),(25,16912678936),(26,34155733428288628411514894),(27,9150449851754554531870),(29,2064485),(30,139104932995265),(31,14942407690241203429452),(32,12618469229269472436249),(33,71031992780635642532192279),(34,1695927),(35,1058442681200550027),(36,1058451475145834560),(37,3210102802481504575514),(38,1761394),(39,626465666420376771214849835064),(40,2028369718219765427300904573444102),(41,1761339),(42,131956831871091),(43,72844864992250963695075392),(46,36573216146142265327476761),(48,76473708761182573151199346),(50,132502292406414),(51,4169401060404111015953),(52,10671497359),(54,8671005642625087955083),(55,174),(56,129206509453446),(57,76473708761182572614697112),(58,309521584144363424252579815479),(62,931042140052608011589479047229),(64,72846488039968137544212536),(65,1892466),(66,14362787926),(69,53171574250566331846787305714336481286),(70,15772287183),(71,139101174407282),(73,2039922),(74,1049437680969285774),(75,18943588268311194510422012579210027042),(76,9150512881256066441231),(77,31133418919791602167889937),(78,8855365002463449587776),(79,16980459702),(80,8782565635006407006921443971874822),(82,9335137998011993661554),(83,4169432578454677028881),(84,792356585627828941553341571132),(85,106394622792125094088638551),(86,100067303481398),(87,4464630027627306311705),(90,9335169526511544508531),(93,1117021915707867167),(95,9150512907648506642489),(97,1067469673812541582),(98,1288059732078215175),(101,9335110970918416515230),(102,1013416029499654160),(103,16443531378),(104,12618117929806504124441),(105,111061278883978),(106,846825949127511839492044873840),(107,824252750724522122),(108,1080969475833340048),(109,1612415116274950179),(110,1080917242319331386),(111,15503089718),(112,1058472919918043271),(113,767590530917966999241062023193),(116,579425459220892939877165031446),(117,1139543212648308937),(120,139104396075215),(122,100949475365900790123454481),(123,36573585103549432558960657),(124,34155991682700714220847121),(126,1080987069696835665),(127,36573216069575573701386266),(129,87421577379898),(130,1657386792058101839),(131,16913317990),(132,136352328245279),(133,136354945564703),(134,299615645240526346702414929947),(135,1917110),(136,933974),(138,76473708761182573486932124),(139,62675854024727),(140,15772000427),(141,12618117929805699014681),(144,129207784300683),(148,26297162157915291007500302),(149,16912613392),(151,1117015867252219962),(152,6490997545790706143291931220164686),(163,12618009843414642122777),(166,16913121358),(173,6774587281134231325918179115991110),(174,76473450286058919081254976),(175,7626493056676983223126425174900808),(176,16912711708),(177,15089589791726120427526),(179,94018043199622),(180,100067639189650),(181,76170222400688170847559697),(182,1917029),(183,12282290311),(184,1116998272918437945),(185,9335137998011658092658),(186,9335137998014007066738),(188,11437526309087280939033),(189,39881505337834764828402326304861683739),(190,1544801199621603384),(191,36573843362474465589395478),(192,16980517037),(196,13825368142),(197,6774587281134563385326454354542662),(198,1499200),(200,114912857899151),(201,129207046365326),(203,18943588268311194510422012578471624727),(205,1917043),(206,1499250),(207,1139543212648357946),(208,36574175471427284195876889),(209,36574175471427282517827601),(210,1139543212648169648),(211,15235440754),(214,34155954870290006558785615),(215,963870386419859479),(216,14295916658),(218,5030631862445970836599073125040158),(221,14161174642),(222,8634112172072002486443),(223,8855148803290908991518),(224,36574175471427284128686105),(226,138551351279677),(227,132502560956561),(228,7748141471047520346126),(229,76473450479711500880060471),(230,1117019165787865203),(231,16443400306),(232,130302598029450),(236,1585333595798208599),(238,6937178365188563638535128731017271),(239,87420973473808),(243,138548934615101),(247,15436898419),(265,139104060350578),(267,66528104685657),(268,15033327712),(275,1085473625216540847),(278,9298276029016866521177),(281,62676055351319),(283,117661637386355),(285,2064499),(292,3800421135786149404686),(296,76473708761182573218349171),(298,10604142622),(300,9150670557278186627245),(301,16643981427),(306,138551350526011),(309,14430060658),(311,114363101986931),(314,1679475),(316,1103511666850087026),(319,1286259),(320,14228750536),(327,554660311501097625746096128143),(330,299616552525281456820524163089),(333,1013416022721683479),(340,4169401058206027432006),(341,1117016414861123641),(342,123707273224246),(348,118211661627592),(356,436896997912944662),(359,12215115830),(360,1139547061341700269),(362,132506252411092),(363,4169432579004432842769),(371,116562259992721),(372,58490798614119928183282294438897106973),(373,8597218666330316988586),(375,10671480967),(376,1139543212648177871),(379,16913006656),(381,106394622747099001271402576),(384,12618536770069407916057),(386,96723400707168341942870071),(387,4317051569790614134802),(393,8671005660219488985293),(394,15705047104),(398,1058470171138973835),(405,36574175471427284128694297),(407,129207784562862),(429,122114716163302961300955206),(433,103367622153040725921095702),(438,3547423),(451,1080987069898670224),(452,1585329197751697487),(474,76473560610684008281899056),(478,1917053),(479,1581239),(495,132506923581645),(512,15704752156),(513,9150670557827942711496),(533,1058456974784544867),(534,18438295717155610424459286),(543,511841506800300719987525046715560516452374),(566,1085473075191349264),(571,2398346976348290105366),(573,9335137998015013822638),(583,4464634540575601393744),(592,9298240006267967496396),(595,1585329197751664719),(620,16912924726),(623,113643639274792352479641625),(627,1753174),(656,2064618),(661,1837536825339363386),(663,4612231005115496538168),(665,16913399920),(674,8486466158039661658246),(675,8486466157489234174016),(681,123616834470152191827386402),(687,3481873),(690,3547417),(691,11812520078),(692,3416349),(693,3383583),(697,111229846392185101606518864),(701,87421510377614),(705,11437526296992653131814),(712,3547447),(714,810742502202261534),(720,3547457),(723,2066283055127776673814),(726,1441218405574606903),(730,1080944184179867760),(732,10589570575541299847193),(739,1116972981198831736),(741,1441187618846343197),(744,13208413754460270772294),(753,13577943113284969103440),(758,1135033563759697991),(759,3449191),(774,139103993348301),(776,13892837519),(781,11811479567),(786,5608458783280471924752),(795,5030631862445970944682165109637176),(798,15435980902),(828,927828395126538267),(829,3209985700644520189978),(838,139104395567261),(839,1085466478122352670),(854,235851754438736),(857,12214755382),(859,80273610948666),(865,11437373169657520111647),(871,72846488431799447537066040),(875,4169319985712931749905),(883,3210026235790281293849),(884,945799907514769422),(889,1116998270905163831),(897,5030631862445675805811126671048840),(900,103375628089502813068115986),(959,1288072926217814033),(966,9150404794861318774800),(969,1080980472493310064),(991,1085463728806281351),(998,3383655),(1001,9150621011627119288416),(1002,9150593972441799458873),(1003,9150666047626010296409),(1005,139104396075196),(1006,3449209),(1012,4464634536726975152184),(1016,2892063),(1017,36574175471427284195794969),(1019,36573843430029008950460454),(1021,3088695),(1022,15772303567),(1025,8855301932278463569979),(1026,1585329197751664657),(1028,1062978716488294539),(1030,1139543212648366288),(1031,1139543212648317130),(1036,3514721),(1038,3481935),(1039,65289410679054060817121415),(1041,8301989711202151415872),(1042,3383607),(1043,4464634531777360658488),(1045,2398324453952576495638),(1046,3449175),(1048,3247018808625449877526),(1049,3383639),(1052,113643491624268673533354039),(1054,2892119),(1058,9150301218122102784120),(1059,3383631),(1065,3247018808625449869326),(1069,1035913683047817277),(1073,1040428282691068039),(1076,1035914786183626779),(1078,3481969),(1091,13872496542762679066649),(1099,80273879416966),(1100,1116976274834137143),(1106,9150593954294085918775),(1107,129206509420686),(1108,15772278938),(1109,72846488503903778604712080),(1111,13872496541113814548536),(1112,1139543212648317098),(1114,932356185352691847),(1116,139104597450987),(1119,12885844032),(1126,16980476085),(1147,936862535503962271),(1150,87421241942158),(1166,129206576603334),(1167,3247018815222519644182),(1174,3579064714900986707990),(1181,7600743172038122463310),(1185,1950094376739209245),(1186,3579064711049407315990),(1188,3247018808627060531226),(1199,1288077325875011610),(1202,4169319983513908494353),(1206,4464580488581832212536),(1208,9335137998015349399721),(1212,16644915320),(1217,12655605911796836737080),(1218,15704768542),(1219,127243907144476693860114454),(1220,129206508961863),(1221,1585333595798167632),(1226,1654811),(1228,680011),(1230,4169432579004432842800),(1231,139104396075189),(1233,8486322025257252274310),(1237,1504253408134668358),(1248,896312544523829383),(1253,3579064711052628934670),(1259,1139543212648112304),(1262,1441187618846277661),(1265,13557293213),(1273,8855364983771751915550),(1274,1080950782457413659),(1275,16913268832),(1277,3209985700644520189966),(1289,15704965174),(1290,36574175471427282584936465),(1291,1139543212648366256),(1308,129206576603278),(1309,16912728094),(1310,1116976276444995642),(1312,1008923974476701785),(1313,1117015867252736089),(1314,86871888846983),(1320,127004197142558),(1322,8855364996965891448886),(1325,16174686353),(1329,96768768458791),(1330,16174686377),(1331,9298194954321929101383),(1335,129206509445262),(1341,12322861933837510909966),(1342,124806650757288),(1349,8486430102296889712670),(1355,1035951623716331725),(1356,1116976276981882938),(1357,16108044400),(1358,15705309280),(1363,16913465464),(1365,8855328947281171587153),(1366,963853889651286074),(1368,9664618512),(1372,10201489432),(1374,15704719384),(1376,1117010365533331514),(1379,1008923972396064826),(1380,8486466127797655748697),(1382,26599578120813522855338001),(1383,9298167937122211668057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x100a08fc36105ad 0x16c045416585f2 0x12440b2880c80b7 0x5960fd81ca8117) (w 0x139a0c7c42d08ed 0x1e9c004804d0492 0x65608487130216 0x65404c801d00dd)) (q (w 0x244bc84910426 0xab408a4195866a 0x10c38583630e0a 0x15b44168335060a) (w 0x15ac2cb804d09ce 0x27e04f810b0012 0xcd400480430221 0x6a608b8a128333))) (q (q (w 0x65404f81230332 0x27e08480130012 0x22e178808b1239 0x4c20cac9790ece) (w 0x82407f408b8116 0x139c04580031426 0x42c0048195009a 0x10c1788a388117)) (q (w 0x6a407fc04d09ce 0x15ac091812500b2 0x2404f808b0b2e 0x62a045c1090026) (w 0x1e2405582c906a6 0x1bcc3c683a502aa 0x63c07a804b1292 0x1cb43da87130596)))) (q (q (q (w 0x42408587990f4e 0x15bc40e83350116 0x4c091856b0bb6 0xd8c25387a2813f) (w 0x1f540c7413187b6 0x2a20cac71f0e0a 0x1c3c329807d02aa 0x87c2a9407d8e16)) (q (w 0xa9c39087290a56 0x9342d6818f0cf6 0x4c40ca85b900fa 0x165c2ed80db013e) (w 0x1f7441685ef10da 0x48c2b6856f0ad6 0xcd402684e70086 0x2408480130216))) (q (q (w 0x4a203ec4790116 0x1c403780771312 0x1c63fe838d0632 0x1c41e480591311) (w 0x15b441687fd071a 0x139c064895f00e3 0x1de3898767009a 0x1c6c05f8043031d)) (q (w 0x48a045c0090e02 0xd24046407180e2 0x2a5c065409f9316 0x18bc01182e68153) (w 0x49402c805b1472 0x27c2f285a106da 0x1c1c35880a90e0a 0x31c06480c10df6))))) (q (q (q (q (w 0x134273808b00e2 0x4c085807d00ee 0x16e08e80090212 0x824126867b09cd) (w 0x25e40018a13009a 0x93408b818e80e3 0x16c39787bd0e2a 0x24009810900e2)) (q (w 0x16e004804c8027 0x1c629780750fd1 0x139c396871f025e 0x1740a5803280eb) (w 0x172202ec40f071a 0x17b40c3870902c6 0x174c41288a90d86 0x16b4077801f0b2e))) (q (q (w 0xef402e81c50cea 0x16c27380c900ea 0x24009852d01da 0x42c392872d0d6a) (w 0x7e08481710df6 0x20b421f814b1479 0x71414381850fba 0x19ec23b85a70ada)) (q (w 0x139c03a80c912be 0x1bec0b8801f00b6 0x4c296872d0e4a 0x4c291810b0212) (w 0x7e10982d48027 0x15a02ec9950245 0x5cc20781750d1a 0x3b40798677014a)))) (q (q (q (w 0xd8c08840578e2e 0x3fc091856d105a 0x148c3a280570212 0x42c39d87430e2e) (w 0x1ccc39b80090092 0x151c08640578026 0x1d6026873309ce 0x1de1ed81971289)) (q (w 0x1d403b805b09cd 0x1ccc02b873f013a 0x1d0c38b86b90012 0x4c39b810b0e76) (w 0xe3402586fc80af 0x9ac3fe84e7031a 0x22a445380ed058e 0x2402b80490632))) (q (q (w 0x57408a404b8026 0x1c5c1328061133e 0x12c00480130216 0x18cc1f08acc80af) (w 0x19dc0a5814f0cae 0xf84418405b81e6 0x18cc0aa86570172 0x139c2a3805b12ca)) (q (w 0x243998717009a 0x1cfc025810b0e86 0x208a02bc01300ae 0x12419a8a390046) (w 0x4c004804b00ae 0x10aa004c013062a 0xd0c16385d100d6 0x4400440138682)))))) (q (q (q (q (q (w 0x12606e871a8047 0x1f6a025c0630189 0x1834455405788f6 0x564318405b8922) (w 0x93c4fd805f00d7 0x1c6c0ab8655015e 0x141427385270e5a 0x4404183bf0d66)) (q (w 0x139a03ec21900eb 0x2ac2045c0c90a0a 0x3dc00d8ab902a6 0xefc28284e7025e) (w 0x22c293872d023a 0x20c0c4807500fa 0x20c1df86b30022 0x66c11b80ca8037))) (q (q (w 0x1d608e823b0432 0xc6404f87f100b9 0x1d412d819b00bb 0x22c28284e70036) (w 0x20c1df86b30022 0x6bc0a486728037 0x1f649d876680eb 0x22e04c805f0c49)) (q (w 0x43a002c5290009 0x27044d14099877e 0x52433540b9868e 0xaa43b440bf8d0e) (w 0x104402e830b14ce 0x139c008822d154e 0xf741c681ac8183 0x1e9c05f8767081e)))) (q (q (q (w 0x73c29d40bf9152 0x31e2078291018b 0x30405f805d02f6 0x139c07680110036) (w 0x27d406387b6817f 0x13427380c9017e 0x149c00280ed023a 0x19f205fc0f30a46)) (q (w 0x30607689f7018e 0x2fc26c80c70ce5 0xefc07680f30182 0x1740a640bf8a4e) (w 0x440838aa706c6 0x26ac1d5815a8183 0xd4c16582c9094e 0x2ae3cc87670156))) (q (q (w 0x34c14880c50ff9 0x2ac062c0070632 0x11e400d811d0f4e 0x118c0af40ab89ce) (w 0xd641ae875f074e 0x262c09881d9123e 0x4405583db00ba 0x2ae00d84e70182)) (q (w 0x1ed406a83630ec5 0x20742ed80ab0f46 0x15bc2b587dd105a 0x139c064895f0ada) (w 0x2ae008801b009a 0x18ec41881531481 0x1d6a063c0f50596 0x15bc40e80c7018a))))) (q (q (q (q (w 0x13427380c912be 0x1e043c2878913ee 0x4400d811d0156 0x31608e80c48157) (w 0x3143808a5500ed 0x13438984d909ce 0x2ac38586b10e0a 0x149c0088523017e)) (q (w 0x1de002801b077e 0x4c17381b10819 0xc6404f85db0f9a 0x1dc0374013800e) (w 0x2ae14887da80ef 0x2fe1df803d0399 0x4741df80c900e9 0x52400b803280eb))) (q (q (w 0x17b40b086d9159e 0x6c0b9803b154e 0x7e400285230022 0x139c079807501da) (w 0x5e03b8527009a 0x22a400b817309b1 0x7e400283bf01da 0x10a00bc52700ee)) (q (w 0xefc06484d9018a 0x1ea01dc04d09ce 0x25400e8173148a 0x285c14682131012) (w 0x30424887db0156 0x6c12c81f9023a 0x10e02684e70022 0x20b402180f10181)))) (q (q (q (w 0x5c01d81230ada 0x149c00d804d09ce 0x5e0378077000a 0x7445c80cf00b5) (w 0x1bc248821303f2 0x149c4fb801d81e2 0x5e00b8077000a 0xc7403ac31901a5)) (q (w 0x13403bc1ef04fe 0x6c08e80c909ce 0x1ee00b83bf0df6 0x44203bc11d00ed) (w 0x1c7c03d807700ba 0x6c00b80110e5a 0x5dc1c3870280bb 0x2c40f80b102a6))) (q (q (w 0xf3414086b70072 0x18341e5839d072a 0x8ec00a81210392 0x195401781ef04fe) (w 0x1ca402e871b0382 0x6c39280110e5a 0x32427380b30e3e 0x8cc1df80170df6)) (q (w 0x21b42b9400b802e 0x49c01a856f0616 0xefc0f781cd002a 0x118c02e871b0e3e) (w 0x44396801b0e4a 0xb2c496402f802e 0xbc02684e7025e 0x17438d80490016))))))) (q (q (q (q (q (q (w 0x6c39287290e3e 0x103a005c0170022 0x23c0b481bb0146 0x2c290819b0006) (w 0x1ba005c06f077e 0x54c02d402f80ba 0x7bc11d825103f2 0x195411980358022)) (q (w 0xefc37d801b016e 0xe600b802f0016 0xc2c0d283491395 0x203c54c81f9002a) (w 0x8ec01a8251017e 0x1c6c008871f03de 0x17653180a0806b 0x139c093804b00b2))) (q (q (w 0x10c2e9804d06da 0x1c7c1df86fb03f2 0xbc01a80390e36 0x1bc00d80170016) (w 0x13040518190805f 0x89c17581db02d2 0x6f403783bf03f2 0x2c29081810006)) (q (w 0x6c017819b009a 0x49c30d8242806b 0x8142e9836d0b22 0xd438d80e906c6) (w 0x44396871f0e4a 0x32400182090016 0xbc0cd804d09ce 0xefc00b86fb0036)))) (q (q (q (w 0xefc37d829b0007 0x8ec13a80ca8017 0x12840d387fc802f 0x5c02680a9152e) (w 0x5e08e80030036 0x261c2b6877f00d5 0xc0ab8ab9049e 0x4439683bf0df6)) (q (w 0x55c001400b8016 0xd60be811a805f 0x1cb432a8ac1049e 0x139c165802f09ce) (w 0x1bec00d8725009a 0x1c6c0058011077e 0x443968463002e 0x2e00d87250e52))) (q (q (w 0x544001403980a6 0x92402f80cc8087 0x6c079867910d2 0x10e021811d0006) (w 0x1d9c013807d115d 0x1b5a013c7630ebe 0x198c31f80d11332 0x20c2025c7a30f4e)) (q (w 0x12c16582490116 0x1f74013882d02b2 0x10c01781230ada 0x4400d803909ce) (w 0xc00585270076 0x564317402f802e 0x139c07982cb12ca 0xab4380804d0ce6))))) (q (q (q (q (w 0x5c017870b0e1e 0x149c001801b077e 0xdbc046400b8016 0x62400a86e8802f) (w 0x32c05f82b90692 0x9d407580b50852 0xc00d811d0476 0xa017c0110016)) (q (w 0x17200bc00b002e 0x174c02c806303f2 0xb2c1e3885300de 0x1c9438d86551582) (w 0xe627380110036 0x7e2488073003d 0xe402180190245 0x17b401984d909ce))) (q (q (w 0x134273801f154e 0x6c1df803b02ae 0xbc008800b0006 0x954001c099002e) (w 0xb2c082818a8017 0xf641ea83530712 0x66036806e802f 0x139c54583db012d)) (q (w 0x8fc04883068037 0x261200fc3a901ce 0xefc056402f8006 0x2ab427d8a988073) (w 0x131c28283008077 0x1f7450a85130c7a 0x176c2ee824f1066 0xec402801104b6)))) (q (q (q (w 0xee39486550c62 0x73419780790325 0x29bc1c5404383de 0x1bc18c807911ee) (w 0x14e47b806e8097 0x50409e85270075 0x1d2005c2190016 0x1e09e8149000e)) (q (w 0x6d4026801309cd 0x1a9452886a90d42 0x1c92009c003077e 0x1954318872d0346) (w 0x118c2f1848e8077 0x10942ef886d0cd6 0xb1c09688a680b3 0x17618c81470822))) (q (q (w 0x20cc02e80590cc5 0x199a02cc4250bb6 0x176c419805900ba 0x290c2738083084a) (w 0x1c0058013009a 0xd24189804a80b3 0x504041804d00b2 0x24c00580070026)) (q (w 0x13400d40078016 0x1a644f986a90d42 0x1c001868b0d26 0xb2c04b40138016) (w 0x2f400f88868037 0xac33187a7049e 0x1f7401380db0036 0x15942c888330f9a)))))) (q (q (q (q (q (w 0x10942f285db0bba 0x13400fc4e71486 0x4f41df803b004f 0x1c009814101fa) (w 0x9c394402b8016 0x4f40a080fd0056 0x2c00383bf0026 0x1e00580830126)) (q (w 0xca009c0031476 0x9e0838aa70fe6 0x14cc01383610255 0x1c009813d0282) (w 0x24a003c00b0106 0x1ff2003c0070016 0x290c05e817f071a 0x1e2432f804d09ce))) (q (q (w 0xd2009c7850fa6 0x1342738a430596 0x4f432f80130c6e 0x1a7445287890282) (w 0x1e143e987810006 0x2c00380930106 0xea009c02f000f 0x50409e8007000a)) (q (w 0x160038a9b0026 0x44002800b0105 0x72002c007153a 0x1400186930a4e) (w 0x2e12a8a50800f 0x1e00180071475 0x285c04a83df051d 0x7e414681a513ae)))) (q (q (q (w 0x22e2009c0570fb6 0x60400981ef019e 0x1c0a08005003b 0x17441e809e804f) (w 0x26a015caa70066 0x41c019812b017a 0x139c521802b029a 0x50409e823b009a)) (q (w 0x9e0088027000e 0x25c4009899f14f9 0x9c0a080138302 0x20c11d8007000a) (w 0x9e0178007804e 0x8402680bd09cd 0x5b44bc8401157a 0x1c002803d0336))) (q (q (w 0x14840138137027a 0x50400e4007800e 0x27dc54e80030d3a 0x1a740098a9c803b) (w 0x1fec26f40138006 0x229428284e701c6 0x1e2c27c80830f12 0x50432f801d0026)) (q (w 0x14003869d027a 0x2a2002c003077e 0x2a2c01a4007809a 0x1c02684e707c2) (w 0x55c326824f04aa 0x1aa435286a108c6 0x1e1df810f0006 0x182009c46303b9))))) (q (q (q (q (w 0x6044cf85950a4e 0x760a280030d26 0x1ba010c1d300dd 0x11c0374027916a) (w 0xbe431806e8057 0x1ba007c00f00dd 0x384037403b8f7e 0x11e174806e807b)) (q (w 0x1ba01cc03900dd 0x2e4037404b82ca 0x6ec080840e80af 0xc01c869080b3) (w 0x160028039877e 0x2c002801d000d 0x440018a3b0006 0xefc0878005028a))) (q (q (w 0x206404f40038072 0x13404288390c2e 0xc34a869d0472 0x1a9412a86a108c6) (w 0x1600180090d52 0x145430b8819094d 0x13434d400788c6 0x1434c800707b6)) (q (w 0x1aa434e86a504aa 0xc00480370d42 0x2412a40058472 0x1a3c0e540078006) (w 0x11c042401d814a 0x206434e804b009a 0x7433783050b3e 0x1a5411c8005000e)))) (q (q (q (w 0x28ec00180090d52 0x1092002c0030012 0x4cc09a8aab0fae 0xa9c0f085670062) (w 0x159a01cc5970bb6 0x10a023c18303c2 0x22fa021c0050472 0x4ec558405d8006)) (q (w 0x118c0e0811f1572 0x1c7c39287290e36 0x14293805d049a 0x29ea02fc25b0086) (w 0x165c3188847002a 0x1cb438d83050096 0x734407830b0e3e 0x10c02e823903de))) (q (q (w 0x150200ac52700be 0x30c06c8279052e 0xc40d8856705ce 0x15c2a2840d0232) (w 0xc6451c88a713c6 0xc63088003009a 0x10e00280150472 0x85c00d804d0e69)) (q (w 0x1cec39b809d0e66 0x15e00187170d72 0x47c32a813b0c61 0x1c9402484630342) (w 0x160c02382a68093 0x186413685a10b22 0x2141ed883912da 0x11e1268239009a)))))))) (q (q (q (q (q (q (w 0x77a02ec1bb081d 0x118c08f804700b2 0x250c33f4059849a 0x7c17d81330bca) (w 0x1411c8015009a 0x164021875f06a6 0x5402b824d0092 0x18ea024c0050086)) (q (w 0xd202cc0fd05ae 0x4ec3b5865f1486 0x1343b582cb00b2 0x1243c0875b0fa6) (w 0x540218057049a 0x172c3414035800a 0x174c41985a10072 0x6c07e813b0026))) (q (q (w 0x11c10b804d010a 0x1e8c3b185b505de 0x1ca43c286cd001a 0x5402b824d006a) (w 0x1411c80190086 0x211402e85c6801b 0x105c423815a8027 0x191c2e580670b2e)) (q (w 0xf64099813b0d0e 0x7c165801b07aa 0x1d0c23c804d010a 0xd4c3cc86d50006) (w 0x1e9c3da87890ece 0x8e400280150086 0x21200fc00d0e5a 0x2064212804d002e)))) (q (q (q (w 0x16742cf884710da 0x1a1c0f589dd0b2e 0x226409d81330c8e 0x8e400a8479003e) (w 0xc3a1872d000a 0x10c3b383530f4e 0x3600687b50f12 0x11b40d2401781e2)) (q (w 0xf6c04b834906aa 0x1cec39b87330a8e 0x7e00187170d72 0xd61ed80811315) (w 0xc2c40781a70819 0x13404282cb066e 0xfc230835a8073 0xd241a6880d0d9e))) (q (q (w 0x1d6c31d82cb0072 0x206401a877d0f02 0x165c2cf88470f9a 0x7c12683050096) (w 0x2142488479002e 0x8e400a800d009a 0xec4cf800e802f 0x6400b801305de)) (q (w 0x60400a80050472 0xc17b400d801a 0x9c043812a8027 0xc6451c811f0a8a) (w 0x14cc083804d08c6 0x934308823b13ee 0x56002800d0026 0x4aa00bc00d0025))))) (q (q (q (q (w 0xcac08f80330276 0x14cc0a6810708c6 0x5400b824d13ee 0x34553800d000a) (w 0x7e07d88a8802b 0x16b42cf82170d59 0x7c02981e70692 0x2b1c038401f8632)) (q (w 0x8ec00f4027810a 0x7e00b800d000a 0x9a01ac23b0099 0x1cbc01a824d0472) (w 0x12f2013c00d002e 0x224230813503a2 0x1940c180250fee 0x4ac1a48a5b00d2))) (q (q (w 0x8b40b58a670036 0x8ec00c8035010a 0x148c36c8107029a 0x1411c801f004e) (w 0x5c1268015001a 0x2a9a002c00d13ee 0x3e2002c005001a 0x19bc0a78629037e)) (q (w 0x1a94231804f04fa 0x3400e8114801b 0x95402680a90d32 0x1a8434980051476) (w 0xc00480370d2a 0xf840be400d8472 0x4fc15586570236 0x13401680850a8e)))) (q (q (q (w 0x1cec39f88bf08c6 0x3400282390006 0x14540268ac0802b 0x166c1a487dd04de) (w 0x118c0f582a7133a 0x5e39287290c62 0x1ff402781b10f25 0x267200cca9714de)) (q (w 0x189c0f58a390692 0x64401827d08c6 0x10200cc5270006 0x198c56488a71306) (w 0x149c02680850032 0x4fc3088143002e 0x1400681390472 0x29a00bc015049a))) (q (q (w 0x1ca438d863108c6 0xf8414a40198e4a 0x192c31384dd0916 0x9dc13e853b0a7a) (w 0xf844c1401b809e 0x93400d866703ba 0xed200dc24d0032 0x209c0f5835709ba)) (q (w 0x1d7c42d8ac90c7e 0x134042801b0f46 0x4fc0a180190a4e 0x4e400a824d002e) (w 0x56002800d0472 0x5400bc1390229 0x5600680050006 0x20cc0bc84470235)))))) (q (q (q (q (q (w 0x16b44b68597104a 0xcc04281c507c2 0xc09f804d0272 0x4c126823b0472) (w 0x340028015020e 0xf1c072807e801b 0x1d9c08982cb06ae 0x61c0c2803100a2)) (q (w 0x20ac41985690abe 0x1674106820b04e6 0x1b9c0f585970b32 0x191c13e85cb017a) (w 0x50c15586870cd6 0x13409c8085027e 0x8e43da825b154e 0x1aa43a1872d000a))) (q (q (w 0x1e6436a80030012 0x2a9a009c00d0f4e 0x343548013002e 0x440018009000a) (w 0x22a401e8102800b 0x149c00180bb0d26 0x40c2bd400d800a 0x1a4015802f112e)) (q (w 0xa9c0f081eb1562 0x9fc28f86750002 0x5c4394871b0d26 0x1c8438f872d0e2e) (w 0x149c00180bb08f2 0x611c8005001a 0x1400180bb04a9 0x4e2828004801b)))) (q (q (q (w 0x2b0405780bd0051 0x5c411d813f1572 0x4001872d0e2e 0x3411c8013010a) (w 0x67c00240018a4e 0x6293823b0002 0x600080830009 0x600084f90009)) (q (w 0x60008239021d 0x1c0008045059d 0x40ce8690800b 0x14006c0030012) (w 0x4c0ce82ce8027 0x1aca002c0050002 0x4400240138002 0x560118690800b))) (q (q (w 0x13f400a40178006 0x40018007002b 0x40018015001a 0x6740008016800f) (w 0x5600082ce801b 0x1540094017800e 0x52006c00d0033 0x360068019033a)) (q (w 0x3400180090015 0x54283800c8013 0x59a004c0110012 0x71c01580d711fa) (w 0x1a42b3801302de 0x66c0048a5b000e 0x2994466800e8017 0x1244458805b0042))))) (q (q (w 0x8ec004800505a2 0x160cd800b03de 0x16002800101bd 0x37c0cd81150475) (w 0x2400080030272 0x6740088005000e 0x2e 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h23 h59 h61 h80 h93 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2395708 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1226,Z2267,Z3830⟩,⟨(R u80 Z387 80),Z1510,Z2745,Z3956⟩,⟨(R u109 Z657 109),(R u98 Z1838 98),(R u127 (R u123 Z3056 123) 127),Z4038⟩,⟨(R u82 (R Z916 u66 66) 82),Z2058,Z3506,Z4135⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3875⟩,⟨(R u65 Z447 65),(R (R Z1628 u31 31) u64 64),Z2802,Z3975⟩,⟨(R (R Z746 u16 16) u47 47),(R Z1901 u97 97),(R u63 (R u61 Z3126 61) 63),(R Z4057 u93 93)⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),Z3619,Z4153⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z525,(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z3996⟩,⟨(R u80 Z811 80),(R (R Z2005 u111 111) u119 119),(R (R Z3229 u110 110) u128 128),Z4076⟩,⟨(R u18 Z1087 18),Z2170,Z3688,(R u18 Z1087 18)⟩⟩,⟨⟨Z315,Z1437,Z2647,Z3933⟩,⟨Z562,(R Z1796 u97 97),Z2968,(R Z4019 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3399,Z4109⟩,⟨Z1182,Z2233,Z3762,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2273,Z3848⟩,⟨Z402,Z1516,(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨Z677,Z1850,(R u127 (R u123 Z3063 123) 127),Z4043⟩,⟨(R Z938 u23 23),Z2062,Z3561,Z4139⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3897⟩,⟨Z471,(R u80 Z1644 80),(R (R Z2880 u55 55) u64 64),Z3979⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1917 34),(R u63 (R u61 Z3139 61) 63),(R Z4061 u93 93)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3635,Z4157⟩⟩,⟨⟨(R u65 Z233 65),Z1399,(R (R Z2615 u55 55) u59 59),Z3917⟩,⟨Z531,Z1751,(R u61 Z2919 61),Z4007⟩,⟨(R u80 Z815 80),Z2011,Z3321,Z4081⟩,⟨(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),Z3706,(R u82 Z1109 82)⟩⟩,⟨⟨Z334,Z1444,Z2690,Z3937⟩,⟨(R Z590 u16 16),(R u34 Z1803 34),Z2997,(R Z4025 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2042,Z3452,Z4113⟩,⟨Z1200,Z2245,Z3773,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1251,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3860⟩,⟨(R u1 Z415 1),Z1542,Z2781,Z3964⟩,⟨Z690,(R u109 Z1880 109),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨Z950,Z2080,Z3579,Z4144⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),(R Z2537 u97 97),(R Z3902 u93 93)⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),Z2897,Z3983⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1943 98),(R u61 Z3184 61),Z4065⟩,⟨Z1021,(R u34 Z2135 34),Z3642,Z4161⟩⟩,⟨⟨Z249,Z1407,Z2623,(R Z3922 u23 23)⟩,⟨Z544,Z1770,(R u123 Z2941 123),Z4011⟩,⟨(R u80 Z819 80),Z2017,Z3327,Z4095⟩,⟨(R u82 Z1121 82),(R Z2218 u111 111),Z3722,(R u82 Z1121 82)⟩⟩,⟨⟨Z342,(R u61 Z1457 61),Z2695,(R Z3943 u23 23)⟩,⟨Z620,(R u34 Z1813 34),Z3010,(R Z4029 u23 23)⟩,⟨(R u82 Z902 82),Z2046,Z3465,Z4118⟩,⟨Z1213,Z2254,Z3789,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1286 u93 93),Z2345,Z3864⟩,⟨(R u1 Z426 1),(R Z1551 u93 93),Z2788,Z3969⟩,⟨(R u80 Z709 80),(R u109 Z1892 109),Z3111,(R Z4051 u93 93)⟩,⟨Z967,(R u109 Z2097 109),Z3615,Z4149⟩⟩,⟨⟨Z176,Z1341,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z519,(R u34 Z1723 34),(R (R Z2906 u119 119) u128 128),Z3987⟩,⟨(R u80 Z807 80),(R (R Z1982 u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4072⟩,⟨Z1065,(R u98 Z2152 98),Z3680,Z4165⟩⟩,⟨⟨Z300,Z1425,(R u123 Z2634 123),Z3926⟩,⟨Z555,Z1789,(R u123 Z2954 123),Z4015⟩,⟨(R u80 Z823 80),Z2025,Z3337,Z4103⟩,⟨(R Z1178 u119 119),Z2228,Z3756,(R Z1178 u119 119)⟩⟩,⟨⟨Z346,Z1501,Z2700,Z3949⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),(R u127 (R u123 Z3049 123) 127),(R Z4033 u23 23)⟩,⟨(R u82 Z909 82),Z2053,Z3495,Z4122⟩,⟨Z1217,Z2261,Z3823,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1227,Z2269,Z3831⟩,⟨(R u80 Z388 80),Z1512,(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨(R u109 Z659 109),(R u98 Z1839 98),(R u127 (R u123 Z3057 123) 127),Z4039⟩,⟨Z917,Z2059,Z3553,Z4136⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1303 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3881⟩,⟨(R u65 Z449 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2805,Z3976⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1910 34),(R u63 (R u61 Z3128 61) 63),(R Z4058 u93 93)⟩,⟨(R u82 Z997 82),Z2117,Z3620,Z4154⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨Z528,(R u98 Z1740 98),Z2912,Z4000⟩,⟨(R u80 Z812 80),(R (R Z2008 u111 111) u119 119),Z3317,Z4077⟩,⟨(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),Z3697,(R u18 Z1089 18)⟩⟩,⟨⟨Z318,Z1438,Z2652,Z3934⟩,⟨Z565,Z1799,Z2977,(R Z4020 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,Z3437,Z4110⟩,⟨Z1196,Z2235,Z3763,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1236,(R u109 Z2320 109),Z3849⟩,⟨Z406,Z1538,Z2753,Z3961⟩,⟨Z678,Z1852,(R u123 Z3068 123),Z4044⟩,⟨(R Z940 u23 23),Z2063,Z3572,Z4140⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2488,Z3899⟩,⟨Z472,(R u80 Z1646 80),(R (R Z2881 u55 55) u64 64),Z3980⟩,⟨(R u80 Z751 80),(R u34 Z1922 34),(R u61 (R Z3149 u45 45) 61),(R Z4062 u93 93)⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3637,Z4158⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z532,Z1763,(R u61 Z2929 61),Z4008⟩,⟨(R u80 Z816 80),Z2014,Z3323,Z4085⟩,⟨(R u82 Z1113 82),(R u123 Z2199 123),Z3716,(R u82 Z1113 82)⟩⟩,⟨⟨Z336,Z1453,Z2691,Z3938⟩,⟨Z615,(R u34 Z1810 34),Z2998,(R Z4026 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2043,Z3460,Z4115⟩,⟨Z1202,Z2250,Z3774,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1259,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3861⟩,⟨(R u1 Z421 1),Z1545,Z2782,(R Z3965 u93 93)⟩,⟨(R Z692 u16 16),Z1881,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z960,(R Z2089 u45 45),Z3596,Z4146⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R Z2538 u97 97),Z3903⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2898,Z3984⟩,⟨(R u80 Z804 80),(R u98 Z1950 98),(R u61 Z3187 61),Z4067⟩,⟨Z1023,(R u34 Z2137 34),Z3661,Z4162⟩⟩,⟨⟨Z261,Z1412,Z2624,Z3923⟩,⟨Z546,Z1777,Z2946,Z4012⟩,⟨(R u80 Z820 80),Z2019,Z3328,Z4097⟩,⟨Z1158,Z2223,Z3724,Z1158⟩⟩,⟨⟨Z343,(R u61 Z1466 61),Z2696,Z3944⟩,⟨Z621,(R u34 Z1815 34),Z3013,(R Z4030 u23 23)⟩,⟨(R u82 Z903 82),Z2047,Z3467,Z4119⟩,⟨Z1214,Z2255,Z3791,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1288,(R Z2354 u45 45),Z3866⟩,⟨(R u65 Z437 65),Z1606,Z2793,Z3970⟩,⟨(R Z722 u110 110),(R u109 Z1893 109),Z3112,(R Z4053 u93 93)⟩,⟨Z969,(R u109 Z2102 109),Z3616,Z4150⟩⟩,⟨⟨Z187,Z1344,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z521,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z3988⟩,⟨(R u80 Z808 80),(R (R Z1983 u47 47) u55 55),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4073⟩,⟨(R Z1070 u93 93),(R u98 Z2157 98),Z3683,Z4166⟩⟩,⟨⟨Z302,Z1426,(R u123 Z2635 123),Z3928⟩,⟨Z556,Z1790,(R Z2963 u125 125),Z4016⟩,⟨(R u80 Z825 80),Z2026,Z3339,Z4105⟩,⟨(R (R Z1179 u95 95) u119 119),Z2229,Z3758,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z348,Z1502,(R u61 Z2705 61),Z3950⟩,⟨(R u109 Z648 109),(R u98 Z1829 98),(R u127 (R u123 Z3050 123) 127),(R Z4034 u93 93)⟩,⟨(R u82 Z910 82),Z2054,Z3496,Z4123⟩,⟨Z1218,Z2262,Z3826,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1228,Z2270,Z3832⟩,⟨(R u80 Z396 80),Z1514,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R Z665 u93 93),(R u98 Z1840 98),(R u127 (R u123 Z3061 123) 127),Z4041⟩,⟨Z926,Z2060,Z3559,Z4137⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1305 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3895⟩,⟨(R u65 Z450 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2859,Z3977⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1911 34),(R u63 (R u61 Z3135 61) 63),(R Z4059 u93 93)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3632,Z4155⟩⟩,⟨⟨(R u65 Z231 65),(R Z1388 u95 95),Z2594,Z3915⟩,⟨Z529,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),Z4005⟩,⟨(R u80 Z813 80),(R (R Z2009 u111 111) u119 119),Z3318,Z4078⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3703,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1440,Z2680,Z3935⟩,⟨Z580,(R u34 Z1800 34),Z2990,(R Z4022 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2040,Z3439,Z4111⟩,⟨Z1197,Z2240,Z3764,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3854⟩,⟨(R u1 Z411 1),Z1539,Z2767,Z3962⟩,⟨Z679,Z1856,Z3071,Z4045⟩,⟨Z948,Z2064,Z3575,Z4142⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z2513,(R Z3900 u23 23)⟩,⟨(R Z507 u66 66),(R u80 Z1649 80),(R (R Z2883 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R u80 Z752 80),(R u98 Z1932 98),Z3177,(R Z4063 u93 93)⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3639,Z4159⟩⟩,⟨⟨(R u65 Z238 65),Z1401,(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨Z542,Z1764,(R u61 Z2931 61),Z4009⟩,⟨(R u80 Z817 80),Z2015,Z3324,Z4091⟩,⟨(R u82 Z1115 82),(R u123 Z2210 123),Z3719,(R u82 Z1115 82)⟩⟩,⟨⟨Z340,(R u61 Z1454 61),Z2692,Z3939⟩,⟨Z618,(R u34 Z1811 34),Z3003,(R Z4027 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,Z3463,Z4116⟩,⟨Z1210,Z2252,Z3784,Z1210⟩⟩⟩,⟨⟨⟨Z88,Z1260,Z2342,Z3862⟩,⟨(R u1 Z423 1),Z1546,Z2783,Z3966⟩,⟨(R u80 Z698 80),(R u109 Z1886 109),(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨Z961,(R u109 Z2091 109),Z3613,Z4147⟩⟩,⟨⟨Z172,(R u82 Z1334 82),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),Z2901,(R Z3985 u93 93)⟩,⟨(R u80 Z805 80),Z1958,Z3221,Z4068⟩,⟨Z1052,(R u98 Z2145 98),Z3668,Z4163⟩⟩,⟨⟨(R Z296 u66 66),Z1413,(R u123 Z2628 123),(R Z3924 u93 93)⟩,⟨Z547,Z1779,Z2948,Z4013⟩,⟨(R u80 Z821 80),Z2020,Z3333,Z4099⟩,⟨(R Z1176 u95 95),Z2224,Z3726,(R Z1176 u95 95)⟩⟩,⟨⟨Z344,(R Z1468 u31 31),Z2697,(R Z3945 u93 93)⟩,⟨Z630,(R u98 Z1826 98),Z3015,(R Z4031 u23 23)⟩,⟨(R u82 Z906 82),Z2051,Z3488,Z4120⟩,⟨Z1215,Z2257,Z3792,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),Z2435,Z3868⟩,⟨(R u65 Z441 65),Z1617,Z2794,Z3972⟩,⟨Z724,Z1894,(R Z3123 u128 128),(R Z4054 u93 93)⟩,⟨(R u18 Z971 18),(R u109 Z2103 109),Z3617,Z4151⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z522,(R u98 Z1735 98),(R Z2908 u119 119),Z3994⟩,⟨(R u80 Z809 80),(R (R Z1984 u47 47) u55 55),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4074⟩,⟨(R Z1071 u93 93),(R u98 Z2163 98),Z3684,Z4167⟩⟩,⟨⟨Z305,Z1432,(R u123 Z2640 123),Z3929⟩,⟨Z557,Z1791,Z2965,(R Z4017 u23 23)⟩,⟨(R u80 Z827 80),Z2028,Z3341,Z4107⟩,⟨(R (R Z1180 u95 95) u119 119),Z2230,Z3760,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z377 u16 16),Z1503,Z2732,Z3952⟩,⟨(R u109 Z651 109),(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),Z4035⟩,⟨(R u82 Z912 82),Z2055,Z3500,Z4133⟩,⟨Z1223,Z2265,Z3828,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1234,Z2271,Z3847⟩,⟨(R u80 Z399 80),Z1515,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z671,(R u98 Z1841 98),(R u127 (R u123 Z3062 123) 127),Z4042⟩,⟨Z937,Z2061,Z3560,Z4138⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u80 Z2479 80),Z3896⟩,⟨(R u65 Z452 65),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2878,Z3978⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1916 34),(R u63 (R u61 Z3137 61) 63),(R Z4060 u93 93)⟩,⟨(R u82 Z999 82),(R u34 Z2122 34),Z3633,Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1394,Z2604,Z3916⟩,⟨Z530,Z1746,(R u61 Z2918 61),Z4006⟩,⟨(R u80 Z814 80),(R (R Z2010 u111 111) u119 119),Z3319,Z4079⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3704,(R u82 Z1107 82)⟩⟩,⟨⟨Z332,Z1442,Z2681,Z3936⟩,⟨(R Z588 u16 16),(R u34 Z1802 34),Z2992,(R Z4023 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2041,Z3445,Z4112⟩,⟨Z1199,Z2242,Z3765,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3858⟩,⟨(R u1 Z414 1),Z1541,Z2778,(R Z3963 u23 23)⟩,⟨Z681,(R Z1877 u45 45),(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨Z949,Z2068,Z3578,Z4143⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2525,Z3901⟩,⟨(R Z509 u66 66),(R (R Z1654 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),(R Z3982 u23 23)⟩,⟨(R u80 Z755 80),(R u98 Z1937 98),(R u61 Z3183 61),(R Z4064 u93 93)⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3641,Z4160⟩⟩,⟨⟨(R u65 Z239 65),Z1404,(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨Z543,Z1765,(R u123 Z2940 123),Z4010⟩,⟨(R u80 Z818 80),Z2016,Z3325,Z4093⟩,⟨(R u82 Z1120 82),(R u123 Z2212 123),Z3721,(R u82 Z1120 82)⟩⟩,⟨⟨Z341,(R u61 Z1456 61),Z2693,Z3940⟩,⟨Z619,(R u34 Z1812 34),Z3004,(R Z4028 u23 23)⟩,⟨(R u82 Z901 82),Z2045,Z3464,Z4117⟩,⟨Z1212,Z2253,Z3787,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1282 u93 93),Z2344,Z3863⟩,⟨(R u1 Z424 1),(R Z1547 u93 93),Z2787,Z3967⟩,⟨(R u80 Z700 80),(R u109 Z1887 109),(R u123 Z3101 123),(R Z4050 u93 93)⟩,⟨Z962,(R u109 Z2096 109),Z3614,Z4148⟩⟩,⟨⟨Z175,Z1337,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z2904,(R Z3986 u93 93)⟩,⟨(R u80 Z806 80),(R (R Z1979 u47 47) u55 55),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4070⟩,⟨Z1053,(R u98 Z2151 98),Z3670,Z4164⟩⟩,⟨⟨(R Z298 u66 66),Z1421,Z2630,Z3925⟩,⟨Z550,Z1781,(R u123 Z2952 123),Z4014⟩,⟨(R u80 Z822 80),Z2021,Z3335,Z4101⟩,⟨(R (R Z1177 u95 95) u119 119),Z2226,Z3745,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z345,Z1500,Z2699,Z3946⟩,⟨Z632,(R u98 Z1827 98),(R u127 (R u123 Z3045 123) 127),(R Z4032 u23 23)⟩,⟨(R u82 Z907 82),Z2052,Z3493,Z4121⟩,⟨Z1216,Z2258,Z3813,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z3872⟩,⟨(R u65 Z443 65),(R (R Z1627 u16 16) u31 31),Z2799,Z3974⟩,⟨Z735,(R u109 Z1898 109),(R u63 (R u61 Z3125 61) 63),(R Z4056 u93 93)⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),Z3618,Z4152⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z524,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨(R u80 Z810 80),Z1988,(R (R Z3228 u110 110) u125 125),Z4075⟩,⟨(R Z1074 u93 93),(R Z2166 u110 110),Z3686,(R Z1074 u93 93)⟩⟩,⟨⟨Z309,Z1433,(R Z2643 u119 119),Z3931⟩,⟨Z558,(R Z1795 u97 97),Z2966,(R (R Z4018 u23 23) u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2029,Z3395,Z4108⟩,⟨(R (R Z1181 u95 95) u119 119),Z2231,Z3761,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z379 u16 16),Z1504,Z2736,Z3955⟩,⟨(R u109 Z653 109),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),Z4036⟩,⟨(R u82 Z914 82),Z2056,Z3505,Z4134⟩,⟨Z1224,Z2266,Z3829,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
