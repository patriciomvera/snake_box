import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 103366442483872) (lf 3359083) (lf 17314234378)) (node (lf 50029859659795) (lf 1728595) (lf 117659958689846) (lf 50029859659795)) (node (lf 7046897705) (lf 121510733389981) (lf 7046897705) (lf 7046897705)) (node (lf 1482805) (lf 778303) (lf 1482805) (lf 1482805))) (node (node (lf 112161730035853) (lf 5973352521) (lf 3359103) (lf 112161730035853)) (node (lf 6936696433977169445004) (lf 7852433491) (lf 128657222615126) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 194621209362531) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 3359007) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 117108525703317) (lf 129207314784459) (lf 128652524994576) (lf 117108525703317)) (node (lf 18144022437905) (lf 12617996332616565440534) (lf 18144022437905) (lf 18144022437905)) (node (lf 3154468903) (lf 7047274569) (lf 3154468903) (lf 3154468903)) (node (lf 11584834534455804051482) (lf 3473723) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14429708439) (lf 1695823) (lf 126454307012636) (lf 14429708439)) (node (lf 1482925) (lf 12765570287955624935450) (lf 1482925) (lf 1482925)) (node (lf 11879686289) (lf 202317387923504) (lf 11879686289) (lf 11879686289)) (node (lf 12685107357) (lf 3359063) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1630359) (lf 1630279) (lf 3375473) (lf 1630359)) (node (lf 85232590957988797898440714) (lf 63228026183699) (lf 113262180548666) (lf 85232590957988797898440714)) (node (lf 15637749897) (lf 778271) (lf 15637749897) (lf 15637749897)) (node (lf 7852236853) (lf 3227907) (lf 7852236853) (lf 7852236853))) (node (node (lf 3154370571) (lf 14564335817) (lf 3473791) (lf 3154370571)) (node (lf 1302559) (lf 14832804051) (lf 128657491050586) (lf 1302559)) (node (lf 128655344107691) (lf 16242229475) (lf 128655344107691) (lf 128655344107691)) (node (lf 1515577) (lf 3309861) (lf 1515577) (lf 1515577))) (node (node (lf 47830836387863) (lf 5436448843) (lf 86871619387416) (lf 47830836387863)) (node (lf 2214830097) (lf 118761685926038) (lf 2214830097) (lf 2214830097)) (node (lf 96768768688294) (lf 1630362445917470762) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816351084699) (lf 3547567) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 101715094462613) (lf 13960339658) (lf 102265185058846) (lf 101715094462613)) (node (lf 56628540203047) (lf 120960977617050) (lf 56628540203047) (lf 56628540203047)) (node (lf 32439284441139) (lf 1666395090623021106) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341815) (lf 3391835) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 92919001391241) (lf 127007486189767) (lf 3424627) (lf 92919001391241)) (node (lf 120409073901723) (lf 133605092925651) (lf 1523770) (lf 120409073901723)) (node (lf 32438747488267) (lf 6376054815) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443154611) (lf 3449251) (lf 16443154611) (lf 16443154611))) (node (node (lf 5436088337) (lf 1663051) (lf 85771570872336) (lf 5436088337)) (node (lf 86441664369572614550798358) (lf 16443449557) (lf 1917034) (lf 86441664369572614550798358)) (node (lf 12684992683) (lf 1612345298024710182) (lf 12684992683) (lf 12684992683)) (node (lf 12416639129) (lf 3457327) (lf 12416639129) (lf 12416639129))) (node (node (lf 47832447049751) (lf 7315628109) (lf 117657945423896) (lf 47832447049751)) (node (lf 88521357598865) (lf 5973401685) (lf 88521357598865) (lf 88521357598865)) (node (lf 1450033) (lf 129758144512202) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 3342663) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7969822190145161576596) (lf 5436465229) (lf 126454441230366) (lf 7969822190145161576596)) (node (lf 12282306727) (lf 761947) (lf 12282306727) (lf 12282306727)) (node (lf 11289920815357093109778) (lf 133605831098546) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 4228309023) (lf 3408225) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 352267) (lf 15503909063) (lf 3187075) (lf 352267)) (node (lf 85837127663781805736280084) (lf 133055269994707) (lf 128656685744206) (lf 85837127663781805736280084)) (node (lf 10994520702001000833034) (lf 1585318752055590944) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 11437260579666835947542) (lf 3383707) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 3422773267) (lf 12175256455500821782538) (lf 102264245534736) (lf 3422773267)) (node (lf 10738720918) (lf 48934106587159) (lf 10738720918) (lf 10738720918)) (node (lf 15906250925) (lf 127558852821158) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 3522871) (lf 1531963) (lf 1531963))) (node (node (lf 12282175639) (lf 14832771277) (lf 86871887822876) (lf 12282175639)) (node (lf 10805813393) (lf 119311441666201) (lf 10805813393) (lf 10805813393)) (node (lf 11879702701) (lf 7315742765) (lf 11879702701) (lf 11879702701)) (node (lf 4094124061) (lf 3490127) (lf 4094124061) (lf 4094124061))) (node (node (lf 32437673631771) (lf 663625) (lf 117659421818926) (lf 32437673631771)) (node (lf 15503646887) (lf 761933) (lf 15503646887) (lf 15503646887)) (node (lf 133603213631667) (lf 208914994790492) (lf 133603213631667) (lf 133603213631667)) (node (lf 1548449) (lf 3514795) (lf 1548449) (lf 1548449))))) (node (node (node (node (lf 1237129) (lf 178126521466952) (lf 3391851) (lf 1237129)) (node (lf 32437673615371) (lf 50033618231379) (lf 119858981978166) (lf 32437673615371)) (node (lf 11879653543) (lf 778331) (lf 11879653543) (lf 11879653543)) (node (lf 3825639475) (lf 25636356158) (lf 3825639475) (lf 3825639475))) (node (node (lf 3154370577) (lf 14027399367) (lf 3383707) (lf 3154370577)) (node (lf 8117288054694580748428) (lf 7852466261) (lf 133055269191766) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 194621209395299) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135830) (lf 3490079) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 116560313417877) (lf 129207314800843) (lf 133050571571216) (lf 116560313417877)) (node (lf 2214846489) (lf 119311441748167) (lf 2214846489) (lf 2214846489)) (node (lf 11142112670088899674150) (lf 15638003880) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455803985946) (lf 3506491) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 118209782210711) (lf 5436465227) (lf 1277980) (lf 118209782210711)) (node (lf 12081004712) (lf 121510733439179) (lf 12081004712) (lf 12081004712)) (node (lf 11879653521) (lf 202317119488048) (lf 11879653521) (lf 11879653521)) (node (lf 103916399665309) (lf 3424599) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1630375) (lf 56630687948871) (lf 3457393) (lf 1630375)) (node (lf 102815008792731) (lf 12470404365078758055954) (lf 117660227125306) (lf 102815008792731)) (node (lf 1400875) (lf 6376087639) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 3260675) (lf 12416622771) (lf 12416622771))) (node (node (lf 5301854219) (lf 15638077641) (lf 3506559) (lf 5301854219)) (node (lf 2214846491) (lf 16443416787) (lf 1785946) (lf 2214846491)) (node (lf 4094009387) (lf 16242262243) (lf 4094009387) (lf 4094009387)) (node (lf 1405154423310975000) (lf 3309863) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 47832447000599) (lf 7315497035) (lf 100065759117336) (lf 47832447000599)) (node (lf 2214797329) (lf 118761685827734) (lf 2214797329) (lf 2214797329)) (node (lf 11812593834) (lf 1630362445917274154) (lf 11812593834) (lf 11812593834)) (node (lf 103366643826858) (lf 3178821) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 119307280507029) (lf 13960339654) (lf 113260301500446) (lf 119307280507029)) (node (lf 1324114368627277863) (lf 120960977551514) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 32439284424723) (lf 133605898215603) (lf 32439284424723) (lf 32439284424723)) (node (lf 4228341807) (lf 3490139) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 110511187435657) (lf 127008023109831) (lf 3309941) (lf 110511187435657)) (node (lf 102265185861787) (lf 133605361361107) (lf 117661569302606) (lf 102265185861787)) (node (lf 58827831894059) (lf 6241853473) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443187381) (lf 3482023) (lf 16443187381) (lf 16443187381))) (node (node (lf 792721505079361672) (lf 58829979623499) (lf 86871082516496) (lf 792721505079361672)) (node (lf 88521357615255) (lf 16443482325) (lf 1982578) (lf 88521357615255)) (node (lf 11611234445) (lf 128108608643271) (lf 11611234445) (lf 11611234445)) (node (lf 101717107875993) (lf 3522863) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10671562903) (lf 14027432139) (lf 119856968712216) (lf 10671562903)) (node (lf 10805829785) (lf 5973401673) (lf 10805829785) (lf 10805829785)) (node (lf 3288719405) (lf 129758144512170) (lf 3288719405) (lf 3288719405)) (node (lf 1548349) (lf 3162443) (lf 1548349) (lf 1548349))) (node (node (lf 7969822190145161576584) (lf 663631) (lf 128653464518686) (lf 7969822190145161576584)) (node (lf 12282355879) (lf 6241869853) (lf 12282355879) (lf 12282355879)) (node (lf 102816619602099) (lf 1675403390463148084) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228243487) (lf 3440993) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 614411) (lf 1646665) (lf 3375485) (lf 614411)) (node (lf 85837127663781805736280076) (lf 133055538430163) (lf 1687630) (lf 85837127663781805736280076)) (node (lf 10994736874783114616842) (lf 1585318751787155488) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11437260579666835849238) (lf 3244303) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 5570256915) (lf 12175328513094859710474) (lf 113259361976336) (lf 5570256915)) (node (lf 10671571094) (lf 12617996333166656897094) (lf 10671571094) (lf 10671571094)) (node (lf 12684992653) (lf 127558852591782) (lf 12684992653) (lf 12684992653)) (node (lf 33539064422427) (lf 3309881) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 14429659287) (lf 15906513101) (lf 113260167282716) (lf 14429659287)) (node (lf 10805780625) (lf 1794139) (lf 10805780625) (lf 10805780625)) (node (lf 11879702697) (lf 130307900154029) (lf 11879702697) (lf 11879702697)) (node (lf 4094074909) (lf 3277139) (lf 4094074909) (lf 4094074909))) (node (node (lf 50029859676187) (lf 663569) (lf 1425454) (lf 50029859676187)) (node (lf 3825541159) (lf 6241755165) (lf 3825541159) (lf 3825541159)) (node (lf 102266796671155) (lf 208914994790460) (lf 102266796671155) (lf 102266796671155)) (node (lf 1515697) (lf 3309923) (lf 1515697) (lf 1515697))))) (node (node (node (node (lf 1368201) (lf 1745101) (lf 3457387) (lf 1368201)) (node (lf 50031738740763) (lf 63228026216531) (lf 126456051843126) (lf 50031738740763)) (node (lf 15637749927) (lf 778327) (lf 15637749927) (lf 15637749927)) (node (lf 4094107701) (lf 3162371) (lf 4094107701) (lf 4094107701))) (node (node (lf 5301854225) (lf 14564270279) (lf 3408255) (lf 5301854225)) (node (lf 8117414157133615939732) (lf 7852433429) (lf 1753174) (lf 8117414157133615939732)) (node (lf 102266259734699) (lf 133606435250403) (lf 102266259734699) (lf 102266259734699)) (node (lf 101167352037526) (lf 3522847) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1237015) (lf 128656686547147) (lf 1179664) (lf 1237015)) (node (lf 2214846481) (lf 118211661586583) (lf 2214846481) (lf 2214846481)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375)) (node (lf 11584834533905444192282) (lf 3522875) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 14429905047) (lf 5436465223) (lf 95668115193886) (lf 14429905047)) (node (lf 1368103) (lf 120410684874907) (lf 1368103) (lf 1368103)) (node (lf 797232803100295312) (lf 1990771) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12685058205) (lf 3490135) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 108862792450184) (lf 1468229558850879559) (lf 3482023) (lf 108862792450184)) (node (lf 120407194837147) (lf 12470512453668838203410) (lf 119859250413626) (lf 120407194837147)) (node (lf 32438747504683) (lf 6376087631) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685058227) (lf 3293443) (lf 12685058227) (lf 12685058227))) (node (node (lf 5301985311) (lf 15638143177) (lf 3539327) (lf 5301985311)) (node (lf 2214846487) (lf 14295916693) (lf 1884262) (lf 2214846487)) (node (lf 4094042157) (lf 1892455) (lf 4094042157) (lf 4094042157)) (node (lf 12416639157) (lf 3162411) (lf 12416639157) (lf 12416639157))) (node (node (lf 30238650327059) (lf 6241787981) (lf 102264782405656) (lf 30238650327059)) (node (lf 88521357631633) (lf 118211594469526) (lf 88521357631633) (lf 88521357631633)) (node (lf 11812593830) (lf 1630361895557480490) (lf 11812593830) (lf 11812593830)) (node (lf 103366643826842) (lf 3293509) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 6789122479188201341064) (lf 13893189830) (lf 117658348077086) (lf 6789122479188201341064)) (node (lf 11745435815) (lf 120410617757850) (lf 11745435815) (lf 11745435815)) (node (lf 63225878470707) (lf 134156727894226) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228341791) (lf 3318163) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 106507) (lf 14430101703) (lf 3252619) (lf 106507)) (node (lf 119859250954395) (lf 133605361377491) (lf 119860592590926) (lf 119859250954395)) (node (lf 58827026554891) (lf 1585318752055656528) (lf 58827026554891) (lf 58827026554891)) (node (lf 1499191) (lf 3514795) (lf 1499191) (lf 1499191))) (node (node (lf 936845490254913672) (lf 58829979639883) (lf 95667175669776) (lf 936845490254913672)) (node (lf 87971601793174) (lf 14832803989) (lf 87971601793174) (lf 87971601793174)) (node (lf 15906218155) (lf 127008828350631) (lf 15906218155) (lf 15906218155)) (node (lf 12416622745) (lf 3309875) (lf 12416622745) (lf 12416622745))) (node (node (lf 100615985504407) (lf 14832738507) (lf 126454038577176) (lf 100615985504407)) (node (lf 10805829777) (lf 5973401625) (lf 10805829777) (lf 10805829777)) (node (lf 3288719401) (lf 129207784521898) (lf 3288719401) (lf 3288719401)) (node (lf 4094124085) (lf 3244363) (lf 4094124085) (lf 4094124085))) (node (node (lf 7969822190145161560200) (lf 5436465169) (lf 1294366) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 761941) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945179827) (lf 16443408564) (lf 133602945179827) (lf 133602945179827)) (node (lf 1548473) (lf 3473761) (lf 1548473) (lf 1548473)))) (node (node (node (lf 95118293082253) (lf 5436416071) (lf 3391869) (lf 95118293082253)) (node (lf 103914386186381) (lf 5973385299) (lf 119861129461846) (lf 103914386186381)) (node (lf 102816082665643) (lf 1859683) (lf 102816082665643) (lf 102816082665643)) (node (lf 11437260579116744491030) (lf 3244315) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 5570453523) (lf 120410416455883) (lf 119856431841296) (lf 5570453523)) (node (lf 1318945) (lf 12617996333166656897046) (lf 1318945) (lf 1318945)) (node (lf 1433647) (lf 127008761233574) (lf 1433647) (lf 1433647)) (node (lf 32439015923739) (lf 3359035) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 118209782161559) (lf 14027432077) (lf 117658213859356) (lf 118209782161559)) (node (lf 160532187676712) (lf 12765570287955625001034) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524493969) (lf 15906472108) (lf 97318524493969) (lf 97318524493969)) (node (lf 12685107381) (lf 3293523) (lf 12685107381) (lf 12685107381))) (node (node (lf 50031738724379) (lf 114912858316945) (lf 102266795671606) (lf 50031738724379)) (node (lf 3825606697) (lf 761885) (lf 3825606697) (lf 3825606697)) (node (lf 133053122248883) (lf 208914994659388) (lf 133053122248883) (lf 133053122248883)) (node (lf 1515681) (lf 3342691) (lf 1515681) (lf 1515681))))) (node (node (node (node (lf 1368215) (lf 14228750536) (lf 3285391) (lf 1368215)) (node (lf 85231410240267290920763402) (lf 50033618214931) (lf 1490998) (lf 85231410240267290920763402)) (node (lf 15637815465) (lf 778319) (lf 15637815465) (lf 15637815465)) (node (lf 7852204085) (lf 3187075) (lf 7852204085) (lf 7852204085))) (node (node (lf 5301985297) (lf 15638012103) (lf 3441023) (lf 5301985297)) (node (lf 8117414157133615939724) (lf 14564368595) (lf 126458467762266) (lf 8117414157133615939724)) (node (lf 128654538801323) (lf 15705358563) (lf 128654538801323) (lf 128654538801323)) (node (lf 100617260679318) (lf 3178789) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 30238650343447) (lf 128657491853515) (lf 85772107743256) (lf 30238650343447)) (node (lf 2214830105) (lf 118761685926086) (lf 2214830105) (lf 2214830105)) (node (lf 96768768688294) (lf 1630362445917470794) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399583387) (lf 3350935) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 963870386419859607) (lf 12322848423588720623686) (lf 100066161770526) (lf 963870386419859607)) (node (lf 30239724216359) (lf 120960977617098) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466419) (lf 1666395641519816754) (lf 1466419) (lf 1466419)) (node (lf 12684992669) (lf 3359067) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10268844169) (lf 118211393167559) (lf 3506545) (lf 10268844169)) (node (lf 120409073885339) (lf 120410953392339) (lf 126456320278586) (lf 120409073885339)) (node (lf 58827831877675) (lf 6376087583) (lf 58827831877675) (lf 58827831877675)) (node (lf 12148170901) (lf 3326211) (lf 12148170901) (lf 12148170901))) (node (node (lf 1216014783430656010) (lf 15638012041) (lf 83572547584016) (lf 1216014783430656010)) (node (lf 2080595991) (lf 14832836821) (lf 133056611369066) (lf 2080595991)) (node (lf 11879686315) (lf 1612345848116297766) (lf 11879686315) (lf 11879686315)) (node (lf 12416639145) (lf 3309867) (lf 12416639145) (lf 12416639145))) (node (node (lf 47832446984211) (lf 5436448781) (lf 113259898847256) (lf 47832446984211)) (node (lf 10805829789) (lf 1777753) (lf 10805829789) (lf 10805829789)) (node (lf 11745444006) (lf 129207851638955) (lf 11745444006) (lf 11745444006)) (node (lf 103366643761306) (lf 3342661) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7969714099905612644488) (lf 1712209) (lf 119857371365406) (lf 7969714099905612644488)) (node (lf 127005338443943) (lf 1810525) (lf 127005338443943) (lf 127005338443943)) (node (lf 63225610002451) (lf 134156727894194) (lf 63225610002451) (lf 63225610002451)) (node (lf 4228309039) (lf 3375457) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 221195) (lf 15503843527) (lf 3449251) (lf 221195)) (node (lf 119859250970779) (lf 119861130461395) (lf 126457662455886) (lf 119859250970779)) (node (lf 58827831861259) (lf 1585318752055656480) (lf 58827831861259) (lf 58827831861259)) (node (lf 11437260579666835947558) (lf 3547567) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1543675923) (lf 58829979607051) (lf 100065222246416) (lf 1543675923)) (node (lf 10738720922) (lf 1761367) (lf 10738720922) (lf 10738720922)) (node (lf 12685025453) (lf 127558852821190) (lf 12685025453) (lf 12685025453)) (node (lf 12416524441) (lf 3424567) (lf 12416524441) (lf 12416524441))) (node (node (lf 118208171548823) (lf 15906480331) (lf 1245208) (lf 118208171548823)) (node (lf 10805813401) (lf 119311441764505) (lf 10805813401) (lf 10805813401)) (node (lf 3288719377) (lf 893035) (lf 3288719377) (lf 3288719377)) (node (lf 4094124077) (lf 3342667) (lf 4094124077) (lf 4094124077))) (node (node (lf 1269787) (lf 663629) (lf 102266258800686) (lf 1269787)) (node (lf 15503581351) (lf 6241820701) (lf 15503581351) (lf 15503581351)) (node (lf 133603213615283) (lf 7852630077) (lf 133603213615283) (lf 133603213615283)) (node (lf 1548465) (lf 3490145) (lf 1548465) (lf 1548465)))) (node (node (node (lf 112161729937549) (lf 5973286983) (lf 3416479) (lf 112161729937549)) (node (lf 103914386137229) (lf 6241820755) (lf 126458199326806) (lf 103914386137229)) (node (lf 129204361732267) (lf 63229100089443) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107957927) (lf 3490077) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 99516339658901) (lf 129206509478091) (lf 126453501706256) (lf 99516339658901)) (node (lf 2214846493) (lf 12617996333166656798742) (lf 2214846493) (lf 2214846493)) (node (lf 3288719403) (lf 1908841) (lf 3288719403) (lf 3288719403)) (node (lf 11584834534455804051498) (lf 3391803) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 12282224791) (lf 15906611405) (lf 119857237147676) (lf 12282224791)) (node (lf 1417385) (lf 12765570287955625000986) (lf 1417385) (lf 1417385)) (node (lf 11879702673) (lf 202317388120144) (lf 11879702673) (lf 11879702673)) (node (lf 12685107373) (lf 3342675) (lf 12685107373) (lf 12685107373))) (node (node (lf 32437673615379) (lf 114912858284177) (lf 113261912113206) (lf 32437673615379)) (node (lf 7046832169) (lf 121510733455517) (lf 7046832169) (lf 7046832169)) (node (lf 133053390684339) (lf 208914457788476) (lf 133053390684339) (lf 133053390684339)) (node (lf 1450145) (lf 3424615) (lf 1450145) (lf 1450145))))))
set_option maxRecDepth 65536 in
private def p2573322 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a2114c229040d 0x88c13444b584de 0x108c1d044b784da 0x12e613e82688743) (w 0x81a25dc325066d 0x21424742d985b2 0x10841c1448f894e 0x108c1f743998732)) (q (w 0xfbc2118420897b 0xc6c260c383097f 0xef621183bc8987 0x9b2262c24305cd) (w 0x4141a144c7858a 0x132e10a826c8993 0x8a2266c29505cd 0x133e135822984a6))) (q (q (w 0x81a268c25304d5 0xe9213fc27d04fe 0x48c0a743a5872e 0x1356074814289a7) (w 0xe0a26bc26f04d5 0xe8c1ca84d98856 0x1376104826a89b7 0x127226fc0530171)) (q (w 0x9b2270c303060a 0x3dc19d44cf899e 0x139603180ba89c7 0x5ea0c9c19306e9) (w 0x7f405c44e78316 0x13ae0da80e289d3 0xfda02bc0570171 0xfe41ec44ed87f2)))) (q (q (q (w 0xe461c883b687b3 0xfbc1dbc42307cd 0xfac1ca83c287cf 0x109e213838289df) (w 0xb62278c1b709d5 0xe4c1d842d985ae 0xf8e20b83e28763 0xeca1f0c42307c1)) (q (w 0xf841f743b3872e 0x13ce20f841c87c3 0x80a1cac3950745 0xc1424543a38796) (w 0x13d607a814c8917 0x9aa1f4c41f07d1 0x7b423b420f841e 0x7ac234446588ca))) (q (q (w 0xcea232c46503e6 0xc7c239447781ea 0x10e0c7804289ef 0x72a215c3f90855) (w 0x102a27cc1dd02e6 0x96c1ae43938726 0x1006211840084b7 0x70a205c21704d5)) (q (w 0x1042211c1d90226 0x8541354411882e 0x120c07484a689f7 0x13fe04880b689fb) (w 0xe9c280c4190709 0x2281c0dd0002 0x2da1c2c387070a 0x241354387819e))))) (q (q (q (q (w 0x141e09781288a0b 0x1426248811308f5 0xba2285c3070935 0x5b40e2450d8122) (w 0xe5c1e2450f8702 0xf161de841a872f 0x124a288c24304d9 0x13841218513860a)) (q (w 0x42c0a74515860e 0x52a28cc0e50a2f 0xc1c289451b8246 0x101620684048a27) (w 0xf06287834d0782 0x103609881370295 0x100a081c1030295 0xe5c0df4403883e))) (q (q (w 0xf4e20c83d28a1f 0xbb228ec35706fd 0xd5c1b0451f852a 0xffe20b83fe8a43) (w 0xb3220bc21304d9 0x149600385238016 0xf02293c2af040d 0x85416643c1863e)) (q (w 0x14ae202834a8a53 0x80c00085010795 0x5a40b585028797 0x14b60bc81a68a03) (w 0xc6a297c1df039d 0xfe4207453184f6 0x14ce14a82c8881f 0xa4c17482b306d9)))) (q (q (q (w 0xbb412a82e88567 0x14d6260831684ab 0xb7429bc3e90849 0xc0c17885398706) (w 0x8ac111833a8a77 0x14fe04881cc8a7b 0x2c22a0c357068d 0xf2a2a1c08503da)) (q (w 0xb32141c2870506 0xbc417042878426 0x40e081814e8a8b 0x9a22a3c4250705) (w 0xf9c18b45498462 0x34405c454b85be 0xfde20783f681a3 0xd7a068c05301a1))) (q (q (w 0x2da13cc34104f2 0x23405b43418116 0x103e139835e811b 0xf9205ac0d50169) (w 0x10ae15f83830856 0x14d226dc4db0a85 0x6cc0d2454385fa 0xbc429a40f181e2)) (q (w 0x107420f84248367 0x80a20ec3790706 0x3c03643cf879e 0xdee20d837a884b) (w 0x153619b800b0671 0xc52214c4290705 0xf92210c421097a 0x7c421543e587f2)))))) (q (q (q (q (q (w 0xe5c216442b80a2 0x2da0e2c383038a 0xf241dc44bd817a 0xe0c0cc842d0773) (w 0xb1c00482c88793 0x15460ec81c08a9f 0x6722a9c0d50171 0x6441ba45558772)) (q (w 0x68a2abc36d06e2 0xc622acc1a1000e 0x144058455b87ce 0xfcc1f182bc8abb) (w 0x157e10b833c87e7 0x132619b84c90679 0xefe1df841f0a8d 0x9bc2a4441f8386))) (q (q (w 0xafc1f083148a93 0x80e1e682028ac3 0xe0a1e6c24105cd 0x10841c1430f861e) (w 0xfae1fc83ea8843 0x2e22b1c0510331 0x15405c456580be 0xefe1df81c080ab)) (q (w 0xc62265c2430995 0xc3e178830f097e 0x12fe1c1853705bd 0x99a29bc1e10399) (w 0x84c16342678416 0x3c602c80f0858f 0x15722a2c3030a89 0xc0c0d9455d83e2)))) (q (q (q (w 0x158618285608367 0xc3a2a5c3030a95 0xe34000430f8612 0xe3e1c78000871b) (w 0x21c4c3890001 0xe9c06e40018716 0x3761d480dc8717 0xe7a1c1c42d0705)) (q (w 0x10641d6439f87f2 0xe2620a8388874f 0xf72000c4070001 0xfb41c643a987da) (w 0x80e1f68202871b 0x15721c7c3c7071d 0x7ac21143ad8622 0xc46188842a878f))) (q (q (w 0x1542133c23504cd 0x4c409343dd80fa 0xed2098c1d1039a 0x1dc05b43b5871a) (w 0xdbc155837087db 0xfe600480b88557 0x2e2203c0f90349 0xe3c1ef441580c2)) (q (w 0x1dc14082e88833 0x8641664423857a 0x13641ca80b08857 0x154609a835c885b) (w 0x159e1a8855d86aa 0x13761f184dd057d 0x8321afc35706bd 0x159a106c38f07a2))))) (q (q (q (q (w 0xa0416443d18486 0x14e611a85388acf 0xd42210c2730841 0xa542a74569864a) (w 0xcf411383388ad7 0xfce1f98316844f 0x7440e7818d02f9 0x159e02285668adb)) (q (w 0x81a2b7c24505d5 0x1542180c30105fe 0x97e1a8835504be 0xc622a8c0610595) (w 0x62c0bf44c18982 0x17c07c81a7034a 0x8a61538228834f 0xd441aa835b0249))) (q (q (w 0xb9e14c82e686b7 0x4661c583a70231 0x4860bc81210395 0x81a1d3c059080d) (w 0x9cc1af425984b2 0x7600e803286bf 0xb9a203c1790ab1 0x15c61e8825f040a)) (q (w 0xcda2b9c24304d1 0x4d409245758426 0x15c612185708aef 0x15ca2bcc3f706c1) (w 0xd441aa813504b6 0x96e12184b4826b 0xa8c101841306e5 0x6261bf83790312)))) (q (q (q (w 0xa6a101c23f0971 0x8b4264429b854e 0xfdc1b142a3866e 0xaf21b1c27b0a62) (w 0x15e42984379850a 0x1f416f44b584f6 0x53407b832680fb 0x18405d44b98246)) (q (w 0x14c6003814c8993 0x91a2bcc15f0299 0xdfa13ec26d04fa 0xb94136457b83b2) (w 0x133a2bec529042a 0x14a410a82cb054e 0xe3a2bfc0610a53 0x7422c0c07f0106))) (q (q (w 0x73a0e8c1cf031a 0xa9c1b64583811e 0x161619282b18562 0x141e0a68507029d) (w 0x72a123c253048d 0xc942ae425382ee 0x8b4103455d8ad2 0x153619285850a9a)) (q (w 0x7a2b4c0ef0291 0x28e05180a50276 0x11d209dc211040d 0x32422c45858612) (w 0xf1c1e2851c8b0f 0xb0c26743c583b2 0x133e0ff814c8587 0xb2a2c4c1ff0295))))))) (q (q (q (q (q (q (w 0xaa412c458b8536 0x9a411182ed05d6 0x1454283422384da 0x184004800704da) (w 0x6440bd42598b0a 0x9aa28ac37106da 0xb2a123c26d048e 0x1612114c26b0452)) (q (w 0xa541b8458d882a 0xdb40c883708b1f 0x4ac2814191852a 0x6440bd837086db) (w 0x3cc2834191852a 0x164607a81a48a07 0x2ec2c9c007099d 0x128a2cac585016e))) (q (q (w 0x3840bd83710782 0x1284240810b0252 0x90c17283270b12 0x3dc136849f0462) (w 0x122c26780f30016 0x96405c8077060a 0x161428585950122 0x165404882590afa)) (q (w 0x1272094c5850a16 0xc0c28581290afe 0x1382094c585060a 0x15dc1a842598b1a) (w 0x84c19e435186aa 0xcc610483308783 0x122a24fc0b90b09 0x1dc04882fd078a)))) (q (q (q (w 0x9b412184a1016e 0x11e428982590b0a 0x1172094c3050252 0x16140048129011a) (w 0x18424f830504b2 0x14a2094c585093e 0x132409485850166 0xecc0a141298b0a)) (q (w 0x105c114828684b3 0xa9c16142298426 0x4a6094850a854f 0x732161c0090679) (w 0xc1425243c583f2 0x17c05d41298252 0x105e004826c860b 0x6921adc35b07a1))) (q (q (w 0xaa414c43d180be 0x5a40ea81be88f3 0x95c1aa448b83d2 0xb4219425786a6) (w 0x8c21d449f804e 0xe0a24fc49f08d6 0x156c17044a18a1e 0xeba251c38105e6)) (q (w 0x56407143af871a 0x64a285c15b09c3 0x128a0c9c36f0556 0xcf2251c23504ea) (w 0x3cc0a6450f864a 0x156e1fe83208a27 0x162a2bbc0d50829 0x9122bec5250016))))) (q (q (q (q (w 0x117a122c2ed04aa 0x11122c2c2f105fa 0x126c23184b10946 0x11ec0f784868947) (w 0xd412e80208b17 0xe041f940218066 0x10d40f78436806b 0xe060f7847a84bb)) (q (w 0x115a21ac3570969 0x3b40a6443789be 0x163607b814e896b 0x165624381f108e9) (w 0x1c05c4437886e 0x134a2ccc4d30b2f 0x166425844d3800e 0x31c25145998b16))) (q (q (w 0x91c255834508c6 0xd0421b80b90012 0xd1405b809100ee 0xd062c5815f0b32) (w 0x71c00384e90401 0x2dc1a0814b029a 0xb542b041c78b16 0x10de1ab84728683)) (q (w 0x5320e3c1c70b29 0x3b40a344a381ee 0x9cc18c40ed82ba 0x57611a82e0828f) (w 0xd0a274c08f05d1 0x44c1a4422d845a 0x162e178846e8ac3 0xdbe1b782ab06e9)))) (q (q (q (w 0xd0a1bac1590295 0x7a4243422b8456 0x166616a845683d3 0xb54249459b894a) (w 0x3cc0d24493889e 0x15606980548b3b 0x38a08fc11f0295 0x5320f2c1e703ca)) (q (w 0x1d22cfc107020a 0xa41c74075807e 0xc2c1bc45a1879e 0x99e18682668617) (w 0x10820a3c307028d 0xc3429c4307860e 0x108617782e886f3 0x116a29cc2430445))) (q (q (w 0x38a2d1c43104ea 0xd0a2d2c1af035a 0x7a22d3c339044e 0x33c04645a98a26) (w 0x7ac2d4847a8b57 0x11940ff856483d7 0x11960f581e90372 0x16720f6c1ed08e9)) (q (w 0x56c0ac80e3035a 0x7ae0f481eb08ca 0xd72232c243096d 0x2e212bc35304ae) (w 0x17c0f5435d83fe 0xd320f4c1e903da 0x1740d141eb846a 0x64e0bc819283db)))))) (q (q (q (q (q (w 0x4620b9c17301c5 0x8c417041198256 0x5840b18172896f 0x149a2d6c5590b53) (w 0x89616482cd044a 0x4e612b813906a5 0x15a21a9c2810841 0x662210c12302b6)) (q (w 0x83c103452782da 0x125c074847e841f 0x7a40f7847c8ad3 0x14402384508b5f) (w 0x324063842e88a3 0x112c02484808b63 0x9641c1444b88a2 0x1114011847484b3))) (q (q (w 0x95411282e888a3 0x7a42144225852a 0x50c00c836c84ab 0x12060d4820086db) (w 0x40a1dfc1e9077d 0x7dc0a545b38246 0x6720fbc1230396 0x4e40a545b582d6)) (q (w 0x3ec0c380dc8b6f 0x16e60f98474830f 0x5222ddc3570ac1 0xe620cfc1cb033e) (w 0x48c2db45bd8252 0x170606a85648b7f 0xbd617c82f5079d 0x157a2e1c3fb0641)))) (q (q (q (w 0x167c2d3455f81ee 0x74c10045c58672 0x172620283488b8f 0x17122e5c2f10631) (w 0x9bc20545c581ee 0x4d612181348b9b 0x13820fbc17903ed 0x7dc194851b0842)) (q (w 0x16fc2c481c709f2 0x22c1c341f78246 0x108607981a0870f 0x9521c2c0830709) (w 0x91a12ac3570b92 0x13e60a784e18016 0xa5e1b882ab052d 0xf2a155c27b0b95))) (q (q (w 0x5415280370442 0xc5c18c837d049e 0x106c04d80990162 0xef41cf839509da) (w 0x1e417e81c10786 0x5618481e903b2 0xd8201bc2f300f9 0x2bc0ce407984f6)) (q (w 0xe2c03f838480fb 0x122c03e81d701ce 0xe5c1dc81c5037e 0x128204cc1e90706) (w 0xe3204dc1e90226 0x112c23640e78052 0x76607380dc83af 0xd32127c31f04a9))))) (q (q (q (q (w 0x95618f85470806 0x12aa0b8c3b502e1 0xe7404442a585e2 0x53423d40898712) (w 0xe601c81708613 0x5c613d82730875 0x11121bec27b0981 0x12c22443858046)) (q (w 0xb7a15bc2b70896 0x168215cc3eb0572 0xb84144829d0492 0x14d41f4822105be) (w 0x1ec17985470982 0x10b2144c4630966 0xae629a84d90572 0xe2e0a383f7081d))) (q (q (w 0xf3a1cfc2f10879 0xae217bc2fb05ee 0x14424142b9810a 0x142425842fb893a) (w 0xef60b683be876b 0x21e1c4839d010d 0x1be15782b500dd 0x1262157c1770399)) (q (w 0xa141b442b586ae 0x4bc071439d82da 0x2fc0628430877f 0xf0c2c384328787) (w 0x71c2d7847a8787 0xfde016849a87d3 0x12ac207c0850921 0x111c06584308877)))) (q (q (q (w 0xbf4231446d8b62 0x127617e845a8917 0x126a250c02d0929 0x1122284c31904e6) (w 0x10ba224c0c50196 0x161e22484330186 0x116e22780c708b5 0x32c2d0c2f108a5)) (q (w 0x58410040cb873e 0x108a2d7c0d9073f 0x124213842d07c6 0x137626e84268847) (w 0x13722d8c1610039 0x10d226ec4c304de 0xbbc211415782ae 0x16e416a80c30a6a))) (q (q (w 0x30c0d984a08847 0x16e421184dd05aa 0x12602482d50186 0x155a211c5230349) (w 0x79c2d742b18562 0x10d6115826a83cf 0x14a2151c2a30595 0xfdc02484a500ca)) (q (w 0x124400a84628093 0x1276139849c802b 0x169a151c2130545 0x90c1ad44a1800e) (w 0x12c41da824e86b7 0x93e24884b3095a 0x8021dac12504ad 0xb2a26ec1e101b2)))))))) (q (q (q (q (q (q (q (w 0x12423a45238426 0x3760a980dc8093 0x48609083270325 0x64e07181750ab1) (w 0x155e02483a708ad 0xdf6245837d0889 0xb2403882ad0085 0x1112021c05d03da)) (q (w 0x4bc09c405d818a 0x1c60f2820102ca 0x1c603880df0769 0x38a0b2c04908ad) (w 0x3c40c941ed82ea 0x2fc00a40f183ce 0x3c42ac816708c6 0x156200ac38502ca))) (q (q (w 0x49409c40f182fe 0x3c4070818d0402 0x36c00a83290ab2 0xe142ab813d02ca) (w 0x3c409e824e81e3 0x5623a80150aae 0x12400a81b108ad 0x126c0128444802b)) (q (w 0x4961ab841c81e3 0xe9a0bfc5a90709 0x101a0c6c1650362 0x5fc2ac41938362) (w 0x6c40f080d70402 0xf4c08a823882ff 0xd5c1d185410692 0x129425882d1063e)))) (q (q (q (w 0x9dc24d80430ae2 0x12ac06d82cf0442 0xdf429a84c1028e 0x100c0bf848b0512) (w 0x12cc1cc854707de 0x63425681930652 0x542dc81650362 0x11142d684dc8087)) (q (w 0x31422b81b108c6 0x540248043017e 0x10e13d8444802b 0x814120825f05cd) (w 0x78406b82008093 0x5960ef839e822b 0x11d203cc0790889 0xbf42d14015802a))) (q (q (w 0x63613d843082ff 0x64e137826b02e1 0x63626185430319 0x6c622382d508b9) (w 0x12ac01b84ef07b9 0x636236818c806f 0x1592038c0cf00e1 0x108a0f3c015019e)) (q (w 0x79c0c6422180c6 0xa040b38036831b 0x18c11081a30a66 0xb3c23184910b36) (w 0xde0f38015031a 0xdc0c6c1e90921 0xdc0d38014806f 0x54038824e83cf))))) (q (q (q (q (w 0xdc09e81e70652 0xdc236837c806f 0x3e41e84037831a 0x542e0803680e3) (w 0x14d4183845a806f 0x5402a803683cf 0xde00a856503fa 0x15622280270935)) (q (w 0x702110c195056d 0x7a40e141c183d2 0x6fe0f481be8387 0x712127c3030555) (w 0x7a420f41c583d2 0x1f60f9807c8513 0x158a0f9c1e90a4d 0xc340ae41f183e2))) (q (q (w 0x68c05983c482bb 0x52155c1fd02f2 0x8142b742ad860a 0x81612282990552) (w 0xa142218157095d 0x12942cd84ab0a96 0x1dc06980d5017a 0xab404885850556)) (q (w 0x55e00a80cf006e 0xd541db84b70955 0x1c418b832907de 0x55c0d1859b0392) (w 0x1dc05980910b0a 0x34c06780bd055a 0x7f400a80370556 0x15f2038c0150aca)))) (q (q (q (w 0x69427280630122 0xdc00a81fd00c6 0x1c403180b900e2 0x3e409040b3802a) (w 0x14b40d185a503be 0x1c403180b302f2 0x49a00ac015006e 0x7842c14037825e)) (q (w 0x1c60ac811e80c7 0xf0415181050941 0x42c0df40b38aea 0x39428340f983a6) (w 0x5600a847a823f 0x5640ad81730341 0x167400a853101e6 0x47407140f3802a))) (q (q (w 0x6bc0fa819f0243 0x5407981ad03f6 0x12c41ab807881e7 0x1e60c684290726) (w 0x130c0618449085d 0x12442cd819303d2 0x17c23a80590012 0x166079801502be)) (q (w 0x6940a2825700f1 0x540af815902a2 0x16602c832901e6 0x4e40a280650349) (w 0x164194815100f2 0x16600a815f01e6 0x10840ad815903d9 0x542898059002a)))))) (q (q (q (q (q (w 0xcfc1b1844480b3 0x242c3859b08ee 0x3cc0d383a700ca 0x142c0ba815f02a2) (w 0x3d40d084f50b22 0x5202cc059002a 0x5602c81fb0a26 0xbac14082ef07e5)) (q (w 0x8840eb405985da 0x19628e84a880bf 0x11aa03cc3ed08e9 0x139c03a40f384e6) (w 0x5dc090407582f6 0x48609484c081eb 0x3d60e780f50399 0xd22097c21909c5))) (q (q (w 0xcf209cc499056a 0x22c264414581ee 0x56609484be82af 0xaea058c1290161) (w 0x4a418d41738252 0x5e6094831682eb 0xb7a0bdc12905c1 0x4a416e41938252)) (q (w 0x6860948318833f 0xafa0d1c1290629 0x4a416041a58252 0x6b609482bc834f) (w 0xf220d7c1290a69 0x4a41c141bf8252 0x77e094842683af 0x13620f6c1290a8d)))) (q (q (q (w 0x4a421441f58252 0x71609481c483f7 0x130a0fec1290859 0x4a404d42218252) (w 0x26609480988137 0x96212ac12904a9 0x4a415c42578252 0xa26094828884b3)) (q (w 0xef2151c1290a11 0x4a409242a98252 0x79e09481e6824b 0x136a00ac1290029) (w 0x4a402c42ab8252 0x4a61f281a480b3 0x17e225805f08cd 0xd82156c02d08f5))) (q (q (w 0xfbc20481a104a2 0xec1e5425184ee 0x13cc0f6429f853e 0xade08981c4856b) (w 0x56215cc3e702f5 0xa140c942bb850a 0xafe02881fc857b 0x73a160c52b03f5)) (q (w 0x4741ba42dd83c2 0xb8620281fa85bf 0xb9e1ab85bd06f5 0x9a4135823d0275) (w 0x9ec0d0413b84fe 0xc0e1ec81f484f7 0x72a160c2350581 0xbc40904305824e))))) (q (q (q (q (w 0x8e61248238861b 0x92616882d3079d 0x5d2133c30304cd 0xf84185430385aa) (w 0x48218ac2d502ea 0x4a40fa431785fa 0x7d218cc20b0253 0xb841a6431b87ca)) (q (w 0x540fc81c685c3 0xd262aa81d683f3 0xa320e2c16d0389 0x6960d281a7053a) (w 0x6b21aac2d5085d 0x77c1f181af06a6 0xd8e2c5812086a7 0x96215ac2b50a39))) (q (q (w 0x2c267425985e2 0x6542c981c686eb 0x6541ba81c686f7 0xdf6091858886eb) (w 0x2ec0488375048e 0x6340ca81c706f6 0x6561c0849b08ea 0x6541bac015090d)) (q (w 0xdee00a8594832b 0x9b20cac1950152 0x9fc135438189a2 0x58c0db82008707) (w 0x7bc26a439981b6 0xaae0f482aa873f 0x138c25181070869 0xa542154107842e)))) (q (q (q (w 0x88418b81b08747 0x8840bf81ae8363 0x68416a85a082ff 0x11c24143a782ea) (w 0x21424443b588a6 0xd8a1dec46b092a 0x60c01c43638b2a 0x60e15c81a08073)) (q (w 0xae615184ed03e9 0x91a0b9c20b02e5 0x11e417643c5842a 0x14423843c985d6) (w 0x12c1a043cb890a 0x121402584548683 0x720b9c173035a 0x44c14443cf801e))) (q (q (w 0x13e02785b487a3 0x40608080fb065d 0xa4614882d70591 0xaba164c113073d) (w 0x77412942af83ba 0x9840ca85bc84a7 0x8fc1a842d787de 0xcbe18d81a6847f)) (q (w 0xb0a158c2b10a9d 0x4241a143d3800e 0x39c2e14109845e 0x762117c113073e) (w 0x16ec117815302aa 0x8be003852883b3 0x67a1a1c50708f5 0x9c12e43d987ce))))))) (q (q (q (q (q (q (w 0xfa41bd819501aa 0xd2013c47b002a 0xd606382d50096 0x31e0c681f7004d) (w 0x142c2db82530651 0x4620fbc1230a36 0xec04380ff03b6 0xd2c1b0837f0032)) (q (w 0xe4c279815d033e 0xfd41f883b70802 0x4f405481e907de 0xb6c0678585004e) (w 0x71c13080d502e2 0x8d41bd8015031a 0x12c40a38357032a 0x161405e80c7032a))) (q (q (w 0x540c681c7019e 0xe2a043c2db06f6 0x33c2c280bd06ae 0x6340e3819505b6) (w 0x31c258837b002a 0x35405b4087810e 0x3fe06984de818f 0x88208cc08f0a6d)) (q (w 0x24288415d84ca 0x76e1ef81a4833f 0x12ca11ac08708a5 0x9fc107425d8a1e) (w 0x99605e808c841f 0x76204cc1130131 0x10140b6816902d6 0x75c0fd80990766)))) (q (q (q (w 0x7662c784b28133 0x12ca02ec05d08e9 0xc7c259436186e2 0xc9c123858f05c2) (w 0x42c09181c90962 0x8c41308195095a 0x53a1b8c21504da 0x25a117c371045e)) (q (w 0x25e10a85110afe 0x10141a3837706cd 0xaa40ef81fb0822 0x121c259816d063e) (w 0xc9c12385030322 0x9840ca84ad0962 0x854136823100ee 0x25e11780970922))) (q (q (w 0x121a10ac0bf08c5 0x65403b8015057e 0x163404b84a504c2 0x73c20680e2812f) (w 0x8be08181cf83a2 0x38c0f18215012d 0x4de0a58103026e 0x3040f1c15f0889)) (q (w 0x1c002806d08ae 0x62c0c78097017a 0x53c0a5810301c6 0xb7c11781370396) (w 0x2f41798182800b 0x12ac05c823104de 0x2c231826d04d6 0x22c048814f000e))))) (q (q (q (q (w 0x8bc03b800508ea 0x25e292814e800b 0x7140b681410691 0xa5425940c183de) (w 0x53e0bb84b2826f 0xcaa0bbc3250965 0xdac259418386ca 0x5f61b2817c8317)) (q (w 0xa620e5c2930965 0x147c259429386ca 0xa661b28328852b 0x12ca159c2b30965) (w 0x64425942bf8976 0xbce2ae84b28323 0x12ca192c3650ad9 0xdbc25943298a9a))) (q (q (w 0xd1e2b584b28657 0x12ca1a4c5150965 0x894259436b8a66 0xa5e14b84b2844b) (w 0x12ca024c3650091 0x3d4259436f899a 0x8161b2820481eb 0xf2214dc3650535)) (q (w 0xabc259436586ca 0x94e12984b2855f 0x12ca1b8c3a30965 0xac425942918522) (w 0xedc0c984aa8563 0x14920c9c2a307de 0x2c04885510536 0xa042c281928017)))) (q (q (q (w 0x52c0e4800b06c2 0xc9c0ab80bd00ee 0x2441e280b901ee 0x2e40ff80610992) (w 0x18405c84cf00c2 0x2e03080b906fa 0x12a20abc0870905 0xc7c2e44193810e)) (q (w 0x5b415b429b83f6 0xdf618d830a86ef 0x16fa04fc09f0065 0x2ac060437f82ee) (w 0x63c0be40c1815a 0x55a052c1cd014a 0xdf4255418f83de 0x3dc16141ef8096))) (q (q (w 0x2e426980b90306 0xa6a161c4a303fe 0xc6c0d6437d86ae 0xe2e1ec81a08637) (w 0x60c29e81cb040d 0xcf428885050702 0xd0e0118342867b 0x35c0538133003d)) (q (w 0xd0c24582dd03c2 0xb5c23a84450342 0xe04288800700ce 0xb8c172850504de) (w 0x29e00a800904da 0xda03ac0750655 0x1d416e81150a16 0x104034806b0526)))))) (q (q (q (q (q (w 0x2f41e180a3007e 0xe040018067014e 0xc9c13682e305ca 0xe00a80090a22) (w 0xda40b683250921 0x12b412a831f0216 0x77c20884870962 0x654001827f0396)) (q (w 0x1414288828104c2 0x2413682e50462 0x24003833d002a 0x9bc118838a8007) (w 0xde004850504da 0x9b4118853b0955 0x241408261032a 0x31421e40038006))) (q (q (w 0x11bc2c580368083 0x19e02d8002806f 0x9840ca830f0955 0xc01b84fb04de) (w 0x8c429d40378502 0x11bc061845280d3 0x9b4130819500d2 0xc162803700ce)) (q (w 0xc16285110502 0x19e2638002806f 0xd32034c38508f5 0xbdc13d406b8a2e) (w 0x1ac2208089071e 0xfbc1b4816f02da 0x100c0ef84110b7a 0xc7c256406b83da)))) (q (q (q (w 0x5c03584b100eb 0x11402d858703fa 0x9840ca81830782 0xb6c1408069090e) (w 0x8f4103821b0462 0xdc0338007051e 0xe0c0018137002a 0x1a6001828f058a)) (q (w 0x5b4085832508d1 0x10442018369069a 0x11c40ef81ed09ee 0xf04034846708e6) (w 0x19c11882e5000e 0x9840ca81370306 0xdc00180150502 0x1a6162824680cf))) (q (q (w 0x1102035c1830165 0x1a2044c4390132 0xe0018067006e 0x9840ca859b0635) (w 0x1842528281008a 0xe00180530006 0x63c22b81ef090d 0x19e01f80a0806f)) (q (w 0xa32034c2290949 0xcbc14e803b0832 0x7f400b820b0632 0xb1c00185228077) (w 0x28e0bb835a8143 0x29e0bb837f0321 0x35e09185b3039d 0x6b208ac2430529))))) (q (q (q (q (w 0xc442524133853e 0x8a20b7c2090426 0xdea0c7c4a5008a 0x10520d6c0270016) (w 0x6b424841cf817a 0x98410241ad83d2 0xdec0c68091032a 0xdec04880d7035a)) (q (w 0x12aa06bc027031a 0x55c11a804b062a 0x354069817101ae 0x12940c681c7017a) (w 0x65413081ad06f6 0x16141a0404b802a 0x14fa06bc157046a 0x24412281f90316))) (q (q (w 0xcec10480d702af 0x5c406780d30672 0x129406a819504c2 0x71c025837f0016) (w 0x17120c5c0f7002a 0x55c0a241ad8666 0x9841bf818b035a 0xd7a0a2c04b032a)) (q (w 0x64c1d383f50726 0xdfc0c5833f028a 0x5c406980bd0096 0x71c06a819504c2) (w 0x12e00a800b094a 0x129c14080910489 0x115404382fd006a 0x984105848508c2)))) (q (q (q (w 0x71c06780d3032a 0x12c00a800b094a 0x5d41f08172806b 0x914140859b032a) (w 0x2f401a80d70122 0x9840b880cf01a6 0x12940e380d5032a 0x7dc02580150016)) (q (w 0x9c00a85950096 0xd60bb85c4804f 0xd52013c0270319 0x9c0d8817f04ea) (w 0x21e01382208097 0x4a206bc0270365 0x61a0a2c02702ba 0x1440f8819d071a))) (q (q (w 0x3e41004157804e 0x9c0d740f98292 0x50e01381428293 0x662058c0270161) (w 0x9c0cd415d804e 0x5d6013819682e7 0x6fa0c5c0270339 0x9c2de418d804e)) (q (w 0x65601383068327 0x77a0cbc02703ad 0x9c0f64199804e 0x67601381f48337) (w 0xde20d6c02703f5 0x9c0fe41af804e 0x48601381208363 0x9520d9c02706d9))))))))) (q (q (q (q (q (q (q (q (w 0x9c12b41bf804e 0x4960138124838f 0x5620ebc02703cd 0x9c15d4159804e) (w 0x79e013831883bf 0xb820f4c02705cd 0x9c16041ed804e 0x7d6013831683e3)) (q (w 0xd4a0fbc02704cd 0x9c09441f9804e 0x7ee01382588253 0xae20bfc02702fd) (w 0x9c02741fd804e 0x2660138098809f 0xcba102c02706f9 0x9c186421b804e))) (q (q (w 0x8a601382b48443 0x7ba11ac0270535 0x9c04441ef804e 0x9e013803a8113) (w 0x48201dc0890865 0x7d422c408984de 0x95602881b0847b 0x65212bc13705d1)) (q (w 0x11b20cac45305e2 0x9660af85870b56 0x99e14083010989 0x77a13ac1770691) (w 0x2b4055830b0626 0x115c0618474815b 0xa3e0748174851b 0x11ea0e7c1cf0519)))) (q (q (q (w 0x30424342938af2 0x41c23d40c1802a 0x4340888500852b 0x65c1cb81c10512) (w 0x16c04f806c821b 0x58c1cc8011036e 0x11ea008c0bd039e 0x13ac0e7409f8182)) (q (w 0x2f41008011079e 0x44600881e5039e 0x10920b0c16101c5 0x5840da803f00b6) (w 0x73c0888011017a 0x44614083608023 0x11d405f801108c5 0x56c25a401180ba))) (q (q (w 0x15c008416188f6 0x1052008c0bd039e 0xa9c1664057819a 0x85c13e40cd8596) (w 0xc05c41b58816 0x6c42b38158836f 0x73e03b81f88383 0x65c1dc811f0315)) (q (w 0x20604081b0823f 0x50a13ec16d0315 0x11ea07ec0fd01f6 0x47423d414385be) (w 0xa6e2e2847a823b 0x87400b824d0265 0x4a40d8814907ca 0xeaa094c087033a))))) (q (q (q (q (w 0x9f2075c0eb071a 0x9cc0fb413380a2 0x126c25584ad0962 0x6be0d7849a83ef) (w 0x126a10ec051090d 0x442013c4ad004e 0xff2088c21b02ce 0x11ea126c323071e)) (q (w 0x98c0bd42738296 0x1a20bdc2f10242 0x682034c04500a2 0x46a131c27105f2) (w 0x98c124411b875e 0x64c0d883ef0b02 0x72c13a4145828a 0x121c028814484c7))) (q (q (w 0xbbc03b825684e3 0x141213ac1490362 0x894252427d84de 0x73e0e781b0853b) (w 0xb3c166804504e9 0x9d60508213026e 0x5ea14fc5bb0961 0x5ee0ce83eb010a)) (q (w 0xa7602280510539 0x83a153c3950339 0x11c10184550522 0x80e0228485087e) (w 0xbc406b82cf0381 0x2c403b80588383 0xf41c781da80b3 0xae1f281a70056)))) (q (q (q (w 0x3aa01ec25f05d5 0xaac25540eb81f6 0x123420781b081f7 0x5ec25541a781f6) (w 0x12541de81c083b7 0x83e24880a903b6 0x124415581450929 0x51610784a500a2)) (q (w 0x120c23f817b08f9 0x3c20a2c015028a 0x714085814b02be 0x124401680af08f6) (w 0x3940f1814c82f7 0xe44012847b0316 0x12440b68199005a 0x12920bdc49b02f6))) (q (q (w 0x5ec022805106e2 0x29c122420f828a 0x1292053c015026e 0x6c403b80a704e2) (w 0xab42488145002a 0x29e24d820f02f6 0x7cc03f80eb0315 0x29c24340eb82da)) (q (w 0x1a603480a7802a 0x516135826f010d 0x5ee0508213059e 0x1aa0d3c069034d) (w 0x1ae05382130a22 0x12420a2c16f0289 0x1dc29c811f02da 0x1a40d380a70362)))))) (q (q (q (q (q (w 0x6141dd81aa823f 0x44c04d80fd01ce 0xb540b681f300fe 0x12c40a284a50922) (w 0xe441d980770a72 0x29c0cc81970362 0x11ec03481a700d6 0x4ea034c375023e)) (q (w 0x7b4222831d0566 0x14e411884b10226 0xeb401180770446 0x12940348375014e) (w 0x29a035c47b054e 0x1ac248409b820e 0x1a413a406b8136 0x14407d806b014e))) (q (q (w 0x5ec2488375094a 0xe3c2ad4069814e 0x1a2035c11303da 0x12aa04dc4910182) (w 0x57c02e40a7873a 0x6a409980e501f2 0x65c0c68391072e 0x2f4054816d0332)) (q (w 0x129400a848700a2 0x11ec03484910022 0x13c4100409b8136 0x3c019801d013a) (w 0xce18e829e803b 0x28c09d81cb0692 0x66c201809b08f6 0xea04ec107002a)))) (q (q (q (w 0x2a423d80a30046 0x54243809d020e 0x92c124403b8136 0xc84136856102de) (w 0xe3c03583fb0462 0xcb415b816b01ce 0x1ae014819b0806 0x1aa020c0850081)) (q (w 0x4425284b10156 0x1514255406b890e 0xfac11f82f30462 0x1ac0558177033a) (w 0x26c034801508f6 0xcd4088406b8076 0x394123818b0412 0x6641c8815f029a))) (q (q (w 0x121c02880a900ba 0x1a400884a5002a 0xee01d809b00d6 0x1ac01d81770abd) (w 0x264258403b8136 0x1ae00a848708f6 0x5cc0d4800700e5 0x81c113801301ca)) (q (w 0xd440bb82410652 0xb424f80c3089e 0x11ec02880bd0152 0x12940cc839102ee) (w 0x1a413184870022 0x5404d806b0076 0x15141188350800f 0x12540ce83eb02ee))))) (q (q (q (q (w 0xec03480ab005a 0x1c04d806b08f6 0x6a407280f8800f 0x6641c8818d0316) (w 0x1482009c197072e 0x1ce0a8815f02e2 0x70c04cc1a90b8d 0x52c072810b02e6)) (q (w 0xe4402880bd029a 0x12940cb83970332 0x27600a84870022 0x64c20480730156) (w 0x1c01d80690962 0x124404d8007006a 0xd627e807c800f 0xee0aa81530a01))) (q (q (w 0x3a40a8848102e5 0x70425240698592 0x12b2039c48303f6 0xa84145407d800e) (w 0xc7c04dc36906ce 0x1442c083df00fa 0x1fc04281990822 0x43c11a40a382da)) (q (w 0xc7c1b3818706b2 0x7cc0c5838d01d6 0x10441c8813d0146 0x5b403f80830332) (w 0x48413b81888147 0xd2c11882eb05de 0x66c20181930836 0x55c0f440eb86ae)))) (q (q (q (w 0x3ac0de81bb021e 0x1fc04181990722 0x1dc02881f905a6 0x28c0c884a50962) (w 0x1ac2588327002a 0xd2a051c00706ea 0x4840a381bb0472 0xfbc1eb82f500ca)) (q (w 0x66c20181930836 0xd5c13c858106ae 0x21404180a3091e 0x1c0c984090962) (w 0xf6c03a809a80cb 0x5b40e281170002 0x104400a82db0322 0x129a000c4a50332))) (q (q (w 0x9ec01740758382 0xe3c1cd82f5028e 0x641a5402f8712 0xd5c13c802f0036) (w 0x100c0c9840907de 0x13409e84b10336 0x13400080750362 0x1941d681b1094a)) (q (w 0xe5403584b1064e 0x60038375033a 0xbb40878231037d 0xda41b3828102ae) (w 0x44252816d063e 0x20c03b8015090e 0xe0c24d401b80fe 0x82410582b300ba))))))) (q (q (q (q (q (q (w 0x1dc00884a50152 0x8a40ea8372805f 0xc4c1688413024a 0xbc0d283110752) (w 0xf9424384a500a2 0x6c03f8085033a 0x440cc83910822 0x42588327002a)) (q (w 0x6e21d807d000e 0xe440e285190265 0x78c04e402f8332 0x400d8065818a) (w 0x15e4078400180d6 0xe44057818b01ca 0xf4121816d0332 0x4003829900ee))) (q (q (w 0x6e00a84870876 0x45412b82ef03f9 0x14429c8026807b 0x10ec003803d094a) (w 0x400d808500ee 0x46a00dc015090e 0x71402680190256 0x6c0d883750552)) (q (w 0x660008345027a 0xbbc1b7834f012d 0x4dc1b582cf0292 0x87425240278322) (w 0x640d88045004e 0x66000801b002a 0x70402285290929 0x14425281db0362)))) (q (q (q (w 0x1cc00d81b10032 0x6600c801b002a 0x6e01685690315 0x11ec000835b07ed) (w 0x9e00382990032 0x11ec00a80850069 0x5b400381990722 0x94411d8544806b)) (q (w 0x4fc1c483d50956 0x6c40e2804d0052 0xd140138035005a 0xfac0c9847b0002) (w 0xe7a013c019033a 0x125c01ac1bd0076 0xa7401685390036 0x6641c880770106))) (q (q (w 0x113a00dc1970766 0xbbc26283cd05b2 0xdac09b82cf0292 0xeb40228047094a) (w 0xe5400d802d0362 0xd40c5401b833a 0x20c24784fd015e 0x6641c88015010a)) (q (w 0xd600381970766 0x80c06680e90661 0xa4252824d07ee 0x6c41d68045009a) (w 0x9c00d80350046 0x11ec0008345002a 0x6641ff819d072a 0x661ba80070032))))) (q (q (q (q (w 0x794071801f00cd 0x56c0af82590786 0x121c05e8013017a 0xba00dc071002a) (w 0x2a4024801b00ee 0xa6400884a500a2 0x27c00a848702da 0x82c01580128037)) (q (w 0x2a402e849b02be 0x442528051017a 0x12b40ce8015090e 0x24c133821a803f) (w 0x14e423285110412 0x144054801f0047 0x542438011094a 0x1c00c801b05b6))) (q (q (w 0x2ac00c401f8002 0xeec08081aa804f 0x13c0b480e7049a 0x125c2b4818b02e6) (w 0x6641ff8391002a 0x8c0288029005a 0x30c00d801f08f6 0x1c00083450152)) (q (w 0x121c00884a500a2 0x10200dc0150032 0x11ec017801302be 0x14405e816d0182) (w 0x4400d8487094a 0x5ca009c0150032 0x42c07282890132 0x6641c8814b029a)))) (q (q (q (w 0x140409681b28037 0x5a41268101021a 0x3a40c58173009e 0x19423d8029095a) (w 0xffc1d98013004e 0xd140cc81970722 0x129402880070002 0x6400a84870022)) (q (w 0x2bc0e040018922 0x8cc1418158800f 0xd5c2a282f104f2 0x6741f581930812) (w 0x62c01c81728027 0xee4058801701d2 0x403c4017874a 0x7e00084748033))) (q (q (w 0x8e00f819f0aa5 0x11bc2a285490441 0x6741f58001004f 0x6a015c0230032) (w 0xe9c252401b82be 0x9bc04a805700a6 0x674276800904d6 0xac05b85530046)) (q (w 0x6c1e3847a8047 0x1142d584630922 0x65c1cb801f0aa6 0xae01184b10032) (w 0x9e0ce83eb004d 0xddc1a481b5064d 0xc248801b08f6 0xac0138553008a)))))) (q (q (q (q (q (w 0x5400c80230962 0x165c28340198002 0x129426b83028047 0x2e40048061089a) (w 0xfb41bb402789be 0x67427680268057 0xbe1278444804f 0x12aa01ac5850111)) (q (w 0xbe0ce84ed005e 0x9a01cc19f0171 0xae25880278056 0xc9c01581b70691) (w 0xe4011847b002a 0x11ea015c00108ea 0xdc2013c023004e 0x137c2cd403b80c2))) (q (q (w 0xf42e68086807b 0x12c401580270076 0x600084750072 0x121c0008019005d) (w 0x2342454001802a 0x674276801f0546 0x3cc1b140198002 0xa941514027802a)) (q (w 0x64015c19d09da 0xf4c05c40018002 0xb3c05084ac8033 0xd5c17e857a805f) (w 0x118c02181f48077 0x400f80d5019e 0x5fc02584928003 0xbe017859a807b)))) (q (q (q (w 0x11ea020c15f08f5 0x3dc23d40438246 0x12e09e81268093 0x11ea027c15b08f5) (w 0x40c23d405781de 0x19e25c847a80cb 0x11ea035c50b08f5 0x167c23d407181da)) (q (w 0x1d625a847a80e7 0x4c203cc0f508f5 0x4bc23d407d827a 0x20e09e830480ff) (w 0x11ea042c58d08f5 0x16fc23d408789f2 0x24e269847a8113 0x11ea04ac22f08f5))) (q (q (w 0x2c23d4005800a 0x25e161847a8017 0x11ea011c02308f5 0x44252401b8036) (w 0x9bc15281a28133 0x137c282859b0137 0xe40c983ef0aa6 0x7c0008011017a)) (q (w 0x68c0188444813b 0x27426f859b0196 0xe40c983ef0022 0xc600080bd003e) (w 0x1140f380530b31 0x126c04c80bd0172 0x12b4018801f0002 0x2e4022801a8063))))) (q (q (q (q (w 0x8a00dc0b700ee 0x405e801f0062 0xf440e980688047 0x2dc05c8077008a) (w 0x12b40cb83b90766 0xc425880230922 0x8e00080bd003e 0x7ba018c195089d)) (q (w 0x32c0d1405385aa 0x23400f40698b36 0x118a046c001017a 0x64c20d808d0076) (w 0x405e80390962 0x75a01cc491003e 0x344222403b8b36 0x118c06482fd0076))) (q (q (w 0x7c000801104ca 0x26c20540398072 0x4405e84df0b36 0x64c1f7801f0046) (w 0x5da046c0010072 0x104400c831d014e 0x404c80bd0332 0xe4248801f0046)) (q (w 0xcc00c409b8962 0xd140cd84030036 0x440344019817a 0x2f400c817109be) (w 0xfbc248801f0046 0xe4046809b0326 0x62a000c3750002 0x90c1b240198282)))) (q (q (q (w 0x7e2c281208037 0x222011c1b90001 0x38a019c0010532 0x10c0a1825300ca) (w 0x12b201cc0330002 0x196258810b040a 0x118c034c0bf08e9 0x160028000811b)) (q (w 0x51a031c0630001 0x118c034849b0916 0x64c1f7800500c6 0x9ca002c03900ca) (w 0x53c000409b80d6 0x27e0ee8000813b 0x2021c0430001 0x244000408f811e))) (q (q (w 0x28e0e480008123 0x2045c08b0001 0x73400040a783c2 0x2ae08e80008153) (w 0x2033c0670001 0x13a400040b18a5e 0x30e26e80008183 0x2062c1650001)) (q (w 0xe1c000407980f2 0x1f603e80008197 0x2066c50d0001 0xb7400040cf89fe) (w 0x39629b800081ab 0x2041c0830001 0xabc00040eb864a 0x3be129800081db)))))))) (q (q (q (q (q (q (w 0x2044c0890001 0x24c00040f18232 0x25604a80008127 0x207ac1d10001) (w 0x2c00040a5814a 0x604b80008017 0x1d200bc023002d 0x29c076807900d6)) (q (w 0x5840714023811e 0x1d6055806b81da 0x129424383ad08e9 0x1d403b80a303b2) (w 0xe41938197074a 0x4dc1584079800a 0x26e077809a812f 0x23203cc079000a))) (q (q (w 0x5403c80050046 0x8e2708308800b 0x19614c808900c9 0x25203cc0d508c5) (w 0x13c011406580ca 0x2ac00280ed01c6 0x22604a80650086 0x5c2032c06500e9)) (q (w 0x1614071812100e2 0x22400280d50162 0x1e2038c06501ea 0x196032807100d2) (w 0xbec11b80130795 0xd5c294834b094a 0x101408581b1008a 0x1dc0028475035a)))) (q (q (q (w 0x4e02184b100ca 0xa3410a80410039 0x4c05e847500ba 0x14043401380ca) (w 0xac009c0130072 0xe40fb401d800a 0x14009801d0132 0x34c2cd4005802a)) (q (w 0x2dc022809103f2 0x2c04884a50176 0x1404884bd000a 0x8c004835c8027) (w 0x140098033048e 0x91a00ec0130056 0x137c018402387f2 0x8c252848700a6))) (q (q (w 0xc60058033017a 0x12ac1898285035d 0x8c25884a50062 0x2c019801d017a) (w 0x252009c0050026 0x14009809100ea 0xc9c0518296803b 0x91c00580090176)) (q (w 0x4c00e8039010e 0x4e00e802b000a 0x8a015c005097a 0x137c01d40238126) (w 0x22c2c2800b0063 0x7401580b90046 0x540028013017a 0x11bc21b81f0800b))))) (q (q (q (q (w 0xc22009c47308d6 0x760718057009e 0x121c14280510435 0x12011c4a50956) (w 0xae02181830536 0xce04a80ab00d6 0xe623a8255090d 0x8b2020c2950009)) (q (w 0x13e1a3807f00e6 0x360d880450019 0x4a027c04f0009 0x1fc10c8109001a) (w 0x13c021810b0092 0x104002803300ee 0xe4252400d8056 0x36019800d00ee))) (q (q (w 0x10f201cc08f0119 0x94258829303d6 0xa5c024831d0272 0x101400880050216) (w 0x4c02180a3035a 0xcc01c810b0082 0x36021802b001a 0x5400680850009)) (q (w 0x14055801c801b 0x4c075809a8027 0x4c00080ec8027 0x2ea000c00d000a) (w 0x161401840038006 0xa6c033800b03fe 0x2440458085052a 0x5400680050002)))) (q (q (q (w 0x12ac03d85448003 0x48413782690462 0x118c23a8585017e 0x4d4072819d07d6) (w 0x5f403e817d0532 0x12740fa40058002 0x11d405f846303fa 0x5f4072800508c6)) (q (w 0x3f407380dc800b 0x3a40d683b1038e 0x3a40ba818b009a 0x60425681990722) (w 0x2a4085816708ea 0x4002809f01ea 0x14a424d4005890e 0x11401683ad094a))) (q (q (w 0x1dc0ce83950362 0x11d42438001000a 0x6c41d6818e8017 0x2006c197074a) (w 0x7623a801387ee 0x29c06c808f0149 0x51c013823d05de 0x674276846b01e6)) (q (w 0x960008013093e 0x9e05082cf0289 0x12ac10f80810419 0x8e25281290046) (w 0x1dc0578539004e 0xa4130832d001a 0x9e0058001004a 0x8c40b380190695)))))) (q (q (q (q (q (w 0xee4000822300fa 0x8c0cd8403032e 0xa4130832d06ae 0x3405784b100ee) (w 0x9401381830166 0x682005c0010016 0x11d2006c48b04b6 0x2e00a84870016)) (q (w 0x4400d4019842a 0x102a011c08f0016 0x12c19b80df0456 0xc0410880230306) (w 0x23c03180a7014a 0x2c05e80010032 0x852009c013002a 0x540098005011e))) (q (q (w 0x2b425540058016 0x1404c819d07ca 0x12a002c4750016 0x1f4075817d01c2) (w 0x2f405b80048017 0x12942cd80368027 0x7e0b8801e8033 0x5c4011c1f508c5)) (q (w 0x9600280c70196 0x94048808b003d 0x48200fc0050aee 0x161400c80d102e2) (w 0x94048808b003e 0x7e00a80050002 0x1412012c0050afe 0x32c05d801b006a)))) (q (q (q (w 0x2c012801f000a 0x12aa005c0150002 0x5e41f783b7057a 0x3fc2c284a50b36) (w 0x2c03b80910116 0x4c005c005004a 0x6600a80188027 0x77c22f80c90879)) (q (w 0x1dc00c80d10132 0x44048808b0b0a 0x4002800b0026 0x2e00b8196800b) (w 0x4e04880610449 0xed200cc0bd019d 0x4141154007800e 0x102c10b82bf04ba))) (q (q (w 0xbc0a2401b800a 0x121c23a801d065a 0xfbc006401f802a 0x14e402c808f0742) (w 0x17c252801d0486 0x129a006c59b002a 0x5a012c02f01ae 0x132c0cb8025000e)) (q (w 0x7c00e80050002 0x5c0124007802a 0x740028001032e 0x3400a805f003e) (w 0x166c0e74007800e 0x1404b84a500be 0x5400f8007064e 0x5c0238456800f))))) (q (q (q (q (w 0x40cb8007004a 0x1e00f801d000a 0x2e002800b0001 0x54243800708e9) (w 0x3602280b4800f 0x64c1f785850545 0x5c2bf8006802f 0x1c00280cb0026)) (q (w 0xf400681f88027 0x1c04884a50196 0x161406680910006 0x4c2cd814905de) (w 0xa34001c0070196 0x442c2803a800f 0x1c00c8002801b 0x68c13e85528027))) (q (q (w 0xfbc236859b001a 0xc00885850326 0xe00980070196 0x82003c0510015) (w 0x13c407181630186 0x2e00180db001e 0x59c0ae828f0795 0x384062832b0352)) (q (w 0xc06d80050002 0x12c077400d802a 0xa006c00d0016 0x74000805501a2) (w 0xc9c02d82868027 0x1409b84cb012e 0x8a00bc0130006 0x66009840b04de)))) (q (q (q (w 0x72c00c82ff0181 0x4c002840b04fe 0x2403784c48033 0x3c13f85110396) (w 0xc06d80050ae6 0x1400640098026 0xee40048327094a 0x5c0008019032e)) (q (w 0x360468015090e 0x27402583bf079d 0x29c07880630732 0xc06d80050002) (w 0x6d2004c009001a 0x3600480130036 0x4c001805b0a51 0x11d400384ac802f))) (q (q (w 0x5c252800d090e 0x105c0364007802a 0xfc14b8083069e 0x2c278809d01de) (w 0x2e053800f0b62 0x44005808d000d 0x406d8009000e 0x160098003000a)) (w 0x3fc00284510001 0x6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573322 : (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) p2573322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h48 h55 h59 h60 h61 h62 h67 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u96 (R Z1653 u95 95) 96),Z3801,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z631,Z2064,Z4039,Z631⟩,⟨(R u18 Z985 18),Z2364,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1288,(R u63 Z3246 63),Z1288,Z1288⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u34 Z1810 34),Z3880,(R (R Z298 u66 66) u69 69)⟩,⟨Z718,(R u34 Z2125 34),Z4119,Z718⟩,⟨Z1058,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),Z3460,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z498,Z1886,Z3913,Z498⟩,⟨Z782,(R Z2196 u59 59),Z782,Z782⟩,⟨(R u7 Z1141 7),(R u56 Z2653 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1470 u61 61),Z3594,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u67 Z556 67),Z1958,Z3955,(R u67 Z556 67)⟩,⟨(R u82 Z910 82),(R Z2300 u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1222 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1529 96),Z3716,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1746,Z3826,(R u67 (R u65 Z129 65) 67)⟩,⟨Z643,Z2083,Z4053,Z643⟩,⟨(R u82 Z1012 82),(R u63 (R u48 Z2392 48) 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1306 18),Z3321,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u7 Z314 7),(R u98 Z1836 98),Z3884,(R u7 Z314 7)⟩,⟨Z724,(R u98 Z2148 98),Z4128,Z724⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1394,Z3495,Z1394,Z1394⟩⟩,⟨⟨Z519,(R u34 Z1906 34),Z3919,Z519⟩,⟨(R u48 Z792 48),(R (R Z2219 u111 111) u123 123),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,Z3620,Z1490,Z1490⟩⟩,⟨⟨Z594,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3965,Z594⟩,⟨Z935,(R (R Z2325 u111 111) u125 125),Z935,Z935⟩,⟨Z1236,(R (R Z2938 u59 59) u61 61),Z1236,Z1236⟩,⟨(R u63 Z1566 63),Z3735,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨Z184,Z1778,Z3837,Z184⟩,⟨Z660,Z2093,(R (R Z4063 u60 60) u124 124),Z660⟩,⟨Z1037,(R u63 Z2401 63),Z1037,Z1037⟩,⟨(R u82 Z1323 82),Z3333,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u7 Z362 7),Z1852,Z3896,(R u7 Z362 7)⟩,⟨Z747,(R u98 Z2157 98),(R (R Z4160 u60 60) u124 124),Z747⟩,⟨(R u82 Z1107 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1426 96),Z3540,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z531,(R u34 Z1922 34),Z3929,Z531⟩,⟨Z808,(R u48 Z2224 48),Z808,Z808⟩,⟨Z1182,(R (R Z2747 u119 119) u125 125),Z1182,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z3651,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z614,(R u48 Z2013 48),Z3975,Z614⟩,⟨(R u67 Z951 67),(R u62 (R u48 Z2332 48) 62),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R Z1260 u17 17),(R (R Z2964 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u63 Z1572 63),Z3759,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u67 Z1792 67),Z3866,(R u7 (R u1 Z206 1) 7)⟩,⟨Z694,(R (R Z2114 u73 73) u97 97),Z4109,Z694⟩,⟨(R Z1044 u17 17),(R (R u48 Z2459 48) u64 64),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1364 u59 59),Z3341,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1874 u33 33),Z3902,(R u1 Z423 1)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z2174,(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,Z3579,Z1447,Z1447⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z1942 98),Z3940,(R u67 Z546 67)⟩,⟨(R u96 Z817 96),Z2258,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1210 96),(R u56 Z2757 56),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u62 Z1510 62),Z3686,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z621,(R u56 (R u48 Z2028 48) 56),Z4023,Z621⟩,⟨(R u67 Z963 67),(R u62 (R u48 Z2343 48) 62),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1274,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1274,Z1274⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3763,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3803,(R u67 (R u65 Z116 65) 67)⟩,⟨Z632,Z2065,Z4040,Z632⟩,⟨(R u82 Z997 82),(R u63 (R u48 Z2385 48) 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1290 18),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1826 98),Z3881,(R u7 Z308 7)⟩,⟨Z719,(R u34 Z2131 34),Z4121,Z719⟩,⟨Z1064,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1064,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),Z3465,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1892,Z3915,(R (R Z510 u66 66) u73 73)⟩,⟨(R u48 Z784 48),Z2198,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R Z1151 u55 55),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1471 u61 61),Z3595,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z557,(R u7 Z1962 7),(R (R Z3959 u60 60) u124 124),Z557⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2307,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1225 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1532,Z3719,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1763,Z3829,(R u67 (R u65 Z130 65) 67)⟩,⟨Z647,(R Z2086 u33 33),Z4054,Z647⟩,⟨Z1023,(R u63 Z2394 63),Z1023,Z1023⟩,⟨(R u82 Z1316 82),Z3323,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 Z315 7),(R u98 Z1837 98),Z3885,(R u7 Z315 7)⟩,⟨(R u7 Z726 7),(R u98 Z2151 98),(R (R Z4131 u60 60) u124 124),(R u7 Z726 7)⟩,⟨(R u18 Z1081 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1420 u32 32) u60 60),Z3505,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩⟩,⟨⟨Z522,(R u34 Z1911 34),Z3923,Z522⟩,⟨(R u48 Z795 48),(R (R Z2221 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3632,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z595,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3969,Z595⟩,⟨(R (R Z940 u3 3) u17 17),(R (R Z2326 u111 111) u125 125),(R (R Z940 u3 3) u17 17),(R (R Z940 u3 3) u17 17)⟩,⟨Z1247,Z2958,Z1247,Z1247⟩,⟨(R u63 Z1568 63),Z3739,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨Z185,Z1789,Z3848,Z185⟩,⟨(R (R Z665 u69 69) u73 73),Z2096,Z4103,(R (R Z665 u69 69) u73 73)⟩,⟨Z1038,(R u48 Z2448 48),Z1038,Z1038⟩,⟨(R u82 Z1329 82),Z3335,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1860,Z3897,(R Z400 u71 71)⟩,⟨Z751,(R u98 Z2160 98),(R (R Z4165 u60 60) u124 124),Z751⟩,⟨(R u82 Z1108 82),Z2623,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1428,Z3543,Z1428,Z1428⟩⟩,⟨⟨(R u67 Z543 67),(R u98 Z1932 98),Z3930,(R u67 Z543 67)⟩,⟨(R u96 Z809 96),(R u48 Z2228 48),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u56 Z1186 56),(R (R Z2748 u119 119) u125 125),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1500,Z3661,Z1500,Z1500⟩⟩,⟨⟨Z616,(R u56 (R u48 Z2019 48) 56),Z3976,Z616⟩,⟨(R u67 Z960 67),(R u48 Z2333 48),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1262,(R (R Z2989 u50 50) u60 60),Z1262,Z1262⟩,⟨(R u63 Z1573 63),Z3760,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z1799,Z3873,(R u7 (R u1 Z207 1) 7)⟩,⟨Z695,(R (R Z2115 u73 73) u97 97),(R (R Z4112 u60 60) u124 124),Z695⟩,⟨(R Z1046 u17 17),(R (R u48 Z2460 48) u64 64),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1366 u59 59),Z3385,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1875 u33 33),Z3906,(R u1 Z424 1)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z2191 u59 59),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1455,Z3586,Z1455,Z1455⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z1943 98),Z3949,(R u67 Z547 67)⟩,⟨(R u96 Z820 96),Z2276,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1213 96),Z2789,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u62 Z1519 62),Z3703,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z622,(R u56 (R u48 Z2031 48) 56),(R (R Z4032 u60 60) u124 124),Z622⟩,⟨(R u18 Z972 18),(R u48 Z2344 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3773,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u98 Z1739 98),Z3806,(R u67 (R u65 Z117 65) 67)⟩,⟨Z634,Z2076,Z4044,Z634⟩,⟨(R u82 Z1000 82),(R u63 (R u48 Z2388 48) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z3317,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1827 98),Z3882,(R u7 Z309 7)⟩,⟨Z720,(R u34 Z2137 34),(R (R Z4122 u60 60) u124 124),Z720⟩,⟨(R (R Z1070 u69 69) u81 81),Z2525,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3467,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R (R Z1901 u69 69) u97 97),(R (R Z3916 u60 60) u124 124),Z512⟩,⟨(R u48 Z786 48),Z2211,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨Z1156,Z2700,Z1156,Z1156⟩,⟨(R Z1473 u61 61),Z3596,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u67 Z558 67),(R u7 Z1965 7),Z3963,(R u67 Z558 67)⟩,⟨Z917,Z2320,Z917,Z917⟩,⟨(R Z1231 u120 120),Z2912,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u96 Z1538 96),Z3722,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),(R (R Z1769 u3 3) u33 33),Z3830,(R (R u67 Z139 67) u71 71)⟩,⟨Z648,(R Z2089 u33 33),Z4055,Z648⟩,⟨Z1025,(R u63 Z2396 63),Z1025,Z1025⟩,⟨(R u82 Z1319 82),Z3325,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u7 Z320 7),(R u98 Z1839 98),Z3886,(R u7 Z320 7)⟩,⟨(R u7 Z729 7),(R u98 Z2152 98),(R (R Z4156 u60 60) u124 124),(R u7 Z729 7)⟩,⟨(R u18 Z1087 18),Z2594,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1421 96),Z3517,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z524,(R u34 Z1916 34),Z3924,Z524⟩,⟨Z805,(R (R Z2222 u111 111) u123 123),Z805,Z805⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3639,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z612,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3970,Z612⟩,⟨(R u67 Z949 67),(R (R Z2328 u111 111) u125 125),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1248,(R (R Z2959 u123 123) u125 125),Z1248,Z1248⟩,⟨(R u63 Z1569 63),Z3756,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u67 Z1790 67),Z3854,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z669 u69 69) u73 73),Z2102,Z4104,(R (R Z669 u69 69) u73 73)⟩,⟨Z1039,(R (R u48 Z2456 48) u64 64),Z1039,Z1039⟩,⟨Z1341,Z3337,Z1341,Z1341⟩⟩,⟨⟨(R Z404 u71 71),Z1866,Z3900,(R Z404 u71 71)⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z2161 98),(R (R Z771 u71 71) u95 95),(R (R Z771 u71 71) u95 95)⟩,⟨(R u82 Z1109 82),Z2636,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1432 96),Z3560,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z544,(R u98 Z1936 98),Z3934,Z544⟩,⟨(R u96 Z811 96),(R u48 Z2230 48),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u56 Z1189 56),(R (R Z2752 u119 119) u125 125),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u62 Z1507 62),Z3665,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z617,(R u48 Z2020 48),(R (R Z3979 u60 60) u124 124),Z617⟩,⟨Z961,(R u62 (R u48 Z2341 48) 62),Z961,Z961⟩,⟨Z1265,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1265,Z1265⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3761,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨Z287,(R u34 Z1800 34),Z3874,Z287⟩,⟨Z705,(R u34 Z2119 34),Z4114,Z705⟩,⟨Z1051,Z2488,Z1051,Z1051⟩,⟨(R Z1367 u59 59),Z3445,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z426 1),Z1880,Z3908,(R u1 Z426 1)⟩,⟨Z777,(R Z2193 u59 59),Z777,Z777⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),Z1129,Z1129⟩,⟨Z1464,Z3589,Z1464,Z1464⟩⟩,⟨⟨Z548,(R u98 Z1944 98),Z3950,Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2297 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1214,Z1214⟩,⟨(R u96 Z1527 96),Z3704,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z628,Z2041,Z4034,Z628⟩,⟨(R u18 Z981 18),(R u62 (R u48 Z2345 48) 62),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3774,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3823,(R u67 (R u65 Z128 65) 67)⟩,⟨Z639,Z2077,(R (R Z4048 u60 60) u124 124),Z639⟩,⟨(R u82 Z1009 82),(R u63 (R u48 Z2390 48) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),Z3318,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1828 98),Z3883,(R u7 Z310 7)⟩,⟨Z721,(R u98 Z2145 98),Z4127,Z721⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3488,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R (R Z1903 u69 69) u97 97),Z3918,Z518⟩,⟨(R u48 Z790 48),(R (R Z2217 u111 111) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2721 u55 55) u61 61),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1481,Z3613,Z1481,Z1481⟩⟩,⟨⟨(R Z561 u73 73),(R Z1979 u55 55),Z3964,(R Z561 u73 73)⟩,⟨Z922,(R (R Z2323 u111 111) u125 125),Z922,Z922⟩,⟨Z1235,(R (R Z2934 u59 59) u61 61),Z1235,Z1235⟩,⟨(R u96 Z1540 96),Z3733,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1777,Z3831,(R u67 Z172 67)⟩,⟨Z654,Z2091,Z4059,Z654⟩,⟨Z1032,(R u63 Z2398 63),Z1032,Z1032⟩,⟨(R u82 Z1322 82),Z3327,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),(R u98 Z1841 98),Z3895,(R u7 (R Z323 u3 3) 7)⟩,⟨(R u7 Z735 7),(R u98 Z2154 98),Z4159,(R u7 Z735 7)⟩,⟨(R u82 Z1103 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1425 96),Z3524,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z528,(R u34 Z1918 34),Z3928,Z528⟩,⟨(R u96 Z806 96),Z2223,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2745,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3641,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z613,Z2011,Z3971,Z613⟩,⟨Z950,Z2329,Z950,Z950⟩,⟨Z1251,(R (R Z2960 u123 123) u125 125),Z1251,Z1251⟩,⟨(R u63 Z1571 63),Z3758,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u67 Z1791 67),Z3861,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2112 u73 73) u97 97),Z4108,(R (R Z670 u69 69) u73 73)⟩,⟨Z1043,(R (R u48 Z2458 48) u64 64),Z1043,Z1043⟩,⟨(R Z1363 u59 59),Z3339,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1872,Z3901,(R u1 Z408 1)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z2170,(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1437 96),Z3575,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z545,(R u98 Z1937 98),(R (R Z3938 u60 60) u124 124),Z545⟩,⟨(R u96 Z815 96),Z2253,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u56 Z1192 56),(R u62 (R u56 Z2755 56) 62),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u62 Z1509 62),Z3670,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨Z618,(R u56 (R u48 Z2025 48) 56),Z4018,Z618⟩,⟨(R u67 Z962 67),(R u48 Z2342 48),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1268,(R u62 Z3195 62),Z1268,Z1268⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3762,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1801 34),Z3875,(R (R Z296 u66 66) u69 69)⟩,⟨Z714,(R u34 Z2122 34),Z4118,Z714⟩,⟨Z1053,Z2499,Z1053,Z1053⟩,⟨Z1369,Z3456,Z1369,Z1369⟩⟩,⟨⟨Z497,Z1881,Z3912,Z497⟩,⟨(R u48 Z781 48),(R Z2195 u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u7 Z1132 7),Z2647,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1469 u61 61),Z3591,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u67 Z555 67),(R u98 Z1948 98),Z3951,(R u67 Z555 67)⟩,⟨(R u82 Z906 82),(R Z2299 u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1216 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1528 96),Z3706,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z630,Z2044,Z4038,Z630⟩,⟨(R u18 Z983 18),Z2362,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3787,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573322 ok2573322)
