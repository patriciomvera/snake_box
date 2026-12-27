import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2571626 : Store4 := (node (node (node (node (node (lf 155655) (lf 1414163272303001626) (lf 3506491) (lf 155655)) (node (lf 1237015) (lf 14832738507) (lf 131953610063926) (lf 1237015)) (node (lf 8117414157133615939732) (lf 1135028616763703452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7315234859) (lf 133605831098546) (lf 7315234859) (lf 7315234859))) (node (node (lf 10268778631) (lf 68723570860061) (lf 3539291) (lf 10268778631)) (node (lf 12282224791) (lf 16309182611) (lf 128657491050586) (lf 12282224791)) (node (lf 35736342749213) (lf 15235342503) (lf 35736342749213) (lf 35736342749213)) (node (lf 62126769446929) (lf 136905574121688) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1171471) (lf 106115490054304) (lf 3219847) (lf 1171471)) (node (lf 32437673615379) (lf 122060287918278) (lf 32437673615379) (lf 32437673615379)) (node (lf 106113677893777) (lf 1071986469458690250) (lf 106113677893777) (lf 106113677893777)) (node (lf 133053390676114) (lf 139104060407996) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 720655664502898824) (lf 860233) (lf 86871887822876) (lf 720655664502898824)) (node (lf 102815008776331) (lf 8191345281055680184474) (lf 102815008776331) (lf 102815008776331)) (node (lf 1450151) (lf 1958095) (lf 1450151) (lf 1450151)) (node (lf 35737953558553) (lf 3178789) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1204363) (lf 103916399648923) (lf 3473729) (lf 1204363)) (node (lf 100615582834835) (lf 15906480269) (lf 119859653066816) (lf 100615582834835)) (node (lf 1288047087694594070) (lf 14967070879) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1360113478899417126) (lf 136905641320661) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 11476770955) (lf 139100906021021) (lf 3342697) (lf 11476770955)) (node (lf 84122774184073) (lf 14832836821) (lf 2031736) (lf 84122774184073)) (node (lf 18143888220177) (lf 130857454583974) (lf 18143888220177) (lf 18143888220177)) (node (lf 132504104607919) (lf 136904768684216) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 43433863667727) (lf 1679561) (lf 3539325) (lf 43433863667727)) (node (lf 50031738740763) (lf 122059885166742) (lf 50031738740763) (lf 50031738740763)) (node (lf 19596214316) (lf 1941613) (lf 19596214316) (lf 19596214316)) (node (lf 3825655847) (lf 3195139) (lf 3825655847) (lf 3825655847))) (node (node (lf 10403094675) (lf 1044953874296258696) (lf 105563719991326) (lf 10403094675)) (node (lf 120409073868939) (lf 1810525) (lf 120409073868939) (lf 120409073868939)) (node (lf 1450121) (lf 1085498367919587504) (lf 1450121) (lf 1450121)) (node (lf 12953526455) (lf 3326245) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 2617434119) (lf 846779546229620890) (lf 3211591) (lf 2617434119)) (node (lf 100615582834823) (lf 1071978770998018190) (lf 136352327729216) (lf 100615582834823)) (node (lf 8191075032088930599054) (lf 1859683) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1071953480082866342) (lf 138554908754132) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 13624270987) (lf 1581121) (lf 3506539) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 14967054547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 16712081641) (lf 88521357631641) (lf 88521357631641)) (node (lf 16174686353) (lf 1711436585662906428) (lf 16174686353) (lf 16174686353))) (node (node (lf 87420906365063) (lf 1630279) (lf 105562780467216) (lf 87420906365063)) (node (lf 120407194837147) (lf 14564270233) (lf 120407194837147) (lf 120407194837147)) (node (lf 1433767) (lf 138554573168874) (lf 1433767) (lf 1433767)) (node (lf 3691307031) (lf 3547567) (lf 3691307031) (lf 3691307031))) (node (node (lf 12013756563) (lf 113813212455051) (lf 136350046027806) (lf 12013756563)) (node (lf 121506840682651) (lf 121510733455517) (lf 121506840682651) (lf 121506840682651)) (node (lf 1908873) (lf 134706483716307) (lf 1908873) (lf 1908873)) (node (lf 16711622839) (lf 3408175) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 13355835527) (lf 35738222026797) (lf 3359067) (lf 13355835527)) (node (lf 10671546515) (lf 16309199059) (lf 131955220676686) (lf 10671546515)) (node (lf 999886538786652302) (lf 15638225095) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 62125695688749) (lf 942135) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 7453250302387237781643) (lf 1441187618644951072) (lf 3457393) (lf 7453250302387237781643)) (node (lf 1269787) (lf 14564253847) (lf 1269787) (lf 1269787)) (node (lf 106113677910169) (lf 1630362445917470794) (lf 106113677910169) (lf 106113677910169)) (node (lf 133603213631667) (lf 139104127525053) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113810124955783) (lf 1695943) (lf 128652524994576) (lf 113810124955783)) (node (lf 120407060603019) (lf 1558296054712647706) (lf 120407060603019) (lf 120407060603019)) (node (lf 100617059360903) (lf 16175194319) (lf 100617059360903) (lf 100617059360903)) (node (lf 101167352135830) (lf 3408159) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 86321931657363) (lf 1053955576194228362) (lf 131953073193006) (lf 86321931657363)) (node (lf 103914386137229) (lf 139103053717661) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816082649227) (lf 134156727894226) (lf 102816082649227) (lf 102816082649227)) (node (lf 136902151184537) (lf 3162419) (lf 136902151184537) (lf 136902151184537))))) (node (node (node (node (lf 141838208024582) (lf 1414163272302936090) (lf 3522875) (lf 141838208024582)) (node (lf 17044108140551) (lf 15906480331) (lf 113262180548666) (lf 17044108140551)) (node (lf 8117414157133615939724) (lf 1135028616763637916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094042157) (lf 2007157) (lf 4094042157) (lf 4094042157))) (node (node (lf 10268844169) (lf 68723839311901) (lf 3318163) (lf 10268844169)) (node (lf 12282159239) (lf 1089990970819895442) (lf 1917034) (lf 12282159239)) (node (lf 18144022437905) (lf 130857454813382) (lf 18144022437905) (lf 18144022437905)) (node (lf 12953460911) (lf 136905574121656) (lf 12953460911) (lf 12953460911))) (node (node (lf 25840603766799) (lf 106115489988768) (lf 3375485) (lf 25840603766799)) (node (lf 50029859659795) (lf 122060287918230) (lf 50029859659795) (lf 50029859659795)) (node (lf 106113677861009) (lf 1071986469458690218) (lf 106113677861009) (lf 106113677861009)) (node (lf 4094074931) (lf 1958111) (lf 4094074931) (lf 4094074931))) (node (node (lf 792713258540826760) (lf 14564270279) (lf 119857237147676) (lf 792713258540826760)) (node (lf 120407194820747) (lf 999920078253867162) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515687) (lf 1958063) (lf 1515687) (lf 1515687)) (node (lf 66524816023607) (lf 3195173) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 9799024774) (lf 103366643826858) (lf 3506497) (lf 9799024774)) (node (lf 10268893331) (lf 1062970472097464460) (lf 1572928) (lf 10268893331)) (node (lf 1288047087694594062) (lf 1827023) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1360113478899417102) (lf 139104664576213) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 13624254603) (lf 139101174472861) (lf 3359083) (lf 13624254603)) (node (lf 101715094462601) (lf 16443449557) (lf 2064508) (lf 101715094462601)) (node (lf 35736342732825) (lf 130857051930790) (lf 35736342732825) (lf 35736342732825)) (node (lf 132503030849681) (lf 2072701) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 87420906365067) (lf 1745097) (lf 3383707) (lf 87420906365067)) (node (lf 87421711769747) (lf 16711885013) (lf 87421711769747) (lf 87421711769747)) (node (lf 1368103) (lf 68727060930667) (lf 1368103) (lf 1368103)) (node (lf 3825655831) (lf 3350935) (lf 3825655831) (lf 3825655831))) (node (node (lf 10403111059) (lf 1663051) (lf 113260301500446) (lf 10403111059)) (node (lf 8043492070650799079562) (lf 68725718605853) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1908913) (lf 132507124990128) (lf 1908913) (lf 1908913)) (node (lf 106115288719513) (lf 3162407) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 10134560903) (lf 102816283967642) (lf 3293511) (lf 10134560903)) (node (lf 10268893319) (lf 7583948877) (lf 119860592590926) (lf 10268893319)) (node (lf 999887088878043286) (lf 16309379299) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1071953480082866318) (lf 138555110105300) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 11476885643) (lf 1441187618913452080) (lf 3539307) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 14564352151) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 88521357631633) (lf 1974505) (lf 88521357631633) (lf 88521357631633)) (node (lf 1466419) (lf 1711436585126035516) (lf 1466419) (lf 1466419))) (node (node (lf 96217938927759) (lf 179225227747334) (lf 113259361976336) (lf 96217938927759)) (node (lf 102814874558611) (lf 16711884953) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282290311) (lf 131957302051020) (lf 12282290311) (lf 12282290311)) (node (lf 101717107957911) (lf 3383707) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 14161240211) (lf 120410282221707) (lf 105564793733166) (lf 14161240211)) (node (lf 103914386186389) (lf 139103053766861) (lf 103914386186389) (lf 103914386186389)) (node (lf 1400875) (lf 134706483716275) (lf 1400875) (lf 1400875)) (node (lf 136901614297241) (lf 3457327) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 11208417415) (lf 35738222026781) (lf 3391835) (lf 11208417415)) (node (lf 12282159251) (lf 14295916691) (lf 136353267253326) (lf 12282159251)) (node (lf 1318945) (lf 15637995687) (lf 1318945) (lf 1318945)) (node (lf 35737416622097) (lf 2039929) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 106115288670369) (lf 3482023) (lf 86321394720907)) (node (lf 32437673631771) (lf 14967005383) (lf 32437673631771) (lf 32437673631771)) (node (lf 106113677910161) (lf 1630362445917470762) (lf 106113677910161) (lf 106113677910161)) (node (lf 133602945163411) (lf 139104597410012) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113811198828687) (lf 13893165191) (lf 131951059927056) (lf 113811198828687)) (node (lf 120409073885339) (lf 1558296054712582170) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282355879) (lf 16175194287) (lf 12282355879) (lf 12282355879)) (node (lf 101167352037526) (lf 3473695) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 117108525703317) (lf 1053962173263995018) (lf 105565330604086) (lf 117108525703317)) (node (lf 121508719730837) (lf 139103053652125) (lf 121508719730837) (lf 121508719730837)) (node (lf 129205167022219) (lf 134156727894194) (lf 129205167022219) (lf 129205167022219)) (node (lf 16711622809) (lf 3359035) (lf 16711622809) (lf 16711622809))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 3375425) (lf 1138823)) (node (lf 30238650343447) (lf 15906611405) (lf 1523770) (lf 30238650343447)) (node (lf 8117414157133615890572) (lf 1827035) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 68727329169461) (lf 7315365933) (lf 7315365933))) (node (node (lf 110511187435657) (lf 106115557187741) (lf 3514795) (lf 110511187435657)) (node (lf 6715326495144419672198) (lf 14832804051) (lf 1966192) (lf 6715326495144419672198)) (node (lf 35736342749209) (lf 130857454813350) (lf 35736342749209) (lf 35736342749209)) (node (lf 16174686383) (lf 136905573990584) (lf 16174686383) (lf 16174686383))) (node (node (lf 43432789811215) (lf 106115221553312) (lf 3391869) (lf 43432789811215)) (node (lf 32437673615371) (lf 118761350283414) (lf 32437673615371) (lf 32437673615371)) (node (lf 864779649745649816) (lf 1062978719843958954) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1499191) (lf 1949918) (lf 1499191) (lf 1499191))) (node (node (lf 792721505079378060) (lf 15638012103) (lf 1277980) (lf 792721505079378060)) (node (lf 120409073901723) (lf 999920078253801626) (lf 120409073901723) (lf 120409073901723)) (node (lf 1908903) (lf 1657386792527921200) (lf 1908903) (lf 1908903)) (node (lf 35737953542169) (lf 3227941) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 1105927) (lf 103366643826842) (lf 3522881) (lf 1105927)) (node (lf 100615985504407) (lf 1504245711217672206) (lf 128655746220096) (lf 100615985504407)) (node (lf 1288047087694561294) (lf 1826975) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1360113478899384334) (lf 138555110105330) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 105565801365660) (lf 3391851) (lf 10403045515)) (node (lf 119307280507017) (lf 16443482325) (lf 136355548954736) (lf 119307280507017)) (node (lf 35736342732817) (lf 1908841) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953460881) (lf 1711436585663037532) (lf 12953460881) (lf 12953460881))) (node (node (lf 96216999387275) (lf 1745101) (lf 86871082516496) (lf 96216999387275)) (node (lf 87421711769739) (lf 14564368537) (lf 87421711769739) (lf 87421711769739)) (node (lf 161631833481222) (lf 13429788191944845393964) (lf 161631833481222) (lf 161631833481222)) (node (lf 3691405351) (lf 3482023) (lf 3691405351) (lf 3691405351))) (node (node (lf 12013723795) (lf 58829979639883) (lf 1294366) (lf 12013723795)) (node (lf 8043618171440365453450) (lf 68725718556701) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515657) (lf 132507124957360) (lf 1515657) (lf 1515657)) (node (lf 136902151184567) (lf 3211559) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 3457359) (lf 10134610055)) (node (lf 12282175639) (lf 7583948817) (lf 1687630) (lf 12282175639)) (node (lf 999887088878043278) (lf 16242262243) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1071953480082833550) (lf 991347) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 13624369291) (lf 1441187618913452064) (lf 3244397) (lf 13624369291)) (node (lf 7969822190145161576584) (lf 14967054535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106113677910173) (lf 16712016073) (lf 106113677910173) (lf 106113677910173)) (node (lf 11289920813158069854226) (lf 139104664527069) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 113810124972175) (lf 1646791) (lf 119856431841296) (lf 113810124972175)) (node (lf 120407060603027) (lf 1117012018828214424) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499303) (lf 138554371817676) (lf 1499303) (lf 1499303)) (node (lf 100617327796375) (lf 3211543) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14161436819) (lf 120410416439435) (lf 113261375242286) (lf 14161436819)) (node (lf 121508719730843) (lf 121510733389981) (lf 121508719730843) (lf 121508719730843)) (node (lf 32438747504683) (lf 134706483585203) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953526425) (lf 3506479) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 13355901063) (lf 68723839311931) (lf 3473755) (lf 13355901063)) (node (lf 100615985488007) (lf 16309248211) (lf 138552290541646) (lf 100615985488007)) (node (lf 18144022470681) (lf 16040878279) (lf 18144022470681) (lf 18144022470681)) (node (lf 62126769446959) (lf 136905641238745) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 869298094524989600) (lf 3252619) (lf 112710479093899)) (node (lf 50029859676187) (lf 14967005335) (lf 50029859676187) (lf 50029859676187)) (node (lf 88521223381137) (lf 1630362445917274154) (lf 88521223381137) (lf 88521223381137)) (node (lf 133603213598867) (lf 139104597409980) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7600842263877932630150) (lf 1630343) (lf 113259898847256) (lf 7600842263877932630150)) (node (lf 102815008776339) (lf 1558295504352788506) (lf 102815008776339) (lf 102815008776339)) (node (lf 11745419399) (lf 1958123) (lf 11745419399) (lf 11745419399)) (node (lf 100617260679318) (lf 3490079) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 116558434312338) (lf 1053962173398212746) (lf 113261912113206) (lf 116558434312338)) (node (lf 6936696433977169445004) (lf 1135028616763703500) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128654538793098) (lf 134156727763122) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531963) (lf 3391803) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 103916399648939) (lf 3408193) (lf 1204359)) (node (lf 10256632912558071889926) (lf 14832738445) (lf 113262583201856) (lf 10256632912558071889926)) (node (lf 1302559) (lf 14967070927) (lf 1302559) (lf 1302559)) (node (lf 1433647) (lf 139104933028083) (lf 1433647) (lf 1433647))) (node (node (lf 10403029131) (lf 139101174472891) (lf 3309929) (lf 10403029131)) (node (lf 1253401) (lf 16443416787) (lf 1982578) (lf 1253401)) (node (lf 35736342749201) (lf 127558517047462) (lf 35736342749201) (lf 35736342749201)) (node (lf 106114751783057) (lf 1121530463204868280) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 178126521466952) (lf 3416479) (lf 43433863553039)) (node (lf 50029859659787) (lf 122060287819926) (lf 50029859659787) (lf 50029859659787)) (node (lf 864779649611399312) (lf 1071985919098699946) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 3825655859) (lf 3162371) (lf 3825655859) (lf 3825655859))) (node (node (lf 792721505079361672) (lf 15638143177) (lf 100066161770526) (lf 792721505079361672)) (node (lf 120409073868947) (lf 999919527894007962) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 132507124990184) (lf 1515697) (lf 1515697)) (node (lf 66524816023577) (lf 3309861) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 2617368583) (lf 103366643761306) (lf 3195205) (lf 2617368583)) (node (lf 10671562903) (lf 1071978770998051014) (lf 131954281152576) (lf 10671562903)) (node (lf 88521357615247) (lf 14966972575) (lf 88521357615247) (lf 88521357615247)) (node (lf 1360112928808026126) (lf 136355885498580) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 138551351550138) (lf 3457387) (lf 11476787339)) (node (lf 119307280490633) (lf 14832803989) (lf 119307280490633) (lf 119307280490633)) (node (lf 35736342700049) (lf 197920146923592) (lf 35736342700049) (lf 35736342700049)) (node (lf 16174817457) (lf 1711436585663037500) (lf 16174817457) (lf 16174817457))) (node (node (lf 113809185431691) (lf 14228750536) (lf 95667175669776) (lf 113809185431691)) (node (lf 102815008792731) (lf 16711885001) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282355879) (lf 139104127639757) (lf 12282355879) (lf 12282355879)) (node (lf 3691405335) (lf 3514795) (lf 3691405335) (lf 3691405335))) (node (node (lf 14161207443) (lf 120410416455883) (lf 128653464518686) (lf 14161207443)) (node (lf 8043618172539877081226) (lf 139103053766869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1908921) (lf 1990771) (lf 1908921) (lf 1908921)) (node (lf 12416639129) (lf 3359023) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 11208351879) (lf 35738222026805) (lf 3490127) (lf 11208351879)) (node (lf 100615985488019) (lf 1728595) (lf 128656685744206) (lf 100615985488019)) (node (lf 999887088878010510) (lf 16040927459) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1450033) (lf 991287) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 1441187618913386528) (lf 3408241) (lf 13624500363)) (node (lf 7969822190145161560200) (lf 14967054487) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 88521357598865) (lf 2040041) (lf 88521357598865) (lf 88521357598865)) (node (lf 102816619585683) (lf 139104664395965) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 113810124955787) (lf 13490512007) (lf 1179664) (lf 113810124955787)) (node (lf 102814874558603) (lf 1558296054712647754) (lf 102814874558603) (lf 102814874558603)) (node (lf 1368199) (lf 1974511) (lf 1368199) (lf 1368199)) (node (lf 101167352135846) (lf 3359007) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7748434236364146507923) (lf 981897982156300426) (lf 1425454) (lf 7748434236364146507923)) (node (lf 121508719763613) (lf 139103053766813) (lf 121508719763613) (lf 121508719763613)) (node (lf 58827831894059) (lf 133605898215603) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711688377) (lf 3522863) (lf 16711688377) (lf 16711688377)))) (node (node (node (lf 84122371432583) (lf 33539064504349) (lf 3490139) (lf 84122371432583)) (node (lf 10671546503) (lf 14698569875) (lf 1785946) (lf 10671546503)) (node (lf 18144022470673) (lf 16040878247) (lf 18144022470673) (lf 18144022470673)) (node (lf 62125695688721) (lf 136905641107641) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 106115490054320) (lf 3187075) (lf 112710479126669)) (node (lf 50031738724379) (lf 14966907031) (lf 50031738724379) (lf 50031738724379)) (node (lf 106113677893785) (lf 1630361895557480490) (lf 106113677893785) (lf 106113677893785)) (node (lf 102266796662930) (lf 139104597278908) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 6493974569610265067656) (lf 598087) (lf 1245208) (lf 6493974569610265067656)) (node (lf 120407194820755) (lf 999920078253867210) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282290311) (lf 16040943791) (lf 12282290311) (lf 12282290311)) (node (lf 1515577) (lf 3522847) (lf 1515577) (lf 1515577))) (node (node (lf 116558702747794) (lf 1679437) (lf 1490998) (lf 116558702747794)) (node (lf 8117288054694580748428) (lf 995415378645057692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128655344099466) (lf 1099011914909499570) (lf 128655344099466) (lf 128655344099466)) (node (lf 1414163272303001642) (lf 3473723) (lf 1414163272303001642) (lf 1414163272303001642))))))
set_option maxRecDepth 65536 in
private def p2571626 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da257c29d0581 0x11ca258c457033e 0x11420cfc19f0342 0x67e0cf844f033a) (w 0x10140d0c44b07ad 0x1012228c109089f 0x32408444738896 0x10361e8840c8967)) (q (w 0xf7411c83cf0815 0x12de00a8290896b 0xc8a25cc0c90909 0xb4412744bb8626) (w 0x12fe22583ee897b 0xfba1fdc44b07f5 0x77c0ec44c188e6 0x131612c828e8987))) (q (q (w 0xf7a263c28b049d 0x5cc10743df87a2 0xfbc085818b0172 0x8e21ebc3d307ae) (w 0x10ec1ed43ef833a 0x32408544c987e6 0x13360bb818a8997 0x2a093c12708ad)) (q (w 0x10fc1fc44cf837a 0x6d60a481b507c2 0x8ca1fcc0a10231 0x132408544d1843a) (w 0x13561fd840489a7 0xea226bc15b0649 0xe1c1be44d985a6 0x8dc227810c89b7)))) (q (q (q (w 0x13760478116889f 0x105a20ac43b0829 0x111c2034417884a 0x112c20c44df888a) (w 0x138e1e7840089c3 0xf64272c44707f9 0x138e271841e89cf 0x12f2274c4e10885)) (q (w 0xf341f944bd859a 0x1026204818d07e7 0x11f624d839708f9 0x7721fbc3d107ed) (w 0xbcc127449b82b6 0x1116223844489d7 0x12a21e7c3cf07b9 0x78e23f848b03c6))) (q (q (w 0xf76233839708e1 0xf2e0a483cb07d1 0x82a1f4c3870749 0x84a233c20d0066) (w 0xe5c2484471805e 0xe5c254447b88f6 0xd0a276c47f0923 0x102411b44ef8626)) (q (w 0x13c606f81128813 0xf6a279c2590521 0xd8c1944415882a 0x12d408644f582b6) (w 0x119405e849e89ef 0x634264810c89f3 0xb3414d82c289f7 0x13f60b2836c8537))))) (q (q (q (q (w 0x22604481b703b1 0x127a1e6c3cd0871 0x10e623284ab05d6 0x80a225c44b0855) (w 0x17a27fc22102ee 0xdaa02fc029005e 0x4c4089436b8692 0x11cc2154501811e)) (q (w 0x11ce22584428857 0x802281c16f04d1 0x10fc1e3450589aa 0xf1e0a4800307c2) (w 0x8da283c177031d 0x10da284c18b0982 0x37c0054437888a 0x143622383f08a17))) (q (q (w 0x135410143fd87fa 0xf461e8840289ab 0x45a201c3fb0885 0xa54252450f80b2) (w 0xbbe17784ea8a23 0xffc275c43b085d 0x14560bb833c8a27 0x144e19e85130405)) (q (w 0x10b228bc4470859 0xab41e0442d8a1a 0x143611383be8783 0x116e23c819b08b5) (w 0x116a23cc187033a 0xd2c1d9445b833e 0x146e14e82e68a33 0x93a262c3610989)))) (q (q (q (w 0xe441d0451d8552 0xf4c22183b28a3f 0x14861db839287a7 0x148e12181670481) (w 0x84a292c04b0229 0x66c23a45278372 0xd6622d835908a6 0xc06180824d0605)) (q (w 0xb0a181c1b903b9 0xab41bc445b853a 0xe840b783a488eb 0x14ae14380628a53) (w 0x64a277c35d09dd 0xa041714193834e 0x6e41c0452d85ce 0x111e22383d88a5f))) (q (q (w 0x10621aac28506a9 0xda21e9c2d707a6 0xd2c19c4369835e 0x14c6198836c8833) (w 0x4fc12045338786 0x106e223841a8a6b 0x111e06482db0966 0x14de13680bd05b5)) (q (w 0x10721aac35506cd 0xb5c217c42f0876 0x42221dc26d067e 0x96416445398176) (w 0x6e41bd453b8616 0x55419983248a7b 0x150601d80608a7f 0x54e0a981ef03b5)))))) (q (q (q (q (q (w 0xb0a2a1c4df0765 0x76a00ec2c1003a 0x7a40eb454582ce 0x15261ae83c48a8f) (w 0xcdc19281630751 0xc8c0b2832a8a97 0x153e1c383ba8a9b 0x8121cfc39f03b1)) (q (w 0x7cc0ed45518192 0x155606482da8aa7 0xb04164809505a9 0x15661c983788aaf) (w 0x9da20fc425083d 0xde1a18341006e 0xb0213bc3050789 0xc2c1e2434384b2))) (q (q (w 0xd9e1988366884b 0x8e2022c0450215 0xc1428d455b83c2 0x131618584c48a37) (w 0xa6a290c2ad0a41 0x8c41ac429b8116 0x246048815286b3 0x522001c3c90005)) (q (w 0xf8c0a4415387c2 0xf861f281488793 0x91a0a4c3e70291 0x10fc1f54247881e) (w 0xe220800287c7 0x91a1e4c4410791 0x10f41f042478882 0xf96211841287c3)))) (q (q (q (w 0x5f20e9c1d3037d 0xcc07543e78066 0x5f410943eb841a 0x104e0048073081f) (w 0xe02211c2a508e9 0x42a21ec37b054e 0x45220ac28d082a 0xd5c1e2443f8172)) (q (w 0xa3c018827a8883 0xd841e2427b8522 0xb0418e83c488eb 0xb7620d82dc8abb) (w 0x2fc1d984e905b5 0x8d22afc22105d6 0xbac29b41e783ce 0x14de188838085d7))) (q (q (w 0xeba2b0c02f02f9 0xf9c1054437886e 0x5541814563841a 0x6cc14b85368acb) (w 0xcc619883548a6f 0xb22261c1b30985 0x97416445678542 0xd2c13683d28ad3)) (q (w 0x15ae04082c687a7 0xeba2b6c051022d 0xd4c1dd456f888a 0x15ce0f585348ae3) (w 0xb0a2bac0190591 0x93a2bbc30d011e 0x11022bcc2f905f6 0x5c405a457b861a))))) (q (q (q (q (w 0x15f615d854c82e3 0xa8a1d6c34b0759 0x15fe16382c100de 0xd0225dc35d0975) (w 0xa641bc43418626 0x254163438b8716 0x160e0aa81da8b03 0x10a22b4c0a30ad1)) (q (w 0x57c0ee43cb8796 0xcac13283248853 0xd04140803684cb 0x97416340378626) (w 0x161606b820e8683 0x104a2c3c07103b1 0x9542bf441380ea 0x6e40eb457f8496))) (q (q (w 0xbd4178824e8b13 0x163604f83408b17 0x57c2c7c1c103b9 0xd5c198409d813a) (w 0x95416782c68663 0xb3c165824e8b23 0x147e156851e8b27 0x8d22cac1f90751)) (q (w 0xc6c0ed4597843a 0x87411b4599858e 0x16760db81dc8b37 0xa9c18dc31b0589) (w 0x2541d483a503b6 0x7c41d442a783e6 0x8c05a459f866e 0x168e15a83228b43)))) (q (q (q (w 0x12ea1cfc39f06f5 0xe822d2c26304ce 0xa0c16f45a7866a 0xbcc2a74283850a) (w 0xc14141859285e7 0x6e41064283853a 0x164c14182f28b53 0xbce00280a48507)) (q (w 0xb1a137c26f0989 0xa3a12dc25b096e 0x92c17f428f84ea 0xcb40cb8364896f) (w 0xb0a2d5c3a3047e 0xde22d6c2a10136 0x9ea2d7c2990712 0xccc1b4427b84b2))) (q (q (w 0xb1c037834286d3 0x14ea2d8c2590616 0xea22d9c07300d6 0x11d22dac33703f6) (w 0x9341a945b7860e 0x16ee267820c8b73 0x80a2dec0970225 0x105c21844e389c6)) (q (w 0x10c60fb83a8882f 0x45a1c8c2ab0721 0x1bc005405580aa 0xc4c1a345bf8036) (w 0x17060d38194868f 0x166a260c4c10315 0x14ea2e1c21d09aa 0x8a410745c58542))))))) (q (q (q (q (q (q (w 0x17260fa82448b8f 0x6f410645cb835a 0x173e09d82448b9b 0x117a05ec0bd0215) (w 0x7840f185d185a6 0x13fc201851883c7 0xbbc17144038442 0x147e28f83a089ff)) (q (w 0x16fe16085bf058d 0x174e03680150015 0x175612782a905c5 0x2a26ac4d5046d) (w 0x6fc1c045d780da 0x13c604c84f08bb3 0xe022edc29508ad 0xa742ec45dd853a))) (q (q (w 0x175629685d48bb3 0x11fa2efc15b03b5 0x38c28541e383c6 0x17861fe81fe8a17) (w 0x44a216c42d0679 0x38c08a45e38132 0x179e12a824e8bcb 0xbfa2a6c2590a99)) (q (w 0x17a61df83bd050a 0xd92104c37b0412 0xe941968383086e 0x6742ad432d8752) (w 0xb0c12a85d4886f 0x66c2cd455b8592 0x17ae06681148bab 0xa041a28207037d)))) (q (q (q (w 0x164c1a783bb077a 0xe1c1bd837900ea 0x1132103c3870a52 0x114a1a2c0470092) (w 0xd161a2846b0086 0x11921a7c5db0929 0x21427b42238446 0x114e187850e8777)) (q (w 0x143e1bd843d0725 0x17b60b381630321 0x7721e0c3c1071d 0xf041c645ef80e2) (w 0x38406e800a871b 0x3b22f8c4850783 0x32c2f145f3853a 0xc3406e85e28beb))) (q (q (w 0xb9c296827881bb 0x5660ac81dc84f3 0x12c173c0510015 0x17de1ae83288bc7) (w 0x38408a802f041d 0x4542e9820c8bf3 0x17ee1c383bc8ba7 0xd4a2e9c5f90ba5)) (q (w 0x5a40584353850a 0x17f62ed84a48bf3 0x7dc12245ff892a 0xef41a983be8c03) (w 0xb0c00e80a486a7 0x5400d81948c07 0x75c2eb83c30c0b 0xbc0bf460783b6))))) (q (q (q (q (w 0x94059417f832a 0x182e113823e8c13 0xcea306c26d05b5 0xcdc192460f82ee) (w 0x184e182855a8c23 0xe0230ac25d0015 0x7b40eb46178542 0x186e0f482448c33)) (q (w 0x17be04b85ef0b79 0x18761ba80750381 0x70230fc02f0321 0x7060ed81d700da) (w 0x6521afc35f0789 0x264005461f8c3e 0x188e1e083f88c43 0x11b2312c3630789))) (q (q (w 0xc142574127824e 0xd9e1ab8366895f 0x122a1fcc30d07f1 0x50c2e54627824e) (w 0xda61ab83688b97 0x13c21a1c30b0685 0x28c0ac44f1861a 0x96e185825a82b3)) (q (w 0x9ea0f1c23103c5 0x1c04e42318616 0x9ee18584f2813b 0xa9a279c3610a99) (w 0xd8411842a78596 0x9ee1b0827a8463 0xda165c30d0c45 0xc1c147403786ba)))) (q (q (q (w 0xc1e00a8574851f 0x76a0bfc17f0321 0x32c2de454d802a 0x25c2c385bc8197) (w 0xf2e1e5832e812f 0xcfa2bac31f06f5 0xf9c106458784da 0x16f604a81d887cf)) (q (w 0x8fa217c42f067d 0x82a311c1f70346 0xe341de46298372 0xb24131851c871b) (w 0x16e41c7451d8586 0x15321a9c353071a 0x26c0ec4017802e 0xdb6199836c871b))) (q (q (w 0xe441d4438f835e 0x7dc1d143918746 0x16e6209837c8a9b 0x118a315c1ef0bbd) (w 0x118e08584cb0176 0x10b60bb842d0999 0x144a316c3870745 0x9b424f451382ee)) (q (w 0x9b4223462f892a 0x82e113820a888f 0x11fa1dec2270779 0x32423046318732) (w 0x48c22b4461817e 0x62c26484ca8247 0x18d61ca84a68c67 0x10c31946378952)))))) (q (q (q (q (q (w 0x18ce1ca84a88087 0x156e182829d0ab5 0x8da1c9c2ab0725 0x49411a4639833a) (w 0xcdc218463b83c2 0x18f602484948863 0x125231fc04909f5 0x67c24746418616)) (q (w 0x150c268419f88f2 0x69e0d3824288f3 0xb0a121c1b906f9 0x138c16d454380da) (w 0x10e0bb804285b7 0x622271c5d30225 0x3c0a645d38bc2 0x54c1f181890316))) (q (q (w 0x54e2b78406801f 0x18421f1c0cd0a49 0x5cc0c9440782a2 0x15be05d82008327) (w 0xefa2f0c3370c59 0x71c10043bf870e 0x4e42e44611846a 0x6240e681fe8c87)) (q (w 0x174a0c4c4bf07f6 0x101426881c70392 0x81a0c4c21d0312 0x1d40df42078626) (w 0xd94130832e8ba7 0xc9a0c2c183030a 0x62a197c5f7062a 0x5dc0ff45f78992)))) (q (q (q (w 0x187c30285d683ff 0x175e0ad85df03ae 0x132a302c61f0c0d 0x9b428a46078092) (w 0x13341fe82028a2b 0x5e42c243fd82ee 0x434264818e8b0b 0x191619b83288993)) (q (w 0x191e07b80f10419 0xf52324c0490219 0x762001c0870006 0x11c284408783de) (w 0x7440c640478336 0x16d21eac405097e 0x1936276864b85a6 0xf5e11c83d70809))) (q (q (w 0x76c15382a30635 0xb4c04a84d90372 0x7cc04483050b7a 0xc4c28740898c9a) (w 0xa9e069800a8547 0xf7c05e450f81ae 0x2540dc8086817b 0x13f627e81da810f)) (q (w 0x21e25480870c69 0xf0c0f781b109f9 0x1934044808689fb 0x67429984a4810f) (w 0x5540e04089832e 0x76c30e831a8383 0x7cc2de84d9074a 0x52c0ef81da8637))))) (q (q (q (q (w 0x18760c682390a67 0x81c327c399094d 0x12ac251847f0ca3 0x194c04a85528ca7) (w 0x25430e45538296 0x154c254839708fe 0xfcc202818d0baa 0x66c1ed81a10086)) (q (w 0x125424f84570c0e 0x11dc08d8345090a 0xc14185830d010e 0x71c2de847e8aa7) (w 0x8040d9823503be 0xf640d084e5080a 0x119427c86070436 0x4f42428495093e))) (q (q (w 0x21c23b811b0aa6 0xc3423683050616 0xfc07f40878916 0xbc403d80fe89f3) (w 0x154e2f081c085e3 0x16f60e481cb0c7d 0x8e42eac3d509ed 0x77c2c145e18b7a)) (q (w 0xe00880028c3b 0xa008c1ef0b41 0x42c0c680c70186 0x113c20281a1097e) (w 0x10143084003846e 0x30e1ec81a109ca 0x31e04a82d30635 0x12a218dc1ef0b05)))) (q (q (q (w 0x15e2044c3970112 0x18741eb444f866a 0x127c0538003042a 0xc2c24a8049060a) (w 0xe04a81c508ee 0x29e04a82d30021 0xe541ebc565094d 0xc09380a70952)) (q (w 0x193404a8485020e 0x25427e4003810e 0x129427e8456810f 0x254001819d0336) (w 0xc92001c4770c9a 0x29e1e1816f02c6 0x10140c6853309a1 0x49e1ff83fb07e6))) (q (q (w 0x80425381b30545 0x31c2548127072a 0xff425181fd012a 0x125402484ab043a) (w 0xc1424f80c90616 0x31e001864d08ee 0x115c044808708fd 0x21e0ce819b094a)) (q (w 0x10b2044c477018e 0x17ec25183490c5e 0x124276864f040e 0x11fc182830b092a) (w 0x11fc32884ec818f 0x31c10a83fd0946 0x32418584950092 0xc6a063c305093e)))))))) (q (q (q (q (q (q (q (w 0x11dc0638127812a 0x11dc04380890006 0x125c1a584988007 0x2262e9837a810f) (w 0xc063c30d08d9 0xc325847a8007 0x81e0bb85508007 0x1552151c0950b05)) (q (w 0xa18dc177085e 0x2f42104003824e 0xc960d785c8817b 0xdb205ec0bd05d5) (w 0xff600181af0786 0xff41ffc5cb0bfd 0x47c23240038006 0xe1858002823f))) (q (q (w 0xff624083970959 0x10be1e185a30a95 0x12060d681410c01 0x12b60d681410489) (w 0x1f225fc41b0c19 0x1f607e8103055e 0x96404d828f0015 0x151a147c5690a76)) (q (w 0x28c00542af82aa 0x9d426244d18136 0xc741c582d484eb 0x13f616182c904c6) (w 0xb0c164826305a9 0x14ee12a856a8a67 0xa3e1b0829d051d 0x151e1c182150b55)))) (q (q (q (w 0x13622a5c0d50015 0x136616980950b32 0x62a151c1eb0545 0x12c2f244d389a6) (w 0x178c05081168aa3 0x168600b800a8ad7 0xc9a2d1c0e30ab5 0x16cc00545ab86ee)) (q (w 0x44a2e4c02d00ba 0x172408b45d3819a 0x67a2e4c0a10226 0xd5c29f419f830e) (w 0xd1e1ae83468a7f 0x10ba1aec36309ad 0x4cc1f1442f866e 0xc26184855087c7))) (q (q (w 0x175a26bc3630bd9 0xf0c302455186c6 0x15ae186856a8baf 0x154a0dec1bd0b71) (w 0xc3426e455383e2 0x11e610e847889bb 0x9022dcc1ad0c35 0x181611385e583d2)) (q (w 0x45c01680970b41 0x7a404bc0a10226 0x18461a584a28b43 0xd3a30dc5490945) (w 0x2a30ec4a508ea 0x47c236463f87c6 0xd8c23b411f88ae 0xd8c0bf464d878a))))) (q (q (q (q (w 0x5fa327c1a302b6 0x6a60d4865182b6 0x702329c11d08c9 0x6e415741c183d2) (w 0xb7e14e82de855f 0x144c174843904d6 0x88405d834b0806 0x1194242846d0946)) (q (w 0x15be110856e8807 0x100a32ac13b0c39 0xabc23b86550a92 0x189425584a50c6a) (w 0x12ac20184a48cab 0x1c2f983068807 0xe4c1bf45f3805a 0x16b40dd82c90642))) (q (q (w 0x17cc00582a10bde 0x2840898117005a 0xdfc201847686ff 0x195431b8549055e) (w 0x5042ff43938c4a 0xc5427985e50807 0xe4c2a482af044a 0x10c147849e855f)) (q (w 0x129c2a484a3069e 0x129422b84b1072a 0x50409a848508da 0xabc23b83930236) (w 0x5bc2d581dc8087 0x2c183815f04ba 0x32c08980cd022e 0x187204bc0a1012e)))) (q (q (q (w 0x10e31280430b72 0x12a204bc09706fd 0x532021c4410086 0xf240da83ed0002) (w 0x63c0c181c30003 0x5dc26682070406 0xf6c27283f30197 0xd4a0a6c0c907b2)) (q (w 0x6cc1034183844e 0x6d609d85fe831f 0x60e02185490305 0x60c0dc83e70c51) (w 0x60e0218549044e 0x181a0e1c3610369 0x2103c049029a 0x2ec1018205043e))) (q (q (w 0x12c40cc814108ca 0xf6c27283f30316 0x20408684c907b2 0x81c24f829d09fa) (w 0x12540e1846d0092 0xdbc1e282a306c2 0x186c24281770c6e 0x46c0c18477094a)) (q (w 0x12c2000c043038a 0xa7427e40bb8b72 0x81c086849f0102 0xd8424a804906de) (w 0x60c2dc81228307 0x2ec26683f5079e 0xd8422f84950092 0x11b431a83c50546)))))) (q (q (q (q (q (w 0x186c24284a90b42 0x43028477094a 0x118a000c043038a 0x10e024811d029a) (w 0x622086250001 0x14ca05dc1b70719 0x6ec04d837d0556 0x163a0a6c2a10b5a)) (q (w 0x51a03ac1dd00ea 0x44c025802f0b8e 0x85428441838232 0x62e109820d02e6) (w 0x1820ccc2f705c5 0x1cc1c041b7804a 0x108c17e41c380e2 0x8d426182008407))) (q (q (w 0x65210fc40b0802 0x6ec30b419582ce 0xa8e2d8800a851f 0xc5400584d10acd) (w 0x6e407084708557 0x15ac2e440e18596 0xb2e04f856c855f 0x8021a9c5e7095d)) (q (w 0x7dc120437f8172 0x6400a82c68483 0x12843038496802b 0x170c20281770342) (w 0x170423b4019846e 0x6221c6c0410092 0x48c236418982ee 0x13a428c412388be)))) (q (q (q (w 0x18bc236821d0aaa 0x122c252849f0946 0x20420f821e8727 0x1040c98476843f) (w 0x115c2658607067a 0x107414a83df09d6 0x11b41a585550842 0x129424f84a30c5e)) (q (w 0x2fc11082da8327 0x11a110c17704da 0x122422a8177043a 0xd642e1433d8942) (w 0x125c24380c902ee 0x11dc24e849308d6 0x11c064844c86b3 0x5dc136821d05b6))) (q (q (w 0x132c20d8554808f 0x11e136804708d2 0x32410e819b0031 0x11c237848d08b2) (w 0x114200cc33d068a 0xbf2023c63b010a 0xb5a19ec2490496 0x5dc0ff833f0a6e)) (q (w 0x112c27083fb04da 0x17600a805c83ff 0x4be22f812f08ad 0x44c08b80cd00b9) (w 0x46c186812f011e 0x3360d7860080bb 0xd6c1ac801908ed 0xb5e19983548033))))) (q (q (q (q (w 0x6617486270032 0x62022c4bf0089 0x15ec23640198af6 0xecc0d5836a8667) (w 0x13840bb844308ee 0x324136860d05b6 0x6419982e90946 0x122c1ab821d092a)) (q (w 0xa141014019893e 0x640d5c0370626 0x111c10f860c8033 0x80e06484a309da) (w 0x6410fc357071d 0x4cc2ff40198956 0xc340fe80970667 0xba4180839309da))) (q (q (w 0x427643558032 0x11dc275851486b3 0x11b42aa864f083a 0x12941a5826d03fa) (w 0xc34251849509da 0xd5400c82e906b2 0x8742454355893e 0xd560d5835486b7)) (q (w 0xdae28c81ff0885 0x8cc0ef86110659 0x77c196438f833a 0x1264243819d08f2) (w 0x7fc251432d810e 0x11dc252838f080a 0x12320ffc30d0c4a 0xcb40ff848f06d6)))) (q (q (q (w 0xd6c186862508ee 0x6417481ab0726 0x1b40e9401986aa 0x1464274860c83a7) (w 0xcb6186858c83ff 0xe3e1d0831906f1 0xc441e8818f06f5 0x9b4306831b0842)) (q (w 0x10c400c418f8192 0xe3c160401986aa 0x12ac00c849e8637 0x4c404b84ec8033) (w 0xba4220839303fa 0xaa416a81ab0602 0x129204bc019067a 0xdac25141318c22))) (q (q (w 0xdae1ad833d894a 0x7fc0998053087d 0x11dc25285ff0946 0xe4c24f835b06d6) (w 0x6ac04b8331092a 0x45a04bc30105d2 0x7fe05083f901e2 0x125419e82150481)) (q (w 0x68c30040cd819a 0x4d41ac80cd08ee 0x11dc0988514819b 0xd6425186250662) (w 0x11b42aa841d09d6 0x128c13682e9019a 0x336180849f092a 0x25a19ec34b0a29))))))) (q (q (q (q (q (q (w 0xde204bc1ab019a 0x120409140cd873a 0x10620c9c3c30326 0x64c180434b84da) (w 0xba41988393092a 0x25c186835505a6 0x181c23640198032 0x6ac00c4097893e)) (q (w 0x86c16d40198956 0x11943178177017e 0x11dc0c9c48b0946 0xcc6174849f0c4a) (w 0x28416382550af1 0xb1e00c833109da 0x1194236821b0405 0x48423642038916))) (q (q (w 0x1252090c48b08ca 0x127c09082038406 0x11b2198c2c705d2 0xd56251862f0aaa) (w 0x11b42bc853b088d 0x6417484950946 0x9542c0845e86b7 0x122c2368579024a)) (q (w 0xb1c00c835b09da 0x80a163c49f0662 0x18aa101c30d05d2 0xd6e0018331812a) (w 0x56c0ee83770655 0x20423b8255058a 0x15e41cb8447040e 0x12a427684a308da)))) (q (q (q (w 0xdae24a836f05d2 0x6410183c3061a 0x22c0594203858e 0xd6c22f437b80f2) (w 0x13b4245846d024a 0x127c1638203061a 0xbfa163c5490407 0xdc18982850716)) (q (w 0x12ea1c9c019006f 0xc4c12a826502ca 0x12da132c57902cb 0x594127439d8492) (w 0xe4c17d83c305f2 0x59600c8203058e 0x80e152822d0bd1 0x640b283870636))) (q (q (w 0xe1c1d0844f03fa 0x122a116c01902ca 0x74c26d412f825e 0xe3c16242c7857a) (w 0xb1c1c3820305f3 0x11b2101c1fd07d2 0x128c24f8495031e 0xe842278202831f)) (q (w 0x8b400c8165070e 0xda2101c35902cb 0x69c091422d876a 0xf0c0d441a78236) (w 0x11dc116818e8353 0xc340fe82e90352 0x1184100418f8032 0x6401b818e8353))))) (q (q (q (q (w 0x56c1c68462831f 0xa54210845707be 0x1254252846d06aa 0x1194236845f023a) (w 0x127c174830d0786 0x10c22f411d8662 0x127c24a846508da 0x47423b80030946)) (q (w 0xdc0e2830d06de 0x80c0b284ed031e 0x69c1b540438032 0x13b42b9830d0786) (w 0x80c0b280430456 0xf44065411d8032 0x324024842107ee 0x128c24a846d06aa))) (q (q (w 0xdbc174811d08ee 0x80c27681c5061a 0x6402183c304ca 0x14a2021c49f0406) (w 0x6402180cb870e 0x10340cb82328087 0x10840b981df0322 0xb6c2ef836302b6)) (q (w 0x86c23b80950c1a 0x13b416a862f017e 0x125424584650326 0xaa4174839d0946) (w 0x127c00c80370086 0x7fc2f1834e823b 0x11b4092820682cb 0x53427a847702ca)))) (q (q (q (w 0xdbc25184ed072e 0x1694254845f092a 0x15e425e826704c6 0x1104021848b094a) (w 0x127c00c811d05f6 0x81c27a8476829b 0x125425184ed038a 0x4942d2816588da)) (q (w 0xdbc245846d08be 0x15e417d84bd04ce 0x53415a830d023a 0x47624f80190086) (w 0xb541ac835b09d9 0x10c08e82a9073a 0x46c2dc8122829b 0xc342768165031f))) (q (q (w 0xb44133826306b2 0x10c1b7814d0af2 0xdc08ec019023a 0x16942bc414d8032) (w 0x64021811d029a 0xac4312411d893e 0x11dc10081b306fa 0xb6c210817707a2)) (q (w 0x119431780bf0c1a 0xba41c384950946 0xe1c15485e9042a 0x536021811d0032) (w 0x127a0b2c55108ed 0xb3c00c8579029a 0x15e41c98043023a 0x64021811d059e)))))) (q (q (q (q (q (w 0xabc05084288033 0x384005404381ba 0x47626f863881c3 0x180a0a6c35705ad) (w 0xd5c1b641918a86 0x69e2c285ba8327 0x64a0ffc0930681 0x6424242038362)) (q (w 0x2c0bc84d6845b 0x5640ee85890136 0x13b40adc1b902b6 0x62c05c804483bb) (w 0x11b4276819b0372 0x1254251848b08ae 0x133c2074045868a 0x57c05183028317))) (q (q (w 0x16a401982a68147 0xc34280415f8c52 0x8ce159839e8337 0xd2a131c0cf0335) (w 0x57a132c41d09d6 0x99e051853d0a42 0x69e2c282a7034d 0xa9e0b9843b0945)) (q (w 0x1120eec1dd0909 0x5b402f84770c4e 0x1624293804302ce 0xc7c07a80f70556) (w 0x28c1e2815f063a 0x77417484ed0372 0x10e00c8301090a 0x90c0aa82bd0605)))) (q (q (q (w 0x28c0af8521008b 0xc04242804309da 0x99c27640438032 0xc0400c84850086) (w 0xd2c23985188087 0x17e25584a3094a 0x7760fd8023016d 0xd8c12e815d0c89)) (q (w 0x5e403b800a83f7 0xca41b985ed057e 0x54419b85290752 0x7ec0d380f501f6) (w 0x21c19d417986c6 0x14a2043c49d092e 0x19120bcc17906e2 0xad40d3c36302a2))) (q (q (w 0x5e6242862502f2 0xd8c12e815d0655 0x5e41b1840682bb 0x5e618080430032) (w 0x78c1a5842b07dd 0x12ac251848b094a 0x99e03e811b03f7 0xabe188800b01ae)) (q (w 0x125415780d30b99 0xa1c169815f08ee 0x189c0fd42bd8b26 0x125413380f100c2) (w 0xb2404f801308ee 0x1c12e80a3060e 0xb4c2c98287057a 0x5e418884850aba))))) (q (q (q (q (w 0x640a683010086 0xf7c085846c84cf 0x1842108627068a 0xba405c80f105b2) (w 0xaf609884aa81e3 0x13ac251826d0672 0xb1e05c82d9083a 0x125416382a70421)) (q (w 0x1214133829706ee 0xba400c814d0622 0xbe415784948423 0x2941bb83730052) (w 0x1734106820f0016 0x1912014c15f0a1e 0x9741e182c50036 0x6c1bb85628037))) (q (q (w 0x7ea00dc019090a 0x122c236845f024a 0xa4051801b092a 0x844186800308ee) (w 0x10c0bc8311090a 0x6e00c814d0602 0x180c0c88009081d 0xc4402f84948053)) (q (w 0x5540eb405f85d2 0x7ee0dc81f10323 0x53400d821500bd 0x17e08e85188037) (w 0x138a08ec0a302bd 0x14a2107c0cf0666 0x16d4301821186ea 0x83c28785cd041a)))) (q (q (q (w 0x8441064267890a 0x5414b801301e2 0x99c196801d0682 0x474242828708ee) (w 0x17402f401d890a 0x12ac251848b094a 0x158410984cf07c6 0xa202ec477022a)) (q (w 0x17c14b862703ba 0x128c24584a507a6 0x85402e84770956 0xcdc19340298b3e) (w 0xa4002825d0b7e 0x7407a80fb01ee 0x761748485092a 0x72014c50f0315))) (q (q (w 0x1241dd401d885e 0x78c236845f033a 0x176245847f094a 0x143c004807d0236) (w 0x57c23b84950052 0x172014c20f05a6 0x122c236845f024a 0x33e24a80cf01e3)) (q (w 0x1f408d833300b9 0x28c23b8495019e 0xb4c1438029000e 0xad406683228053) (w 0x12aa02ec3c30562 0x6341f884450762 0xcdc1c183270296 0xacc1f18379033e))))))))) (q (q (q (q (q (q (q (q (w 0x44c0c580410572 0x3c423b805d022a 0x1f624a82d308ee 0x3360dc82330a5d) (w 0x97419b8157064d 0x3d407b80cd00fa 0x7402e8029042a 0x6c21182fd090a)) (q (w 0x64174804302f2 0x6e24f814d0602 0x1214112815f09d9 0x76180801b0032) (w 0x6424280a309d9 0x100c120401d803a 0x6c00e8485044a 0x660a683010032))) (q (q (w 0x6e15282ad0485 0x14a200cc1ab0031 0x164c2d3401d855a 0xde01b80188053) (w 0x82a021c3df0865 0xdd402ec22707d6 0xaa400e407d8542 0x5b42f18062803b)) (q (w 0x33618b862d02ce 0xacc08c818305cd 0x14a406683790412 0x17fa067c387028e) (w 0xacc08940cd819a 0x3341bc82090a52 0xf140de8441019e 0xbfc14383870c4a)))) (q (q (q (w 0x64276822d003a 0x125403385fc819b 0x18b40b3816d019f 0x3c61b38145066e) (w 0xbfc1dc8287019a 0x13b41c3801d0bd2 0xb4c29440cd8032 0x13b41c380cd01eb)) (q (w 0xa1c07840cd8032 0x742f482ff0772 0x33407a830d070e 0xdc00c84ed070e) (w 0xa142c98528803b 0xe1c116801d077a 0xa200ec01909da 0x742bc82fb070e))) (q (q (w 0x18a200ec01909da 0x33a014c5a90066 0x59c0b681ef028a 0xa41db85750b12) (w 0x6405180e10016 0xbfc14383c50372 0x7411684410036 0xa3c18e82aa8067)) (q (w 0xf1401980070012 0xedc0224033803a 0x3aa022c1b908ce 0x1140c585650136) (w 0xcc18680a302b6 0xce00e822d0032 0x18a4014815902f9 0x6e4019822902be))))) (q (q (q (q (w 0xa600e8019045a 0x8b401b82290239 0xa600e80190052 0xce01480010039) (w 0x7ac19082d50589 0x2ec04d828f0b3a 0x17a41ce805d00fa 0x6e113801b0372)) (q (w 0xc3400d86470c09 0x6e400c80290066 0x8b200cc01d045a 0x6600e801903f6) (w 0x109200dc26d0859 0x17541f7401d86c2 0x1240ce85bd033a 0xce1ea82388053))) (q (q (w 0x59201bc03b01fd 0x18e411a81df032e 0x10413d4045846e 0x1f62fb810c80bb) (w 0xd3204dc3570a61 0x19a051c1770b36 0x2be01f80ff015e 0x9e205dc1390225)) (q (w 0xbaa037c0e700de 0xb7426540cd84ca 0x49402340cf8192 0x3860b38066808f) (w 0x1782019c1cb0065 0x12426040eb8092 0x15ba078c19d07de 0x104c13c40f589ce)))) (q (q (q (w 0x1822073c00901ce 0x7841dd40f7827a 0x4660a1806681f7 0xcdc08ec2b9065d) (w 0x4e60dc81d50b3e 0x11b40a2c1250915 0xafc195414788be 0x189c06b8036829b)) (q (w 0x122a01bc11b0242 0x7c42c141578446 0x6e431b41598272 0x5660f4819102b2) (w 0xf0c13b84250031 0x53c0f485d682b7 0xadc2cf414f8346 0x6a20afc1ed0b06))) (q (q (w 0xf640eb84e50366 0x125424f809702aa 0x8fc10a830b060a 0x7a424281ad095a) (w 0xc340ac8477031e 0xd3a0b2c14f0006 0x59625281650616 0x5e60e083130a7d)) (q (w 0x53c001830d031d 0x81c0bc84a282fb 0xc2c1828495093e 0x1214254817d072a) (w 0x57c186846d038a 0x5940ac814f08ee 0x12541108464829f 0x121424f84a30956)))))) (q (q (q (q (q (w 0x9841e541598872 0x6b42e7415f86ca 0x3d429c416583da 0x15609d805481eb) (w 0x5e632084750929 0x186409cc13903b5 0x6940c9417d83da 0x55408e85828307)) (q (w 0x4760f8859f066e 0xb9209cc13903ad 0x664090418f860a 0x6b40fa823c8323) (w 0x67e18282de8333 0x6620d2c38706f1 0xc3431241438286 0x1be004806e8333))) (q (q (w 0x2ba07dc12501f5 0x60405140af827a 0x4760fd811c8147 0x1852092c3c309f9) (w 0x168c2ad82c901be 0x119209ec29d060a 0x53c00040bf817e 0x53e2ed81788003)) (q (w 0x7b419b862d0381 0x7b430581818002 0x58409c41a98002 0x60400081a903da) (w 0x11b407a84648273 0x5940d980810282 0x7b430c81db0b72 0x16e408d84850002)))) (q (q (q (w 0x1292000c00102fa 0x4e42558001029e 0x3d60c9800182aa 0x607a81af0001) (w 0xe3a07ac1d306f9 0x194c22f41398712 0x40611781008283 0x79a0a7c00109d9)) (q (w 0x49c202845f028a 0x87410084ed07f6 0x12a4064814f0916 0x11b4255849f090a) (w 0x16bc21e81b3061a 0x13b2064c38b060a 0x10f406481b90b5e 0x6e421784ec8193))) (q (q (w 0x5162be8380824f 0x512093c3c3024e 0x55419541458786 0xf0c15082bb037e) (w 0x76a093c145024e 0xf0c0538155029a 0x5161c384ec814f 0x29e0938379014e)) (q (w 0x49c053842f0ab1 0x5842a240a78192 0x49e13484c68193 0x482077c02d01dd) (w 0x12920a6c11b0206 0x3c6236849501e2 0x161a0b0c313014d 0x25c0bb83d90a2e))))) (q (q (q (q (w 0x127c24a84850946 0x5060a080c682cb 0x122c07dc0fb08bd 0x874023417d88fe) (w 0x6a625e837a8303 0x12940ce80fb08fd 0x11b207dc46d0916 0x59423b41ab8c7a)) (q (w 0x3241818651035f 0xc44182830b0786 0x51c053816102aa 0x6ba064c30d06b6) (w 0x5ac0b7861f0b12 0x32415f84d10652 0xf0c1ad8155028e 0xc3418883050616))) (q (q (w 0xea2064c0a702c2 0x55619b81a7056a 0xa320b7c0c909d9 0x128c3178587082e) (w 0x5cc020849f092a 0x55412885ed032a 0xf0c0a8816f034e 0x58418883050616)) (q (w 0x3ec23b4155814e 0xc3406481550006 0xc2c18681aa81f7 0x3ee0aa847701f6) (w 0x11dc18582030689 0x55618680fb0306 0x5f20b7c3730ac5 0x5540638193032e)))) (q (q (q (w 0x3ec0c180030192 0xffc063c21f0007 0x5fa064c30b0006 0x143207dc3c302a2) (w 0xc000815b028a 0x3ee0d180fa828b 0x11dc291811b02c9 0x5561c3854c82a3)) (q (w 0x5441158141035d 0xc2c0b0814501f6 0x29c188830d060a 0x6ba0a2c0c90006) (w 0xc441858305061a 0x3ee00180a701f6 0x48c0a0848109d9 0xc00080c901f6))) (q (q (w 0x5bc1d140c9861a 0x13b4311833703ee 0x12ac0668465044a 0x127c24a84a3094a) (w 0x31c18580010622 0x51418280a70006 0xc4c186846d0192 0x6042454003814e)) (q (w 0x1de0458076814f 0x1194245812d08ad 0x1cc03884da818f 0x2540f985988193) (w 0xa4401882a2819b 0x6207dc25b098a 0xc220412d8a36 0x51600186248283))))))) (q (q (q (q (q (q (w 0x1ae0dd806b0935 0xb0a0a8c3130385 0x56e0018299059a 0x11920b0c0030789) (w 0x14142cb412b8256 0x5be19b854c82cb 0x15220bec09f0c41 0x606253817f8006)) (q (w 0x50425341838732 0x2a0c9c3990283 0x16402b817d0b8a 0x2ee04780ba80b3) (w 0x592061c21d0185 0x30c25981cf0396 0x3d41d240c3843a 0xc14c83890586))) (q (q (w 0xe1c04481a482cb 0x16602c827a8113 0x27c04c80e30015 0xc14e813d0a5a) (w 0x40e117810281c7 0x184a02dc05b04f5 0xa742ec80df0132 0x10dc240848a8133)) (q (w 0xcf422b8433081a 0x2242558159052a 0x129423b84f3092a 0x128c169845f0326) (w 0x129c0fe8099093e 0x37e0e284910732 0x4cc1f18621022d 0x157c23285ff00a6)))) (q (q (q (w 0x18bc04484ab057a 0x127c06f815d00b6 0xe6425380030132 0x1244251819303fa) (w 0x514253405b838a 0x120422b40998732 0x7f41d5829502b2 0x55425540df892a)) (q (w 0x122c0b0831701be 0xcfc219840d086e 0x18bc04c847702ee 0x16c188805901c6) (w 0x12941cc84a70946 0x164c169845f0326 0xe64253817f0922 0x16e09a85ea80b3))) (q (q (w 0xb0206fc0f5074d 0xc2c9824f0272 0x3d618685f481c7 0x66a09ac1690489) (w 0x96407d40d181a2 0x59412740fb86c2 0x177425341398b26 0x1561878054827b)) (q (w 0x153a0a2c381094d 0x13bc25341558032 0x59614e84a682bb 0x129a0b4c313094d) (w 0xdbc18a417f899e 0x66e1c384a6832b 0x129a0d1c2a1094d 0xe2425341a58372))))) (q (q (q (q (w 0x6be28d84a6834f 0x15fa0d9c303094d 0x12bc25341b986de 0x2761b7809c8377) (w 0x129a0dec283094d 0xdbc28f41bf8bb2 0x72e2c484a68383 0x129a0e7c5fb094d)) (q (w 0x156c25341d38c5a 0x75e1df84a683ab 0x129a0edc347094d 0xdbc03a4125824a) (w 0x70e0e184a680eb 0x129a00cc019094d 0xd4c253419f833e 0x62e0c584a683bb))) (q (q (w 0x129a0f0c36f0721 0x4b425340c98192 0xe00184a6825b 0x129a0b0c161094d) (w 0x54425340898112 0x38e07184a682a3 0x129a06fc0df094d 0x116c25340cb8196)) (q (w 0x56e0ad84a683c7 0x129a035c06b094d 0x55425341398272 0x79e0f984d882ab) (w 0x18fa0f4c16504f1 0x2fc24f41eb8596 0x117c095848a817f 0xc24278800a8257)))) (q (q (q (w 0x7520f6c30d0596 0x6fc09e81c300da 0x8601080b080db 0x2a09bc1370bfd) (w 0x3ea027c627009e 0x4f615980fb8616 0x484015803501fd 0x15c02d402b8236)) (q (w 0x15e09e8342806b 0x15c25e82710989 0x15e0008005014a 0x17fc02dc1ad0231) (w 0x29405684bd007a 0xf602b8001000a 0x294055813f0269 0x2da055c001000a))) (q (q (w 0x29409f80ab03ea 0xf601e8001000a 0x29402b81430bfd 0x17fa055c001000a) (w 0x2ac07c805b00ae 0x14052803d0152 0x4fc192403d8002 0x400280a5007a)) (q (w 0x404c847e800b 0x66c2c983a0807b 0x15e0eb81cf050a 0xa1402b83350271) (w 0x3ea02bc1d7039e 0x86c26a405b8b26 0xcdc0f881e08133 0x2ae25a810a814b)))))) (q (q (q (q (q (w 0x2b609980f50ad5 0x3d205bc08b0a39 0x68c03b40f98236 0x42e18281e280ef) (w 0xb2a002c0090009 0xc140f44119861a 0x4f60b282e28273 0x154a067c297019d)) (q (w 0xe5425480a5023a 0xe00186310006 0x2a052c0f503d6 0xc01a817d08a6) (w 0x87c288403581ea 0x1254052845701eb 0x2a01ac11b006a 0x7f406e85f10a4a))) (q (q (w 0x19206ec1190006 0x12c08a8027035a 0x119409484570006 0x9e08d845f006a) (w 0x5640b080c90249 0x11dc1cc80730302 0x45c089805500a6 0x374013817d0016)) (q (w 0x4a422b811903da 0x46c001803508ca 0x9e22f800108fe 0xd6201ac39708fd) (w 0x46c122800303ee 0x9c0918053835a 0x16002800a804f 0x7d401040558126)))) (q (q (q (w 0x22c00240218126 0x16029811f004e 0x46c01381f50269 0x1940fa80b080cb) (w 0x9c08d8021000a 0x7e402a8170800b 0x1e408d82d30b2a 0x14c08f8027000a)) (q (w 0x7d42fc4005829e 0xb400580690c86 0x1fc0798534805b 0x2ec003802103ea) (w 0x1e047815b0006 0x23c05d802d09b9 0x9c00280070006 0x423f83990236))) (q (q (w 0xc1698014800b 0x1c04884ec800f 0x27c08d8003022e 0x46c0018116800f) (w 0x84028812e8043 0x1e04f8007000a 0x140a010c2d30c65 0x9e01f824f04ae)) (q (w 0xc00f801500c1 0x1c00286270236 0x560038005028e 0xb60038005028d) (w 0x2d4059807b004d 0xb40498627003e 0x1c002811b002a 0x5600380050242))))) (q (q (q (q (w 0x46c03080e1002d 0xd43138121007e 0x12f400f82d30952 0x1c00a80050c4e) (w 0x1e0038005028e 0xc14f80d505c1 0xec06c8102802b 0x1c08d80150016)) (q (w 0xeac00286270242 0x11fc04a8590802b 0x4b41ca83990952 0x2c2c5827501b2) (w 0x4840a380070006 0x3da00bc015000a 0x22c03c858b097a 0x51c00a82f5002e))) (q (q (w 0x5600286270242 0xa7c06a81910955 0x5e00281210006 0x36425582f705c9) (w 0xc00a80170016 0x560028121000e 0x1ec00fc1b7049d 0xec015803104e6)) (q (w 0x5c255800b05ee 0x4840a380070236 0x5e00a80050c4e 0x7a013c03b0205) (w 0xec018827305e2 0x189c09081470236 0x940d4401f800a 0x1e408082f50b16)))) (q (q (q (w 0x1c08d801f0016 0x143138121028e 0x3642a5401f8756 0x48400a8017003e) (w 0x44a00ac007000a 0x1c00540178006 0x7e00a811b09e2 0x34408d8309025d)) (q (w 0x7e00a8005003e 0x23c088804b0015 0xc00f812b018e 0x46c2788007000a) (w 0x1c00a850b002a 0x17bc1908144802b 0x1c400182c909da 0x15dc169863300e6))) (q (q (w 0x5408d80ed00e6 0x44c002812b011e 0x4ac04780030236 0x12c08b401f800a) (w 0x4ac063808f003e 0x7e002811b0006 0xae00f811b0149 0x174c00380f90015)) (q (w 0x4bc047811b0006 0x7e00f802b000a 0x32a015c19d0311 0xe64254802d85a6) (w 0x14e0028147072e 0xb0c127807309f1 0xc04580790536 0x184077802680ab)))))))) (q (q (q (q (q (q (q (w 0x8bc07e40278076 0x46c00182c300e6 0x8400280790116 0xfc14084c50032) (w 0xa6c00a8579049e 0xb4407b40658006 0x11dc035803480d3 0x9b414583490a26)) (q (w 0x240a884a304fa 0xe5424a849f0172 0x16cc10a84850952 0x15407f810505a6) (w 0x1a41278065007e 0xa6c04580150236 0x1431380790006 0x7c0028121003e))) (q (q (w 0x7040668630806b 0x6e42bc86330006 0xc00a80fb0032 0xfe002801f0242) (w 0x3bc02ac02300c1 0xec00a811b01fe 0x48400380350016 0xfc002801f0c4e)) (q (w 0x11fc029802680cb 0x5408d80950152 0x189c00380350016 0x140908065007e) (w 0x59c05a4027803e 0x46c013802300ce 0x1c01a800b0076 0x7c00281210c4e)))) (q (q (q (w 0xd240cb801a804f 0x76c14580af0946 0x125423b83950032 0xc4017804d01de) (w 0x127c2428041009e 0xb34168824f002a 0x2c01d82d30952 0x189c0908007006a)) (q (w 0x154002801f004e 0x484313800b0076 0x1c002811b006a 0x1400f8147003e) (w 0x940188540802b 0x14b405b858b0016 0x36c0b2813d035e 0x51c003811b0006))) (q (q (w 0x5400286270242 0x34c03c80768037 0x54003800b02fe 0x7e0028121028e) (w 0x8c0ed803100c1 0x189c01d81470236 0x14090801f02f6 0x9540934025802a)) (q (w 0xa2c0b584bd049e 0xdc03d811b00ce 0xe402780190046 0x35c00d8009000e) (w 0x54090801f0076 0xd440028627028e 0x640a68229004a 0x240038039009e))))) (q (q (q (q (w 0x7c01d80d70036 0x1409080150c4e 0x1c0d88066800f 0xec0a3811b0046) (w 0x143138121003e 0xec0178054800f 0x51c090801f0c4e 0x152004c11b000a)) (q (w 0xec00480070062 0x4840a3811b003e 0x84003c0050c4e 0x42004c005028e) (w 0x189c0048631012a 0x46c0028147000e 0x46c06e80c6800f 0x2600a8007000a))) (q (q (w 0x2413180a5025d 0x46c0028015000e 0x1e09980a4800b 0x1102004c4b9093d) (w 0xc2a440118006 0x1040678556802b 0xa44124824d04d6 0xc12c8231098a)) (q (w 0x7e00186248037 0x11dc10381810945 0x125424281c5003e 0x86319849f09da) (w 0x57c0b9834902b9 0x11410c8217001e 0x6841e683f3080a 0x3e0ce81c507b6)))) (q (q (q (w 0xd8424280150035 0x14276849f0042 0x8600183c48037 0x752011c5b70035) (w 0x1f426980810172 0x41c0d58177033a 0x9e00f8476804b 0x4425184a5004a)) (q (w 0x18cc00a801b090a 0x6e2458023000a 0xd72011c1530469 0x10d40514025832a) (w 0xcdc00d402f87c2 0x794017815e806b 0x2ac1e6840502ea 0x6741ed81a109a6))) (q (q (w 0x129422f84cb0526 0x121424a849f0012 0x41c00f84770356 0xbe16980110736) (w 0x96001835f0049 0x11dc0d5819d0155 0x41c00484a5004a 0xd41d481df0022)) (q (w 0x6c01786310036 0x81c00784a2804b 0x125424f84a50c0e 0x7c23b81c5090a) (w 0xb422f400f8736 0x11fc02b8215008e 0x3a00fc00f0012 0x3e00d8011004a)))))) (q (q (q (q (q (w 0x2425580c308fd 0x7c0078485093e 0x3e00d8011004a 0x77200fc1bd0195) (w 0x96124824b059e 0x3140608083078d 0x134c03e81e50432 0x128c0bb80f10a12)) (q (w 0x6ac0ce845f002a 0x41c312847703ce 0x121400d8003094a 0xf441bf401b8022) (w 0x77422481c70a5a 0xe0c0d383af0046 0x42c0dd831901be 0x8e001821d02ca))) (q (q (w 0x141c0e680090409 0x13941f984a302ee 0x192402483d907b6 0x1524001862508ee) (w 0x5ba016c4950006 0xf3c04b402f8336 0x41c024850707ea 0xd600184a30c9a)) (q (w 0x74401a864b08b9 0x12140168181010a 0x11fa016c00306b2 0xe6401680358002) (w 0x42a016c00108fe 0xb404080850ba2 0x183a01bc399029e 0x87c24284ab0262)))) (q (q (q (w 0x7c18881690946 0x4341ec851700da 0x11dc0008049006e 0xe640a7802d0c4a) (w 0xb4c08540378006 0xe6040808508ba 0x5dc0848043010d 0x14b425180b9043e)) (q (w 0x94071831102d2 0x40b2806d003e 0xc241862508ee 0x53c1cc80370072) (w 0x11d4000847f005a 0x11b4016c0050006 0xe600181fe806f 0xbe1cc802f0921))) (q (q (w 0x115c0f680a502b1 0xf424a847701ea 0x74016802f08da 0xda016c0350306) (w 0xb6016801d036a 0x14b2017c0030591 0xc2b440358006 0xee00184fe806f)) (q (w 0x1ba01ec003060d 0xc073403f8006 0x11600185908087 0xb2001c0030279) (w 0x61c0c5402d843e 0x10e0c38042808f 0x122a026c19908ed 0x714044404f805a))))) (q (q (q (q (w 0xb4c07d40538732 0x128c0bb80f080ab 0xc5c0e981df0916 0xb4083802106c2) (w 0x124402984850732 0x32a029c0270306 0x1214029846d00b2 0x14e00284910732)) (q (w 0x29a015c02b0955 0x16c22f826f0012 0x1244242802d00aa 0x29a004c0530956) (w 0x164c22f80350172 0x1b40b2802305a6 0x1342368009001e 0x71401682bd0956))) (q (q (w 0x60c02984850732 0x128a004c04f0922 0x60c00484a50056 0x140278053090a) (w 0x6c23640098326 0x6e004847e801f 0xb400d800f009d 0x6e026800f803a)) (q (w 0x63c14f80310015 0x17fa011c2ef0076 0x1d4309402b815a 0x12ac10e84090296) (w 0x142c1fc80410046 0x284016848b090a 0x128a011c00908fe 0x86c26a8177002a)))) (q (q (q (w 0x8c0158465017e 0xe54254809d008a 0x11fc00e84850142 0x122c0ce800f0012) (w 0x6e00d84a5005a 0x5940ea80370a15 0x2fc04c40238142 0x5dc2ff80ad08ca)) (q (w 0x67401181810946 0x12142458027094a 0xb4007801b08fe 0x44002801d0012) (w 0x22007c0e90013 0x394004401b81b6 0xae0d280088047 0x22016c2270011))) (q (q (w 0x72c00440318366 0xde1e08008806b 0x2201dc0470011 0x10c004403f807e) (w 0x10e08e80088083 0x22022c3d70011 0x6140a4400981ba 0x10c3184047884e)) (q (w 0x20402240438c66 0x10c0bc80270c92 0x7e021801e809b 0x9c252802908fd) (w 0x65c075847e809f 0x13c27680270136 0x4e401f82f2809f 0x13c24a403f83aa))))))) (q (q (q (q (q (w 0x13e236848b028e 0xd2029c1410949 0xfbc0c681df0296 0x14c0218027033a) (w 0xf6c1f981a1080a 0x5e40138049009a 0x122c0a380358086 0xea026c46d009e)) (q (w 0x18c087804b00a2 0x74c0b6816700ce 0x15c414483370bfe 0x66c00f81550032) (w 0xa01dc0270086 0x17c17484390046 0xa5422b800702ae 0x1401384a30956))) (q (q (w 0x5401d8043094a 0x13b424a804d0916 0x58c0ec40038022 0xac02680a10062) (w 0xe00e80430006 0x10c0eb801f0031 0x1e001802d029e 0x1464030823b0a8d)) (q (w 0xba4143852b075a 0x10c20a826b033e 0x11a00cc0270092 0xbb41d68519070a) (w 0x94c20883e5048e 0x641a7401f84be 0xf40178013003e 0x12ac15e800d04ba)))) (q (q (q (w 0x38c232800b04fe 0x59405c801b001e 0x401f8041004a 0xf341ec84450736) (w 0x1294251864907b6 0x54013802106ae 0x2e0218003000e 0xd3c05e848108c9)) (q (w 0x129400584ab093e 0x1240108357000e 0x542518085004e 0x11fc22f84950006) (w 0x6001800108da 0x74000814f0005 0x17fc09d80088003 0x401083610022))) (q (q (w 0x13da000c0050006 0x1252001c4fb0392 0x12940ce80eb00aa 0x122c0088001004e) (w 0xcc001400788fe 0x1e003846c8007 0x174001400988f6 0xff4014819d08fa)) (q (w 0x11fc01380070012 0xe00383dd0022 0x11b400180350915 0xdc00b4003800a) (w 0x404782d30072 0xc00081370006 0x1600884ed003a 0xc002808d0089))))) (w 0x42e580010086 0xe80110bfe 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2571626 : (runProg 5 (evenMask 217) (s2571626,get4 s2571626 0) p2571626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h40 h48 h59 h86 h90 h95 h107 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2571626 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1470 u31 31) u61 61),Z3595,(R u1 Z9 1)⟩,⟨Z512,(R u98 Z1936 98),Z4046,Z512⟩,⟨Z720,(R Z2378 u112 112),Z720,Z720⟩,⟨(R u18 Z1083 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u84 Z175 84),Z1510,Z3741,(R u84 Z175 84)⟩,⟨(R u107 Z557 107),(R u107 Z2106 107),Z4128,(R u107 Z557 107)⟩,⟨Z780,(R u115 Z2636 115),Z780,Z780⟩,⟨Z1202,(R (R Z3118 u123 123) u128 128),Z1202,Z1202⟩⟩,⟨⟨Z300,(R (R Z1655 u95 95) u128 128),Z3868,Z300⟩,⟨Z630,(R (R u107 Z2217 107) u123 123),Z630,Z630⟩,⟨Z817,(R Z2747 u125 125),Z817,Z817⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3227 u125 125) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z401 u104 104),(R u40 (R u34 Z1811 34) 40),Z3940,(R Z401 u104 104)⟩,⟨Z658,Z2324,Z658,Z658⟩,⟨(R u84 (R u82 Z997 82) 84),(R u127 (R u115 Z2849 115) 127),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1400,Z3488,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1479,Z3617,(R u65 Z28 65)⟩,⟨Z541,(R u98 Z1950 98),Z4069,Z541⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 Z2424 127),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2994,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1536,Z3800,(R u65 Z226 65)⟩,⟨Z593,(R u98 Z2154 98),(R (R Z4139 u48 48) u112 112),Z593⟩,⟨Z788,(R (R u115 Z2645 115) u123 123),Z788,Z788⟩,⟨Z1217,(R (R Z3122 u123 123) u128 128),Z1217,Z1217⟩⟩,⟨⟨Z320,(R u98 Z1735 98),Z3879,Z320⟩,⟨Z634,(R (R u107 Z2222 107) u123 123),Z634,Z634⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2753,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u59 Z1350 59),Z3319,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1850 u104 104),Z3966,(R u65 Z437 65)⟩,⟨Z664,Z2329,Z664,Z664⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2907 u128 128),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u84 Z1425 84),Z3496,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1498 u125 125),Z3644,(R u1 Z102 1)⟩,⟨Z546,(R Z2009 u104 104),Z4077,Z546⟩,⟨Z772,Z2488,Z772,Z772⟩,⟨(R Z1177 u95 95),(R (R Z3016 u90 90) u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1606,Z3808,(R u65 Z233 65)⟩,⟨Z612,(R u107 Z2197 107),Z612,Z612⟩,⟨Z804,(R u115 Z2678 115),Z804,Z804⟩,⟨(R u84 Z1227 84),(R (R Z3200 u61 61) u64 64),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z331,Z1746,Z3903,Z331⟩,⟨Z648,(R u107 Z2258 107),Z648,Z648⟩,⟨(R u115 (R u84 Z950 84) 115),(R (R Z2801 u86 86) u114 114),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u59 Z1361 59),Z3339,(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩,⟨⟨(R u65 Z449 65),Z1882,Z3979,(R u65 Z449 65)⟩,⟨Z701,Z2362,Z701,Z701⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2946,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u84 Z1429 84),Z3538,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1502,Z3733,(R u65 Z127 65)⟩,⟨(R u107 Z551 107),(R u107 Z2093 107),Z4110,(R u107 Z551 107)⟩,⟨(R Z776 u95 95),(R u115 Z2623 115),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1186,(R u63 (R u59 Z3031 59) 63),Z1186,Z1186⟩⟩,⟨⟨Z244,(R (R Z1631 u31 31) u64 64),Z3829,Z244⟩,⟨Z618,(R u107 Z2205 107),Z618,Z618⟩,⟨Z809,(R (R Z2721 u55 55) u61 61),Z809,Z809⟩,⟨Z1274,Z3223,Z1274,Z1274⟩⟩,⟨⟨Z344,(R u115 (R u107 Z1789 107) 115),Z3913,Z344⟩,⟨Z653,(R (R Z2299 u47 47) u61 61),Z653,Z653⟩,⟨Z960,(R u127 Z2840 127),Z960,Z960⟩,⟨(R (R Z1390 u95 95) u123 123),Z3462,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z486,(R Z1901 u97 97),Z4030,Z486⟩,⟨Z714,Z2374,Z714,Z714⟩,⟨Z1063,(R (R Z2959 u123 123) u125 125),Z1063,Z1063⟩,⟨Z1439,Z3553,Z1439,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1471 u31 31) u61 61),Z3596,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z517,(R u98 Z1937 98),Z4053,Z517⟩,⟨Z721,(R Z2379 u112 112),Z721,Z721⟩,⟨(R u18 Z1087 18),Z2965,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u84 Z184 84),Z1516,Z3756,(R u84 Z184 84)⟩,⟨(R u107 Z558 107),(R Z2115 u97 97),(R (R Z4136 u48 48) u112 112),(R u107 Z558 107)⟩,⟨Z782,(R (R u115 Z2641 115) u123 123),Z782,Z782⟩,⟨(R u84 Z1213 84),(R (R Z3119 u123 123) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z308,(R (R Z1656 u95 95) u128 128),Z3873,Z308⟩,⟨Z631,(R (R u107 Z2219 107) u123 123),Z631,Z631⟩,⟨Z820,(R Z2748 u125 125),Z820,Z820⟩,⟨(R u18 Z1293 18),(R u127 Z3260 127),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z402 u104 104),(R u98 Z1827 98),Z3951,(R Z402 u104 104)⟩,⟨Z659,(R Z2325 u125 125),Z659,Z659⟩,⟨(R u84 (R u82 Z998 82) 84),(R u127 (R u115 Z2850 115) 127),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1401,Z3489,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),Z3618,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u107 Z542 107),(R Z1955 u104 104),(R (R Z4070 u48 48) u112 112),(R u107 Z542 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u107 Z2425 107) 127),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2997,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1542,Z3801,(R u65 Z227 65)⟩,⟨Z599,(R u98 Z2157 98),(R (R Z4140 u48 48) u112 112),Z599⟩,⟨Z789,(R (R u115 Z2646 115) u123 123),Z789,Z789⟩,⟨Z1218,Z3177,Z1218,Z1218⟩⟩,⟨⟨Z328,(R u98 Z1736 98),Z3881,Z328⟩,⟨Z645,(R u107 Z2252 107),Z645,Z645⟩,⟨Z917,Z2755,Z917,Z917⟩,⟨(R u59 Z1351 59),Z3328,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1852,Z3969,(R u65 Z443 65)⟩,⟨Z666,Z2339,Z666,Z666⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2909 u104 104) u128 128),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1426,Z3498,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1499 u95 95) u125 125),Z3649,(R u65 Z116 65)⟩,⟨(R u107 Z547 107),(R u40 Z2014 40),Z4104,(R u107 Z547 107)⟩,⟨(R Z773 u95 95),(R u115 Z2525 115),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1179 u95 95),(R (R Z3017 u90 90) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1628 u31 31) u64 64),Z3809,(R u65 Z237 65)⟩,⟨Z613,(R u107 Z2200 107),Z613,Z613⟩,⟨Z805,(R u115 (R u84 Z2680 84) 115),Z805,Z805⟩,⟨Z1235,(R (R Z3201 u61 61) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z334,(R (R (R Z1770 u33 33) u43 43) u51 51),Z3906,Z334⟩,⟨Z650,(R u107 Z2259 107),Z650,Z650⟩,⟨(R u84 Z951 84),(R (R Z2802 u86 86) u114 114),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1370,Z3341,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z450 65),Z1887,Z4019,(R u65 Z450 65)⟩,⟨Z703,Z2363,Z703,Z703⟩,⟨Z1023,Z2947,Z1023,Z1023⟩,⟨Z1430,Z3540,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1503,Z3735,(R u65 Z128 65)⟩,⟨(R u107 Z554 107),(R u107 Z2094 107),Z4112,(R u107 Z554 107)⟩,⟨Z777,(R u115 Z2630 115),Z777,Z777⟩,⟨Z1190,Z3071,Z1190,Z1190⟩⟩,⟨⟨Z275,Z1649,Z3830,Z275⟩,⟨Z621,(R u107 Z2207 107),Z621,Z621⟩,⟨Z811,(R (R Z2722 u55 55) u61 61),Z811,Z811⟩,⟨Z1277,(R (R Z3224 u125 125) u128 128),Z1277,Z1277⟩⟩,⟨⟨Z346,(R u107 Z1790 107),Z3914,Z346⟩,⟨Z654,(R (R Z2300 u47 47) u61 61),Z654,Z654⟩,⟨(R u115 Z961 115),(R u127 Z2841 127),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3464,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R Z1903 u97 97),Z4035,Z498⟩,⟨Z716,Z2375,Z716,Z716⟩,⟨Z1069,(R (R Z2960 u123 123) u125 125),Z1069,Z1069⟩,⟨(R u84 Z1440 84),Z3589,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),Z3614,(R u65 Z24 65)⟩,⟨Z518,(R u98 Z1948 98),(R (R Z4056 u48 48) u112 112),Z518⟩,⟨Z723,(R u127 (R u107 Z2420 107) 127),Z723,Z723⟩,⟨(R u18 Z1094 18),Z2984,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z185,Z1529,Z3763,Z185⟩,⟨Z559,(R u98 Z2148 98),(R (R Z4137 u48 48) u112 112),Z559⟩,⟨Z783,(R (R u115 Z2642 115) u123 123),Z783,Z783⟩,⟨(R u84 Z1215 84),(R (R Z3120 u123 123) u128 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨Z309,(R (R Z1657 u95 95) u128 128),Z3874,Z309⟩,⟨Z632,(R (R u107 Z2220 107) u123 123),Z632,Z632⟩,⟨(R Z826 u112 112),(R Z2751 u125 125),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1341,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R Z403 u104 104),(R u98 Z1828 98),(R (R Z3952 u48 48) u112 112),(R Z403 u104 104)⟩,⟨Z660,(R Z2326 u125 125),Z660,Z660⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2881 u55 55) u64 64),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1406,Z3491,Z1406,Z1406⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1496 u95 95) u125 125),Z3619,Z88⟩,⟨Z544,(R (R Z1984 u47 47) u55 55),Z4074,Z544⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u107 Z2427 107) 127),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z3013 u90 90) u114 114),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1547 u86 86) u90 90),Z3803,(R u65 Z231 65)⟩,⟨Z600,(R u98 Z2160 98),Z4163,Z600⟩,⟨Z791,Z2647,Z791,Z791⟩,⟨(R u84 Z1225 84),(R (R Z3198 u61 61) u64 64),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z329,(R u98 Z1739 98),Z3897,Z329⟩,⟨Z646,(R u107 Z2253 107),Z646,Z646⟩,⟨(R (R (R Z941 u17 17) u20 20) u51 51),(R Z2778 u50 50),(R (R (R Z941 u17 17) u20 20) u51 51),(R (R (R Z941 u17 17) u20 20) u51 51)⟩,⟨(R u59 Z1356 59),Z3335,(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨(R u65 Z446 65),Z1866,(R (R Z3972 u48 48) u112 112),(R u65 Z446 65)⟩,⟨Z669,Z2348,Z669,Z669⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2910 u104 104) u128 128),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1427,Z3500,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,Z3684,(R u65 Z125 65)⟩,⟨(R u107 Z548 107),(R u40 Z2021 40),(R (R Z4105 u48 48) u112 112),(R u107 Z548 107)⟩,⟨(R Z774 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1180 u95 95),(R u63 (R u59 Z3019 59) 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1629 u31 31) u64 64),Z3813,(R u65 Z238 65)⟩,⟨Z616,(R u107 Z2201 107),Z616,Z616⟩,⟨Z806,(R u115 Z2681 115),Z806,Z806⟩,⟨(R Z1259 u17 17),Z3220,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z335,(R u115 (R u107 Z1780 107) 115),Z3908,Z335⟩,⟨Z651,(R Z2275 u112 112),Z651,Z651⟩,⟨(R u115 (R u84 Z952 84) 115),(R (R Z2804 u86 86) u114 114),(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1381,Z3424,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z452 65),Z1893,Z4022,(R u65 Z452 65)⟩,⟨Z707,Z2364,Z707,Z707⟩,⟨Z1025,Z2948,Z1025,Z1025⟩,⟨(R u84 Z1437 84),Z3542,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1504,Z3738,(R u65 Z129 65)⟩,⟨Z555,(R u107 Z2102 107),Z4113,Z555⟩,⟨Z778,(R u115 Z2632 115),Z778,Z778⟩,⟨Z1191,Z3111,Z1191,Z1191⟩⟩,⟨⟨Z282,(R Z1653 u95 95),Z3854,Z282⟩,⟨Z622,(R u107 Z2209 107),Z622,Z622⟩,⟨Z814,(R (R Z2724 u55 55) u61 61),Z814,Z814⟩,⟨Z1280,(R (R Z3225 u125 125) u128 128),Z1280,Z1280⟩⟩,⟨⟨Z349,(R u115 (R u107 Z1792 107) 115),Z3928,Z349⟩,⟨Z656,(R (R Z2302 u47 47) u61 61),Z656,Z656⟩,⟨(R u115 Z962 115),(R u127 (R u115 Z2843 115) 127),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3465,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z1904 u97 97),Z4038,(R (R Z509 u66 66) u90 90)⟩,⟨Z718,(R Z2376 u112 112),Z718,Z718⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2961 u123 123) u125 125),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1447,Z3591,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1478,Z3615,(R u65 Z25 65)⟩,⟨(R Z536 u43 43),(R u98 Z1949 98),Z4067,(R Z536 u43 43)⟩,⟨Z724,(R u127 Z2422 127),Z724,Z724⟩,⟨Z1129,Z2992,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z225 65),Z1530,Z3799,(R u65 Z225 65)⟩,⟨Z565,(R u98 Z2151 98),(R (R Z4138 u48 48) u112 112),Z565⟩,⟨Z785,(R (R u115 Z2644 115) u123 123),Z785,Z785⟩,⟨Z1216,(R Z3121 u123 123),Z1216,Z1216⟩⟩,⟨⟨Z310,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3875,Z310⟩,⟨Z633,(R (R u107 Z2221 107) u123 123),Z633,Z633⟩,⟨(R Z829 u112 112),(R Z2752 u125 125),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u59 Z1345 59),Z3317,(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨(R Z405 u104 104),(R u98 Z1839 98),Z3964,(R Z405 u104 104)⟩,⟨Z663,(R Z2328 u125 125),Z663,Z663⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2906 u104 104) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1413,Z3495,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1497 u95 95) u125 125),Z3633,(R u1 Z100 1)⟩,⟨(R u107 Z545 107),(R Z2005 u104 104),Z4075,(R u107 Z545 107)⟩,⟨Z752,(R u127 Z2428 127),Z752,Z752⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z3015 u90 90) u114 114),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1548 u86 86) u90 90),Z3806,(R u65 Z232 65)⟩,⟨Z606,(R u98 Z2161 98),Z606,Z606⟩,⟨Z794,(R (R (R Z2671 u20 20) u50 50) u51 51),Z794,Z794⟩,⟨(R u84 Z1226 84),(R (R Z3199 u61 61) u64 64),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨Z330,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3900,Z330⟩,⟨Z647,(R u107 Z2257 107),Z647,Z647⟩,⟨(R u84 Z948 84),Z2787,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u59 Z1357 59),Z3337,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨(R u65 Z447 65),Z1880,Z3976,(R u65 Z447 65)⟩,⟨Z670,Z2361,Z670,Z670⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2912,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u84 Z1428 84),Z3536,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1501,Z3686,(R u65 Z126 65)⟩,⟨Z550,Z2064,Z4109,Z550⟩,⟨(R Z775 u95 95),(R u115 Z2621 115),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1182,(R u63 (R u59 Z3025 59) 63),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1630 u31 31) u64 64),Z3827,(R u65 Z239 65)⟩,⟨Z617,(R u107 Z2203 107),Z617,Z617⟩,⟨Z808,(R u115 (R u84 Z2682 84) 115),Z808,Z808⟩,⟨Z1273,Z3222,Z1273,Z1273⟩⟩,⟨⟨Z341,(R u107 Z1781 107),(R (R Z3909 u48 48) u112 112),Z341⟩,⟨Z652,(R (R Z2297 u47 47) u61 61),Z652,Z652⟩,⟨(R u115 (R u84 Z953 84) 115),(R u127 (R u115 Z2837 115) 127),(R u115 (R u84 Z953 84) 115),(R u115 (R u84 Z953 84) 115)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3460,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z455,(R Z1900 u97 97),(R (R Z4025 u48 48) u112 112),Z455⟩,⟨Z713,Z2365,Z713,Z713⟩,⟨Z1038,Z2958,Z1038,Z1038⟩,⟨(R u84 Z1438 84),Z3543,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩⟩,⟨⟨⟨Z172,Z1506,Z3739,Z172⟩,⟨(R u107 Z556 107),(R u107 Z2103 107),(R (R Z4124 u48 48) u112 112),(R u107 Z556 107)⟩,⟨Z779,(R u115 Z2633 115),Z779,Z779⟩,⟨Z1192,Z3113,Z1192,Z1192⟩⟩,⟨⟨Z288,(R (R Z1654 u95 95) u128 128),Z3866,Z288⟩,⟨Z628,(R u107 Z2214 107),Z628,Z628⟩,⟨Z815,(R (R Z2726 u55 55) u61 61),Z815,Z815⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3226 u125 125) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z400,(R u40 (R u34 Z1800 34) 40),(R (R Z3931 u48 48) u112 112),Z400⟩,⟨Z657,(R Z2323 u125 125),Z657,Z657⟩,⟨(R u115 Z963 115),(R u127 Z2847 127),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1394,Z3467,Z1394,Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z1905,(R (R Z4041 u48 48) u112 112),(R (R Z510 u66 66) u90 90)⟩,⟨Z719,(R Z2377 u112 112),Z719,Z719⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2962 u123 123),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3594,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2571626 ok2571626)
