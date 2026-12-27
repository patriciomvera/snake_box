import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 828762948696850582) (lf 130307900154029) (lf 126454441230366)) (node (lf 14161191059) (lf 118210990497927) (lf 14020102025498824900668) (lf 16107814990)) (node (lf 8043492070650799079562) (lf 102158438020455122562727954) (lf 3547567) (lf 8043492070650799079562)) (node (lf 129204227498123) (lf 6375989279) (lf 3408255) (lf 129204227498123))) (node (node (lf 11208302727) (lf 33539064487979) (lf 1666395641519816786) (lf 14631067738)) (node (lf 47830836371475) (lf 127556839325832) (lf 3285391) (lf 133055537627226)) (node (lf 10671562897) (lf 1745107) (lf 3178841) (lf 10671562897)) (node (lf 63225475784723) (lf 56631493189671) (lf 1179749) (lf 63225475784723))) (node (node (lf 5033385995) (lf 4094074909) (lf 66528306159669) (lf 12214640694)) (node (lf 118209782145159) (lf 981897982156300426) (lf 3490079) (lf 136355146301546)) (node (lf 160535408967714) (lf 12691900403601361141784) (lf 3539303) (lf 160535408967714)) (node (lf 8929043885775664726162) (lf 132506789404873) (lf 119856968712216) (lf 8929043885775664726162))) (node (node (lf 5301854223) (lf 811075) (lf 1135041812513849524) (lf 136351925076026)) (node (lf 32437539397643) (lf 113813078204559) (lf 3359031) (lf 32437539397643)) (node (lf 127004935774343) (lf 16980336845) (lf 3539315) (lf 127004935774343)) (node (lf 31339772796951) (lf 130307900334251) (lf 10469810204) (lf 31339772796951)))) (node (node (node (lf 1335431) (lf 8120639543) (lf 1135037413930401964) (lf 136350046027806)) (node (lf 14161240211) (lf 127007486173319) (lf 16980549821) (lf 119861129461846)) (node (lf 1286299) (lf 133605361361107) (lf 3211591) (lf 1286299)) (node (lf 12684992683) (lf 106994141352965631956762658) (lf 3539327) (lf 12684992683))) (node (node (lf 13355835527) (lf 1414163272302936090) (lf 134706483716307) (lf 1966115)) (node (lf 47832447049751) (lf 58829979639883) (lf 3449251) (lf 15704342629)) (node (lf 1286297) (lf 1761367) (lf 3473755) (lf 1286297)) (node (lf 63225878437907) (lf 1612345298024710182) (lf 16241524850) (lf 63225878437907))) (node (node (lf 13624270987) (lf 139100906021045) (lf 68727597867061) (lf 133053121708086)) (node (lf 1253401) (lf 7315497035) (lf 3227941) (lf 16913399932)) (node (lf 1417385) (lf 1558297154224209946) (lf 3391851) (lf 1417385)) (node (lf 4094074931) (lf 136905372803273) (lf 16107372568) (lf 4094074931))) (node (node (lf 113810124955787) (lf 1679561) (lf 66527500640313) (lf 14630469699)) (node (lf 32437673615371) (lf 13893157006) (lf 3522871) (lf 32437673615371)) (node (lf 1035920284480454790) (lf 1745053) (lf 3375481) (lf 1035920284480454790)) (node (lf 1396146674501828630) (lf 129758144512170) (lf 133051376877596) (lf 1396146674501828630)))) (node (node (node (lf 89070240874630) (lf 8120639513) (lf 1974508) (lf 12482723875)) (node (lf 1237015) (lf 1035941177416278150) (lf 8658067577) (lf 16107880534)) (node (lf 1288081172555055126) (lf 120410953375891) (lf 3277139) (lf 1288081172555055126)) (node (lf 352295) (lf 133056343859362) (lf 1179683) (lf 352295))) (node (node (lf 7305658333200028598407) (lf 12550758555) (lf 134156727894226) (lf 16644333688)) (node (lf 100615985504407) (lf 129206509478091) (lf 3383707) (lf 16912449637)) (node (lf 319523) (lf 12617996332616565440534) (lf 3514795) (lf 319523)) (node (lf 133602945179827) (lf 1044962122311188646) (lf 86871619387416) (lf 133602945179827))) (node (node (lf 95117487743115) (lf 1532063) (lf 136905641320629) (lf 113262180548666)) (node (lf 12416393353) (lf 15906480331) (lf 3211559) (lf 12416393353)) (node (lf 1368103) (lf 14698504347) (lf 3309933) (lf 1368103)) (node (lf 7852236853) (lf 1117020816129196200) (lf 86871887822876) (lf 7852236853))) (node (node (lf 79724123619464) (lf 1630279) (lf 136905641238713) (lf 16241279043)) (node (lf 85232590957988797898440714) (lf 50033618231379) (lf 3506491) (lf 85232590957988797898440714)) (node (lf 15637881001) (lf 16980287645) (lf 3219847) (lf 15637881001)) (node (lf 101717107957927) (lf 68726792478797) (lf 10940039198) (lf 101717107957927)))) (node (node (node (lf 4764852231) (lf 136901614280857) (lf 64329148555347) (lf 13825761358)) (node (lf 30238650343447) (lf 7047159881) (lf 3187075) (lf 14630559834)) (node (lf 1302679) (lf 1089988771796639890) (lf 3408215) (lf 1302679)) (node (lf 1466419) (lf 893029) (lf 1179715) (lf 1466419))) (node (node (lf 1812062219) (lf 4094124061) (lf 133605831098546) (lf 12214362166)) (node (lf 118209782161559) (lf 129207314800843) (lf 3359007) (lf 136354877866086)) (node (lf 1368227) (lf 14430126230) (lf 3359079) (lf 1368227)) (node (lf 133603213631667) (lf 66527500755017) (lf 102264782405656) (lf 133603213631667))) (node (node (lf 5301723147) (lf 175930450870328) (lf 139104933028053) (lf 126456320278586)) (node (lf 17044376608779) (lf 43435743043599) (lf 3522863) (lf 17044376608779)) (node (lf 56628540137479) (lf 2072795) (lf 3359091) (lf 56628540137479)) (node (lf 16443187381) (lf 1630362445917470762) (lf 10469531676) (lf 16443187381))) (node (node (lf 5570224147) (lf 118211393167559) (lf 16712007864) (lf 119860592590926)) (node (lf 120407194820755) (lf 50033618214931) (lf 3375425) (lf 120407194820755)) (node (lf 7181131819) (lf 6376087631) (lf 3441021) (lf 7181131819)) (node (lf 12282388647) (lf 132507057873101) (lf 113260301500446) (lf 12282388647))))) (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 139104396091597) (lf 128653464518686)) (node (lf 10403111059) (lf 127007083520135) (lf 1711438235534524476) (lf 133054732320846)) (node (lf 1286173) (lf 120410953392339) (lf 3178821) (lf 1286173)) (node (lf 129205167022219) (lf 1859683) (lf 3441023) (lf 129205167022219))) (node (node (lf 13355786375) (lf 33539064487963) (lf 1666395641519816754) (lf 15435874339)) (node (lf 47832446984211) (lf 1663051) (lf 3293443) (lf 136354072559706)) (node (lf 1302681) (lf 16443416787) (lf 3359067) (lf 1302681)) (node (lf 32439284424723) (lf 1612345848116297798) (lf 15436218470) (lf 32439284424723))) (node (node (lf 11476770955) (lf 8389107765) (lf 68727329415253) (lf 126456051843126)) (node (lf 6715326495144419672198) (lf 1053955576194228362) (lf 3522847) (lf 138554169589866)) (node (lf 1384611) (lf 1794139) (lf 3178857) (lf 1384611)) (node (lf 8929061900174174208146) (lf 132506789404841) (lf 10201374744) (lf 8929061900174174208146))) (node (node (lf 113809185431691) (lf 827469) (lf 1135043461982617780) (lf 138550948364346)) (node (lf 50031738724379) (lf 13893189830) (lf 3424567) (lf 50031738724379)) (node (lf 127005875298439) (lf 14698520733) (lf 3277173) (lf 127005875298439)) (node (lf 31339772698647) (lf 130307900137643) (lf 126454307012636) (lf 31339772698647)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 1135039063399170220) (lf 138549069316126)) (node (lf 14161436819) (lf 127008023044231) (lf 139104597409980) (lf 14362124374)) (node (lf 1548445) (lf 120410819158163) (lf 3457359) (lf 1548445)) (node (lf 15906218155) (lf 106994141370980030466244642) (lf 10201727000) (lf 15906218155))) (node (node (lf 11208417415) (lf 1414162721943142426) (lf 134706483716275) (lf 1966243)) (node (lf 47832446984199) (lf 50033081278475) (lf 3482023) (lf 1966181)) (node (lf 1286289) (lf 12617996333166656897094) (lf 3490139) (lf 1286289)) (node (lf 92484965266054652776169490) (lf 128108608643271) (lf 16644178040) (lf 92484965266054652776169490))) (node (node (lf 11476885643) (lf 139100906021037) (lf 112434676557187076642734132) (lf 136351656640566)) (node (lf 48929945346069) (lf 7315529805) (lf 3260709) (lf 136355683172466)) (node (lf 1482921) (lf 12765570287405265141786) (lf 3457387) (lf 1482921)) (node (lf 7852171315) (lf 136905372803241) (lf 133051108442136) (lf 7852171315))) (node (node (lf 113810124955783) (lf 1745097) (lf 13872528070710125199416) (lf 15435874371)) (node (lf 50029859659787) (lf 113813011087502) (lf 3359035) (lf 50029859659787)) (node (lf 12416524455) (lf 2072781) (lf 3424633) (lf 12416524455)) (node (lf 1396146674501730326) (lf 129758144315562) (lf 136349911810076) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 136901614297269) (lf 1974504) (lf 12483584058)) (node (lf 17044108140563) (lf 1035945575462789254) (lf 1056893) (lf 133055269191766)) (node (lf 1288081172555055118) (lf 133605092909203) (lf 3293523) (lf 1288081172555055118)) (node (lf 352271) (lf 133056612294818) (lf 1335440) (lf 352271))) (node (node (lf 84122371432583) (lf 846779546229620890) (lf 134156727894194) (lf 16912449571)) (node (lf 118208171548823) (lf 113813212455051) (lf 3244315) (lf 128658296356966)) (node (lf 352291) (lf 118211661586583) (lf 3162467) (lf 352291)) (node (lf 133603213615283) (lf 127558852591782) (lf 10200834072) (lf 133603213615283))) (node (node (lf 918828892453707914) (lf 1499295) (lf 139104664576213) (lf 117660227125306)) (node (lf 828746454143238280) (lf 1941709) (lf 3162411) (lf 828746454143238280)) (node (lf 3691307015) (lf 120410617757850) (lf 3342701) (lf 3691307015)) (node (lf 12416622771) (lf 1117024664621220008) (lf 10469269532) (lf 12416622771))) (node (node (lf 1204243) (lf 56630687948871) (lf 16712106216) (lf 16643981379)) (node (lf 120407060603027) (lf 63228026200147) (lf 3522875) (lf 120407060603027)) (node (lf 15637749897) (lf 16980222109) (lf 3375485) (lf 15637749897)) (node (lf 101717107957911) (lf 1639370194860933196) (lf 100066161770526) (lf 101717107957911)))) (node (node (node (lf 2617434119) (lf 136901614182553) (lf 64329148555315) (lf 14362001443)) (node (lf 47830836387863) (lf 15638012103) (lf 3195139) (lf 126458467762266)) (node (lf 1302671) (lf 1089990970819895442) (lf 3424599) (lf 1302671)) (node (lf 32439284441139) (lf 958565) (lf 13825605710) (lf 32439284441139))) (node (node (lf 2885804043) (lf 8389107771) (lf 2007157) (lf 113261912113206)) (node (lf 118208171532435) (lf 120410416439435) (lf 3408159) (lf 138553901154406)) (node (lf 1400995) (lf 14430027926) (lf 3424615) (lf 1400995)) (node (lf 133602945163411) (lf 1621353597059760200) (lf 10201096216) (lf 133602945163411))) (node (node (lf 2080497671) (lf 581699) (lf 139104933028021) (lf 128655343566906)) (node (lf 32437673631771) (lf 12322848423588720623686) (lf 3162419) (lf 32437673631771)) (node (lf 10847144912192639614982) (lf 1794205) (lf 3391859) (lf 10847144912192639614982)) (node (lf 16443220149) (lf 1630362445917274154) (lf 113260167282716) (lf 16443220149))) (node (node (lf 3422773267) (lf 127007486189767) (lf 2072701) (lf 13825253454)) (node (lf 120407194820747) (lf 63227757748243) (lf 3408193) (lf 120407194820747)) (node (lf 7181000715) (lf 6376087583) (lf 3539325) (lf 7181000715)) (node (lf 12282388631) (lf 132507057873069) (lf 117658348077086) (lf 12282388631))))) (node (node (node (node (lf 1138823) (lf 3825655861) (lf 139104396091565) (lf 16107421726)) (node (lf 12013723795) (lf 127008023109831) (lf 1711438235534458940) (lf 136353267253326)) (node (lf 1279055281468424212) (lf 133605092925651) (lf 3227973) (lf 1279055281468424212)) (node (lf 837764100167843978) (lf 63229100089443) (lf 3473791) (lf 837764100167843978))) (node (node (lf 10134610055) (lf 1414163272303001642) (lf 1666395641519685682) (lf 15436374118)) (node (lf 30238650327047) (lf 50033081294923) (lf 3326211) (lf 138553095848026)) (node (lf 1302673) (lf 2007253) (lf 3391835) (lf 1302673)) (node (lf 63225878470707) (lf 1612345848116297766) (lf 15704653930) (lf 63225878470707))) (node (node (lf 13624254603) (lf 8389107741) (lf 68727329415221) (lf 128655075131446)) (node (lf 7895918115861830975622) (lf 1053962173263995018) (lf 3178789) (lf 16242311282)) (node (lf 1417379) (lf 1558297154224275530) (lf 3309929) (lf 1417379)) (node (lf 1482805) (lf 136904835915977) (lf 126454038577176) (lf 1482805))) (node (node (lf 113809185431687) (lf 827477) (lf 2039929) (lf 13825065027)) (node (lf 32437673615379) (lf 113813011087502) (lf 3473719) (lf 32437673615379)) (node (lf 819747502366670982) (lf 16980336797) (lf 3342709) (lf 819747502366670982)) (node (lf 30239992635415) (lf 129207851638955) (lf 128653330300956) (lf 30239992635415)))) (node (node (node (lf 1335435) (lf 3825639449) (lf 16175169768) (lf 12214255651)) (node (lf 7748434236364146507923) (lf 1035945575865450695) (lf 1056863) (lf 126458199326806)) (node (lf 1302559) (lf 133604958691475) (lf 3490127) (lf 1302559)) (node (lf 15906349229) (lf 133606435250403) (lf 10470162460) (lf 15906349229))) (node (node (lf 13355901063) (lf 12685107371) (lf 134706483585203) (lf 16241279011)) (node (lf 100615582834835) (lf 58829174300683) (lf 3514795) (lf 16241279077)) (node (lf 1253521) (lf 12617996333166656897046) (lf 3539291) (lf 1253521)) (node (lf 92487031301390908245950482) (lf 127558852821190) (lf 16912613500) (lf 92487031301390908245950482))) (node (node (lf 13624369291) (lf 139100905971869) (lf 139104933028083) (lf 138550679928886)) (node (lf 48932092846103) (lf 7315496973) (lf 3309861) (lf 138554706460786)) (node (lf 1482925) (lf 14698569931) (lf 3178861) (lf 1482925)) (node (lf 3825639445) (lf 132506789159081) (lf 136349643374616) (lf 3825639445))) (node (node (lf 711647915559436422) (lf 1745101) (lf 13872528070710125068344) (lf 15704342595)) (node (lf 50031738740763) (lf 184723389907016) (lf 3391803) (lf 50031738740763)) (node (lf 15637749927) (lf 1679517) (lf 3449251) (lf 15637749927)) (node (lf 1396146124410372118) (lf 129207784521898) (lf 138548935098396) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 136901614297257) (lf 16175169768) (lf 1335363)) (node (lf 30238247673875) (lf 1646665) (lf 1056889) (lf 136353804124246)) (node (lf 1288081172555022350) (lf 133605361344659) (lf 3342675) (lf 1288081172555022350)) (node (lf 319503) (lf 827491) (lf 12214992950) (lf 319503))) (node (node (lf 756688309946753158) (lf 1548349) (lf 134156727763122) (lf 16912769148)) (node (lf 100615582834823) (lf 129207314784459) (lf 3391773) (lf 16108011622)) (node (lf 417827) (lf 14430126278) (lf 3309923) (lf 417827)) (node (lf 133602810945683) (lf 127008761233574) (lf 10939990040) (lf 133602810945683))) (node (node (lf 1171471) (lf 12483739806) (lf 139104664576181) (lf 119859250413626)) (node (lf 1269787) (lf 15906480269) (lf 3309867) (lf 1269787)) (node (lf 6912663591) (lf 1794261) (lf 3285391) (lf 6912663591)) (node (lf 16443154611) (lf 1925227) (lf 100066027552796) (lf 16443154611))) (node (node (lf 1812127763) (lf 47834057990151) (lf 136905574121656) (lf 16912449603)) (node (lf 120407060603019) (lf 63227623530515) (lf 3277117) (lf 120407060603019)) (node (lf 1400875) (lf 1135026967093543068) (lf 3391869) (lf 1400875)) (node (lf 12416639143) (lf 1639378441399468108) (lf 102265185058846) (lf 12416639143)))) (node (node (node (lf 4764917767) (lf 833265998702641304) (lf 64329148424243) (lf 14362632278)) (node (lf 47832447000599) (lf 13490512009) (lf 3227907) (lf 128657491050586)) (node (lf 10671595665) (lf 5973385299) (lf 3490135) (lf 10671595665)) (node (lf 63225610018867) (lf 1892455) (lf 14362476630) (lf 63225610018867))) (node (node (lf 5033287691) (lf 33539064504349) (lf 68727597867123) (lf 117659958689846)) (node (lf 118209782145171) (lf 129206509461643) (lf 3440927) (lf 16108044394)) (node (lf 1466531) (lf 118211594469526) (lf 3457383) (lf 1466531)) (node (lf 133603213598867) (lf 1621361843598295112) (lf 113259898847256) (lf 133603213598867))) (node (node (lf 43432789794823) (lf 614467) (lf 136905641074869) (lf 16107651130)) (node (lf 50029859676187) (lf 12322848423588720590862) (lf 3277107) (lf 50029859676187)) (node (lf 100616656707719) (lf 16980336853) (lf 3424627) (lf 100616656707719)) (node (lf 1499191) (lf 1630361895557480490) (lf 117658213859356) (lf 1499191))) (node (node (lf 5570256915) (lf 113812943986823) (lf 68727329366077) (lf 126457662455886)) (node (lf 120409073868947) (lf 63228026183699) (lf 3440961) (lf 120409073868947)) (node (lf 10994736881380117200906) (lf 6376054863) (lf 3359103) (lf 10994736881380117200906)) (node (lf 100617327796375) (lf 139104127639757) (lf 119857371365406) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 3825655833) (lf 132507057627309) (lf 133051511095326)) (node (lf 14161207443) (lf 118211393151111) (lf 16980549869) (lf 138552290541646)) (node (lf 1279055281468424204) (lf 118211795902611) (lf 3293509) (lf 1279055281468424204)) (node (lf 1053936882281627786) (lf 106993846205060452603936802) (lf 3506559) (lf 1053936882281627786))) (node (node (lf 11208351879) (lf 1414163272303001626) (lf 1666395090623021106) (lf 15704342563)) (node (lf 47830836371463) (lf 58829174317131) (lf 3350935) (lf 15435874405)) (node (lf 10537345169) (lf 1745045) (lf 3440987) (lf 10537345169)) (node (lf 63225610002451) (lf 1612345848116068390) (lf 1966224) (lf 63225610002451))) (node (node (lf 11476787339) (lf 11658900734477227950108) (lf 68727597867093) (lf 16107618358)) (node (lf 7896026205551422750854) (lf 5436448843) (lf 3195173) (lf 16644964472)) (node (lf 1482915) (lf 1558297154224275482) (lf 3342697) (lf 1482915)) (node (lf 3825639475) (lf 136904835915945) (lf 128653061865496) (lf 3825639475))) (node (node (lf 113810124972175) (lf 11953940565911115726914) (lf 66528305946681) (lf 14362001475)) (node (lf 50029859659795) (lf 13893189774) (lf 3506487) (lf 50029859659795)) (node (lf 1035927981128999074) (lf 2072789) (lf 3252619) (lf 1035927981128999074)) (node (lf 1396146674501828646) (lf 129758144512202) (lf 16107405340) (lf 1396146674501828646)))) (node (node (node (lf 1335443) (lf 8120639541) (lf 16175169768) (lf 12215148598)) (node (lf 86321931657363) (lf 963883583378350214) (lf 25636634718) (lf 128657222615126)) (node (lf 17044242358287) (lf 133605361377491) (lf 3244369) (lf 17044242358287)) (node (lf 15906218125) (lf 128658297348258) (lf 10604380190) (lf 15906218125))) (node (node (lf 13356032135) (lf 12550824107) (lf 133605898215603) (lf 16643981347)) (node (lf 118207768879251) (lf 120410416455883) (lf 3547567) (lf 16643981413)) (node (lf 86871888822416) (lf 12617996333166656798742) (lf 3318163) (lf 86871888822416)) (node (lf 92487031319405306755432466) (lf 127558852821158) (lf 85772107743256) (lf 92487031319405306755432466))) (node (node (lf 13624500363) (lf 1532087) (lf 136905641320661) (lf 12482797626)) (node (lf 12416393367) (lf 1679563) (lf 3326245) (lf 138555109113976)) (node (lf 98967590600866) (lf 14698569883) (lf 3244397) (lf 98967590600866)) (node (lf 7852204085) (lf 1080992019110232232) (lf 138548666662936) (lf 7852204085))) (node (node (lf 9731956873) (lf 14228750536) (lf 13872528070709319761976) (lf 1966147)) (node (lf 50031738707979) (lf 1728595) (lf 3473723) (lf 50031738707979)) (node (lf 12416524425) (lf 2072733) (lf 3187075) (lf 12416524425)) (node (lf 12416639155) (lf 1941613) (lf 10603487262) (lf 12416639155)))) (node (node (node (lf 2617368583) (lf 136901614297241) (lf 1990771) (lf 13825064995)) (node (lf 17044108140551) (lf 7047028807) (lf 3162371) (lf 138552827412566)) (node (lf 10671579279) (lf 981902380739747986) (lf 3359063) (lf 10671579279)) (node (lf 166029074677774) (lf 860261) (lf 12483428410) (lf 166029074677774))) (node (node (lf 900812294652502150) (lf 4094124085) (lf 1099011914909499570) (lf 102266795671606)) (node (lf 118207768879239) (lf 129206375243915) (lf 3522845) (lf 133056342933606)) (node (lf 811043) (lf 118211594469526) (lf 3342691) (lf 811043)) (node (lf 102816619585683) (lf 1908841) (lf 100065759117336) (lf 102816619585683))) (node (node (lf 2080497675) (lf 499769) (lf 134706483601589) (lf 12483076154)) (node (lf 17044376608787) (lf 1695823) (lf 3457327) (lf 17044376608787)) (node (lf 6912532487) (lf 1794253) (lf 3482023) (lf 6912532487)) (node (lf 12685090997) (lf 1630362445917470794) (lf 102265050841116) (lf 12685090997))) (node (node (lf 3422740499) (lf 98530627489893313900199942) (lf 16712106168) (lf 117661569302606)) (node (lf 120409073885339) (lf 63228026216531) (lf 3350935) (lf 120409073885339)) (node (lf 3959775243) (lf 6376087639) (lf 3416479) (lf 3959775243)) (node (lf 12416639127) (lf 139104396091627) (lf 10603749406) (lf 12416639127)))) (node (node (node (lf 9597689991) (lf 1531963) (lf 63228563054643) (lf 14630469667)) (node (lf 30238650327059) (lf 15638012041) (lf 3260675) (lf 16107913306)) (node (lf 1302685) (lf 7852433491) (lf 3539287) (lf 1302685)) (node (lf 63225878454323) (lf 57731273482279) (lf 14630912090) (lf 63225878454323))) (node (node (lf 2885902347) (lf 68723570860061) (lf 66528306159701) (lf 119858981978166)) (node (lf 118209782210711) (lf 129207314768011) (lf 3473695) (lf 133056611369066)) (node (lf 1859747) (lf 66526426882073) (lf 3506535) (lf 1859747)) (node (lf 6863008549520194945170) (lf 136905372803303) (lf 117657945423896) (lf 6863008549520194945170))) (node (node (lf 5301723143) (lf 680003) (lf 1117027414004367540) (lf 133053390143546)) (node (lf 32437539397651) (lf 12322848423038629232654) (lf 3309875) (lf 32437539397651)) (node (lf 127005875314855) (lf 14698586269) (lf 3506547) (lf 127005875314855)) (node (lf 31339772796967) (lf 130307900334283) (lf 119857237147676) (lf 31339772796967))) (node (node (lf 5570453523) (lf 127008023060679) (lf 1711438235534524524) (lf 128656685744206)) (node (lf 120409073868939) (lf 102157552558725185994768402) (lf 3522881) (lf 120409073868939)) (node (lf 129205167038635) (lf 6376054815) (lf 3383707) (lf 129205167038635)) (node (lf 12282290327) (lf 139104127639725) (lf 10604027934) (lf 12282290327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8a368c30f0669 0xe8a369c25b04c2 0x15fc29c46d584e2 0x1b5e2bf84b88a73) (w 0x1b6e08886d989f2 0x13fa36ec0ed0221 0x15b42b544ff895e 0x1b7e1c683ac8ad7)) (q (w 0x12b4370c587091d 0x454372c4c10dc7 0x12c42be848e8dcf 0x11b2374c5690afb) (w 0x15fc27546eb8422 0x141c29784cc89d7 0x11b2376c2670282 0x12ac29e46ef8dd2))) (q (q (w 0x11aa379c3a90de3 0x5b41e946f58ad2 0x1be601282e88def 0x44c261c4af0985) (w 0x1bee247858901da 0x162237ec42907cd 0x12fa37fc48f095e 0x179a380c4d70aae)) (q (w 0x9c417447038472 0x1c1e05b833a8e0b 0x42384c0ed0225 0x136a385c13d037a) (w 0x6b426284db8ade 0x8240f3470d8282 0x1c460ec84628e1f 0x13e2389c1d3037d)))) (q (q (q (w 0xfdc206471589d6 0x1c6630e80108e2f 0x142a258c4b10ae5 0x124c305450b8aae) (w 0x1436298850c8e37 0x12e2254c4a909c5 0x15dc27d44b98962 0xddc2fe44e38aea)) (q (w 0x148e2bf85228e3b 0x13b238fc4ad09e1 0x1c8e25d87218aee 0x4238fc71f0a55) (w 0x148c2b946218c42 0x18d631a80108e4b 0xb8a309c6130021 0x160c2474727850a))) (q (q (w 0x1bfe37f84e88b07 0x1ca61b5836704dd 0x1a5a395c4ab09ad 0x19da396c60b06fe) (w 0x17ea397c5f906fe 0x1cbe397838106fa 0x89a270c57f09c1 0x12b427347318332)) (q (w 0x146a273c4c103d6 0x1cce25e851b8ada 0x145e2b4857f0a2d 0x1612307c60f0021) (w 0x135e24784d70aae 0x1a5226cc4af09b1 0x9ba39ac63d0412 0x15dc2ba473786c2))))) (q (q (q (q (w 0x12b625684c08e73 0x132c0d784a109b9 0x130630e814e8943 0x129e0a084a7099d) (w 0xce2267c44d08ed 0x1134219461d8622 0x1cf61c683e88e77 0x146439fc5770a49)) (q (w 0x182a3a1c3470e83 0x125430447458922 0x1d261e487288e8f 0x9e4174474b88f2) (w 0x1d3e24a86948e9b 0x12fa3a8c44d08e5 0xefc34647538a16 0x100c20847558d22))) (q (q (w 0xb8c024806c8eaf 0x1c742fd475985d2 0xdfc1bd86888e3b 0xbdc34d471d8e3a) (w 0x8ec11c85ec8eb7 0x196411c85e28ebb 0x18241bd86a28ebf 0x18241c086848ec3)) (q (w 0x18241bf86948ec7 0x186630c80108ecb 0xce23b3c3850c05 0x4e40b44307860e) (w 0x1da60b6841282d3 0xba22c3c5310b0d 0x5e4114476b8512 0x15b42ae476d847e)))) (q (q (q (w 0x15fe2bf85588abb 0xb0e1a982cf0585 0x1dbe24184e304b1 0x962258c4b10ab1) (w 0x15bc24b455989f2 0x50400184c50ee3 0x18223bac17b0ee7 0x15dc2ad4777887a)) (q (w 0x1de60bc81968ab7 0xa3bbc7770c15 0xba224bc499092e 0x8242e64499805a) (w 0x1c54114477b840e 0x4e40b3471584b2 0x1df60bc866082cf 0x13ca3bfc15503d5))) (q (q (w 0xfbc24244af895e 0x1e0621e848289e7 0xe423c1c1550751 0x12ac2724391827e) (w 0x12c02683ec8957 0x11c02483ec809b 0x1e1e1fb83e88f0b 0x1cda3c4c1a5084d)) (q (w 0xc441a9473786ba 0x2bc19b478b81fa 0x1e362ab854a866f 0x79c255c4ab0a79) (w 0x694113453d8752 0x15262bb85488f1f 0x10323c8c4af0449 0x5441d847938782)))))) (q (q (q (q (q (w 0x1e5615c83528763 0xcea3cbc27b05d1 0xc84137479984f2 0x1e763cc83390f37) (w 0x14ea3cfc30f06a5 0xd5c137453b8ada 0x1e8613c82e28adb 0x11823d1c2870679)) (q (w 0x1e96239847903b2 0xb9a3d3c3550ad9 0x12ac0f547a98236 0x74c10e44ab874e) (w 0x11dc0b883ce8f57 0x16d400847ad88e6 0xc3b885028b6b 0x68c3b9450384ce))) (q (q (w 0xde4351419b8336 0x50c00847718d0a 0x18fc1bc863a8287 0x16741be859a8f5f) (w 0x16fc1bb85c08f63 0x1ed618783388f67 0xc243dbc3250861 0x1eee15c82e28f73)) (q (w 0x5c6239817108ed 0xd4a250c4a10281 0x26c08847bd859e 0x15dc25d47bf86fe) (w 0x1bbe21e86ee8f83 0xd143e1c73f0b01 0xaac28147c5891e 0xe3421847c7854a)))) (q (q (q (w 0x124c12282588f93 0x8c14e80368f97 0xefc20947cd82de 0x14963e085248f9f) (w 0x1f0607683490dba 0xbe617c82f10a05 0x104a281c585091d 0x8442378585876e)) (q (w 0xaa406e83488fa3 0x1b8e371852a8fa7 0xd142a585570a51 0x4422a5c2a907ba) (w 0x1604247455781b6 0x1084298855e8b03 0xff41f3455f8a56 0x1bfc0f447d58562))) (q (q (w 0x1f5e37281108dff 0x57c3ecc3c3075d 0x123c2c3851c8fb7 0x1b9637286dc8b0f) (w 0x15d43eec5770b01 0x1f623efc47f0aeb 0x1f660a7840b02c2 0x14723f0c1fb0671)) (q (w 0x60c385451d8a62 0x8ac25785888fc7 0x140427447e5891e 0xcd4016833889d3) (w 0xb9c01482e28fcf 0x1fae10b84768fd3 0x1e8c143802505d5 0x1fb60e984768f47))))) (q (q (q (q (w 0xcd23f7c23f044d 0xa4a3f8c7e70522 0x11e23f9c2e30fd2 0xb4c13747f5842a) (w 0x1fe605481108fef 0x11da3fdc2a307d9 0x5ac23c47fd83de 0x10ca3ffc3c7075e)) (q (w 0x57c1d741ef83de 0x6c42194801878e 0x1414133480388a2 0xebc017828e8a0b) (w 0xed2403c3ad100b 0x1bdc1da48098512 0x1f7427646f7875a 0x11ca3eec22909db))) (q (q (w 0x9c174480b877e 0x8ae076822a901b 0x9bc407c2b10fe5 0x204e07683489023) (w 0x118a133c50704cd 0x141e218843903aa 0x10d240ac3bd0745 0x14c429547ed8fda)) (q (w 0x14c607f83528a57 0x89a40bc0a903d1 0x13c16044ed89da 0xd1a40cc3e907ce) (w 0xcd23e1c48f0f86 0xefc206481b850a 0xe3e09f838e903b 0x5920e1c13d0385)))) (q (q (q (w 0x4fc1c941658272 0x70609e81c08727 0x61a0c2c13b0309 0x4f40df41878276) (w 0x1c4e09e8712837f 0x5f21ddc3970775 0xe5c1de417d8266 0x112e1cd844a877b)) (q (w 0x6b20d7c135035d 0x4d40d541ad826a 0xfd61cc83f48357 0xc021f9c39907e5) (w 0x97c17f430184be 0x56e098815a85ff 0xe2213bc25b04ed 0x4dc1c34389826e))) (q (q (w 0xe2e09b838a870f 0x1c3236ec37b0db9 0x4cc3ba470d826a 0x1f1e12e87c68eeb) (w 0x1f6217cc25f05f1 0x128c00147d98012 0x129625280028947 0xa24dc49b0005)) (q (w 0x127c001449d893a 0x127e26281408007 0x502262c4c70281 0x132c0a044c78992) (w 0x50626681408993 0x12d2247c589091d 0x140425b44b58aee 0x132e2b78532896f))))))) (q (q (q (q (q (q (w 0x126a266c56f09a5 0x15c4262449b8ae2 0x12762b3849c898b 0x1412263c567098d) (w 0x155400144d38ace 0x13262aa84c88007 0x128a280c52f0a25 0x14bc13344a38a5e)) (q (w 0x129627b84a484cf 0x4209cc1390021 0x4fc0084147828e 0x4ee09d8010827f) (w 0x4209ec13d0021 0x18540084145828a 0x14162f8801089ef 0x42289c6250021))) (q (q (w 0x18c4008452f8c56 0x462c980108a67 0x53a004c009029d 0x3c0a7400d801a) (w 0x53e1308388801f 0xe2a1c3c261070d 0xe540a7438984c2 0xe1e1ca8386829f)) (q (w 0x1fe21c4c3950711 0xdec3e0438b86fe 0x5241e884128aab 0x159e20883d18812) (w 0x1c4a2b7c0e30fdd 0x2409e457183e6 0x8e412c4577801a 0x10ca2c9c2110b13)))) (q (q (q (w 0x10422f8c3170116 0xee4376461585a6 0x18962be84f88773 0x89a315c4a309bd) (w 0x145c19646318476 0x36c113451788da 0x1fca3e0c2390ddb 0xc843db47ef855e)) (q (w 0x10cc19184388f6f 0x207e02482c48ff3 0x1212410c2e905c6 0x1b8c3e94823848a) (w 0x14562528514904b 0xeca413c2ef0869 0x1efa414c3b702a2 0xbf43e3482b81ba))) (q (q (w 0x145e04e851685fb 0xe8c1a2852b0a7d 0x962416c2a904e6 0x142c16f482f8c4a) (w 0x1414982e89063 0x20d616288338092 0x120c2b7841d068d 0x15be0c5840a883b)) (q (w 0x20e61f3883787da 0x206228bc20b0a2d 0x99c2a8483b87ee 0x154382455187e6) (w 0x20fe11c882e907b 0x20e2420c1f708ed 0xbbc19c48438572 0x80c21d8476908b))))) (q (q (q (q (w 0x1076071841c908f 0xd1a424c2730745 0x157c1a2484b81ba 0xcf6014833c8abf) (w 0x1f12426c3b70819 0xbbc19a47c58552 0x21461a2884f84e2 0xf5a429c2cf07cd)) (q (w 0x214416d485587ea 0xdc41b9826e90a3 0xdce253855286e3 0xcec19a80870635) (w 0xfca42cc27f10af 0xf041d643f38a9e 0x217614d840c90b7 0x141a42fc28b0e0d))) (q (q (w 0xe341f34861871a 0x114c182843090c7 0x219e22a843290cb 0xbfa434c1e10355) (w 0x21ae211842100fe 0x21b61fc82b507cd 0xcd2437c4a70a8d 0x3d43cf487184fe)) (q (w 0xed414d83ae81eb 0x76e0ed846290e7 0xe3443182cf1031 0x21de145833a90eb) (w 0x7a243cc85d0669 0xfdc43c487b8332 0x2064214848a90f3 0xb04005831690fb)))) (q (q (q (w 0x2206139832a90ff 0x104a42cc26b10b1 0x24442248838782 0x221e1778424910b) (w 0x1c5c40c83c10721 0x5d4112488987ee 0xd8c1af826e9117 0xfb4169856e86c7)) (q (w 0x10ec23a456f87ce 0xeb40178164911b 0x80c23b488f875e 0x11e40fa888e9123) (w 0xcc2449c3af0ffe 0xf9a17dc2fb0142 0xf24137489587f2 0x22661e283ac912f))) (q (q (w 0x202c44dc3250f49 0xf243d2489d877e 0x1e6c3f8489f84d6 0x228e1fc840c9143) (w 0x8ec241884704b1 0x22961fe826e908f 0x1082453c23b04b1 0xe9a454c5830aba)) (q (w 0x22b623988ab876e 0x103a457c21308ed 0x1182207c3f70796 0x22c63d683cf0296) (w 0x220217ec2f305f9 0x22ba2c3c58705ee 0x1ffc447488188a2 0x22ce18a8438915f)))))) (q (q (q (q (q (w 0x22d622881b30869 0x10c245bc4050915 0xe3444945f18be2 0xe24265849e9127) (w 0x107611f841c9173 0x9ba45dc3f904dd 0x62c0c248bd8562 0x9c41c283a2917f)) (q (w 0xa1c37c833a9183 0x9ac22c87ac8df3 0x231615c856e9187 0xa4c016802301a5) (w 0x11140ce8422805b 0x9ac13c8856918f 0x11e02382e69193 0x233615e88cb87da))) (q (q (w 0x2252467c27b05c5 0x2a408a48958562 0x234e0e3870c91a3 0x11ca46ac2a305cd) (w 0xedc1d948d78756 0x2116422834691b3 0xb9a46dc29b05c5 0x2f419c48dd857a)) (q (w 0x113c21848df8626 0x1eb2471c30511c3 0x3f41a948e5889e 0xac417348e7862a) (w 0x23ae15882e291d3 0x9bc476c3c90825 0x23c6189833891df 0x203a479c3bf1125)))) (q (q (q (w 0x207c174480f84d2 0x208240fc2850e4e 0xb441e848f584f2 0xb3c3cd43d18822) (w 0x11be374846e91ef 0x2022374c4dd0355 0xa241d9480982c6 0x21c40d48f982c6)) (q (w 0x11e240dc2850676 0x23ee1e3821b8436 0xba244cc27b1131 0xbdc195427d84fa) (w 0x9e4189833491fb 0xd143a0833091ff 0x1c7e38f82288e83 0x240618782790669))) (q (q (w 0x11da481c48708e5 0xc94137490588b6 0x242627481ea920f 0x1bda485c0e3068d) (w 0x21c09c46f7871a 0xa1c19d490d8056 0x2446108864a921f 0x1212489c38d07d9)) (q (w 0xaa431f4915847e 0x83c1218258922f 0x9640e784829233 0x3ac25141cf8486) (w 0xda4137491b81ce 0x83412c491d86da 0x34307491f846e 0x1d0a490c009001e))))) (q (q (q (q (w 0x20da3a1c8fd05ee 0x22ca41bc863071a 0x10ca47ec60f0e16 0x44a491c1b308a2) (w 0x9ba492c0dd06f6 0xd861b0892784f6 0x24a6143806505d1 0x1e9244dc89b08e5)) (q (w 0x243419d48b19162 0x6441ec492b866a 0x24be042813c925b 0x10e421881d5037d) (w 0x24ce18784389263 0xc3c21881d50871 0x24d40df8438926b 0x5b40b24937861e))) (q (q (w 0xcea49cc3ad076a 0x22419c493b850a 0x24fe169840a927b 0x22fe1f688bf07cd) (w 0x9ba4a0c2850769 0xa1449c494384fe 0x251e15c83ec928b 0x10824a4c1570ee5)) (q (w 0x694212494b870a 0x10962ad8424929b 0x1dca4a7c1a503cd 0xcea3b9c261072a) (w 0x64411249518536 0x255611f85e692a7 0x11dc0b881d70439 0x9c01483b492af)))) (q (q (q (w 0xa61908318804f 0xba218cc33f0dd5 0xeba375c4130536 0x4942cf4959877e) (w 0x1ca24adc3770e3a 0x9ec394495d878a 0x25861c687b692bf 0x258e22683670be1)) (q (w 0x10324b2c29b0525 0x92c24549678792 0x1c4c0e9857707fe 0x10c4045847702e2) (w 0xfb24b4c44d0866 0x163a4b5c3e905a2 0x25be2cd896d80c2 0x65a4b8c0990dcd))) (q (q (w 0x18437344d789ae 0x17e406d85da92e7 0x36c2f349758ca2 0xfa24bbc65d0c0a) (w 0x1edc137497987f6 0x1c4c0bf896b12f7 0x5c423b81d30aee 0x25f621984310116)) (q (w 0x25fe218834d0be1 0x8724c0c4930d91 0x9ac4bf8951019e 0x1c4c0bf83ed12fa) (w 0x5c423b81d30aee 0x10cc218808b08e6 0x426084837483a7 0x8ec3c8c791091d)))))))) (q (q (q (q (q (q (q (w 0x24006850492fb 0xc9422f497f801e 0xed24c1c48b08bf 0xe341d74985871a) (w 0x14e629c83a4930f 0xfa24c4c321062d 0x14dc0a7498b87fe 0xaa416d414f894e)) (q (w 0x26360b8821c85b7 0xd1413888310a51 0x16b421e85a89063 0x2646226848a931f) (w 0xbe24c9c3850c85 0x209a155c2ab054a 0x9ac1ba42f98876 0x1f9c061482784d2))) (q (q (w 0x62c4bf49958672 0xf343b483ae932f 0x10ae21583909333 0x21a60e3807710d1) (w 0x104a4cdc45b08e5 0x1d244cd499d8796 0xf624cdc99d12fe 0x267e0bc85810a92)) (q (w 0xa424d0c2a90691 0xa4618d8857000e 0xf7c0e987fd0865 0xe340f781d28637) (w 0x268e0bc83d883df 0x57c0df800b117d 0x11443f1897f134b 0x269e1c684310872)))) (q (q (q (w 0x218a4d4c7ff12fd 0xeba4d5c2b105a6 0x1f8c4bf83c3134a 0x218c1f688370316) (w 0x26ac4bd49a5871a 0xa3a4d5c38d04f6 0x13c0c249ad8672 0x223c14d89ac935f)) (q (w 0x6ec04289af0292 0x26ac1c680070116 0x26ac1f18874935b 0x26ce15a897a9363) (w 0x26b428282831362 0x26ca4d6c04f071a 0x1c2c1418875071a 0x13c1f189ab135a))) (q (q (w 0xa3c0038316935b 0xa2c18985049363 0x9bc15a89b09367 0x206418a8504936b) (w 0x26cc4da82690506 0x13c4d684390ff2 0x26b64d5838d07c6 0x21fc18a82bf0a09)) (q (w 0x10c4243850690ff 0x9fc141887f136f 0x25ac1f489ab04d6 0x25ac4bd838d135a) (w 0x26924bdc38d135a 0xc14432843108ae 0x26961c6826d0ff2 0x26ac002828f0fee))))) (q (q (q (q (w 0x141a4d6c97b10c6 0xa2c4d989a5114a 0x26964bd8863071a 0x9bc4d883fd0a0d) (w 0x26b44d28961071a 0xff64bd88631356 0x10c422b84530fb1 0x18123ecc26d0612)) (q (w 0xa3c3ec826f10da 0xfb4431818b1356 0xa3e1fe838d12f6 0xa3c3cf804b1349) (w 0xe344bd83ed07fa 0x10c038858e851f 0xa744bd83ed0f0a 0x26da021c38d051e))) (q (q (w 0xcfc28b43fd862a 0x218c1fb86048f0b 0x17cc12788be8fb3 0x34c2d8833f0a2e) (w 0x1244177890d0102 0x1f6430585070e22 0x14141fe85f10876 0x21cc2fd872f0086)) (q (w 0x9ac13f8283053a 0x18244bd8863051e 0x26a2021c9ab071a 0x21fc43183ed0316) (w 0x26ac1c682690506 0xa0e0218451089e 0x25ac43183c7132d 0xa0c13789b5100e)))) (q (q (q (w 0x113c4d5838d1366 0x269a141c04308a2 0x25fc1e383af005e 0x10c1c688630316) (w 0xbc0dd8504851f 0xa3a14ec3af111e 0x113c137896b059e 0xa3e1c6804308a2)) (q (w 0x26a41c681490539 0xa0c21c828f078a 0xa0e021838d08a2 0xa3e21981b103a5) (w 0x1ff40df429d871a 0xe3421884330116 0xf1c0dc81d2878f 0xe341418433053a))) (q (q (w 0xc6c1f642838086 0x10c141818107d2 0x7c423c429d871a 0x113c13783c510e6) (w 0x25fc0c0896b053a 0x10c14181b11002 0xf14457429d871a 0x6fc3f1896b04de)) (q (w 0x141c6844f08a2 0xa7402182830016 0x10c1c6829d03a6 0x9bc13f887e837f) (w 0x144d583ed12d6 0x6fc3fc84390506 0x6044d4429d871a 0x6fc2198451053a)))))) (q (q (q (q (q (w 0x10e1c680430506 0x6fe1fc83c104dd 0x6fc1e98269106d 0x1fe4228828388aa) (w 0x24e44bf81b10866 0x14027818110c6 0x1b7c1c683b502da 0x248c0c241818086)) (q (w 0x10cc0d98184853b 0xc6c22b82828637 0x62c1f1897f053a 0x1b7c1c683b502da) (w 0x6120c0c1810086 0x136c24f4283849e 0xc6e03b84a0853b 0x18121e3c1eb03ce))) (q (q (w 0x6fa0c0c1810822 0x10c36f86050f6e 0x10e1c6818107d2 0xcea0c0c3c504dd) (w 0xae417341ff83fe 0xe14379850287fb 0x145e17b874088af 0x1bce325833f0b6d)) (q (w 0x754216808b0385 0x1f6617784388e83 0x1f8e19a829b0fe1 0x181a400c0b90bf5) (w 0xa6c23c48078086 0x94c2fa487f866a 0x18431d4961849e 0x256e194895a92f7)))) (q (q (q (w 0x15da409c37b1025 0x12443c04577801e 0x1f4e1bc87d28f03 0x1c22425c37b1095) (w 0xdfc17d470986f6 0x2466248891885f7 0x1dca468c37f11a1 0xde42c34773826e)) (q (w 0x1bbe24886ee8b0f 0x1fba2a5c3790a95 0x124c3b747ef84d2 0x73e24981ce8edf) (w 0xee24a4c1311291 0xdf441643b9872e 0x1f4624a87d0905b 0x22223e2c3790f89))) (q (q (w 0xddc3a1488984d2 0x25f6249897c8e87 0x10ca1bbc3770a2d 0xcf228bc7f908c6) (w 0x9143b7433d804a 0x198a4d2c663132f 0xe3440249a786b2 0xe141d248058dbe)) (q (w 0x26ae13983a69353 0x26b61f489af07cd 0x102e1f4896b0815 0x24006800f0a65) (w 0x1a4c21e8696935f 0x212c39284829363 0xde14f80368e4b 0x16c2029c2d500a5))))) (q (q (q (q (w 0xbdc21042d59002 0x117e22f88b69003 0x24006800f027d 0x26ce0078138916f) (w 0x13d2191c32308c1 0x10f432544618992 0x1bce379863c89eb 0xf3a458c3251161)) (q (w 0xc3c21848db91b6 0x1f9e18787e6936b 0x1e02298c2bf0a61 0x120a2bac4910aea) (w 0x15cc17cc34705f2 0x26de370857d0a56 0x180a4dcc2730bf1 0x1e7a021c6070086))) (q (q (w 0xba2025c04b009e 0x26f613d89bb8236 0x16fc1bf811b0b61 0x26fc37585c8937f) (w 0x26fe1ab835504de 0xcd44e0c34d05c5 0x9bc4df89c384f2 0x4ba4dfc35706aa)) (q (w 0xb3c3ce49c580c6 0x46c08c89c785ce 0x17041bd85b10f66 0x4942c547b3937e) (w 0x16f41c085b1137f 0x138c3c047b38f66 0x3c004813a89c7 0x3400486188f03)))) (q (q (q (w 0x55431d4619801e 0x36c2ef49c98cfa 0x273608987091397 0x11d24e7c3bf111d) (w 0x3b44e54475889a 0x2a404c85be9397 0x12ae0aa84aa93a3 0x274e07180ed0ba1)) (q (w 0x27561bc837b0bf1 0x194a4ebc0dd0bad 0x27662dc85f50136 0x27442db809b0c79) (w 0x55404c85c493b7 0x3c004851293bb 0xa6c36849df801a 0x4f415d87e293c3))) (q (q (w 0x1b4421a83ab010a 0x9bc19287b70fce 0x1ef43da879f13c2 0x2a40f549e3861e) (w 0x279e497833893cb 0x262a4f4c1b310cd 0x81c12c498b82fe 0x68e0d181ec93d7)) (q (w 0x1b1a4a6c2f71299 0x124c39249ed892a 0x6e421a4725848a 0x27be04283388373) (w 0x121238fc71f0691 0xa6c20949f18926 0x27d6171826f13e7 0x27de21e84491171))))))) (q (q (q (q (q (q (w 0x53a4fcc243094d 0x12040a7c43d0892 0x27f602a82e893f7 0x23524ffc0650ed5) (w 0x1e341ec4a0180aa 0x281618a83529407 0xb9a503c2b90fd1 0x282e0318a098576)) (q (w 0xfca506c0e9092d 0x86423b43f3898e 0x283e1f78410898f 0x27d63f9826b13e9) (w 0x28461fc82b107d5 0x284e1fc82b507d5 0x285639782b90e39 0x285e3f7835511dd))) (q (q (w 0x286621c87f9062d 0xbe639c873f05f1 0x1f4a50dc0a5092d 0x11340b84a1d8a4a) (w 0x112e18f844a943f 0x1c72443c43b110d 0x6942764a2186b2 0x28963aa84789447)) (q (w 0x289e34887550825 0xef2514c2711155 0x28ae1d283a9052e 0x28b612c82031449) (w 0x954517c1250b39 0x65c08781ec9463 0x28360728a0c9467 0x27c50d4a35893e)))) (q (q (q (w 0x1e460bc87909437 0x112e211844b084d 0x108a51bc38d12d1 0x14d40a083870882) (w 0x16c02b84a28883 0x28ee1fb84109473 0xdbc2ee4a3d8d22 0xf043944a3f8472)) (q (w 0x276c2fd4a418826 0x29161298a309487 0x17ea523c2a90e3d 0x94c2fd4a45948a) (w 0x84c10a84c09493 0xc243fe8434842b 0x225a3fec26f089e 0x101e2088413080e))) (q (q (w 0x234a525c1790449 0x2936114822500f6 0x75e0ec81d70915 0x962527c1b110cd) (w 0xdcc1fa4a51949a 0x294e16483f486e7 0x1c3252ac9a307ba 0x295e112822901be)) (q (w 0x295c277878d14a9 0x129c1c185dd0aa6 0x1a2c0e28a4f049a 0x11ec51881dd0c36) (w 0x93620b865302f2 0x1e6a52ac3c30825 0x93421a848b0806 0x295426081b108aa))))) (q (q (q (q (w 0x1772126c8831462 0x10423cdc23906e2 0x1e6c1268a57880a 0x2922126c8830ca6) (w 0x28c432985dd01b6 0xb242a983f48f37 0x29664d183dd094e 0xf7252aca550981)) (q (w 0x296e1c285810a92 0x129c52ec5471455 0x6444fb83a494bf 0x120421e8a4d02f2) (w 0x104420983ef076e 0x12bc29d82590d22 0x123c2c184f90ae6 0x186c345868d0afa))) (q (q (w 0x8ec2498a3103ba 0x17724fbc6950ca6 0x1042530c0db06b6 0xe3444187b71176) (w 0x268a531c9f70d22 0x13ac3c6857313f6 0x8ec249822909de 0xd8c2ee49fb82f2)) (q (w 0x17ec07680db0d12 0x220c50789fb04a6 0x1a2c531868f0d22 0x1a543298a310c36) (w 0x27de34b89f7073a 0x15f42b98a0f0901 0x124c4fb89b10d22 0x1a5432986970476)))) (q (q (q (w 0x1fbc4fa869093ef 0xe3446588be94c7 0x2854397871d14c6 0x29964fb8a3104a6) (w 0x27d43db834d0a0d 0x94c397871d0fde 0x27dc348838f1462 0x298438e4a6794ca)) (q (w 0x283c4fd82530bf6 0x194c518861b0d16 0x1a3c533839d0d22 0x27dc34a869714ca) (w 0x27ee129871c93ef 0x1674108812d0b7d 0x8ec24984e304b2 0x29861aa826e89c7))) (q (q (w 0x1a544fb84e30d25 0x1c22271c6530d2e 0x64c08949f780c2 0x204c38f852d0986) (w 0xa8c15c868901da 0x203e11d880f13ea 0x19dc03084930df5 0xfe453046fb901e)) (q (w 0x1a2420984110792 0x138c34b86530df6 0x1bee51882530bf6 0x138c37d88f31139) (w 0xd6c3cd46fb8d22 0x5d427983ea8f37 0x13ec27587390452 0x298c1ce8a2d09f2)))))) (q (q (q (q (q (w 0x2854397871d0f36 0x8ec24986fb04a6 0x28c427186530d2e 0x13ce249862489d7) (w 0x1edc312c4070981 0xe744ce838f1006 0x138c5188a270d22 0xfbc4cf46fb89d6)) (q (w 0x1a445128411070a 0x1a4c27982590406 0x194c34b823b0926 0x1bec275868f09c6) (w 0x1bee1aa840689e7 0x10223cdca2f0e39 0x104437d839d0fde 0x1e6c3978691144e))) (q (q (w 0x138c27584f304a6 0x138e51e84099462 0x1c24275ca390281 0x1f94256819f0352) (w 0x186c34586670dc2 0x13ce0768179092a 0x1edc26083cd04dd 0x934202838f149e)) (q (w 0x1a4420884130eae 0x194c51884f30d26 0x102434a84e30d1e 0xd64344424d948a) (w 0x2302126c409049a 0x1034174868d076e 0x1540308677103a 0x13c437884ad0e12)))) (q (q (q (w 0x5e4076822909de 0x101410a874a89df 0x1ca43c9838e842b 0x13bc524440592c6) (w 0x1a4c344868f0ca6 0x1a445188215080a 0x194c51f840909c6 0x10241ac824d0812)) (q (w 0x8544fd8a30842b 0x93650083da842b 0x85620483590429 0x1752202c2530e5d) (w 0x18ac0d744098412 0x127425980f0835f 0x454380819681e3 0x96c12f8330893b))) (q (q (w 0x4d403d81ae8967 0x91e2308246835f 0x176a200c40107d5 0x9cc3c14461848a) (w 0x10b421781d289c7 0x10060bf8400885b 0x212a277c05511a1 0x16c48d44f185ee)) (q (w 0x18ae4bd85f289e7 0x194e3bd89110b6d 0x16c237dc61f01e1 0x1c0619489db013a) (w 0x26c3cdc0610229 0x1e0600687809007 0x203e45288bd07cd 0x204e2d582090b29))))) (q (q (q (q (w 0x1b22452c209105d 0x1a7a460c5e7048a 0x5f2488c5e701ba 0x28744924963807e) (w 0x17cc452860892f7 0x267e36c87ca914b 0x27d64b989750fad 0x176a500c19909d9)) (q (w 0x1c2250ac67901c6 0x1b843ee84ad0326 0x11e2512c0ed0476 0x12b44924a27877e) (w 0x140038100945b 0x28be0ea85768203 0x1b0251fc0ed0c6d 0x1ec51c477d8efa))) (q (q (w 0x28962498a24948b 0xea2176c50f05d9 0x2b4282450f8706 0xd2417e8346815b) (w 0x864228847685fb 0x26ae0aa89aa9493 0x128a527c2730751 0x10242f5403b8076)) (q (w 0x18ec10486848813 0x253621d894c94c3 0x26a2115c1790455 0x15dc50c4a6382aa) (w 0x19740bc86bc94cb 0x194403085f494cf 0x3c45b8a6494d3 0x244c0c58862801f)))) (q (q (q (w 0x16f44ba87be94cb 0x1a1c030892492eb 0x14944d04a6b8bda 0xae445f4a6d8226) (w 0x29c62bb873a94df 0x1c424d6c3f71359 0xc942314711864a 0x198c07686a494e7)) (q (w 0x146028807094eb 0x4442cf80ed0b2d 0x198c0bc86c294ef 0x29ee0c183ec94f3) (w 0x2600680091365 0x19520e1c1d50385 0x5a24d9c5d701ba 0x28e426f402f805e))) (q (q (w 0x155c36e85de94fb 0x2a0609d83ec94ff 0x14a01bc173006d 0x7743804053831e) (w 0xb6e1bc82da8e03 0x154222fc14d08bd 0x4dc0a745518732 0xfce1cc83f2829f)) (q (w 0x1bea1bec37d1005 0xe641b946fb8cd2 0x66e09a819a86e7 0x2682401c38112e5) (w 0xe6c0a7497386f2 0xbf61bc82fc829f 0x18020c5c18b0f01 0x26c2ab49a19372))))))))) (q (q (q (q (q (q (q (q (w 0x2a0e07185ec9373 0x1ba2259c4b30ccd 0x26e42f346e98006 0x1a4432e85c90c0a) (w 0x1bb611f86ec9373 0x56a438c87104dd 0x131438684d10002 0xe644d14001826a)) (q (w 0x65c0e48001072a 0x1cac0bc822b0452 0x12ec25f87210a92 0x25d42fc400181da) (w 0x274c4e585fc82b7 0x102e09d840a898b 0x5a2268c0bd0c39 0x1c4453982010296))) (q (q (w 0x25d619284348e23 0x2b2539c06311b9 0x1e541c740ad8162 0x2443eb82d48163) (w 0x2a16182843485ab 0xee0a080150075 0x2112459c1bb1165 0x211604886e10a56)) (q (w 0x9ba023c04f008d 0x62422f4a878eae 0x145a0c4c9ad0f0e 0x4ec0a3813d0f0e) (w 0xb44208445f827e 0x2a024d6c82105c6 0xaec1714a818572 0x1f660cc87d89513)))) (q (q (q (w 0x1a42545c0bd0f69 0x15b2546c60506fe 0xce419d83030502 0xe0433c42818182) (w 0x94c2b6c9d50bfa 0xd5413e826e93ab 0x1dac39787ef151f 0x163a548c2530e5e)) (q (w 0x94c3978a9100ca 0x2a46127821506fe 0x19f2549c0c1121d 0x2a4254ac6010702) (w 0xe0434042818502 0xe042de4a918c0a 0xa044fd4a978b62 0x1a6c1bd860093f7))) (q (q (w 0x1a941bd860a9533 0xa04487856c9537 0xa0612989fb0182 0x27ee34f83790d01) (w 0x292a54ec3790b3d 0x26942eb4a9f8eba 0x182c1c08686934b 0x26943ae876e9543)) (q (w 0x14141bd8620934b 0xb964e282e48c43 0x271634f837b0c09 0xba2542c4531509) (w 0xdec2d84aa38092 0xccc1714aa58b82 0x1952553c3331546 0xc1419c4aa986f6))))) (q (q (q (q (w 0x1c641bf85049557 0xa60148352955b 0x14ba557c7990e51 0x134654684d10502) (w 0x2ac634e837b0c05 0x2712559c12d0f65 0x9e417244d189a2 0x2a3405c84d104de)) (q (w 0xd541ab84d10576 0x1e6413742e586b6 0xd5c1aa82e509a3 0xe0434142e5951a) (w 0x180c1c0867e956b 0x2ad655a8606956f 0x252a55cc3030fe1 0x12c6246847f0962))) (q (q (w 0x2692172c2e51521 0x232439449a58422 0x1a841bd86069577 0x94c17289c4957b) (w 0x2afe4b2841285cb 0xa0455682bb05c6 0x2c2556c71d05ca 0x1b2058c8b3062a)) (q (w 0x1ddc37589a51566 0x1c42559c35b0c0e 0xc5405884350106 0xa043b28ab30376) (w 0xdfc3968aad0016 0xd54137824f042a 0x1c7417287ef1442 0x1fbc1aa826f11da)))) (q (q (q (w 0x9ba058c2e50e3a 0x1c461ab83551386 0x2a9c31049c38162 0x9e405e8621866a) (w 0xa0405887290f32 0x93c55489609443 0x1044169856692c3 0xce2553c9ad04f2)) (q (w 0x210619083251082 0x2a9c420861511dd 0xb9405889c31442 0x2ab615e845e9553) (w 0x1e643d088c9017a 0x2e41088aa49567 0xc8427f833904b2 0xfe4242826f0af6))) (q (q (w 0x1d84559841107de 0x2a6c4b0823b091a 0x2c44e182811442 0x1d624b0caa905ca) (w 0x9e44138aa58256 0x2ace30a826e9553 0x28844b088411552 0x2c417282811386)) (q (w 0x18c028800c8163 0x146539812e801b 0x1014058c2530161 0x10ec4d28762880b) (w 0x7dc54b843510fe 0xc3c19c80b903f6 0x2a842b68405049e 0x254420941f78162)))))) (q (q (q (q (q (w 0x26943d980b903f7 0x2ad444f8763087a 0xd5c13782e503ee 0x2a841ad840506aa) (w 0x93c058856d06b2 0x1a941bc86868163 0x2c612980b083ef 0xd5c1aa888304dd)) (q (w 0x2c438e8a8d05cb 0x1ece03488dc880b 0x2502202c2530809 0xa1440d892b027e) (w 0x210617480491037 0x2c41408727050a 0x93c4d24281880a 0x2e455a8a97087a))) (q (q (w 0x9bc13f833b0da2 0xd5c1aa835b1542 0x1014058876306b2 0x226a46ec2530502) (w 0x9bc13f83c50da2 0x23741ac835706aa 0x166a058c4050162 0x2c44ea4405953a)) (q (w 0xde42ef40b18502 0xe0431d42818bb6 0x8241bcc0b10be6 0x17cc1bf863c8703) (w 0xdfc30348dd8162 0x258639689b1087a 0x2c42f9837b0c7d 0xaf437c881a86f7)))) (q (q (q (w 0x8241bd49a58e4e 0x237610488dc9387 0x206a4eac7011485 0xace393881f0566) (w 0x206e3b1889f1521 0x220c5484a218702 0x2a5e3f184129487 0xfbc2b4884d08d5)) (q (w 0xbbc4a584b10afe 0x10f42468a91152e 0x2adc54a83591542 0xd5c1aa826f1486) (w 0x9bc5108ab51036 0x12c61ac835706aa 0xd341e283910add 0x1d8c44f887f08f2))) (q (q (w 0xd5c13783590702 0xe0610184b106aa 0xa843b4802102c9 0x11aa010c3c10766) (w 0x13a42b481eb1052 0xe0c21085610afe 0xd3404880210ade 0x9fc19a833b05de)) (q (w 0x5961ac80b1091a 0x15e42b5858508d5 0xd341f383ef08fe 0x10f40b2848d152e) (w 0xd5413783591542 0x12aa2bcc37906ae 0xce419a809104e2 0xe442bc8a908aff))))) (q (q (q (q (w 0xd5c137837902ca 0x10f41c084b106aa 0x59655a83591542 0x1f8c1c8834d0add) (w 0x1d8c44f87a5078a 0xd5c137835902ca 0x59638884b106aa 0xd5c13789e10825)) (q (w 0xde6548816506aa 0x5941bc890104dd 0x17420b2c35506ae 0x5941ad85dd06fe) (w 0x1cb446e899686f3 0x5941ac896106f2 0xd6444f8a8c86f3 0xd5c13783790eca))) (q (q (w 0x141a1bcc16506aa 0x104c1c7829b1382 0xdfe1aa83591106 0xdfc1c0c9f30f75) (w 0xd541ab826f0e5e 0x594546816506f2 0x3440b7821c86f3 0xa8423c847303b2)) (q (w 0x5be058827b078a 0xd5c1bc88ef1519 0x207a0b2c16506aa 0xde65538727059e) (w 0x12c60b2856d0e3a 0x15b44648729138a 0x1dfa2bcc1650e3a 0xfbc23f857b09d2)))) (q (q (q (w 0x270c54c84110122 0x9bc19089a50672 0xdec38e848d0c2a 0x1d843948a9b087a) (w 0x15e44e281650ada 0x2af438e856d1192 0x9e4394447f82ca 0x1ca41b588f48af3)) (q (w 0x5942b6871d0962 0x14f2258c165138a 0xe0c138819902aa 0xc943db8335086a) (w 0xdec30a826f060a 0x269454c87611386 0x1c742b6847f0962 0x23dc2b744b182ca))) (q (q (w 0x12c40b289c48af7 0x1e6437c86208963 0x11fc258827911fe 0x11fe0b2856d0e3a) (w 0x80c23b83251565 0xc8455944b188fe 0x13a40f580910672 0xdec0aa83a50a82)) (q (w 0xe1425881650e3a 0xedc5588a99157a 0x1be415987291136 0x59438e856d08fe) (w 0x12c445887ac8963 0x11fc37c82b30e52 0x12c60b2871d0ada 0x1edc13786151389))))))) (q (q (q (q (q (q (w 0x1be4159838f0962 0x12c60b2871d0ada 0xb3c2a0c2d307cd 0x15fa310c32504de) (w 0x80c30a826f0642 0x2a641bd862108ee 0x15b425889a50722 0x1c7423f889b076e)) (q (w 0x14f22bfc1650e52 0xe0c13882030332 0x1edc19a8477086a 0x18541378305064a) (w 0x269454c837b02aa 0x59438e856d08fe 0x5944e284b10afe 0x33c267882686f7))) (q (q (w 0x1be406144b18252 0x232447f87990962 0x11fc2b680b106f6 0x1c3a0b2c1650e3a) (w 0x48c329437b82aa 0x14f60ce870e88ff 0x10160b281250809 0x12141f7841113f5)) (q (w 0x9143e584fb0e72 0x824246891d0502 0x7dc3b880b10f5e 0x169a0fbc7a70e52) (w 0x59409281f706f2 0xdec35a42818e52 0x4942d543798c8e 0x123605d88f086f7)))) (q (q (q (w 0x1ca428b456d82ca 0x15b409f813d028e 0x5940fb87b30df2 0x1c4608c83388aff) (w 0x265c2c6471d82ca 0x1c72396c98f0b5a 0x1cbe30a826f0642 0x26941c8857b0e39)) (q (w 0xa042bf872f0e52 0x51420541f783ee 0x7de3d381f6828b 0x256c140c2511461) (w 0x1e9c0b280b103ee 0x102e128816483ef 0x59420282791375 0x594058828103ee))) (q (q (w 0x4644a8457b92b6 0x169a397c1650aff 0x104c0b28761824a 0x512397c1f70e5e) (w 0x4943d84145827e 0x15ea397c72f02ca 0xdfe0fb872f06fe 0x7dc39783810af5)) (q (w 0x26f40b2437f86fe 0xb9a1c0c72f03ee 0x594283811b069a 0xe041c7835904d6) (w 0xe062bd872f03ee 0x1fa408b8a05027d 0xae41fe88430f66 0x1cbc0fb826902ca))))) (q (q (q (q (w 0xd641bf83810af6 0x46c37541178af6 0x7de39781f702ca 0x1cb21bfc11b07f9) (w 0x48c3298125023e 0x7dc36380b102ca 0x45e08b857b06b2 0x46409287b50f61)) (q (w 0x1b420fbc40502ca 0x10ec3b743819286 0x15ee23c84730406 0xc1423b8713086d) (w 0x1a40084437889e 0x10dc1ba82cf05ce 0x59408f81250162 0x1be4159838f0ada))) (q (q (w 0x1e72008c11703ee 0x51409f8119112a 0x1be420580110f66 0xa042b681f702ca) (w 0x464ad81650162 0xd5c09288ef0b4d 0x4408b816506aa 0x5c43d584328023)) (q (w 0xf7c17142b388ee 0x1ca40b7829b071e 0x11cc4ab82b30916 0x113405881650246) (w 0x460fb8011022e 0xd6444d857f0f4d 0x4943d88165080a 0x5be008811702ca)))) (q (q (q (w 0x232438e88f70f51 0xa04008816502de 0x2c64ad81650162 0x226c3d3829b1375) (w 0x2c41ac81650022 0x273a008c11702de 0x94432e40b1933a 0x596008857c822f)) (q (w 0x22920b7ca830d49 0x124436341f78022 0x44372859e8503 0x17e43e28602880b) (w 0x3b41a3440b8bfa 0x10de36e85250022 0x1b8a2b6c09105de 0x274c38f46e38022))) (q (q (w 0x1c7a38ec0110552 0x1cb600880e3047e 0x1cbe0088a01136d 0xe3416987b706e9) (w 0x124c397476390ea 0x47c2ed8a15047e 0x1cba3b2c6870cf2 0x1cb42c6476f81c6)) (q (w 0x167c2d282a902f2 0x1c7a396c765024a 0x5bc53c82a90eba 0x1d9439686c30d4a) (w 0x1c7e08f8011043e 0xc84396c61506e9 0x209c3b2c7630fe2 0x289238fc71f023e)))))) (q (q (q (q (q (w 0x19e42fc87718022 0x274c397477f8d0e 0x1c723d2c4930476 0x1c7c3d2471d82f2) (w 0x1db439189cc8f4b 0x177c00889cb00c2 0x1dfc3d285fd0d3a 0x1d7438e476d8e3e)) (q (w 0x1dfc3b686a50d86 0x1c7641387650e3e 0x444f580990db5 0x1d96095859a8db7) (w 0xbe23b6c23b0e5d 0x27dc25d87210e62 0x8ec249858f01da 0x16b4095859f0022))) (q (q (w 0x1c7438f812b0eca 0x440aa84d68e3b 0xf2c1fd897e89af 0x1fd238fc4130822) (w 0x250c19d47318796 0x1024059836906da 0x13fc45382530ca6 0xa043b680e3091e)) (q (w 0x1c7430280110e3a 0x2cc076876c8167 0x1af2059c71d0502 0x1cfc1a286810552) (w 0xbbc00882810b02 0x2cc1c787b70a0e 0x2ce38e869f0e3a 0x21423b6c23f0edd)))) (q (q (q (w 0x111c2a882c90596 0x24742428483052a 0xf5433785e70476 0x1cfc3b680b30d02) (w 0x1b8428685810e72 0x2ce008871d0502 0x1cbc076811f0c11 0x1db405985eb0476)) (q (w 0x1c7434f871d0502 0xdb40c084728167 0x80c453418186d2 0x13fc241843b08ee) (w 0x442c08739091e 0xeb2059c0b30476 0x21c41e2827f0852 0x6061b68181123a))) (q (q (w 0x2ca140c0850ae1 0xeac21840b38926 0x16b21d6c33508e6 0x1c7436444298256) (w 0x5e438a40b38166 0x16f433f82390422 0x111e3428a150bb6 0x46419d827f0e51)) (q (w 0x1f1448585e48aa3 0x2fc49845718022 0x15c2246c48d0672 0x15c600885810e7e) (w 0xe3c24682ef0b3e 0x87c22381250aa2 0x111e09180b306de 0x15461d981ff0041))))) (q (q (q (q (w 0x101238ac3c104fe 0x19e450a85f9108a 0x84441f44058022 0x4434285db0b7a) (w 0xce40488a7e8e3b 0x15c44b982ef0c06 0x12b42c0873f13a6 0x177a2b8c0110dc2)) (q (w 0x15c435185c10b26 0x1c74008848f09fe 0x10142b8859e8b27 0xdbc2238593025a) (w 0x125434244058166 0x38c11c8a46888f 0x12542f586c10efa 0x1a8a2b8c011043e))) (q (q (w 0x15b43f14593892a 0x15c42c9456d92a2 0xdbc20284470ae3 0x8e42ac44058166) (w 0x24c404284388ab3 0x139c088471d8672 0x15fc38b472f8022 0x194c38182588aff)) (q (w 0x94c008848f09fe 0xd9c137857f0246 0x1db6059840506d6 0x1ca23b7c2090e19) (w 0x2cc3b689ed0afe 0x84416a476d880a 0x182411c88a504b2 0xce404886e50ba2)))) (q (q (q (w 0x1cfc27f834705de 0x274c1948581091e 0x15b216ac76d0022 0x1d1c38b87290782) (w 0x2cc3b682d513da 0xb56059836f080a 0x41412c81cd0edd 0x13b425a84ff00ee)) (q (w 0x8e42c0848f0fae 0x15fc34f41cd8022 0x732194c0b30e52 0x177c19485fd1396) (w 0x1a64351859306de 0x1014059841705aa 0x10cc0f982b2839b 0xf144a8838f0962))) (q (q (w 0x113423984cf0e52 0xace05981cd03e7 0x18120f7c44d03dd 0x24408c869f086e) (w 0x11cc39483c912a2 0x7bc3f182ef089a 0x113423984cf0566 0xe3a059c0b3039a)) (q (w 0x24e20e6c71d10e2 0x9fc439833b0056 0x21e413741ef871a 0x1b3a159c3f710fa) (w 0x104a16ac493092a 0xcd43f883298756 0x209c39683210f6e 0x15b6008882e8757)))))))) (q (q (q (q (q (q (q (w 0xb5412786531182 0x182c50e8a6a8e3b 0x1db634385ed0d86 0xeac059871d0cb9) (w 0x176c3e285e48e3b 0x160439f834701ba 0x1a1a3b7c0110816 0x4b42d3446188c2)) (q (w 0x1c761d5871d0efb 0x1fc23bfc6151141 0x80c3e547a58642 0x120c21d87a988ee) (w 0x14b429184ff0ae6 0xaa42498245068a 0x194432d86630bae 0x1dba3d5c0110caa))) (q (q (w 0x1ebe3f882ef04a2 0x1f2c09682070b81 0x18fc2be84f90b3e 0x443d786a50bbe) (w 0x1fc417787ab049e 0x209c38e80b30f9e 0x944249876c8afb 0x1ebe24986a48bbf)) (q (w 0x2cc3d5857d0bbe 0x209c3e787f105de 0x212c2fc457d8e3a 0x212c30145df8bb6) (w 0xd142ef82a90bca 0x81c32345df8022 0xeb23d5c7cb0b92 0x177c24182ef0876)))) (q (q (q (w 0x13e427d85230e72 0x124c2f382450f56 0x169c096824f0eda 0x15f405981170cba) (w 0xeb62be869f0e3a 0x1b2400884930b01 0xbbc08b85df0e7e 0x2cc1d6869f0fe2)) (q (w 0x165208bc57d104e 0x18121d6c5a302aa 0x1bf43d645238e4a 0x23dc1ba82d30756) (w 0x45c3b187f10f4a 0x265208bc8270e3a 0xc844ba43ab93de 0x177e441891c8afb))) (q (q (w 0x45a37ec01114d9 0xbbc41845df8bbe 0x1c7600883390676 0x1c9632887c50cb5) (w 0xb54373809103f5 0x102c095896f0022 0xbbc08b891d023e 0xb541c787b70a0e)) (q (w 0x23b448e41fb8bbe 0x7ee08b81fb0bbf 0x17e431d89710b79 0xdb443847638022) (w 0x1f1435e476d86d2 0x1db417782d50d02 0x6023b6c11703f6 0x2643cd418186d2))))) (q (q (q (q (w 0x4432386050b92 0x45c0c0876c8f57 0xb7a0c0c1fb0d3e 0x4415487c5109e) (w 0x130c048879a8edb 0xd14030852d0e3a 0xeaa205c0110816 0x102c17784390252)) (q (w 0xe3c12886bd0552 0x604059865d0d02 0x93c4c0811703f6 0x1a7c0fd80b30cba) (w 0x4ac2cb418183f6 0x102e059811703f7 0xbbc21787fb0689 0xeae00882330756))) (q (q (w 0x163c2ca89dd1005 0x1cac1d58175032e 0x160428187630e7e 0x4a4095801112de) (w 0x7bc08482d50216 0x604127891d04a2 0x45c1b683690816 0x5544ee86008213)) (q (w 0x12a437f81e70217 0x169a0c0c0110b06 0x247447683698256 0x191a084c109022e) (w 0x167a1b6c6b502aa 0x42408b83ab8256 0x198424a87c48213 0xbbc32d865503e6)))) (q (q (q (w 0x45e1b58367039a 0x73632e857f04a9 0x102e23983c90cb9 0x194408b81cd0e51) (w 0x17e208bc0b30212 0x4940f585bd0132 0x123c2cd84e9025a 0x4431d87151392)) (q (w 0x111c53087290d02 0x1c5439441cd8212 0x15fe0088582885f 0x160e281850b0ed9) (w 0xe3c3b787d90301 0xcec243885c8303 0x7ac0cc80910866 0x15fc0aa84a90e1e))) (q (q (w 0xe3c0c0812d0b46 0x139c3cd41818412 0x4b42cf44e78022 0x55427380990b82) (w 0x8240c085fd0d36 0x37403086fc8303 0x1a8c2f586c10c12 0x1ca40e682510302)) (q (w 0x6060848117085e 0x10be09284950b55 0x12542f5897b0d81 0x10bc3a386fd80c2) (w 0x6060e681810b26 0x1f4c19c81190be5 0x16043e2873f05de 0x192c2ea8645092a)))))) (q (q (q (q (q (w 0x440e681810c7e 0x1af43e2869e8303 0xdac43882ef13da 0x4240c081cd06ce) (w 0x13a4048887a8e3b 0xbbc24783390872 0x82435e80110f8a 0x20943044763871e)) (q (w 0x1d8c00885eb0d82 0x45c128869f13da 0x191c38e81cd0302 0x7bc13741818302) (w 0x4241c6886506d6 0x1c5c1e688b6839b 0xacc40c82490496 0xd9c1b583f70efe))) (q (q (w 0x1df42e441ef8212 0x139c38ec0990567 0x1ad4302820902aa 0x7bc34087610d8e) (w 0x191c0c081cd022e 0x6040e6811703de 0x160a0c0c10906de 0x443e141ef8022)) (q (w 0x1d8e45b8a708b07 0x7ce08481f30301 0x30c1f081010465 0x12c44ab81191322) (w 0x1f8c4a88313085a 0x113408b872908e6 0x6040f98969039a 0x406084836f0212)))) (q (q (q (w 0x45e33084950e49 0xbbc0f7848d14d1 0x125438a8117071e 0x1974328865b0cc2) (w 0x2cc32a81090e52 0x45c1278100822f 0x42451d865c822f 0x40412780b3022e)) (q (w 0x11342058728822f 0x93c08481170166 0x1e9414840b38202 0x442080c0b30fe2) (w 0x4408a41098022 0x456008832a8223 0xd22089c0110225 0x441a341178022))) (q (q (w 0x73600883448303 0xcc20f7c011065d 0x4419641f38022 0xcae008834a8523) (w 0xb7a16ec01105b9 0x4437342df8022 0xcbe00886ee865b 0x1bfa198c0110aad)) (q (w 0x4424743458022 0xd260088580868f 0x140a1a5c0110dc1 0x442af440b8022) (w 0x12360088784885b 0x1f5a247c0110fc9 0x4420e44b18022 0x140e008897c883b))))) (q (q (q (q (w 0x115a2abc0111215 0x4445444578022 0x160600887de8abf 0x15d2370c0111399) (w 0x4427645758022 0x1b9e008879089db 0x296a17cc01105f1 0x443ee46ef8022)) (q (w 0x1c560088a228dff 0x29fa24ec0110939 0x444dc47258022 0x1dbe0088a768edb) (w 0x27d2237c01108dd 0x44259477f8022 0x1b9600886e48967 0xd2a008c0110f35))) (q (q (w 0x1b8c3e94785945a 0xb4441a46e38926 0x1b32168c4110fe6 0xf2448147918926) (w 0x4023cdc72912ce 0x1e6c3c841018f4e 0x1e9628e81ee8f23 0x1ec64ed89d50be5)) (q (w 0x19323d9c4930d2d 0x124c2e747c38926 0x1f6624986ba8faf 0x10423eec4930d0d) (w 0x85c3eb47df87f6 0x1f96054809b0f86 0x11cc206844f0fed 0x1fd624986c28fe3)))) (q (q (q (w 0xc843ef87ed116d 0x18541ba87b7089e 0x40c41387f10796 0x1edc55947ed8f22) (w 0x1fc41df87ed071e 0x40e3c88103104e 0x1fb617188f70669 0x177c24981030bd9)) (q (w 0x1cce39981f28207 0x40c3f8c8ed0f4d 0x11343a484728207 0x1e463c881030ff7) (w 0x206e08486dd13ad 0x87240fc8850655 0x18c174482583b2 0xc1e05e83069053))) (q (q (w 0x44a1e7c951079d 0x2c062482f81b6 0xfec40e40c5800a 0x20c62618346903b) (w 0xd2241ac16509f1 0x5e4247483f8e72 0x12f425489e49087 0x152e1c1854a908b)) (q (w 0xcaa425c2f70b05 0x266c304484d85ee 0x21461c286c0909f 0xaca416c3851059) (w 0x105c44d482b9056 0x21c616a89810206 0x1c6c09787e50059 0xb3c1378327123a))))))) (q (q (q (q (q (q (w 0x1e9c3d7827106ee 0x21c41e487f30546 0x40c20b889d0f66 0x1f0a016c98105aa) (w 0x48c3eb809d04a6 0x1ebc1388377005a 0x22743f987a70546 0x21c41e48103082e)) (q (w 0xb64c082d50f66 0x24943e1824f0bad 0xc9e3d788d10dc2 0x154193811b0e35) (w 0x21c41e487a7123a 0x1c2193c98105aa 0xba44b2802d0046 0x130c2088053064e))) (q (q (w 0x20cc17b81cd0a5a 0x1e9c3f987af0546 0x227443883c9123a 0xb544c08103082e) (w 0xb3c16040238f66 0x1f5c091871a805b 0x198a029c09d0152 0xe442a043278926)) (q (w 0x26040818417113a 0x1fac3eb454185aa 0x1e3c0f980cb0f86 0x12dc257851b020a) (w 0x155c3a1852d0a4e 0x124c3ae85ed02de 0x260408187af05ee 0x4942d640cb85aa)))) (q (q (q (w 0x8c2498a6b0e36 0x14c0f9851f0986 0x32c193824f0f86 0xb42a0826f064a) (w 0x105c44e87d904e6 0xbdc41380230fba 0x260408187b30f5e 0x2534065410585aa)) (q (w 0x14642ad8a7b064e 0x14c1bb81f30546 0x260408187af05ee 0x1884065405385aa) (w 0x14c3e1824f064e 0x9cc1c88827020a 0x40c20b889d0fb2 0x8c3ee82d51302))) (q (q (w 0x227c3d340538f66 0x2604081841700a6 0x227c48e405385aa 0x2604081841700a6) (w 0x20b43fa405385aa 0xf243d387af05ee 0x1f743d98413076e 0x105c44e87d90046)) (q (w 0x14c16a89810206 0x8c19087108047 0x1be4249863480a7 0x105c44f889d0202) (w 0x8c16a89810206 0xf2c1838213001a 0x4043f687cd1136 0x33c029812f113a))))) (q (q (q (q (w 0xc9423b83210672 0x105c011889f123a 0x364c082d50206 0x80c00684ab0f85) (w 0xc9419c84770122 0x226c1db87d90642 0x227408087ed04e2 0x40c20b8023113e)) (q (w 0x1e9c396898105aa 0x40c20b889f123a 0x2082006c98105aa 0x23fc3d08279155a) (w 0xd641b587291192 0x2aea011c00d0df2 0x8c00683590ff6 0xb8c024852e8047))) (q (q (w 0xcec04386f905d2 0x340118579066a 0x12624a86608047 0x1b2a029c41113d9) (w 0x27cc41040cb892a 0xdac1ac805307ee 0x14e4f6800d0e52 0x33e34882f70d3d)) (q (w 0x14a081c95f1041 0x169c029c00d0f36 0x5be24a86c0820b 0x17aa109c4950b99) (w 0x6e44c642d5892a 0x1b1422684cf116a 0x1cfc0c082ef019e 0x3434887bf0976)))) (q (q (q (w 0x6e62e4869f13da 0x1d440b883c511b5 0x33c15186c5089a 0x26c32e84370aaa) (w 0x37401186910372 0x4b409285c90c0a 0x27b413785e70d3e 0xd9c1b5836f00a6)) (q (w 0x8e082800d06b2 0x12542e6809d0c95 0x41624a864a80a7 0x1a020dcc4950d71) (w 0xe0c40a42e38046 0x1f2421885450d6a 0x1b141338275089a 0x33c17882ab054a))) (q (q (w 0x60408b86bd05de 0x12f439f853b0fa6 0x1814488882b0976 0x27b423286910ec2) (w 0xa54355866f0c52 0x179c1ac869f0e52 0xb72067c00d06de 0xa9402e84d305da)) (q (w 0x1cfc285811705fa 0x24408484bb097e 0x18a417782f30672 0x1a7c14a86ab0cde) (w 0xd9c42b82710d8a 0x33c39480230166 0xdbc1ac86051222 0x206435e4267801a)))))) (q (q (q (q (q (w 0x149c2ae8421070a 0x181448882670302 0x1b141b7869f06d6 0x10ec42c83910d6a) (w 0x215c14d8473090e 0xd9c1ac80230166 0x344f680cf0e52 0x121c20a40cf8ec2)) (q (w 0x944388821484cf 0x11ca13ac2f705de 0xa9640582958fc6 0x343a5847104cd) (w 0x9d43c8842e84cf 0xd642c94275819e 0x99c23942ab801a 0x99e00687290792))) (q (q (w 0x9d606782750556 0x240a155c039092d 0x103400680cf0e92 0x33c16ec749019e) (w 0x283c1eb42ed801a 0x14a43c680cf070a 0xbc613a82a9039a 0x7cc0f582710761)) (q (w 0x94c082865300a6 0x6e41e088590e9e 0x149c274851b05e2 0xe4c15481cd0a5a) (w 0x8c394888902de 0x34067812304ea 0x4161768593082e 0x121c178c7930e51)))) (q (q (q (w 0x341ac810485e7 0x164c2a585f0820b 0x34179835906ce 0x944024817904ea) (w 0xbb406781050196 0xbcc3da840485e7 0x4640248a3b02de 0x34067802304a2)) (q (w 0xbce17681050196 0xbb41b783590ae1 0x9441768049001a 0x7cc12980528093) (w 0x9cc1d1853f0a3a 0x20ec05983830e9e 0x1c5c1ac836b076e 0x32c17981b90092))) (q (q (w 0x48c13a8023020a 0x12600680cf05da 0x14e1ac88890e51 0x164c05988890df9) (w 0x8c1ac836f0e52 0x3406780490e8e 0x84c09482d48197 0x41608889250136)) (q (w 0xedc1c188490371 0x14c38b883b10ea 0x14ec1b5802307ee 0xd642c98105097a) (w 0x3406780cb0e9e 0xb52029c0490e8e 0x1cfc029816f0fa6 0xdbc2c981050976))))) (q (q (q (q (w 0x34024874706b2 0x1d1c03080cb0e9e 0xf2c10d40498092 0x1ffc207839280a7) (w 0x122065c3cb0ea2 0x3600680cf05ba 0xb8c0118267088d 0xb3c3f4400d801a)) (q (w 0x126006832c8047 0x15b2067c2f703e5 0x340b24105801a 0x1c9440d865482df) (w 0x84e0b285588373 0xf9c02783590059 0xa42016c78707ee 0xd22027c33f0136))) (q (q (w 0x99e39f821b801a 0xd2a13ac55b0435 0x341a242d5801a 0x7ca171c1a505bb) (w 0x342af42ed8a3a 0xbf628e82d485e7 0x102a193c4250691 0xa8c08b43778a16)) (q (w 0x101625682d48763 0x2240a3440d8212 0x11cc4128478881f 0x10be3c6840a884b) (w 0x249a21bc6f10815 0x111e17382e9055e 0x1282238c0dd0961 0x59437a44958392)))) (q (q (q (w 0xedc255c4650e6a 0x77e0ef8a2a896f 0x12fe3488a3b0725 0xe4420883fb14a9) (w 0x12da28cc6910726 0x1a544d88413001a 0x202a25bc4bf0d22 0x7661df847903b2)) (q (w 0x1a441c88519096e 0x12fe4d884aa896f 0x2442df80330061 0x1c640f381ed040e) (w 0x16743b98073034e 0xe9402a805900be 0x135c1468167038a 0xefc1e484c102aa))) (q (q (w 0x12fc34a83cb0eaa 0x1a4c348863d076e 0x102c378834709d2 0x60c0bf84130cee) (w 0x28f43488a3102ea 0x106c12b81e68063 0x5942b98581090a 0x5541d2834709d2)) (q (w 0xedc25f86950eaa 0x102c37886930c7a 0x1a4451e84130d2e 0x12dc01883e907de) (w 0x1f1420c83d68063 0x12ac39b86890552 0x1a343aa83c10d2a 0x10441db83ef14c6)))))))))) (q (q (q (q (w 0x1a4c348863d0826 0x102c3c686f10d1e 0x1a52019c6770062 0xedc25f8a630eaa) (w 0x102c37886930c7a 0xc434780330826 0x104c34840318d22 0xedc52084be8067)) (q (w 0x1a4401983bf0d2a 0x1a3c21b8a6282cf 0x19c174428d8d26 0x135c4b1811287d3) (w 0x246c04f81088833 0x17ec20c805b1472 0x50424f84cd07d2 0x16741fd84c1038a))) (q (q (w 0x12fc34a83cb0822 0x87c333861b0d16 0x1a2426183d51462 0x1bc41d382710f76) (w 0xd1c51d80310816 0x55401983b7051a 0x1a440b3868d0c7a 0xf342094031801a)) (q (w 0xf2c23a416784de 0xc434882030e6a 0xfa652b8690851b 0x1304208840302cd) (w 0xc4348845508a6 0x22418b416787d2 0xc5a044c321069e 0x8cc0c3800b06b2)))) (w 0xfa421a83210112 0x59c24583f70062 0xb3c6911462 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600871),(6,129),(7,8966099522201434030248),(8,157235464626198),(16,1085494517279801526),(17,13893214343),(19,127008760782983),(20,8929210537655118545042),(22,1139543212648317134),(23,126457193234599),(24,133055269748822),(25,15571009622),(27,128103306305670),(29,247607957051754753504219119631),(33,1040418382992457758),(35,13892935819),(36,2080555022),(37,1094495120404078731),(38,129207784136843),(39,12618117929806504124441),(40,8670902046638243774603),(41,136905372278937),(68,14363025563),(86,6752197464743073595422),(88,1121528813870399670),(89,133605294268622),(98,963857191877664907),(101,1139547611097522345),(103,12618090910408099020822),(120,1825580289944514897476308764278790),(122,8966104026352293486731),(128,126458267287752),(129,9335106470618062250188),(130,491576),(132,157232243359766),(133,8486213926214093299735),(136,157232243326990),(137,157232243359758),(138,1540279456911474758),(139,190221619118106),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(160,222108060123170),(161,92918531571846),(162,9298240006262598221958),(163,99515601338502),(167,563016481727365219),(173,708163969013848120577982390350),(178,3383424),(179,9335016374983598686294),(180,126455112851590),(183,413),(184,16712106153),(190,1342130966965346314),(192,190221619183642),(194,102266125508746),(196,76473708765689471985008826),(197,130304208887976),(205,30225580726326077035724806),(209,11437247068317056942099),(213,11289668611578937106450),(214,11289920813158069854226),(215,282270278373146871828672757766),(220,10552519497145680912406),(223,8892398125847945208020),(224,1089971177462849682),(225,1103514962096447634),(230,190221619183690),(231,208928685137973),(233,9187577560622870315190),(235,139104060121269),(236,136905372786869),(237,1135043461982617789),(239,891425031574011809570312609843),(247,1540279456911376406),(249,1540278906820018198),(251,9150404802562128052254),(253,12483534906),(255,118210789040295),(265,70372704059421),(266,14362820694),(269,416),(277,11585037213481465954335),(291,37480390031619712922959900),(294,13356375013869389955087),(307,347),(314,371),(315,12027664488512367419398),(318,113812943519879),(320,102266997989527),(321,100616858067082),(326,9335016371684190634041),(327,9187577560622870315189),(328,1540279456911474710),(330,9187577553474702426318),(334,168781746176034),(338,9187577559522016379086),(341,117570471080877648846643206),(345,1966104),(353,8634062630277010899082),(360,72846414743955679271837896),(362,428),(365,12322906976431257542726),(366,30790016974870),(367,1504245711217672206),(369,517946396499173398),(370,16175128795),(374,1932092074401251350),(376,139104396083431),(377,63779392733266),(380,1032515441575166157706720935962),(381,12618090908207934595091),(382,343),(383,12470404365078758055954),(384,12470512453668838203410),(387,118211795673235),(396,13872528070710125060121),(397,34458075469069042502090775),(401,1135041812513841332),(403,576524531696025650),(404,132506655154375),(405,1558295504352788506),(406,70370824732686),(407,563016481593032760),(408,1288061931101593622),(411,968389381894381715),(414,118211594018951),(418,576491542320398358),(419,3539072),(420,3408000),(421,3506304),(432,9335092953221707718855),(433,14698479773),(436,1966237),(438,131956831862823),(440,16980181149),(441,558506282278354978),(443,2744448),(444,11438062316066542919730),(445,16644300920),(446,1288077327485624345),(447,129207314800799),(448,8966158071747718054092),(451,194620672491619),(452,194621209395299),(453,1288077325875011610),(455,15705358563),(456,16242229475),(457,16242262243),(469,14631018586),(470,126456052187175),(472,190229135450138),(476,299613227610234533880162320418),(477,197919140266056),(478,197920146923592),(483,6287829257686260463036423767113762),(487,8855486620552029077654),(488,76171477306278366437531848),(500,139102583627862),(505,490950638600355874),(506,200119438647372),(510,129207314800782),(512,1058458625931436205),(514,287),(515,136905372631213),(516,1116992773615460380),(517,3473536),(518,2080587798),(519,950359037580492934),(526,7708172398800220013494626989596701),(530,1121523862779265176),(532,16912719996),(533,134705611301043),(534,4280162592939940921418),(535,2973824),(544,8195009592078595304595242908794914),(547,1040451924674601102),(549,921139219441970303187357696050),(555,4722884455657577693222),(559,74962367019223544285446278),(560,1135020366264647741),(567,576527279736946744),(568,576510782163099670),(575,136351656960057),(582,38690090862199362336251929),(583,576493191252230170),(586,34458075482583139919085586),(587,14351864145614343323654),(588,113809588076679),(589,14499438098204019736582),(590,189172077151043598),(591,213311967100962),(592,34458075469069042502090770),(593,14942159955973048975366),(594,15089733908562725388294),(595,224856839192610),(596,3449143),(598,3514655),(599,3547451),(600,70370824765462),(601,188030850195478),(602,3416349),(604,3121439),(608,963869287847886934),(609,3547423),(610,981871590654828571),(611,136905573703833),(612,220458792681506),(613,3187043),(614,3186987),(615,139104933011640),(616,968390482010407062),(617,14647165200672710262850),(619,576517380843585550),(620,3547439),(621,3186995),(624,3383607),(625,13208332681419566997559),(627,2914837795464362057750),(628,3547447),(629,30225580694789333429927951),(630,576493741612089370),(631,1288108114348269599),(632,12765664862997775114269),(633,122407096840658888262115343),(634,9150404784419448447030),(635,80273610948675),(639,3547457),(640,3318099),(641,68723436568618),(642,711649014735487006),(643,9298276039463033012434),(645,3481935),(646,3514703),(647,1612413468081176614),(649,1035908187906162790),(650,12507189738243388162054),(651,9298276039463032750258),(654,3514711),(657,72541378911018773903982621),(658,2842911),(661,3514715),(663,131951194357894),(664,1058466323049701515),(665,1116972981198831736),(668,1860043827621675046),(669,3449191),(670,11437526324480443850790),(676,3416427),(680,8892375605649576894662),(685,3416435),(686,3449203),(691,76171477306278366437540040),(693,3449209),(694,8590426168),(695,1135039063265132746),(698,68727597850684),(699,98968060395688),(701,136904767938620),(702,16309199026),(703,3440768),(704,70377133736044),(705,70374851756058),(706,1974377),(707,38689869442725882091987023),(708,1441222253462618141),(730,684627416971264024),(751,16712081565),(760,9003105606939157643476),(775,819735405792378934),(777,837749804301860922),(778,1974477),(780,927840490828922958),(782,120410952876179),(786,75264524565541074700140630),(789,927841589400092687),(792,1414199006430904346),(794,1134987379708313724),(809,136351656902713),(872,133605361377478),(873,196819561537603),(874,1612398074985767010),(875,3383583),(876,2629919),(877,4722636729085937795097),(878,1288079525166702614),(879,1094503917638443206),(880,10552519480646496935950),(881,4612167953620597465117),(882,576510784042164246),(883,576519580202524722),(884,1338782651207984607975840436797446),(885,132505044328590),(886,11585118260681968443421),(887,4722884455657577725994),(888,3481959),(889,9150548930945954291766),(891,74962367014719950362837190),(892,14430101639),(893,539769060099315557196938428422),(895,576493741612023834),(896,711652309847171095),(897,131951864815675),(898,13892698183),(899,118210788794503),(900,1288079525166702606),(901,1094477525801844870),(902,4206308038458818846738),(903,1396182408629731366),(905,837771247731761298),(906,4722884429816101527578),(910,131945086574615),(911,9187564045422250147870),(912,3416379),(913,2580767),(915,127008023109834),(916,2072776),(917,3481903),(918,1135039611879981212),(919,2066283055127776673814),(920,136905372393641),(921,1292580927314640918),(922,1117010367546572857),(923,16980336840),(924,3416445),(925,1139547611231699122),(926,1094504467595583658),(927,3416411),(928,134704335896755),(930,1134993976173994014),(933,139104932995256),(934,118211393167502),(936,139104933011688),(937,2744607),(938,1121524414682021974),(939,16980517069),(940,932353985121222790),(941,8486484121853924925523),(942,138548934582331),(943,1035930179346415677),(944,1966239),(945,9335174031206992150696),(946,13825712206),(947,8633787858466026315806),(948,16174620839),(949,127007485706375),(950,86447051503473952019415192),(951,10552519497144875606038),(952,68725584125983),(953,445884951620042758),(954,32342455320772237928316934),(955,9298275992726473170974),(956,1360145915297710094),(957,136349642858551),(958,1966233),(959,62266542610603334072262678),(960,98967590625448),(961,1612345298024710199),(962,576510782163099662),(963,1139543212648317098),(964,13651108582383788974135),(965,986406529451647123),(966,3481963),(968,136905371951218),(970,1058466323049865370),(971,127007486189710),(972,118211393167510),(973,16980582641),(974,118211393192086),(975,1094495120404332698),(976,118211393175753),(977,968389382498762887),(978,1932092624492609558),(979,1794248),(980,1441288786331803677),(981,10552618574138595016783),(982,1121530463741853896),(984,963870386419859479),(986,133605361377430),(987,16309305557),(988,133605831172309),(989,129207314800838),(990,120410617782426),(991,1288077324264357913),(992,1414162721943052317),(995,2028466290842674116885172300431366),(997,175930249510941),(999,16712081639),(1000,1693485959163346969),(1001,12765628834200219279389),(1002,1139539913509298381),(1005,1085494518957400233),(1007,16175161517),(1008,118211594346675),(1009,1049465171444646094),(1011,133605361377415),(1012,13893189767),(1013,136905573720217),(1015,1035948325181448397),(1016,16712081627),(1019,15906537672),(1020,133605831123122),(1021,139104933011697),(1022,9187573043827022823607),(1023,136904701657257),(1024,13651113095330339184727),(1025,70374046031894),(1026,73450914556265487358607560),(1027,1058472916629209118),(1028,1040455772629557383),(1029,136905574195431),(1030,113812742398087),(1031,9335110971468507898056),(1032,8671005660219757420744),(1033,136351656837177),(1034,891425031574011810672575840326),(1035,11437373169657520209951),(1038,1121528814138876077),(1039,12766115222959639707671),(1040,1053962173465329862),(1041,1711438235534458909),(1043,138553096478876),(1044,113812742217867),(1047,1288061931101593614),(1048,2351232),(1050,2629760),(1051,76171292834334579537576138),(1052,9298240006267967471818),(1053,76473450479738995181469900),(1054,13892116495),(1055,3121280),(1056,8523364149786775699590),(1057,576519580135342106),(1058,10588822942266880737311),(1059,14020966784797806403643),(1061,576523980329639962),(1062,12765664862997775466522),(1063,9335137963375833579550),(1064,9150638968851158327395),(1065,129758144512205),(1066,110025605586145804856950858),(1067,1089990971021230278),(1068,1089998118048161993),(1069,1085494518957547718),(1070,132506990485703),(1071,127008022667399),(1072,76171477315286115515269330),(1073,1094504467595583690),(1074,1139544311555875029),(1075,1139544311555596466),(1076,1378133375638200343),(1077,916177787583101432530488442964),(1078,1085496717980950733),(1079,198468560125986),(1081,127008761258150),(1082,8966180598543021719758),(1083,127008022642823),(1088,136905506611381),(1089,16175128777),(1090,14429085719),(1091,1666466566462398514),(1092,76473487400253688167121097),(1093,1414224295265525810),(1094,136904768422005),(1095,1044962122311057576),(1096,16712106041),(1097,1121529913650512103),(1098,1085496717980852429),(1099,1121528814004502732),(1100,1121523315976560841),(1102,1135044011537342695),(1103,1135044011537342665),(1105,132506923630797),(1107,1441222257891827768),(1109,1612416766616059942),(1110,13208990287230585585702),(1111,1121523866068074678),(1113,1094498968963309715),(1114,1121529911972421813),(1115,124806650757288),(1116,4206335085348504633378),(1117,1085497818096500936),(1118,1058462474557808840),(1119,1058470170803519626),(1120,138554572505149),(1121,1139547611030405333),(1122,9298240006267967594703),(1123,13651153627726985224245),(1124,1089990971021189321),(1125,1058470171139195019),(1126,129207784562827),(1127,127007486197961),(1128,1288077325875011598),(1129,4206308040108220506130),(1130,13892698187),(1131,1121530463137849543),(1132,127006881923177),(1135,133605092679827),(1136,1121529913046376658),(1137,1121529913046393045),(1138,9187573055373639852232),(1139,1094495119531794579),(1140,129206509478030),(1141,129206509478086),(1142,16712081609),(1143,136905372631244),(1145,1121529914053189863),(1147,14161633480),(1148,1044962121035997319),(1149,136904701190297),(1150,601707171482019217629267410998),(1151,1094492920844198035),(1152,1094495120404373705),(1154,139104932528309),(1155,16443343048),(1156,1950089428668301334),(1158,116009685147786),(1159,118211392749703),(1160,1080983767805583387),(1161,1094503917571096746),(1162,14020102025498287628317),(1163,8043600130098720235574),(1164,175930250043445),(1165,122407096840658888262115334),(1166,1638557),(1167,1441222253462593561),(1168,819754099772031030),(1169,1121529913046163637),(1172,118211392708743),(1173,118210788909194),(1174,1630362445917470759),(1175,98416425255046),(1176,8966135548799832473746),(1177,1094498968963571890),(1178,1094498968963571893),(1179,73450582456316567458594962),(1180,1040455772025569414),(1181,127008023109782),(1182,118207903088787),(1183,138554573168812),(1184,1040455773166624934),(1185,1040449725651321031),(1186,8523413693780991590534),(1187,1058470171944542378),(1188,31133529501157608485175306),(1191,11437499272096421175334),(1193,1414163272303001639),(1194,1080949680864993339),(1196,1121528813870399654),(1198,139104932929767),(1199,139103724757191),(1203,136905372827849),(1204,9335174031210683580598),(1205,129207784546474),(1206,86871082917903),(1207,113260302041103),(1209,1558304301049831450),(1211,1080966175754780699),(1212,1085496717980573866),(1217,9335169527061367193780),(1218,1094503917571063974),(1219,1094503917638443174),(1220,119861130453138),(1221,1139539913509134509),(1224,1139547611231781052),(1225,8486321992267675230262),(1226,7933045807683017572498),(1227,68727261823005),(1228,1085494518957547689),(1230,16712081577),(1231,157788307652637),(1232,8486430102296889712670),(1233,1630362445917470779),(1235,120409006506042),(1236,13208386729564038815782),(1237,13208337187767973437495),(1238,1085496167688167622),(1239,1116991675178483832),(1241,8043618171433854951451),(1242,1099011914909573335),(1247,10671554584),(1251,118211392749710),(1252,1035941176207327271),(1253,981870484633411611),(1255,9187564043226314096808),(1256,963853886832238615),(1257,711654509138894875),(1260,7896044219949998620695),(1261,963870386016215063),(1263,1035926881885814886),(1264,1094502817254269129),(1265,1094502817254269082),(1266,11437373169657520111647),(1267,968389380619190406),(1268,1139544311555645621),(1269,1441222253529718809),(1272,208915598770236),(1275,1288079526509109279),(1276,1842040973782655010),(1278,13893156879),(1279,127007485730951),(1281,1914089222441812010),(1283,129207314800775),(1284,120410415939723),(1285,120410415964299),(1286,117570471193471488694116358),(1287,1974381),(1288,1085496716705767594),(1289,1085496717511073962),(1291,9187564042676088783055),(1292,8966135553199758000274),(1293,117570471175457090184601610),(1295,139104933011625),(1299,136905372786872),(1300,1612416773058781222),(1301,13283268087715086483494),(1303,134702188298408),(1304,117660227911766),(1305,767614100285683726121861111835),(1306,247607957310049702933336121350),(1307,9335174031210683621558),(1308,14942159955973921456143),(1309,16980517099),(1311,6863008500583537827867),(1312,16980517095),(1314,122406174435901208373977103),(1316,136905506594969),(1317,1414189110893436978),(1318,777460802746696892727100358698),(1319,13208332681419566997542),(1320,6491148538203038290185648475652138),(1321,200119438647371),(1323,16980517037),(1324,7342539317994102932668354847391778),(1326,15054155518791203438630),(1327,886401339703400408729478545442),(1328,1117005969499996217),(1329,13208386729564038815799),(1330,1094503917571096749),(1331,131957100331051),(1332,927843788423381007),(1335,8670987648569691291786),(1337,129206508986507),(1338,9298140900131283918875),(1340,1135035761441079339),(1342,11326598117526849339407),(1344,71032730817082908377956486),(1346,1139544310817661106),(1347,139104395886792),(1348,120410416398475),(1349,1094495120404177043),(1351,986402131538985095),(1353,118211393020039),(1359,11585690271164783878194),(1361,113813078196363),(1362,932353985121329286),(1365,133605092925590),(1367,139102651015318),(1372,8486488680436583743688),(1375,1085493968396411014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4439483cd0065 0x28c40b381b30982 0x15b20b3c3e90062 0x28c412484c1051a) (w 0x59c11a800d07d2 0x61e41a87ca82cf 0x120a146c697001a 0xa321a7c1650ae6)) (q (w 0x49c2ce428d82ce 0xd12146c28d0bba 0x504258832d148a 0x11240d743cd9232) (w 0x7ac2358039002e 0x15ac084811103d2 0x13e427e86d709c2 0x17ec14687b1079a))) (q (q (w 0x199c30d868b04a2 0xc420b821f0c7a 0x28c40b38697001a 0x7a639a8695076e) (w 0xf1a146c8310225 0xe0c29c43c782aa 0x9640bf897909f2 0x340e282430982)) (q (w 0x1bc445c83a4879b 0x1a2c1e683c709ca 0xf540aa821f0c36 0x7a41e587551122) (w 0x105c0b38697076e 0x28c431e86910062 0x1144227862482cf 0x1a441e5803102ce)))) (q (q (q (w 0x22440f3416783d2 0xc431e84330332 0x1a441e58624878f 0xd1c27483c7089e) (w 0x5540b3838f1246 0x28c400680310c7a 0x7a43aa8691077e 0x59e00683468063)) (q (w 0x1822018c0310065 0x20fc24240338e8a 0x44c01d822883d3 0x1c841a584ad0962) (w 0x15a43e842298692 0x38c11c86fe878f 0x9cc3d2834a81c7 0xf36006857e8797))) (q (q (w 0x16020f4c23b03d1 0xe1435a43e9887a 0x7c06880348807 0xecc174816b00de) (w 0xf1413d84790542 0x2f4060852e803f 0x1be21783dc806b 0x197205ec2090cc1)) (q (w 0x1ba068c69f01da 0xa860bc816b801a 0x123a1d9c00d0dcd 0x1c8c3764419834a) (w 0x1b74076881e885f 0xdc09082548867 0x10ca21bc41300e2 0x86c1a3873f0986))))) (q (q (q (q (w 0x10dc1298607001a 0xa8c50580450d42 0xba432f828705ce 0x10de50783da808b) (w 0x10cc350445582f2 0x130c22a86bf14de 0x86c1a3873f0a92 0xa8c1298607001a)) (q (w 0xa1432f839105ce 0x16141d3443385d2 0x342bf853b08ab 0x9c4219864902aa) (w 0x11417482850d6e 0x81c10940458d8a 0x48c08f85cb0bd2 0x94432f82530c92))) (q (q (w 0x29f43844213801a 0x130c0508237035a 0xd1c37286ff091e 0x10ce076800d02f2) (w 0x1a4c2198a3b0d7d 0x7743168671008a 0x1b143b886cd04aa 0x11610986070cbe)) (q (w 0x154219c8310e11 0x197c1098607008a 0xca41c84045801a 0xca65058a6f0f76) (w 0x283424f823714a1 0xcb40cb81130036 0x13640b284f902f2 0x341a384af0986)))) (q (q (q (w 0xb9c15184368037 0xd242a4801b00aa 0x1a8419486bf02f2 0x19c412a81dd008a) (w 0x84c303862d0d5a 0x116362800d0cbe 0x16a200dc1dd0035 0xfbc0f44045808a)) (q (w 0x3451d84110d9a 0x6c12a43298d8a 0x1a0c19486bf00c2 0x18b43568671008a) (w 0x6e32f82130c0e 0x34a022c2b91195 0x18416f40818102 0xca610381ea81a7))) (q (q (w 0x200a21bc00d0795 0x9cc0674475801a 0x12163d282d4819f 0x34a15bc2b707d5) (w 0x1632247c0110ea6 0x20bc30544ab848a 0x44a25bc6630bda 0x7ba000c0ed0002)) (q (w 0x10bc19841ef813a 0x5a4017880c885f 0x5a64148758805f 0x10c2056c0b50159) (w 0x5fc4bc44bf889a 0x138624988a68983 0x5a2272c26b11c9 0x12441f44169800a)))))) (q (q (q (q (q (w 0x7a624981e887d3 0x124e078803911a1 0x9261258249116d 0x24aa125c2090be5) (w 0x25144a08285000a 0x1466256876c89fb 0x2aaa140c2810869 0x149408940bf817e)) (q (w 0xfe420841818302 0x170404c863e8a37 0x16e410886608a3f 0x19e407686508a4b) (w 0x26cc089452d8bf2 0x6f421c45398dc2 0x71c0d743138626 0x150612586088a7f))) (q (q (w 0x1b1a05ec0bd0c6d 0x13822a5c6470412 0x155e35185558412 0x18142acc0610d01) (w 0x236057808c8abf 0x1d742eb82450cc5 0xc5c48680808ae3 0xfb2040c2b9057a)) (q (w 0x10621f3c3e70316 0x7c4834419801a 0x15e61df88a31016 0xa3a07ac2bf01e9) (w 0x127a147c3e708a2 0x2a8c3d04451839e 0xcfc1e5457f84f2 0xf2e2d885fb0f62)))) (q (q (q (w 0x15d2019c7910065 0x160630585d1048a 0x1602246c2f70919 0x181c3948609123a) (w 0x3421d834e8b03 0x24742e88245069f 0x1ea22c9c7290c16 0x164c2cec34709fe)) (q (w 0x1ca43058581001a 0x182a2c0c91d0ba2 0xcc48e85d11046 0x10441f78581082e) (w 0x105c019883f0e52 0x1814019c5810e52 0x16fe006884a8b27 0x1bc42eec00d0815))) (q (q (w 0x3744e985d68c37 0xf1a2ebc9cb0caa 0x5e437f43c7867e 0x189651f863e8c43) (w 0x170231eca1f0ec5 0x3434486a30632 0x342a582588633 0x182419f85b08cbf)) (q (w 0x1be442087268d13 0x173409685aa8d1b 0x1a4e20b889e8d1f 0x135a34ac205093d) (w 0x68a34bc17700b2 0xb2c1eb41a38146 0x24ac43942c7858e 0x1962165c38d04fe))))) (q (q (q (q (w 0x19121ebc65b070a 0x151c1de46a19326 0xdde00683768d6f 0x44a26ac4d502f9) (w 0x20ba365c0d5080a 0x1b8600683470986 0x1b9e1fb88531075 0x91435a83c90af5)) (q (w 0xd6c3d386bb0bc6 0xedc36a457b86b2 0x1bb6076832a8dab 0x1bd635d82450bc5) (w 0x1a6435688010d15 0x1722345c39b072a 0x1bf630280d10f7e 0x181448f8a350f7d))) (q (q (w 0x172433786ab0c52 0x1fa2384c34709fe 0x23e41e287fd055e 0xe4c14487ba855f) (w 0x2082157c809055e 0xa240b189850046 0x1fac0974023855e 0x27fc137891d064a)) (q (w 0x8c1c9825311d6 0xa2447c8809078a 0x8040ae802e8047 0xbe10b80b50046) (w 0x1fa409482cf06e9 0x1d040e184bf11c2 0x85c23b802f0856 0x1dba017c023000e)))) (q (q (q (w 0x12c425685d70256 0x1efa05ac00d05aa 0x4be2e7860b14ea 0x10440aec3ef03d1) (w 0xb5425680130e12 0x1e6c38441c3801a 0xb5425681c3025e 0xbc10a800d0026)) (q (w 0x276405a85f48027 0x2a4c129802f0026 0x169c0328a8e8027 0x93c00980230fde) (w 0x93c0098a171526 0x1262009c0231526 0x1dc434d4023804a 0xa1c383402f8c02))) (q (q (w 0xaf402383ea816b 0xa7c0b983d2808f 0x2445b8958825f 0x70e142868c82e7) (w 0xa0423b42018166 0x85e182844f0672 0xa0650887df0309 0x2862142c8d70669)) (q (w 0x11453741b18362 0xcb43c6824c808b 0x264008424d8816 0x1924127801a850f) (w 0x17a214fc2070037 0x28ec366812b030e 0xa7c36285a9001a 0x9042b641878b96))))))) (q (q (q (q (q (q (w 0x36424b849f041a 0x24c04b812b0bd2 0x130c03088030226 0x1ab410986070b52) (w 0x341a3862d0ce2 0x64c12640978b96 0x26400d420d865a 0x1b1420883ef041a)) (q (w 0x84c30380970d06 0x342e581870d7e 0x6c09685a88037 0x12c403c832a8037) (w 0x25e1a5852b01ce 0x7ba0c3c20b03d5 0x3437f41ef867e 0x15b41118344841b))) (q (q (w 0x11ba109c00d0962 0xcfc242424d801a 0x68417a8426853f 0x15342a7849709a6) (w 0xf400c83f506e6 0x13644d48197052e 0x156c20586f1068e 0xe1403782c90692)) (q (w 0x686249810880df 0x16bc157c12b0b15 0x5942b98483048a 0x5962e685cf0922) (w 0x13a4387831b03d5 0x10f42248653068e 0x170c2d9815502ca 0x87c2e685cf0922)))) (q (q (q (w 0x5962e2824f0b6e 0x13fc2dc865309c1 0x17342e78491068e 0x15fc2da42f582ca) (w 0x2fc028432d91fe 0x1e9c16983750ace 0x16d42bf8411123a 0x14617a8a9311be)) (q (w 0x173402885750035 0x5942dc85cf0476 0x2cc4f0841480a3 0x7a42ba83ef0036) (w 0x8ec2e680510202 0x1460b285b90b9e 0x4205fc1190b61 0x1ed404885bd133e))) (q (q (w 0x2fc059835b0b5e 0x11e405982030f6a 0x173c08083c9113e 0xcb444f40bf80a2) (w 0x34192859c82cb 0x1e9c48e85af0e5a 0x14405f86f902ca 0x1b4410040518b9e)) (q (w 0x1e9c1e08550817f 0xcd419080bf10ae 0x10441f783e8817f 0x80400d889d0b9a) (w 0x173c05f827f0f4e 0xd64100405180a2 0x2cc37c832c817f 0x596028872906b2))))) (q (q (q (q (w 0x4642d8800d08e1 0xdbc2d785c10122 0xee20f4c05106b2 0x173416381cb087e) (w 0x11cc16d83a3084e 0x142c378878d0aba 0x10b429485270876 0x7a419c82ef039a)) (q (w 0x22242e383850552 0x2324138829b0b7a 0x6c2dd85b310ae 0xd642e087290b8a) (w 0x1441b3816500a2 0x7361ac80508397 0x72c02888590e51 0x1462e48165039a))) (q (q (w 0x6a0b2c26712e5 0x85c13741cb930a 0x7a64b4801a839b 0x8060d28953129d) (w 0x191a163c9330035 0x40a16dc5c9013a 0x264028410386b2 0x1cba196c7b105eb)) (q (w 0x10e400d433f81ba 0xbbc1c1841f068b 0x2cc4f087a6868f 0xd2e43a801a8693) (w 0x40a1fac2f513a1 0x184146410386d6 0x1dc4328428d801a 0x18c2205c6870cf2)))) (q (q (q (w 0x1cf400d441581da 0x10ae4558478883f 0x6a187c30f0035 0x6d400d41b38366) (w 0x10b6218801a836b 0x6a218c4350035 0x1c2c00d438d871a 0xe4e20b8392886b)) (q (w 0x6a0e0c4170381 0x114c00d4439889a 0x1126006846c887f 0x6a226c00d08d5) (w 0xc2400d4305860a 0xc36186801a8613 0x120218ac3150035 0x342414453801a))) (q (q (w 0x113e227801a88d7 0x6a0dec1bd0035 0x3412c41bb8376 0x11b63cf801a84b3) (w 0x6a1c8c4170721 0x141c00d446f8f72 0x1206430801a88e3 0x6a241c8650035)) (q (w 0x1edc00d44858dbe 0x124e3fc801a8923 0x6a20ec00d0839 0x105c44e449991c6) (w 0x134e479801a8963 0x2162283c8630035 0x1b4400d450b882e 0x14a6449801a8a4f)))))) (q (q (q (q (q (w 0x6a2a7c5f10035 0x220400d455191be 0x15b6473801a8acf 0x161a2c5c4171191) (w 0x1bdc00d4587801a 0x16a6480801a8b3b 0x6a2dac00d123d 0x24d400d45cb926e)) (q (w 0x74e0e9801a8bd3 0x6a2f8c8370035 0x23f400d46079246 0x115e00684568c5b) (w 0x6a318c73b0035 0x201400d45178a2e 0x19c63f3801a8c93 0x6a341c9b50035))) (q (q (w 0x219c00d469b9322 0x1afe20b89828d5b 0x6a362c8b50035 0x12c00d46cd9262) (w 0x13b600684ec8097 0x6a368c00d13d5 0x1ed400d46df93c6 0x1bfe4f4801a8def)) (q (w 0x6a267c4cf0035 0xbe400d47079432 0x28dc00d42f9801a 0x1c2e489801a8e13) (w 0x7da377c00d0ddd 0x299400d41f7801a 0x1c5600687148e23 0x1dfa38bc00d1229)))) (q (q (q (w 0x139400d4719801a 0x1c6e459801a89cb 0x622391ca850035 0x343724189882e) (w 0x117e22f801a8dcb 0x1b6a392ca8b0035 0x2cc00d46db801a 0x135e00684d68167)) (q (w 0x160a1c0c3810035 0x3c00d4583801a 0x12fe25f801a801f 0x6a393c7510035) (w 0x105c191472d8ff6 0x162600685888647 0x6a114c00d0451 0x343c2472f930e))) (q (q (w 0xc9e00683268e6b 0xa239dc8e10035 0x18f400d4029882e 0x38e00680e28c7b) (w 0x210a1e5c00d0795 0x34219473d801a 0x1d0650f801a8867 0x1602246c00d0919)) (q (w 0x3d400d4581882e 0xc4e189801a81eb 0x1a5a147c28f0035 0xb2c00d4697801a) (w 0x6c60d8801a8597 0x1a2a310c00d0c41 0x85c00d4417882e 0x1a2e555801a842f))))) (q (q (q (q (w 0x1ba04bc00d012d 0x15f400d406f801a 0x2fe05f801a8afb 0x6a006c00d108d) (w 0xd2400d41cd839a 0x6e524801a8693 0x412381c7030cb9 0x81c08247438472)) (q (w 0x1d1e21d846a8e8b 0x280a3a4c5710209 0x268a3a7c5dd070a 0x1d4630086030ece) (w 0x67c52581d1064d 0xb8a0e8c167095e 0xb8e2e48647040e 0x5aa3a9c1a50e79))) (q (q (w 0x24ec3d8475582ea 0x4ac2ca47598122 0x13ec39c84528ebb 0x1d8e1ad80b289f7) (w 0x10323b7c85d10b5 0x1d0c328477f8152 0x77c22547438bb6 0x132425385630a8e)) (q (w 0x37414641df840a 0xb1c04286f68993 0x80c4cb40858b96 0x1754326847108f2) (w 0x1b7c237875d06b2 0x158e341843b061e 0x21407f86710c59 0x16a43d345638ac6)))) (q (q (q (w 0x1c5c1ac864c8b53 0xcc41f784bb0e72 0x18dc2f985d507d6 0x14c407d80f50096) (w 0x19c41a880830c1e 0x12e18786f70122 0x4fc05d848f0be5 0x12c23682a3057e)) (q (w 0x149c13886710ac6 0x16a431d86f70122 0xe3c13f87a68097 0x12e02585270ac6) (w 0x24e2041c0db0519 0x3bc20c4351800e 0x1066065842481df 0xb52212c20904b1))) (q (q (w 0x4c34442ed85da 0x163a056c505015a 0xbf41484563825a 0x158c06280ad05fb) (w 0x17ec04382ef0122 0x18142bf8032815b 0x2b40438a930a0a 0x2444fe80488067)) (q (w 0xbbc17640338066 0x244127821504e2 0x31a019c0330666 0x8e01980870046) (w 0x1eb2056c38d1271 0x4b403640c58872 0x21c17480250186 0x9601183330066)))))))) (q (q (q (q (q (q (q (w 0x8c012833302d1 0x9613882ec8047 0x2622011c1190045 0x8f424f4033869a) (w 0x38406f83b3092e 0x21e0a98753034a 0xc02063c09d030d 0xbb418e807d0a2a)) (q (w 0xe402e8273086e 0x12ca06fc049081a 0xa82070c6670152 0x466327826104ba) (w 0x143406982510bed 0x97412d82d50232 0x70c07041698cca 0x5a416a851d0bee))) (q (q (w 0x199a070c11904a2 0x2a417641698386 0x97c1308788830f 0xa861bb80d2847b) (w 0xc0612f825d0dd9 0xa8211ec2750479 0x61a13ac25d04b6 0x61e0b4825f04b6)) (q (w 0x61e0c382750cc9 0x1dbc28d849104dd 0xa86070866d071a 0x15dc1e187690e5d) (w 0xfec1fb838d0a2e 0x223c24881be8667 0xa8426983330296 0x384336838d03ba)))) (q (q (q (w 0x94432740e1847a 0x3860c385f701c2 0x61e12f825b05d9 0xc0211ec37705bd) (w 0x186c1d4426784ce 0x19ac130825b02aa 0x113c13740e181c2 0xcce0b081ca8543)) (q (w 0x19ba16bc2d70165 0x99c33440e181c2 0x22fa133c64f0b52 0x21cc127826f056a) (w 0xe3438d84f702c6 0x141a1bbc0e10c72 0x93c15f864f02ba 0xd641aa867506ee))) (q (q (w 0x4620aec0e10c72 0x19b40708639049e 0x93c327411982ba 0xdde3f8866e82bb) (w 0x4541d184690209 0xb542ee851d0de2 0x96c1ac86750476 0x93c327825f04c2)) (q (w 0xddc33980e10c72 0x199208cc1190cd6 0x1bdc1338091091e 0x94c2fb81190cce) (w 0x18e412e825b049e 0x94c31c411981c2 0x159c45b425d81c2 0x99e02287df0e62))))) (q (q (q (q (w 0x17da141c14d0505 0x19a4327830104a6 0x93c07086390232 0x38431c82d50a56) (w 0x41411c815c8233 0x17da0aec0e10c72 0x166212ec25d04ea 0x5760ae85d90256)) (q (w 0x33433987eb0b75 0x10ec08a815d08ce 0x61c16a82f30a3a 0x46412f826104b6) (w 0x19940b480e10c72 0x104c33740cd84ba 0xf3429d86d3076e 0xb02066c0cd0cd6))) (q (q (w 0x8bc1f3896b0ed6 0x10b41a286cd03aa 0x1c002848502da 0x72c0b1838d004e) (w 0x3861c68490804f 0xb2c2ce81bf0821 0x121401380e1062e 0x9ba013c005000e)) (q (w 0xf14147844f059e 0x5b41c6802703a6 0x9e0e58163090a 0xba416040ad815a) (w 0xe340fc8344822b 0x7e424941198396 0x57605681cb071a 0x4640ae81ff062d)))) (q (q (q (w 0x46600580ad0396 0x12f40c0856b0631 0x201c04085390bae 0xbbc12981f506de) (w 0x5341a280550a2e 0x10ec0dd82c1022a 0x153c09c88bf030a 0x4bc4958269049e)) (q (w 0x12140b6838d07a6 0x4640e580ad004e 0x7e447b83448103 0x5b41c683c5051e) (w 0x28ec1418516822b 0xe3408a808103f2 0x46405684850396 0x124c0dd81388103))) (q (q (w 0x121c5528374822b 0xb04346854f04a6 0x20420f870b12d6 0x9c0568119022a) (w 0x1202013c38d0396 0x7c4517847907fe 0x9bc439841f02be 0x1202040c38d12d6)) (q (w 0xc5c0408487115e 0xb042a7800b0e0e 0x9bc13d829b04fe 0xe344b5870b083e) (w 0x2061c68491004e 0x124424380b30a9d 0x2b6013838d12be 0x4561a5827b1179)))))) (q (q (q (q (q (w 0x9c05683670a0e 0x141c08a8026815b 0x1fdc08ac38d0922 0x104c2f840e181c2) (w 0x2b401382690536 0x384040811507c6 0x16f43df8676804f 0x2b622e826e8103)) (q (w 0x38614386d90da1 0x14fa08ac2b908d9 0x23440f689e50072 0x33426184e90716) (w 0x1b1c2aa865c8233 0x9a097c6c90c8e 0x13e432f41398dee 0x16424b415d82de))) (q (q (w 0x286a0afc0cd00be 0x58e066828d007e 0x58c0b4c2510c09 0x57c0cb82210cba) (w 0x79c03b81c9093e 0x191c1b6854b03d6 0x12a434086ab0c52 0x5742ee872b079a)) (q (w 0x474128870282c7 0x44a08ec15d0b4e 0x286c51c8197007e 0x127c0a0811d0c0a) (w 0xde40f580770392 0x574254872b095a 0xdb41e685dd05aa 0x1b1c32386290d56)))) (q (q (q (w 0xc208ec0cd0a96 0x23440b6c0911276 0xb5425686470092 0x286c0e4849e8303) (w 0x65402b81eb03ce 0xf340ae84a90302 0x152c32386290d56 0x4620aec0cd023a)) (q (w 0x1240b3805b032a 0x13cc08441198152 0x14820c0c0cd0222 0xd0416f832b0556) (w 0x188a0c2c0cd0f8e 0x61e0988137149e 0x21dc015828b0395 0x6fe46c824c8057))) (q (q (w 0x27c20e5c09902d1 0x181446081130972 0xb341f941d58d92 0x18a40ea8107039e) (w 0x12ec39c84b51182 0x1b5c27c85e70d92 0x14ba083c6050226 0x41207fc0fd01fe)) (q (w 0x1c0c36d41cf8e06 0x7c60c9882e83ab 0x181416a820d095a 0x7d638185e70cba) (w 0x3cc07c80fd01aa 0x67c01d882e81e7 0x1034276820d095a 0x1814355862905aa))))) (q (q (q (q (w 0x33438185e70cba 0x12bc52682588077 0x25dc0ea40f989fe 0x2bc2e4860506b6) (w 0x10c205dc6f70176 0x66439c81d58e8e 0x2a4198842f0976 0x48c10e41f9847e)) (q (w 0x10c423b8171036a 0x8fc0fc8605069e 0xd6c1ac85e70d92 0x2ec348865d062a) (w 0xd9436440bb8c8e 0x1b2411d810482e3 0x77432e854b06b2 0x10c411d834e836b))) (q (q (w 0x7e636483150376 0x2ee32380bb0369 0x2ec1ac81f90cb9 0x8d407082b28177) (w 0xf9434086050466 0x93c323879504a2 0x2ec0038435068a 0x2c079831506a6)) (q (w 0xe0c3aa823281c3 0x122400f81da836b 0x10c4192826f036a 0x38435e82c3071e) (w 0xa8c05d8435068a 0x2c00387bd06a6 0xeea00fc31501e6 0x49c2f340bb8a8e)))) (q (q (q (w 0x86c39085a70f82 0x94c32e81990c0a 0x1814054801081c3 0x12b42d386810242) (w 0x1a44070864705aa 0x197416d82e281c3 0x4860708691003e 0x12b41ad82530ed9)) (q (w 0xce409080e105aa 0x22c003800b125e 0x1ad453386ee81c3 0x1c0a090c7950d7a) (w 0x5c61d9850302e2 0x66435e865d14ce 0x22c07980e10f2a 0xee4bb803a81c3))) (q (q (w 0x2a4468819503d9 0x12b40b483cd0952 0xce4348416985aa 0x2c497819902d2) (w 0x3840db8647000e 0x2a4024408b8116 0x5a6302855f01c3 0x6d630284ef05d1)) (q (w 0x9ec0da41b7895a 0x1a4432384ad0f4e 0x9ec3dd41b584a2 0x8fc257888a83b7) (w 0xb4c364856107d6 0x9bc39b84270bce 0x29bc0ed838306c6 0xbbc00f865d0016))))))) (q (q (q (q (q (q (w 0x1b220edc34d0616 0x1041b283db08fa 0x54c04387730bce 0x1e342ad8779084e) (w 0x86c19381d10e56 0x299c3a983b30bba 0xb9c02a81db0d7a 0x18a403982ef069a)) (q (w 0x7c32e81a50d56 0xe4c1a84087819a 0xd4c170801f0f2a 0x93c32e41d181e6) (w 0x7441da81510ef2 0x1af41a9805505c2 0x1e542ee872b0726 0x11aa0e8c01f01e6))) (q (q (w 0x1b242b88a9f0836 0x111c32e835d06be 0x86c0b585730e42 0xa8c0e88a6702de) (w 0x93c00f86bd06a6 0x4820fcc0f30f2a 0x93c0fc801f01e6 0x48607983530546)) (q (w 0x1cdc1b189550d91 0x21c32e81d10f2e 0x19740d286bd0766 0x76c3ca4087803e) (w 0x19740d280f3010e 0x20f41764087803e 0x181417780a90092 0x191c188869104a2)))) (q (q (q (w 0x13ac3bc41d1849e 0x76e06685dd0e56 0x1cc129835b0075 0x109a0fcc01f03a2) (w 0x191c0d280870806 0x1af410d855b03f2 0x7c0e8865d05de 0xd8c4bb8106810f)) (q (w 0x19c1c8836104f6 0xff453787bb00aa 0x7442d3808707aa 0x19e00f800b0616) (w 0x6940b840878242 0x7c53380870c8e 0x3cc03387950d7a 0x2bc19c40878cba))) (q (q (w 0x9c412881b6820f 0x6d435a836d08ae 0x93c32386bd0d22 0x19c3ca82d5010e) (w 0x1b42090c01f01e6 0x5bc27c8647046a 0x115c13883370b92 0x93c4a286b506da)) (q (w 0x1af400f8393000e 0x19c07980870f2a 0x279c11941718242 0xe140b5817502e2) (w 0xa8c09089450d6a 0xe4c043824f06a6 0x1c03387950d7a 0x19e00f80f30016))))) (q (q (q (q (w 0x944127864702d2 0x24423a40878d22 0x181404383110672 0x21e033868104a2) (w 0x11d2090c3850d79 0x1a4434085c90136 0xea033c60500ce 0x21c03980670252)) (q (w 0xd419c4067803e 0xd603383110016 0x18142e4809905c5 0x23c01d41698c8e) (w 0x1cc01a8169011a 0x7c043865d01e6 0xd603383110116 0xd201dc61d0d21))) (q (q (w 0x94c01a40678246 0x24416d803a806b 0x1974033803505c6 0x215200fc01f010e) (w 0x3343ba40358552 0xe06680028077 0x1292033c0cd0945 0x33424b4087819a)) (q (w 0x236066849a8117 0x2522047c0cd1235 0x3341dc40f3819a 0x5c60668a3882d3) (w 0x66a0dac0cd1435 0x334506419b819a 0x3c606680f0836f 0x8a20d7c0cd035d)))) (q (q (q (w 0x33437441d1819a 0x1be066806e83f3 0x37a0d0c0cd0341 0x24240b340cd819a) (w 0x81c06fc64706da 0x191c0e5864703ff 0x9c424741cb849e 0x94430283350453)) (q (w 0x24415182bb0d02 0x3fc37b852f06a6 0x3fe00f830f0ce2 0xb5425682510f55) (w 0x72c0e1824f0d02 0x3fc05941cb8b92 0x179c0918522845f 0x31448e843b0d92))) (q (q (w 0x1e64127811d0f5a 0x3fc34f822f0386 0x3160e5833905de 0xcd41a282710a1d) (w 0x12a429d81ed0332 0x24435a836d079a 0x93c32380c50046 0x175a062c22f0386)) (q (w 0x43419640ff821a 0x72e0868718823b 0x163c2c686e10b2d 0x8fe28c82d4845f) (w 0x282402a8063045d 0x96e129824f06b6 0xe2a12ec0db0419 0x1b0212fc0a90e66)))))) (q (q (q (q (q (w 0x1b0c322865b0aaa 0x124054859484c3 0x1a403186050062 0x104c12d8a0900aa) (w 0x1e843d38a890536 0x7b2031c2bb0f4e 0x1ac40e84069834e 0x186c4d4425b8c66)) (q (w 0xfe4023828084d3 0x1a94219860a84eb 0x1a9421986628503 0x13b2141c60b049e) (w 0x15c4082809711a6 0x15417382a30256 0x198c0ee86b10506 0x182c1278a750d4a))) (q (q (w 0x198c03082808507 0xa0c343824f0c16 0x16e2140c2530b5a 0xa0e32885f506fa) (w 0x8fe549877d047d 0x1540358065045d 0x10441ef849080cb 0xb9c13e80271022)) (q (w 0x2a4c129823f07fa 0x25dc0fa406580ca 0x89401f822680d7 0x13b40f0840c83eb) (w 0x1c9c3a083ce83c3 0x8be045849e844b 0x1d3a11fc8b707cd 0x9cc11e406f80de)))) (q (q (q (w 0xa1e0e48258847b 0x1422145c38d111d 0x4f428b408d811a 0xe3c238429b827e) (w 0xace26287148557 0xc1415dc44f0861 0xb2e01183348587 0x8ca166c79904f2)) (q (w 0x51c14d41c18382 0x103444285828537 0xb7e04886f6859f 0x1032170c2350849) (w 0x6422b40e781ce 0x1040b54017802e 0x8ec3a24019807e 0x7b40cc834685c7))) (q (q (w 0x1b9a180c15509c6 0xc2439d430b871a 0xa8615882a08613 0x10840d282f70ca9) (w 0x7c29743178846 0x18fc27885d48633 0x4c40cb43258eba 0x1d742ea432b8266)) (q (w 0xcd611d81f6865b 0x182a19bc84511a1 0x3e40b34335866a 0xd1e11d81790683) (w 0xd2e0e48223035d 0xd361c480870a6d 0x14e21a7c2110b11 0xb54256806103f6))))) (q (q (q (q (w 0xd4616a84ad13ee 0x12b403083ab0a71 0xbc21a8c35105aa 0x5c40a042f187ee) (w 0x8ac0d4819f06a7 0x19fc0b38433095e 0xd4433d86170ca2 0xd7609685968457)) (q (w 0xd8602a88d51099 0x8ae17881030455 0x16e2178c3510815 0xd9e2cb8365825a) (w 0x1474330804f809e 0xd84219437785aa 0x86c39f837701da 0xbc40e1821505ee))) (q (q (w 0x1554343422b8456 0xbc632886850c76 0x1c8a1b0c7710d85 0x2ca182c3050fc2) (w 0x5c426f43778456 0xe260e481ad06f3 0x10cc39e86210142 0x7741bb82150dca)) (q (w 0x43429686510c2e 0xd44115830b0cfe 0x85413f80208617 0x1d0c10980a906e2) (w 0x1944185863b14c2 0xf1c1b2402186a2 0x40a185c16f0b2e 0x952010c0211476)))) (q (q (q (w 0x1dc43434365821a 0xdc601083510ca2 0xaf40d88711047d 0x12120d8c38d0016) (w 0x124c137827b0782 0x70c0d8845f0376 0xe343ed8809112a 0x6ee0e183708363)) (q (w 0x8521bbc3c70b71 0x6ee33081bb0616 0x1cf404b83890c41 0xa8c3b880ed0c66) (w 0x774000805505ce 0x6c40dd8361073a 0xd94115802106e2 0xf1c09685c08003))) (q (q (w 0x70c10a816f0b3e 0xd4400086790d46 0x860da849e8003 0x1aa0d8c12b12dd) (w 0x6ee086806b86d2 0x166a115c36f0bd5 0x40dd430b825a 0x6ee0c9820c8003)) (q (w 0x8ec0dd420d8226 0x6dc107849e8377 0x11d41468105014e 0x1cbc02686de86a3) (w 0xac16381fd125e 0x198a0fec38d0272 0xd6c1ac85710aea 0xda6172800086c3))))))))) (q (q (q (q (q (q (q (q (w 0xd6c34080830bcd 0xda436383610002 0xcc24040838002 0xd641c683550ade) (w 0x40fe871b06d2 0x11ba019c083071a 0xcc12a41fd871a 0x233c3d34033821a)) (q (w 0x401983618572 0x8e40f085888067 0xdc60b784f901b6 0xe2609e813f058d) (w 0x3e21d1c0a50221 0xd6c2f543ab82f2 0xd6400043b581b6 0x4440d881ca8773))) (q (q (w 0x6c616a84ad021a 0x44c19581b7093d 0xd541ab8380836f 0x20609680808397) (w 0x1aac533823b01f1 0xb9407cc65d0d92 0x77401983b902ce 0xc62041c0010106)) (q (w 0xe4c00080631012 0x61b480330106 0xcc0ee80f902cd 0x61dc83690002) (w 0x5bc27c83b9025d 0x742000c00106d2 0x190430681c700ee 0x36c1b887c10662)))) (q (q (q (w 0x12b42b881050812 0xce0b384af05aa 0x622041c23904b9 0x76a07cc0010722) (w 0x3a4072819f01e6 0x18bc35786210766 0x20c11540e58d82 0x3a61c8878702ea)) (q (w 0x8841ec8a5302d5 0x129c2a985650896 0x4be1e6855d046e 0xe1431786af01ca) (w 0x1b3c07486b90d82 0x4bc08240e58cc2 0x152407240e9870a 0x19a072c0010436))) (q (q (w 0x44c0b58015007a 0x6a41118221081a 0x129c0a085650896 0x157416a84ad046e) (w 0x3943634015879a 0x626214857081cb 0x17b425b81930105 0x41410885cf0252)) (q (w 0x43416a84ad0312 0xac43ce419f8cc6 0x39407c819e83a3 0x9a40c8874e81f3) (w 0x104c20883b707de 0x76e32c865b033f 0x2962110c00101f2 0x174c2f0838502f2))))) (q (q (q (q (w 0xdbc111c5e50bc6 0x152407c8239046e 0x8ae11080010436 0x88c041c1f10105) (w 0x41410782d5095a 0x1524110822b06de 0x3e407280010436 0x1f040d4825a81f3)) (q (w 0x173c09485ed01b6 0x624082820f0422 0x3e43318167095e 0x3e632e80e581ca) (w 0x20e16a84ad0105 0x626041836f0bcd 0x3e20d4c12d0b19 0x39436480e50312))) (q (q (w 0x1dc41ad86a281cb 0x20e33080830bd6 0x149407cc5850899 0x3940b7843d0ad2) (w 0x4a42b885748313 0x394041847b0312 0x7c611d85748313 0x20e07280830312)) (q (w 0xfbc0c4c4fb04b1 0x82414e81aa8443 0xfa2111c6110cae 0x113418e816907e2) (w 0x108c03f8223065e 0x13e42b4855d1232 0xf5c0b783cd05e6 0x10f430886590cb6)))) (q (q (q (w 0x1b1c0f8865c82d3 0x3fa041c0e50106 0x84a072ca7506de 0x7c620485d50152) (w 0x332109c35901c9 0x17b2111c23d021e 0x269c06d821306b6 0xec417340e581ca)) (q (w 0x154295810d14d2 0x195416a84ad0226 0x9e4543421381ca 0x8ae1c78483135a) (w 0x166a11bc12d0b99 0xb5414684ad0102 0x15fc13740818166 0x1544549830508be))) (q (q (w 0x168a12dc22b04ea 0xa762e2825d825a 0xb9c1628005157d 0x15451d89ad0eae) (w 0x96c16a84ad0226 0x404183650102 0x9e4345826e800b 0x10142ac81128103)) (q (w 0x191a12dc0e5000a 0x24455742b18e3a 0x4343be86fc85e7 0xb5425682f3042a) (w 0x96c0728005081a 0x96e09685ce800b 0xbce00280830501 0x17b42e781270b59)))))) (q (q (q (q (q (w 0xbcc32683710132 0x84c0728005081a 0x10fc13e8a86800b 0x4f61a2842d027a) (w 0x26c2e7812d0b59 0x103404886f7042a 0x14072808306b2 0x26e0968594800b)) (q (w 0x412072c08305ad 0xbe2109c64b03c2 0x12ec39084150332 0x9f6076823b0dba) (w 0x1054270807711a5 0x12ec36b872109f2 0x44c02a89c685e7 0x1abc13e809105e6))) (q (q (w 0x77433086a301da 0x84c04180e50d0a 0x198411d86a301da 0x284469427d800a) (w 0x85420684ed020a 0x3b410981dd04fa 0x1abc33086a30476 0x247213ec0050106)) (q (w 0x2472179c0ff0e9a 0x15408880910f32 0xb9a179c0ff05e6 0x12b417941d183a2) (w 0x43416b852d05aa 0x44c02a81d085af 0xb5420684ad0122 0x1c32179c2d70ca2)))) (q (q (q (w 0x1dc403b81c70d32 0x77420684ed020a 0x394179823b05ae 0x742179c083000a) (w 0x15407282f10122 0x12b416b840d0226 0xbcc0b782d509f2 0x396041800508f6)) (q (w 0x346068812906ed 0x74607f816f042a 0x138410881290b81 0x9f407f81d101da) (w 0x14072816f09f2 0x4341ae89d883a3 0x74408981bb081a 0x1407282d5095a))) (q (q (w 0x3ac0ac81ae81cb 0x2f41c589e5102e 0x432c86550c6e 0xf44173410d8106) (w 0x19443cc865d02b3 0x44c048805502ca 0xb5425682d7081a 0x11ec00086550cb6)) (q (w 0x6ee04180e5000a 0x8442e0812901fd 0x8ec07686a3020a 0x6b41bc811283a3) (w 0x12b409a8077038e 0xb54082840d09da 0x140dd823b03a2 0x3fa0d6c08303ba))))) (q (q (q (q (w 0x3460b7866101a2 0x19740acc6eb02b1 0x44c02a81650ca2 0x85432a865b01a2) (w 0x34623d82d5095a 0x34411d81d10419 0x40d682d5095a 0x155a068c0e5000a)) (q (w 0x1884076c62501da 0x13e413081bb0476 0x394002847b02de 0x246408640e581a2) (w 0xe2c3ae410d8cc2 0x854086803301da 0x13e425684a901ca 0x3440b782d5079a))) (q (q (w 0x1d22019c00508f6 0x1bdc05c852506b6 0x29c045845081a3 0x88c066804100ea) (w 0x5bc2b984f90686 0xd6c032861281cb 0x1960318795062a 0x11bc23882ef009d)) (q (w 0x3943288065071e 0x11ec06a80d1042a 0x195c0418033000a 0x147432c86610c22) (w 0xd4a027c00105aa 0x1960b784f91232 0x24437b82150142 0x12b4027840d0226)))) (q (q (q (w 0xcc041800505aa 0x13e33086110cae 0x14cc1af82bf0555 0x84408240d18bd6) (w 0x2e406080d100a2 0xc3c39286f708da 0xe64229405181aa 0x61c1a840b98736)) (q (w 0x15cc05c83cd0a76 0x176a060c23b02de 0x119c23540d186b6 0x11bc23882ef0522) (w 0x12402a83fd071e 0x15cc16a851d08f6 0x29c0db40e582de 0x30406880e5021e))) (q (q (w 0x13641da820f0172 0x59c0828573095a 0x14410a816f05aa 0x20c23d800101b6) (w 0x14027823b0066 0x89c0cc81d480a3 0x29e18787210e72 0x29c25d82df0211)) (q (w 0x2e438640a78476 0x13b42b980a1038e 0x8540b78105081a 0x13c11d8051014e) (w 0xcc002808303ba 0x19441148526809f 0xe3c04882a3022a 0x404286f708da))))))) (q (q (q (q (q (q (w 0x35402780830066 0xb7403d849480a3 0x14410a80a9020a 0x18dc30886570106) (w 0x1034028c04f017a 0x286019808305be 0x144050877f0429 0x14ca028c04f0c6e)) (q (w 0x3d437b80b7015e 0xdc42aa838f0812 0x8ec082804b010a 0x152a050c16f09f2) (w 0x15434283fd02b2 0x192c05488d1019a 0xd0c23d862f0d72 0x28410a82d5095a))) (q (q (w 0x14411d81050ca6 0xcc0008005009e 0x15543ae40a78106 0x13e406d81f1014e) (w 0x194c050821502de 0x13c028823b020a 0x404180050066 0x83c03b870c8003)) (q (w 0x84c0f084ed081a 0x4142b980b90002 0x13c028823b02de 0x22f2000c083000a) (w 0x20419d400584f2 0x13e02e83a28067 0x14640583230671 0x17618784390549)))) (q (q (q (w 0xa52040c2710a4d 0x142041c30f0872 0x1aea028c1d90122 0x9fc39b40a18a06) (w 0xcec1818942814f 0x58400440af8672 0x2e62278476816f 0xa2a05ec151037d)) (q (w 0xd12060c3c11332 0x302066c023125e 0xc7c17f40c1871a 0x7b2068c4270846) (w 0xd3206dc4751392 0xf2445d40e5826e 0x27c046827681db 0xea046c0a9014a))) (q (q (w 0x7b402d81a7033a 0x3d61e684a90092 0x7b40f581c7035d 0xe601c815500b6) (w 0x135c01f806709a9 0x43604f80a5021e 0x9bc13c82cb09a1 0x42401c8110822b)) (q (w 0x194201cc4c309d2 0x33e32c8655019e 0x2c07d82bf0051 0x3ee18881068053) (w 0x394055830105d9 0x9cc27186970346 0x59c27483d502aa 0x1702072c3cd0a76))))) (q (q (q (q (w 0x33a083c5af083a 0xc2084c5b9013a 0x9c405e41118386 0x5860558066817b) (w 0x41411c836f0ba1 0x17d419a81dd0a82 0x73a0b2c1dd0002 0x61e51d836f0412)) (q (w 0x4140d6c11f0ae1 0x61e0c381650412 0x11fc27041af8d8e 0x13e451d86cf036f) (w 0x182433081dd02de 0x61e0d781870002 0x11e423b88870fc5 0x20e04180b2835f))) (q (q (w 0x9ba0ddc1dd04a9 0x108a0dfc58b1186 0x22a0e8c39b072a 0xc20eac1a30156) (w 0x17220d7c203035e 0xdb44a782070246 0x13a40ee81bb0cba 0xdbc0e741d982ce)) (q (w 0x61c0ec84cf0406 0xc9c1db888c839f 0xce413882ef074e 0x13a40f680910676) (w 0x7661e6853b02ce 0x4b42e441e18062 0x47c2b885a70e8a 0x73e0dd81cf03e3)))) (q (q (q (w 0x1a1a106c7610375 0x3ba072c6bb01ca 0x68c055808b02ee 0x1a5410181d90062) (w 0x1a940aa894f03da 0x13a40ee86330d76 0x15740d281d102ce 0x85c08a40ef879a)) (q (w 0x2e444b84788423 0xfd419485b88173 0x59c2cb84e9025a 0x84e32c85f502aa) (w 0x3bc11d85df0565 0x61c0e7879b0426 0xd9a109c391008a 0x41a10bc5710e8a))) (q (q (w 0x15cc257852b05c6 0x48c0b7816705aa 0x84c08f821701de 0x73c1c8879b008a) (w 0x1c4c23b4107830e 0xa4c227857d000e 0x47c41382e906ea 0x1e6c12a837f0236)) (q (w 0x77408382750422 0x9ba083c187039e 0x7b208dc6931572 0x1a520eac69503aa) (w 0x8f44a781a302be 0x1a1c31986bb02aa 0x68c0b081ec8423 0x4cc0bb81910282)))))) (q (q (q (q (q (w 0x8442708503040a 0x5bc27c81a503a2 0xf342ae816709d2 0xe0c040878282c3) (w 0x7741e6853b010a 0x5de28d80b88103 0x3b620880ed0825 0xb4108c6930201)) (q (w 0x1d142dc402d8722 0x6842cb8245025a 0x130c054804f05f6 0x184416a851d02ce) (w 0x15c43a2404f8686 0x17d4091811f0b72 0x11aa027c663009e 0xa642b881850886))) (q (q (w 0x27405580a30252 0x33c08482f70b0e 0x26ac139804f0caa 0x194401686630062) (w 0x77430886570cb2 0x15cc0e78a3b08ca 0x14ac28e850d02de 0x41c1e6853b05aa)) (q (w 0xa445f402d830e 0xc40b082a30376 0x73c51d81dd0422 0x61c083802d0722) (w 0x4cc0c881d48053 0x8ec28184e103ea 0x844018802901de 0x157401681a503a2)))) (q (q (q (w 0xf3427c84e9095e 0x77451d816f02ce 0xa608381cf030e 0x26aa016c0810165) (w 0x14ec01680310b0a 0x41c32c8651079a 0x13e01481dd039e 0xb6016857b0165)) (q (w 0x394270820302ed 0x5bc27c802d0062 0x774014872d009e 0xa608381cf030e) (w 0x8ec27484af0401 0x13e1ac8026805b 0x9bc22c83210509 0x75c48240818a16))) (q (q (w 0xf342ae8316813b 0x244398728819f 0x116c4ae84728013 0x223a004c7ff0012) (w 0x26004814912ba 0xf14239843b019d 0xe0c04080310e52 0x77401481870012)) (q (w 0x5ca004c36b06b2 0x20651388fb0432 0x12c40dd800903e1 0x260c380090052) (w 0x33e0e982a1051d 0xad413783c50a51 0x9c0fe87ff051e 0xa40c380e5871a))))) (q (q (q (q (w 0x48435a40098012 0x55412b894e8053 0x284077c1a50766 0x7ba050c1a502f2) (w 0x4942cb40bd817a 0x4942c641078376 0x6ec083858906de 0x41e0b784f90412)) (q (w 0x41e083837b0375 0xef2084c19d048d 0x4240f3412190de 0x4260b384e9020a) (w 0x414084824114bd 0x119423d83d703be 0x14ec0aa86570c22 0x196408383cd0aba))) (q (q (w 0x32c4e741498012 0x17602e80b28197 0x68c045825703e9 0x1a540ec80310156) (w 0x55407781ed0c4e 0x59c25784e903ba 0xf342ae81a503a2 0xdbc3af40ab8406)) (q (w 0x13a44a78155020a 0x832077c14902ce 0x41c07782030e96 0x3be083820d0e5a) (w 0x3bc1df80810831 0x41c1068a5703ba 0x9641218a5e81df 0xf3429d816f09f2)))) (q (q (q (w 0x41c1028a5e820f 0xf5c32c866302aa 0xf3429d86110cae 0xb2083c00901de) (w 0xb3a016c6b30156 0x41a055c2d101fe 0x24077866302d2 0x1b0c016826081ff)) (q (w 0x13e40ee80ff0142 0x3bc0b384e902de 0x7ec2b8402d8012 0x3bc0b784f904b2) (w 0x11dc2b887468143 0x80c10385b90252 0x5bc2b980010142 0xc6a050c0ef0cc6))) (q (q (w 0x9640f381eb0486 0x59c274816f09f2 0xba4138845481ff 0x28409185f4820f) (w 0x55407f82070b72 0x184432b86590cc6 0x79a050c0ef005a 0x17c0af819b0d2a)) (q (w 0x41c0d186870d2e 0xe3c0ee80850062 0xf3429d84e9005a 0x5543588633041a) (w 0x135c02a81670142 0x240778a790d76 0x2163f788ee805b 0x47c35280e30bd9)))))))) (q (q (q (q (q (q (q (w 0x240778a79005a 0x26fa004c1bb0142 0x6ec00482e30246 0x6b421240098142) (w 0x3bc0b784f90cc2 0x24742b8402d82ca 0xb40db86cf084a 0x240ee81651106)) (q (w 0x3bc106816f09f2 0x82c05e80c6805b 0xb5428e816709d2 0x2ee4fc80ba8143) (w 0x83400487cf0059 0x8e01182248013 0xb623f85890ba9 0x2f6349830704dd))) (q (q (w 0xaea063c82f0b5d 0x4ac2c740e3861a 0x158c2d840ef8002 0x182407785d1069e) (w 0x40b784f90bea 0x43ae802c8003 0x240b784f90c6e 0x1cda016c00104a6)) (q (w 0x52077c2b9119e 0x225405e4015870a 0x18d2083c3910f36 0x29cc4748215017a) (w 0x10cc2d680550b7e 0x9540098a750d4a 0xe44035879b008a 0x1e6c0354045805a)))) (q (q (q (w 0x5431040bd805a 0x18cc3588a750d76 0xb200ac02d08ca 0x47e035825504ce) (w 0x9e409f80cd0675 0x4c0e685510afe 0x1a4a066c02d04aa 0x6e2091c7a70f36)) (q (w 0x184c08389d90256 0x130c2cb812d14e6 0x1ac091801302ce 0x32009c02d04aa) (w 0x86c0b7873909f2 0x4e009802d008a 0x11600981db00d5 0x1a7200ac0150d85))) (q (q (w 0x540178771033e 0xb403581230f36 0xb43e780450026 0x1f7c007401380d6) (w 0x47c06687310ace 0x1ac016825504ea 0xf2448e80aa801f 0x3c3f886550826)) (q (w 0x560358013005a 0x8ec34e86990755 0x5400481670ee2 0x2f400787f10502) (w 0x4c035802d04aa 0x4e035802d0f9e 0x1cfc20e85df0ba1 0x15cc10d84af0c16))))) (q (q (q (q (w 0x5bc0b385fd0f36 0x8ec1a040158246 0x1161668592805f 0x3c30583470c05) (w 0x17d40048015017a 0xb403580130bfe 0x4e0048646801f 0x5600481250b29)) (q (w 0x3e0078253001e 0x4e009825300d5 0xb61be8061018d 0x6a2035c00f0615) (w 0xd740358061105e 0x1ae09481670986 0x19443cd800d0d0d 0x15cc27c8013001e))) (q (q (w 0xdbc349400d82de 0x4c00781010ec6 0x4041ac86928157 0x14e205ec013001e) (w 0x12b400680610156 0xc3a006c00105aa 0x24419c800d017a 0x3600780010362)) (q (w 0x12b4016837d055d 0x1d940ad402d85aa 0xb542568283005a 0x1ac0068215001e) (w 0xecc0e38372801b 0x3a41ee812f054e 0x180c3b3875102f2 0x1194009847b1476)))) (q (q (q (w 0x17e42ff85ef0bea 0x3c10d85490c02 0xb600780130422 0x259c101843b0441) (w 0xd2411d847908e6 0xb402e860b0202 0x342fa8013001e 0x23b42c0402d8002)) (q (w 0x17600680010026 0x6442da88b90751 0x4b401785b102f2 0x174396858f0c16) (w 0x5bc2ee84f90de2 0x180401682151342 0x342fa85ef0bfe 0x4009800f0012))) (q (q (w 0x243e780008013 0x83c1b940018026 0x94c00a80008013 0x262425f40018002) (w 0x3e10f8000801b 0x2009c1b30001 0x60c000401582fe 0xbe21a8000805b)) (q (w 0x202ec0fd0001 0x8cc000406b81ee 0x2f6007817c8157 0x2063c00f0355) (w 0x94400040cd849e 0x3de118800081d3 0x207ec22d0001 0x15b40004101837a)))))) (q (q (q (q (q (w 0x47e3038000820f 0x2091c00f10d1 0x1b1400041258a62 0x52637f8000825f) (w 0x20adc00f048d 0x3c37d41618802 0x3c600780f082cb 0x20b4c2490001)) (q (w 0x3c25041739316 0x5e6260800082ef 0x7e20bec3130001 0x1e2c000417f801e) (w 0x46600781188307 0x2062c0c50001 0x3c08640018382 0x6160078494821b))) (q (q (w 0x42201cc00f0071 0x3c07f4109801e 0x1e43508426801f 0x118a03bc09f00ee) (w 0x1e62f486830922 0x1a8432684f50841 0x61e42886b881ff 0x6d404685431029)) (q (w 0x104c36a82e88337 0x374196419f870a 0x17543e9863a81bb 0x68631f875d0c8a) (w 0x92c30587cb0ba1 0x1bdc3d841a38c12 0x1d142de41a58122 0x1b8c2ea41a988c2)))) (q (q (q (w 0x1914326863b0c7e 0x82419b41ab8be6 0x79c08582dc835b 0x58a085c3cd0952) (w 0x6c6302816382ba 0x436024810d0225 0x8d40ccc1990155 0x60410281408367)) (q (w 0x6fc01880a913ca 0x157c3ea83fd0d3e 0x12b4254810d00aa 0x6c41c882d5079a) (w 0x191c30286ab0c52 0x6061ea836d0d6a 0x1dc05282410075 0x77c08480df020a))) (q (q (w 0x115c2ad86f100de 0xa435e821b0bba 0x191c35a836d0302 0x11ec31486ab0c0a) (w 0x79a084c1b108ca 0xd4a0c0c19d040a 0x1a7c41c82a3012e 0x1542af88c511d2)) (q (w 0x181431483d5021a 0xa452f41b78d56 0x12a40c081b70373 0x17741e684ad0de2) (w 0x191c35a836d05aa 0xe4408486290d56 0x1afa084c1b108ca 0xe443c383f701fa))))) (q (q (q (q (w 0x26414e40fd8212 0x5540ca80490377 0x1c3c0d38170837b 0x189c36086a90282) (w 0x1bc17586168383 0x5ac13883970546 0x7041c2845704d2 0x60426b805500c2)) (q (w 0xea0e0c3cd0952 0x1dc0528269072e 0xb542568049021a 0xf3425481810aba) (w 0x7060e081930266 0x29401d8171032d 0x1c3c0f581a70282 0x1a9c35c86b30412))) (q (q (w 0x6f40c081c10c46 0x12a42ee872b08f6 0x2412c41bd879a 0xfbc16486bf046a) (w 0x13e423d874f02d6 0x16141d2400982de 0x1bc43508191039b 0x191400486430bba)) (q (w 0x183432186a10c96 0x5d40cc41bd837a 0x55400481e7046a 0x180c12581f70ece) (w 0x17bc30085f30c12 0x3f41e684a9037a 0x26084879b0212 0x6040f580570041)))) (q (q (q (w 0x18cc3588209021a 0x12a416a84ad0d9e 0x43207ec155079a 0x1cac16a84ad0656) (w 0xb84055410d8bba 0x1920ccc7810aee 0xe9c1d48397026e 0x24404f833b04e2)) (q (w 0x7ac0aa85dd0de2 0x5541ea810d0412 0x7aa0dec3cd0952 0x185c0c0849f036a) (w 0xf342548a610cf6 0x27920e7c05700c2 0x12a40de80310412 0x2407e8155079a))) (q (q (w 0x1dcc1d441bd87aa 0xba41518271012e 0x6041fe86a305ce 0x18402b81bd0d0a) (w 0x554086805500b6 0x12a42ee86f107aa 0xa6405d41bd879a 0x1094197844d03a3)) (q (w 0x1ae435d843d0412 0x15a40de86230d4e 0x6f6004816f09f2 0x109422681d10891) (w 0x74610484f90ad2 0x92c0b7856901f1 0x240de87770c12 0x1e5453041bd8212))))))) (q (q (q (q (w 0x104226863f01a6 0x3cc1cf83a1011e 0x192c320860d02ae 0x65c01f80bc83a7) (w 0x108c17781d3007f 0x133426d80c7064e 0x44c03a8141093e 0x190430683d50092)) (q (w 0x15a416a850d095a 0x15742ee872b02de 0xa8c04b40c7879a 0x25e1fe863f05ce) (w 0x31c02a862b00ca 0x13d40b784f91232 0x190c2f9864d0c96 0x240de860d0c82))) (q (q (w 0x5ec01080f4837b 0x1ac4361845700de 0x12a40aa853d0c66 0xe5c0a04021879a) (w 0x2940bd8a6300ce 0xcac26b810d00ee 0x1774378872b0092 0x12a40aa853d0aba)) (q (w 0x21c52e40f5879a 0x135c03b80a502f6 0x5541e6855d0092 0x11320e9c5dd0de2) (w 0x82403281d5872e 0x15740b7856900ee 0x4d407a843d079a 0x8410481eb03ce)))) (q (q (w 0x860aa83cd0952 0x15403082e90d09 0x1b043c181d304e2 0x1bc4010862f030e) (w 0x10f40e840218bba 0x1a9c35c86bb01eb 0x61e0b780210c46 0x5ac00b803d045d)) (q (w 0x15040f5401789ae 0x69c00b803b003a 0x5543c184230a7a 0x1ddc30486030ece) (w 0x61c2f785ff0c02 0x157425485dd0de2 0x3d879a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,1805962143481282566),(2,8670938105125499658439),(4,76473044412653300526301299),(6,76473745587107379572523122),(7,37783138170996720241262626),(8,157235464626198),(9,12148170866),(10,15772000427),(11,19109822912281631255815856222703468562),(12,58830448975883),(13,136901345615986),(15,16107921555),(16,5111781309110353264899131416436767),(17,626472924366146531271623958642),(18,109407246106646),(19,129208120197234),(20,1080992568865349731),(21,1058472920454586482),(22,15771984011),(23,98415552807026),(24,14362787926),(25,968387733029568626),(26,901329760961706433389148102732),(27,128103306305670),(28,15975393834818532007958),(29,3948053620326769246214),(30,623996741834759920034518032439),(31,11143175551486192214030),(33,1040418382992457758),(34,118211392815134),(35,129758144356491),(36,2080555022),(37,986406528108871734),(38,129207784136843),(39,139103993389170),(40,76171514199764863581839383),(41,136905372278937),(46,14698111123),(49,14698537099),(50,37783396425401655936303119),(51,1823976541990764550),(52,11437499269896189689875),(53,14698127515),(55,2515303549404408924402198767779874),(59,916146359717950851494646571027),(60,9298276030116714438770),(64,1121528813869957273),(65,9335174024062515658866),(66,75264524637602519310827727),(67,1841990940500246534),(68,14363025563),(69,1751918947952836614),(70,193140409412957761349448032266),(71,14942272545964605792262),(75,71032029674139180899491859),(77,12215066678),(78,139104932954293),(80,8522940745993075220505),(83,1139537714016346311),(85,103366039781530),(86,1121531011081502901),(87,1040451924875903126),(88,1121528813870399670),(89,119861197521010),(90,118211392774279),(91,1040430481513177223),(92,1121528812058116210),(93,37782806138634783120924706),(94,163834346430474),(95,139103724822642),(96,8892389116447519326322),(98,16107888754),(99,337599157749727006119230058049429651578894),(101,9335174030110903517366),(102,183),(103,616565172294882412766738841714),(104,916177787546131378791088799762),(105,1504245711217672223),(109,767592345192441855355444781078),(110,819705163584626715),(111,1080990366620385302),(112,47832447049742),(113,1121513417150193778),(114,136904970133618),(115,50029859618835),(116,159),(118,136905372819668),(119,1139539913844941007),(120,27202085446041802861789190),(121,3800479667736824397834),(122,1020100375767646339555251380258),(123,1400987),(124,1693485959163576376),(125,120410952900755),(126,623996737775958268076135735327),(127,7505115550092952816780514607906870),(128,12013690994),(129,139103926280399),(130,491576),(131,120410080436338),(132,1080990366621220979),(133,8486213926214160539698),(134,477438189041344526),(136,127007486034006),(137,157232243359758),(138,118211728761036),(139,190221619118106),(140,62678001704991),(141,5111783787106052186673450977951859),(142,819738698756382743),(143,136904365744242),(144,4427691510631579942946),(145,168229104672791),(146,129207314825355),(151,136903292002418),(156,1058472920454709362),(157,94018043199622),(158,5132046385134865543614059080925298),(159,124804368777350),(160,222108060123170),(161,92918531571846),(162,9298240006262598221958),(163,99515601338502),(164,139103388999794),(167,563016481727365219),(172,76171477306278366437564558),(173,4575242923781300437020),(174,1117024662876241951),(175,1751943688038268943),(176,129206375235757),(177,1117024664419745823),(178,65889777709046191922167814),(179,432),(180,139103456174248),(182,1040445325590577175),(183,413),(184,1823976542863245327),(185,139103993348269),(187,4206308037359239970834),(188,132506923581613),(190,124259243548786),(191,16322417255883433553510406),(192,1396179110094872614),(193,120410953302163),(194,4206308042307042295826),(196,563013732343971896),(197,130304208887976),(204,96720707171748374635290679),(205,3991996743188942522148337431290417021144195082),(207,108207753118476035049742439),(208,104580717454789900360925215),(209,96723363845176257340997662),(210,8080493646288585113623),(212,9298086840444960489527),(213,623992510003987372082644353078),(214,4464503909244412878862),(215,7505108117011517682355288492417074),(216,1117024664419745950),(217,93468823625779),(218,14351814606019314769930),(219,5801393140968397737400241115029556),(220,487324231017310763100319509685780015792162),(221,1035883993079472151),(222,614089292363773003819205738611),(223,5132066196407472397690141375299699),(224,41210814522687075322275115472194420767),(225,15503909071),(229,127008291610738),(230,1612421164662800422),(231,614080525880391556779007533071),(232,1020100375767650843154878750754),(233,2609500278248021248963891253333996558210031630),(234,1693419988130242616),(240,5050775608254090963024653404487718),(244,9335174026812032729202),(249,1540278906820018198),(251,1116992773749702686),(255,8855473083354129309718),(269,416),(277,626470506293146374778295804018),(283,136349173612568),(286,463918595677175822),(287,1058456975187476648),(293,819742001720664094),(294,66527433523256),(300,21475328056),(301,138548196900888),(302,15436292198),(303,3210102802481504575514),(308,517972787999858726),(323,175925618974771),(326,5301854234),(333,9298275986130812846194),(334,15435874328),(335,544983388365463574),(344,131953609400343),(347,1062978718434410635),(353,1121514519010885746),(355,1017933926738837618),(362,428),(365,1080963976328306711),(366,30790016974870),(367,120410952581143),(370,16175128795),(378,968357486459609111),(381,12618090908207934595091),(382,48384350765078),(384,886458763679773548575596142614),(388,1121520566727778418),(391,120410953375858),(401,1135041810433212531),(402,104580126996799920915529759),(405,20267163662),(409,8671010155020405497970),(411,3209985700643714883598),(414,118211594018951),(415,27505128679287941501263894),(421,4206132396422405898246),(425,3689583020616311783439),(432,129208120205519),(433,14698479773),(438,131956831862823),(451,194620672491619),(452,8080642258478279213170),(453,1288077325875011610),(454,129208120270962),(455,15705358563),(456,15436898419),(457,15705333875),(470,126456052187175),(472,190229135450138),(485,529893348768790964247219265566),(486,420),(487,8855486620552029077654),(510,129207314800782),(515,136905372631213),(516,1116992773615460380),(518,2080587798),(519,950359037580492934),(523,1666451723256750181),(530,175929981108279),(533,13208990254245236752422),(540,139104933027954),(544,8195009592078595304595242908794914),(555,517972787932479526),(559,74962293205176722878677106),(565,208915598835772),(567,124259512524914),(570,5301854230),(582,36574286205931623916429337),(585,124259109585010),(588,1121520566459342962),(590,189172077151043598),(591,213311967100962),(596,3449143),(597,85771571667005),(598,3514655),(607,1139547610090717298),(609,3547423),(611,136905573703833),(612,50033080918045),(613,3187043),(614,3186987),(615,139104932528242),(619,56628540162062),(620,3547439),(626,1121528264047370354),(627,2914837795464362057750),(628,3547447),(634,9150404784419448447030),(638,1040455773166624950),(639,3547457),(640,3318099),(646,3514703),(649,1035908187906162790),(654,3514711),(655,8043600154838469697559),(661,3514715),(663,131951194357894),(669,3449191),(672,1116992773749678110),(676,3416427),(684,131955220013071),(686,3449203),(687,131955221053455),(689,10604453918),(698,68727597850684),(699,98968060395688),(700,1121528814138876111),(701,136904634490982),(750,424),(775,819735405792378934),(778,1974477),(780,927840490828922958),(789,927841589400092687),(792,1139547610090455154),(798,1139547607003398258),(804,71032952232058840738758770),(809,136351656902713),(824,120410952753266),(836,9150296712869919252510),(839,16643981336),(841,1135044011469906035),(845,1139547610761625714),(848,8634112154473641828406),(854,1139534962686836850),(859,224308425990216),(869,10402127886),(875,3383583),(885,132505044328590),(888,3481959),(889,9150548930945954291766),(890,1135033560404377661),(892,14430101639),(896,711652309847171095),(898,13892698183),(900,9335174026812368273522),(903,1396182408629731366),(911,9187564045422250147870),(917,3481903),(918,139104932995186),(922,50029859676174),(923,16980336840),(924,3416445),(928,139104932405362),(930,4026982425),(940,8523328107242841112599),(941,8486484121853924925523),(942,12215099446),(947,8633787858466026315806),(949,127007485706375),(953,445884951620042758),(955,9298275992726473170974),(957,136349642858551),(958,1966233),(961,1612345298024710199),(966,3481963),(973,16980582641),(977,968389382498762887),(979,1794248),(984,963870386419859479),(990,120410617782426),(997,175930249510941),(999,16712081639),(1002,1139539913509298381),(1007,16175161517),(1027,1058472916629209118),(1031,9335110971468507898056),(1033,136351656837177),(1038,1121528814138876077),(1043,138553096478876),(1063,9335137963375833579550),(1071,127008022667399),(1077,916177787583101432530488442964),(1078,1085496717980950733),(1081,127008761258150),(1083,127008022642823),(1089,16175128777),(1096,16712106041),(1100,1121523315976560841),(1110,13208990287230585585702),(1115,124806650757288),(1122,9298240006267967594703),(1123,13651153627726985224245),(1126,129207784562827),(1128,1288077325875011598),(1143,136905372631244),(1154,139104932528309),(1159,118211392749703),(1160,1080983767805583387),(1163,8043600130098720235574),(1168,819754099772031030),(1172,118211392708743),(1174,1630362445917470759),(1180,1040455772025569414),(1181,127008023109782),(1182,118207903088787),(1183,138554573168812),(1187,1058470171944542378),(1205,129207784546474),(1206,86871082917903),(1207,113260302041103),(1226,7933045807683017572498),(1230,16712081577),(1232,8486430102296889712670),(1238,1085496167688167622),(1239,1116991675178483832),(1261,963870386016215063),(1263,1035926881885814886),(1266,11437373169657520111647),(1278,13893156879),(1279,127007485730951),(1283,129207314800775),(1288,1085496716705767594),(1289,1085496717511073962),(1300,1612416773058781222),(1301,13283268087715086483494),(1305,767614100285683726121861111835),(1309,16980517099),(1312,16980517095),(1323,16980517037),(1327,886401339703400408729478545442),(1329,13208386729564038815799),(1337,129206508986507),(1344,71032730817082908377956486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc0bf81c90ae9 0x55c00e845680ff 0x124089801900fe 0x157421182d5095a) (w 0x564315407f879a 0x13d4322807f00aa 0x3fc32686a10c96 0xf430686430be6)) (q (w 0x4240de83cd0aba 0x2a40f0416b8012 0x5540f381ed0406 0x28aa0bfc3cd0952) (w 0x9c4456418782aa 0xc419c833b0646 0x6f60aa80910152 0x7262ee86f10855))) (q (q (w 0x15140c38395093d 0x16c23281710116 0x69c1ea810d00ae 0x1774378817f033a) (w 0x277a0c3c17f026a 0x5ac0bc8187133a 0x5ac38f83910212 0xe140e941878212)) (q (w 0x1774395832b021a 0x80c38281c883a7 0x177437881bd03d6 0x1540aa83cd0952) (w 0x71c01d80168393 0x10340f581ed00f6 0x298c22b82970336 0x19fc33d8617070a)))) (q (q (q (w 0x16c03080570392 0x1bc4232815503a6 0x5e1e684a90bba 0x4142d181270de9) (w 0xce419184770406 0x24404c80310b8a 0xb54256804911a2 0x3ec162419b802e)) (q (w 0x1c00580370526 0x62c0c7800100e2 0x104c208826d031a 0x1bac20382e705d2) (w 0x267433e85a313be 0x5c0cd805500c2 0xa5c46381208003 0x182c3b38a630f06))) (q (q (w 0x17bc2ff86010c06 0xf34378855d0002 0x119400481870bba 0x2482000c10902d6) (w 0xa1a003c179133a 0x3cc22284230246 0x15740b784f90c82 0x55c00184dd079a)) (q (w 0x21c35b400b8c1a 0x115c134801d052e 0x1dc00c800b006f 0x183423280490226) (w 0x157416a84ad0c9a 0x19143508643079a 0x1540cf862a8017 0x1c322800b00e3))))) (q (q (q (q (w 0x190c2f985dd0de2 0xe44004816b0002 0x2441e740018212 0x2414101847303d6) (w 0x2792003c45b0296 0x55400380311122 0x1ad422d83cd0952 0x6da003c00102c6)) (q (w 0x1c35a82d5095a 0x181400081c50722 0xa5c04640078c8e 0x18a435581b88013) (w 0x7140aa81b108ca 0x191c35a85dd0de2 0x2b2003c001000e 0x23c068400b8d26))) (q (q (w 0x2344089809f03ca 0x14040a981950092 0xf342ae82d5095a 0x5c40da8068810f) (w 0x12a4043819700ae 0xe1c2ee83cd0e56 0x7140a0849f0996 0x1a9c31183d50002)) (q (w 0x2c26340878c02 0x2640c980488017 0x5d44b5800b0b8a 0x1c0008391010e) (w 0xfdc04e40878c02 0x21e0038001010e 0x23621e816f03a1 0x1ae435386230d76)))) (q (q (q (w 0x21e0038a3b010e 0x2762098a2913f9 0x9c40d387730f05 0x40e289fd02fe) (w 0xf54086805700b6 0x2b604385dd0de2 0x5c40da81a701b5 0x185c33d8141093e)) (q (w 0x12a400081c5015a 0x43402b8061079a 0x1a2056c3d5010e 0x27f40e74069813e) (w 0x1a43b983a904e2 0x43402d8057015a 0x5541ea8001038a 0xf3425485dd0de2))) (q (q (w 0x6cc08540ad810e 0x2c2d882070e8a 0xb9a068c39112d6 0x6ba06dc41107c6) (w 0x69c0f681e70146 0x15406d85f902be 0x127c068817509ae 0x5540038001038a)) (q (w 0x21c1e6855d0952 0x21e05685ff0bde 0x18242a0877701f1 0x15a400380ad010e) (w 0x21e0038a3b02de 0x21b4477826b06c5 0x23c06c863f0baa 0x18341c8815701e6)))))) (q (q (q (q (q (w 0x1d401f86430c82 0x12b41ea80490226 0xfe2ee872b05aa 0xfc31581950139) (w 0x7140a0849f099a 0x190430680070002 0x190c2ee86f10be6 0x25c0b8403f810e)) (q (w 0x31c0a080550c56 0x714326803f09ea 0x17cc320860d0002 0x1c51d80870c86) (w 0x36409385e2807f 0x44c04c81b50b8a 0x188c16a84ad0092 0x654034817080eb))) (q (q (w 0x50424f85a300ea 0xf342548001038a 0x1d630086a70c46 0x16c02b87730399) (w 0x1bc40e2806903a6 0x5541e684a90bba 0x17fc3b38a5e80d3 0xf423280690bde)) (q (w 0x1bc40038001038a 0x1d40aa803f0bba 0x69c00e803a807b 0x115c38781eb00de) (w 0x17fc301884f0a82 0x11ec3cd81c10bde 0x53403a8155007a 0x12a40038001038a)))) (q (q (q (w 0x1c201ec03f079a 0x1c632285dd0de2 0x71423280f3006d 0x1fa01bc6410c1a) (w 0xdc32580ff09ea 0x12408980770032 0xb54256864d00e2 0x190c30683cd0aba)) (q (w 0xde32286a10be6 0x19c079801d0751 0x12408980770032 0x177437882d5095a) (w 0xea200cc3cd0aba 0x640ca819300de 0x191401b847b0282 0x190432185f30d42))) (q (q (w 0x1774378803d0c1a 0x40e28007007e 0x97a003c6cb0003 0x1cc1a940198eb6) (w 0x6401889290a26 0x168c1fe82e904e2 0x1340e2800700aa 0x19f435386230722)) (q (w 0x1e00080d5051a 0x277c4ce808d0d71 0x188c35386bb000e 0xce2003c39102f2) (w 0x16aa00cc90f081e 0xde2c885a100ca 0x1034048804d0031 0x3dc4b5401981aa))))) (q (q (q (q (w 0x185c03286850016 0x64343867b0b7a 0x2641ea810d051a 0x2e06a840d013e) (w 0x4dc1ca8065046d 0xdc17482710f06 0x43402a81bd01fa 0x2642ee86f107aa)) (q (w 0x1a1200cc40d013e 0x185c30c806500a6 0x64343867b0b7a 0x26404f80310016) (w 0x1c086840d0152 0xf5400080d5051a 0x17f2003c39102f2 0xfb44a382a3022e))) (q (q (w 0x2e1c8800101aa 0x5d426b805501b5 0x68a005c6010016 0x8f403580310236) (w 0x25ac1f682a30582 0x402684d702ea 0x17e40b784f90722 0x180416a852b0016)) (q (w 0xc040f94019800e 0xf40968700807b 0xf62fc86011342 0x25ac1f6811b0581) (w 0xfe1c8804d01ee 0x5040f381a700cd 0xf4018803f0a82 0x644b6805900be)))) (q (q (q (w 0x12a40c0800b0bf2 0xf3428e852b0de2 0x18040aa82d50bba 0x400385ef0bfe) (w 0xb9c1d8863e800f 0x14ac089805507fa 0xa3416a863b095a 0x406a80070be6)) (q (w 0x243c49e8144800f 0xc42068091009a 0x35416a84ad0716 0x3541c881130abe) (w 0x1c16a84ad0002 0x1c32380070c0a 0x251c487813a800f 0x1343ea81bf00ba))) (q (q (w 0xc4048815d0722 0x1c51d840d0152 0x44c2af800101aa 0x35451d82d5095a) (w 0x1812005c0070002 0x2e003800b1476 0x1c00cca3b0c8d 0x241d240078016)) (q (w 0x1bc431480290f06 0x1032004c1550bba 0x5a005c0d50376 0x2c010846500d2) (w 0x2c0048001000e 0xa34206811300ae 0xb54256800101aa 0x69c01d400b800e))))))) (q (q (q (q (q (q (w 0x135c090843d0846 0xa5c1e6855d118e 0x1bc4531815508ae 0x740f540178bba) (w 0x12a409080170496 0x157446385ff0bde 0x55422b8297079a 0x5e2ee86f114c6)) (q (w 0x17e416c819307b9 0x1e3400b805505d2 0x9c42ee860b0ece 0x18040aa860308ae) (w 0x115a005c0070016 0x1e6c0e0401780de 0xa74004815508f6 0xa34089809900ae))) (q (q (w 0x59c26180d5081a 0x69c00e80668013 0x484104870f03d6 0x59c27481810282) (w 0x298c14b801702f6 0x55422b83cd0a76 0x18042f785ff0c06 0x4005847b0012)) (q (w 0x67c3234009800e 0x191432183cd0a76 0xa34089863b00aa 0x59c26180090be6) (w 0x6000800701aa 0x244018893b0d01 0x130c030840d0716 0x4ac488400782ce)))) (q (q (q (w 0x57444c87370013 0x400383930b4e 0x1abc0a0400b8ab2 0x6540f581810412) (w 0x32c0b384e902e2 0x204a00bc10f0726 0xb74204877b024e 0x43c00b807b01ae)) (q (w 0x5b200bc3930196 0x59c261840d0716 0x4d40988a32803b 0x136400e80170266) (w 0x73a00bc16709d2 0x6540f54021832a 0x32c00b80208053 0x2e1c980010016))) (q (q (w 0x26ba00bc2b10091 0x1043b981c50332 0x10441f783d907b6 0x5440c883af0786) (w 0x21aa01ec0d514ae 0x19ec2a68511006a 0x1dcc1cd826304ca 0x5ec01d81b50006)) (q (w 0x11ec01e81970302 0x13e41c980170196 0xf342ae84e902de 0x29404f821b0a92) (w 0x130c08984d90656 0xe02480a902ce 0xd62e3812d0b49 0xc401a893b0005))))) (q (q (q (q (w 0x12404880990152 0x290430280010016 0x245c06940038002 0x2e19d8271014e) (w 0x244005812d13b5 0x1d62005c5950092 0x1654005863b025a 0x416a80490a1a)) (q (w 0x2e00186450be6 0x400581030c55 0x2e51d80038006 0x2c00b80358c0a) (w 0xf60708030802f 0x2e005855f002d 0x3bc2d380090039 0xd400080030f36))) (q (q (w 0x57401a40178016 0xa2005c0170016 0x1dec0b3801789d2 0xc51d800a8053) (w 0x2c00c80028017 0x2e01682b68007 0x14bc15a8161127e 0x7c2e4885f015e)) (q (w 0x6602480910132 0x14d40a08387118d 0x1aac34f802d811e 0x29431481130d92) (w 0xf3402484c30aba 0x384018801902ce 0xc00083d5073a 0x14402440198c0a)))) (q (q (q (w 0xfe40e8080806b 0x109a01ac0350079 0x5d4177819703ca 0x21b450987bd0706) (w 0xf342ae816709b2 0x1102020c091015e 0x23c212815b033a 0x1ac435286cf0992)) (q (w 0x1abc01686a2809b 0x10f40ea80f4805b 0x15a401680518412 0xb40268686805b) (w 0x44c19580d50082 0x12b427f84d90aba 0x59c0b783cd014a 0xf541ce804905aa))) (q (q (w 0xc0008035007a 0x4ac2e8402d8032 0x13fc10387cb0b1e 0xfc2d8803582ce) (w 0x6400080030c16 0x17bc07a4019805a 0xf6304816f0bfe 0xe74016860b0032)) (q (w 0x200cc0030002 0xb600c855f0f9e 0xf200cc0190042 0xe7400c860b005a) (w 0x1f2a00cc0030002 0x3c4016c49f040a 0x34c15682a9036a 0x1aac35e833b04e2)))))) (q (q (q (q (q (w 0x29404f80910656 0x1b2408984ff0a1a 0xb5425688d10062 0x640b384d90092) (w 0xfe2af86810006 0x1242d6809904b5 0x1f2c09385ea8083 0x65a026c16709fe)) (q (w 0x13410281e30076 0x1b0435785cd0b56 0x1240528099013e 0xe74028816709b2) (w 0x1364195816f0ad2 0xe4c058804102ce 0x401f80b10042 0x8600c83930006))) (q (q (w 0x2c401e403b8c0a 0x41ce803b007b 0xc30580190726 0x2a408840198042) (w 0x70c00c40218092 0x242d3403b8002 0x8402a800707fa 0x14ba004c0010032)) (q (w 0x7e031801f0ed6 0x1a7c49c82f70049 0x43c2d3801f13fe 0xe4c0e180070062) (w 0x6401080550012 0x8400c40078002 0x22c01640098002 0xbdc30f86a502ca)))) (q (q (q (w 0x105c01882fb03e6 0x27f41fe803b04e2 0x147427f855d021e 0xb540b383cd003a) (w 0x15400080030032 0x26004805b00ae 0x762d6812d0051 0x4b42cf80e7006d)) (q (w 0x124172801d0052 0x2a400180070162 0x241c984fd0062 0x1814003c0010032) (w 0x41b080188013 0xfbc1228188803b 0x4a42e885410822 0x1ddc304848d0b62))) (q (q (w 0x17f401d85fb0af2 0x182c00c8009003a 0x6600380010006 0x641c9803d0011) (w 0x41ce80070c16 0x2c30740038006 0x21dc057831107f2 0x26c4ed40078672)) (q (w 0x18ec23a8091000e 0x1d7439a85d4800f 0x1e32380070c7e 0x14ac44187a70341) (w 0x18ac003864705aa 0x1e00185f30002 0xc92004c0030c8d 0xb5429588830f4e))))) (q (q (q (q (w 0x1c0e180310012 0x600080030be6 0xe107824104b1 0x3cc26680bd032d) (w 0x1e26c832b093e 0x607480cd0001 0x16b2004c2b90305 0x2aa005c1050956)) (q (w 0x4c09783e10112 0x1d040b4821d0916 0x660f48439099e 0x406687090106) (w 0x4e40be80c2803b 0x13a00fc02b071a 0xd6405940218002 0xdb40d640258002))) (q (q (w 0x18142af86c70c8e 0x8401280311476 0x18ea00ec0cd003a 0x1a02010c5bd040e) (w 0x96000880708ea 0xf0c24980130aed 0x21b4060864904de 0x1ec4013802502f2)) (q (w 0x4e000838d003e 0x7e2d882070be5 0x1752014c03902cd 0xb6326875d0f96) (w 0x5541d6812b0de9 0x13e412c802d09ce 0x18fa008c0110dae 0x12c01bc5d50992)))) (q (q (q (w 0x4744ed803b8eba 0xa2008c0010022 0x4431d867d023a 0x46009801d0002) (w 0x182c01ec155001d 0x17bc2ff85f30c02 0x4c00e80010022 0x6943ae80368023)) (q (w 0x840008475023a 0x334008801f0022 0x11d408c863a8023 0x4e01887b10002) (w 0x175200ec11d08e9 0x7401d401f8992 0x405f40218002 0xdc014867c806f))) (q (q (w 0x4010863b023a 0x12c3ae81aa8043 0x166c09581a88077 0x44000803b003a) (w 0x7aa008c0130042 0x42c0aa8185012a 0x1d1427480370c02 0x17fc2f7800102ce)) (q (w 0x4e2f985b1040e 0x7639680a10c11 0x1a2400e83cb0c01 0xc4302872d0c12) (w 0x16c42fc80010026 0xd430540138be6 0x442f985b10026 0x37a008c0e9019a)))))))) (q (q (q (q (q (q (w 0x40e5401385b6 0x8600080b2803b 0x16173800505d1 0x6201ac0010189) (w 0x6601a8001019a 0x9ec43980b71271 0x1ab42498173101e 0xee00080cd071a)) (q (w 0xcca009c0130061 0x5cc01785770512 0xe3401d8149119a 0x194c009403b8002) (w 0x4401d80cd0032 0x42009ca3b006a 0xcf401740198386 0x18c18782c7027a))) (q (q (w 0x641c7817d0456 0x4c0088001006a 0x191c08c86048077 0x4066803b0062) (w 0x462020c79b007f 0xa7c325404b8002 0xa7c304404d8b6e 0x9c4026804b0b62)) (q (w 0xfc0208359135a 0x4c01d80310f62 0x2312009c011019a 0x12c323403b871a) (w 0x6401fc0310c0a 0x1e8a020c7cf019a 0x281c0a2404d861e 0x18c00082b9020e)))) (q (q (q (w 0x13a028c011009f 0x2652027c0110026 0x4066830f02fa 0x13c1c7803f00b3) (w 0x8fa01fc041019a 0x41c50381470286 0x403182b90fbe 0xc2402c8084809f)) (q (w 0x401f804f071e 0x171201fc0410022 0x7fc2e440598052 0x33406287b10c8e) (w 0xd2a02ec0410002 0x103416e805b00ae 0x410387450092 0x15e17a800100b2))) (q (q (w 0x47c24c84071241 0x38c07640598002 0xe3c539860f005e 0x1654494899d00b2) (w 0x17400080cd00ae 0x4402280110082 0x15e08c8030808b 0xf202cc001019a)) (q (w 0x16c4300860b040e 0x402c85ef0bfe 0x18fc06e840c807b 0x1143d8803d0be6) (w 0x4c0668041007e 0x41414b80ba807b 0x1bcc326824d053e 0x183432085b70c96))))) (q (q (q (q (w 0x6401887b10096 0x33401e86530026 0x53c4964019873a 0x7442a4800f08fa) (w 0x182c0fb816f0436 0x17fc2f980430c12 0x4c1ce80190bde 0x4066803d0ca6)) (q (w 0x144026845e8033 0x403182b90012 0x5c02440098022 0x39c032401782ce) (w 0x18fc325864d0092 0x2400b860d0c82 0x33401e86530026 0x44c07580068013))) (q (q (w 0x59c08284c30486 0x192c326809300ca 0x183432085b70c86 0x2416f851f05ea) (w 0x64329801307aa 0x1e00080cd007a 0x574024805502b1 0x16cc0c24009819a)) (q (w 0x26404f810b0b86 0x13e4004802d0002 0x4c003816f020a 0x33401e80190ca6) (w 0x1f403240078022 0x1934024840d05fa 0x1834320864b0de6 0x1c01887b10096)))) (q (q (q (w 0x1e066803d0026 0x42ff85ef001d 0x180430581550be6 0x194c00c80070be6) (w 0x3a400980cd007a 0x2609f8a80800f 0x59c23a80390cf9 0x4014400f8002)) (q (w 0xac092802e8023 0x41c6830f058e 0x21b4060826e8027 0x5e000838d08de) (w 0x18f40b483ff0d35 0x1c000801b0e82 0xe2200cc00103d2 0x19c418780fb024a))) (q (q (w 0x3a014c001000e 0x92007c0310152 0xbc16140258152 0xfac05a8115057a) (w 0x1c00a83fb1422 0x407240158002 0xb63be80068057 0x80c0ba8a130171)) (q (w 0x13c4b78337093a 0x2a42bd8155005a 0x1c096802b0002 0xc4003812d0b2a) (w 0x11c03640298052 0x1437c82d3025a 0x42728021022a 0x22da002c0070056)))))) (q (q (q (q (w 0x8441380cf002a 0x6c002812900a6 0x1600380190002 0xc4054801104b9) (w 0xa4003802b000a 0x191a002c0070136 0xc400b803b004a 0x4e1ac80010026)) (q (w 0xc3c07d81250535 0x5600380010ce2 0x168c0aa81ad0d1d 0x1c064812d12de) (w 0x2200bc0070136 0xae40318107140e 0x4c00a8031002e 0x26002800106b2))) (q (q (w 0x240138021001d 0x7c31d400f8002 0x24007863f0eba 0x204c19f858c801f) (w 0x168a009c59f075a 0x185401980910022 0x9c0038035025a 0x3e004800f0002)) (q (w 0x4a008c12d000d 0xc40548129025a 0x9c0028007001e 0x1c04d80010012) (w 0x142b18006800b 0x8c0594005819a 0x18c425f8101001a 0xdc02b40098002)))) (q (q (q (w 0x1c09685950002 0x1e6c1ac8008801b 0xc402585948013 0x27c0bb870e801f) (w 0x16442d0858d0006 0x42d58013075a 0xf34254816f09f2 0x241ac85950007)) (q (w 0x4b4002800d071e 0x4b42c7836f000e 0x70c0594009800e 0x3e008800e801b) (w 0x3c000800d003a 0x10ec12b846a801b 0x2c2d6820308ee 0x86c39c80070252))) (q (w 0x3a005c0110012 0xe3c004800100f2 0x6006800b000a 0x1c094812d0005) (w 0x26c006800b0002 0x3340038563000e 0x1d2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1391 u123 123),Z2789,Z3975⟩,⟨(R u65 Z441 65),Z1781,(R Z3199 u61 61),(R Z4110 u56 56)⟩,⟨Z666,Z2089,Z3620,Z666⟩,⟨Z1059,(R u63 Z2402 63),Z3882,Z1059⟩⟩,⟨⟨(R u65 Z117 65),Z1452,(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨Z525,(R (R Z1850 u104 104) u108 108),Z3324,Z4130⟩,⟨(R u80 Z808 80),(R u110 (R u98 Z2148 98) 110),Z3725,(R u80 Z808 80)⟩,⟨Z1245,Z2610,(R Z3910 u8 8),Z1245⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1512 32),Z2969,Z4042⟩,⟨Z558,(R Z1900 u97 97),Z3465,Z4160⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z2249 u48 48),Z3792,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨Z1285,Z2679,Z3930,Z1285⟩⟩,⟨⟨(R u23 Z320 23),(R u34 (R u1 Z1669 1) 34),(R Z3016 u114 114),Z4063⟩,⟨Z626,Z1997,Z3572,Z626⟩,⟨Z953,(R u110 Z2363 110),Z3841,Z953⟩,⟨Z1344,Z2733,Z3953,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1401 32),(R Z2804 u114 114),Z3979⟩,⟨(R u65 Z450 65),Z1791,(R u110 Z3222 110),Z4114⟩,⟨(R u110 (R u80 Z701 80) 110),Z2096,Z3644,(R u110 (R u80 Z701 80) 110)⟩,⟨(R u82 Z1107 82),Z2512,Z3886,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1471 u31 31) u61 61),Z2946,(R Z4009 u56 56)⟩,⟨Z531,Z1866,Z3333,Z4143⟩,⟨(R u112 (R u80 Z816 80) 112),Z2170,Z3738,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1254,(R (R Z2620 u55 55) u59 59),(R Z3915 u8 8),Z1254⟩⟩,⟨⟨(R u65 Z233 65),Z1533,Z2978,Z4047⟩,⟨Z565,(R u34 Z1911 34),Z3491,(R Z4164 u56 56)⟩,⟨(R u82 Z906 82),(R (R Z2300 u46 46) u61 61),Z3803,(R u82 Z906 82)⟩,⟨(R u18 Z1293 18),Z2690,(R Z3936 u56 56),(R u18 Z1293 18)⟩⟩,⟨⟨Z341,(R u98 Z1735 98),Z3091,Z4083⟩,⟨Z632,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3579,Z632⟩,⟨(R Z966 u87 87),(R u112 (R u110 Z2368 110) 112),Z3858,(R Z966 u87 87)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z3958,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1413 32),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z3985⟩,⟨Z512,(R Z1795 u97 97),(R u63 Z3265 63),(R Z4120 u56 56)⟩,⟨(R (R Z747 u16 16) u31 31),Z2103,Z3703,(R (R Z747 u16 16) u31 31)⟩,⟨(R u24 (R u23 Z1130 23) 24),(R (R Z2538 u97 97) u114 114),(R Z3898 u8 8),(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨Z139,(R u95 Z1487 95),(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨Z544,Z1881,Z3341,Z4151⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2196 u59 59),Z3763,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1265,(R Z2643 u119 119),Z3919,Z1265⟩⟩,⟨⟨Z276,(R u127 (R u95 Z1595 95) 127),Z2995,Z4053⟩,⟨(R u80 Z608 80),(R u98 Z1937 98),Z3500,(R u80 Z608 80)⟩,⟨Z917,(R u110 Z2311 110),Z3816,Z917⟩,⟨(R u18 Z1306 18),(R Z2697 u114 114),Z3940,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z1746,Z3112,Z4097⟩,⟨Z643,Z2065,Z3595,Z643⟩,⟨(R u82 Z1011 82),(R u110 Z2374 110),Z3868,(R u82 Z1011 82)⟩,⟨Z1369,Z2761,Z3962,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1436,Z2920,Z3994⟩,⟨Z518,(R u34 Z1813 34),Z3318,Z4125⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z2114 u97 97),Z3718,(R u95 (R u80 Z756 80) 95)⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),(R Z3904 u8 8),Z1235⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1503 32),(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z548,Z1892,Z3460,Z4156⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3784,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,Z2655,Z3924,Z1274⟩⟩,⟨⟨(R u23 Z316 23),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3003,Z4059⟩,⟨Z620,Z1971,Z3543,Z620⟩,⟨Z937,(R u112 (R u110 Z2358 110) 112),Z3833,Z937⟩,⟨(R u82 Z1329 82),(R (R Z2722 u55 55) u61 61),Z3947,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1777,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4104⟩,⟨Z657,Z2077,Z3614,Z657⟩,⟨(R u23 Z1038 23),(R u63 Z2396 63),Z3876,(R u23 Z1038 23)⟩,⟨(R u95 Z1378 95),Z2782,Z3969,(R u95 Z1378 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,Z2793,Z3976⟩,⟨(R u65 Z443 65),Z1782,(R (R Z3200 u46 46) u61 61),Z4111⟩,⟨Z671,Z2091,Z3632,Z671⟩,⟨Z1069,Z2488,Z3883,Z1069⟩⟩,⟨⟨(R u65 Z118 65),Z1453,(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨Z528,Z1852,Z3325,Z4131⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z2151 98),Z3733,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1247,(R (R Z2615 u55 55) u59 59),(R Z3912 u8 8),Z1247⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1513 32),Z2971,Z4044⟩,⟨Z559,(R Z1901 u97 97),Z3467,Z4161⟩,⟨(R u82 Z901 82),Z2276,Z3793,(R u82 Z901 82)⟩,⟨Z1286,Z2680,Z3932,Z1286⟩⟩,⟨⟨Z330,(R u34 Z1724 34),(R Z3017 u114 114),Z4064⟩,⟨Z628,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3575,Z628⟩,⟨Z963,(R u110 Z2364 110),Z3847,Z963⟩,⟨Z1349,Z2736,Z3955,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,(R Z2805 u114 114),Z3980⟩,⟨(R u65 Z452 65),Z1792,(R (R Z3225 u125 125) u128 128),Z4116⟩,⟨(R u110 (R u80 Z713 80) 110),Z2097,Z3684,(R u110 (R u80 Z713 80) 110)⟩,⟨(R u82 Z1109 82),Z2513,(R Z3895 u8 8),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1473 u31 31) u61 61),Z2947,(R Z4010 u56 56)⟩,⟨Z532,Z1867,Z3335,(R Z4145 u56 56)⟩,⟨(R u112 (R u80 Z818 80) 112),(R Z2191 u59 59),Z3739,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1256,Z2623,(R Z3916 u8 8),Z1256⟩⟩,⟨⟨(R u65 Z237 65),Z1535,Z2991,Z4048⟩,⟨Z569,(R u34 Z1917 34),Z3493,Z4165⟩,⟨(R u82 Z907 82),(R Z2302 u61 61),Z3806,(R u82 Z907 82)⟩,⟨(R u18 Z1297 18),Z2691,Z3937,(R u18 Z1297 18)⟩⟩,⟨⟨Z344,(R u98 Z1736 98),(R Z3093 u59 59),Z4091⟩,⟨Z633,(R (R Z2010 u111 111) u119 119),Z3589,Z633⟩,⟨(R u82 Z998 82),(R u112 (R u110 Z2369 110) 112),Z3860,(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),Z3959,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1424,(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z3986⟩,⟨Z513,(R Z1796 u97 97),(R u63 (R u32 Z3268 32) 63),Z4121⟩,⟨(R (R Z748 u16 16) u31 31),Z2106,Z3704,(R (R Z748 u16 16) u31 31)⟩,⟨(R u24 (R u23 Z1132 23) 24),(R (R Z2539 u97 97) u114 114),(R Z3899 u8 8),(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨Z172,(R Z1498 u125 125),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨Z545,Z1882,Z3445,Z4153⟩,⟨(R u18 (R u1 Z836 1) 18),Z2211,Z3765,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1268,(R (R Z2645 u119 119) u123 123),Z3920,Z1268⟩⟩,⟨⟨(R Z298 u66 66),(R u127 (R u95 Z1598 95) 127),Z2997,Z4054⟩,⟨(R Z615 u108 108),(R u110 (R u98 Z1948 98) 110),Z3517,(R Z615 u108 108)⟩,⟨(R u23 Z934 23),(R (R Z2328 u111 111) u125 125),Z3817,(R u23 Z934 23)⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),Z3941,(R u82 Z1316 82)⟩⟩,⟨⟨Z406,Z1763,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4099⟩,⟨Z651,Z2070,Z3596,Z651⟩,⟨(R u82 Z1012 82),(R u110 Z2375 110),Z3873,(R u82 Z1012 82)⟩,⟨Z1370,(R (R Z2776 u22 22) u56 56),Z3964,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1440,Z2921,Z3995⟩,⟨Z519,(R u98 Z1828 98),Z3319,Z4127⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z2115 u97 97),Z3719,(R u95 (R u80 Z758 80) 95)⟩,⟨Z1236,(R u34 (R u18 Z2561 18) 34),(R Z3906 u8 8),Z1236⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1504 32),Z2965,Z4038⟩,⟨Z551,Z1893,Z3462,Z4157⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3787,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1277,(R (R Z2670 u20 20) u56 56),Z3926,Z1277⟩⟩,⟨⟨(R u23 Z317 23),(R u34 (R u1 Z1663 1) 34),Z3004,Z4060⟩,⟨Z621,(R Z1979 u55 55),Z3553,Z621⟩,⟨(R Z941 u20 20),(R u112 (R u110 Z2359 110) 112),Z3835,(R Z941 u20 20)⟩,⟨(R u82 Z1332 82),(R (R Z2724 u55 55) u61 61),Z3949,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1778,Z3177,Z4106⟩,⟨Z659,Z2080,Z3615,Z659⟩,⟨(R u23 Z1039 23),(R u63 Z2398 63),Z3879,(R u23 Z1039 23)⟩,⟨(R u95 Z1379 95),Z2783,Z3970,(R u95 Z1379 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1395 32),Z2794,(R Z3977 u56 56)⟩,⟨(R u65 Z446 65),Z1789,(R (R Z3201 u46 46) u61 61),Z4112⟩,⟨(R (R Z694 u16 16) u46 46),Z2093,Z3635,(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1070 u87 87),Z2499,Z3884,(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1469 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4006⟩,⟨Z529,Z1854,Z3327,Z4132⟩,⟨(R u112 (R u80 Z812 80) 112),(R u110 (R u98 Z2160 98) 110),Z3735,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1248,(R (R Z2616 u55 55) u59 59),(R Z3913 u8 8),Z1248⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1516 32),Z2972,Z4045⟩,⟨Z560,(R Z1903 u97 97),Z3488,(R Z4162 u56 56)⟩,⟨(R u82 Z902 82),(R (R Z2297 u46 46) u61 61),Z3799,(R u82 Z902 82)⟩,⟨Z1288,Z2681,Z3934,Z1288⟩⟩,⟨⟨Z333,(R u34 Z1726 34),Z3071,Z4079⟩,⟨Z630,(R (R Z2006 u104 104) u111 111),Z3577,Z630⟩,⟨(R Z964 u87 87),(R u110 Z2365 110),Z3849,(R Z964 u87 87)⟩,⟨Z1355,Z2745,Z3956,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1406 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3983⟩,⟨Z455,(R Z1793 u97 97),(R u63 Z3235 63),Z4118⟩,⟨Z724,Z2100,Z3686,Z724⟩,⟨(R u82 Z1120 82),Z2525,(R Z3896 u8 8),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1475 95),Z2948,Z4011⟩,⟨Z541,Z1868,Z3337,Z4147⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z2193 u59 59),Z3741,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1259,(R (R Z2641 u119 119) u123 123),(R Z3917 u8 8),Z1259⟩⟩,⟨⟨(R u65 Z238 65),Z1545,Z2992,Z4049⟩,⟨Z575,(R u34 Z1924 34),Z3495,Z4166⟩,⟨(R u82 Z910 82),(R u110 Z2307 110),Z3810,(R u82 Z910 82)⟩,⟨(R u18 Z1302 18),Z2692,Z3938,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z347 u87 87),(R u98 Z1739 98),(R Z3094 u59 59),Z4093⟩,⟨Z634,(R (R (R Z2037 u8 8) u48 48) u56 56),Z3591,Z634⟩,⟨(R u82 Z1000 82),(R u112 (R u110 Z2370 110) 112),Z3861,(R u82 Z1000 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z3960,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1429,(R (R (R Z2911 u88 88) u104 104) u128 128),Z3991⟩,⟨Z515,Z1799,(R u63 (R u32 Z3271 32) 63),Z4122⟩,⟨(R (R Z749 u16 16) u31 31),Z2109,Z3706,(R (R Z749 u16 16) u31 31)⟩,⟨(R u24 (R u23 Z1135 23) 24),(R u34 (R u18 Z2551 18) 34),(R Z3901 u8 8),(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R Z188 u66 66),Z1500,(R (R Z2961 u123 123) u125 125),Z4016⟩,⟨Z546,Z1886,Z3452,(R Z4154 u56 56)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3773,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1271,(R (R Z2646 u119 119) u123 123),Z3921,Z1271⟩⟩,⟨⟨Z300,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2998,Z4055⟩,⟨Z618,(R u98 Z1950 98),Z3524,Z618⟩,⟨(R u23 Z935 23),(R u112 (R u110 Z2356 110) 112),Z3823,(R u23 Z935 23)⟩,⟨(R u82 Z1323 82),Z2700,Z3944,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1764,(R (R Z3119 u123 123) u128 128),Z4101⟩,⟨Z653,Z2074,Z3602,Z653⟩,⟨Z1023,(R u110 Z2380 110),Z3874,Z1023⟩,⟨(R u95 Z1372 95),(R (R Z2779 u22 22) u56 56),Z3965,(R u95 Z1372 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1441 u96 96),Z2922,Z3996⟩,⟨Z522,(R u98 Z1829 98),Z3321,Z4128⟩,⟨(R u80 Z805 80),(R u34 Z2119 34),Z3722,(R u80 Z805 80)⟩,⟨Z1239,Z2594,(R Z3907 u8 8),Z1239⟩⟩,⟨⟨(R u1 Z207 1),Z1506,Z2966,Z4039⟩,⟨Z554,Z1894,Z3463,(R Z4158 u56 56)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),Z3789,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1280,(R (R Z2673 u20 20) u56 56),Z3928,Z1280⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1666 1) 34),Z3007,(R Z4061 u56 56)⟩,⟨Z622,(R Z1983 u55 55),Z3559,Z622⟩,⟨Z951,(R u110 Z2361 110),Z3837,Z951⟩,⟨Z1341,(R (R Z2726 u55 55) u61 61),Z3950,Z1341⟩⟩,⟨⟨(R u1 Z424 1),Z1779,Z3195,Z4108⟩,⟨Z663,Z2083,Z3616,Z663⟩,⟨(R Z1048 u22 22),(R u63 Z2399 63),Z3880,(R Z1048 u22 22)⟩,⟨Z1381,Z2787,Z3971,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1400 32),Z2795,Z3978⟩,⟨(R u65 Z447 65),Z1790,(R u110 Z3220 110),Z4113⟩,⟨(R (R Z695 u16 16) u46 46),Z2094,Z3639,(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1072 u87 87),Z2511,Z3885,(R Z1072 u87 87)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1470 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z530,Z1855,Z3328,Z4141⟩,⟨(R u80 Z814 80),(R u110 (R u98 Z2161 98) 110),Z3737,(R u80 Z814 80)⟩,⟨Z1251,(R (R Z2619 u55 55) u59 59),(R (R Z3914 u8 8) u56 56),Z1251⟩⟩,⟨⟨(R u65 Z232 65),(R Z1525 u22 22),Z2977,(R Z4046 u56 56)⟩,⟨Z564,(R u34 Z1906 34),Z3489,(R Z4163 u56 56)⟩,⟨(R u82 Z903 82),(R (R Z2299 u46 46) u61 61),Z3800,(R u82 Z903 82)⟩,⟨(R u18 Z1290 18),Z2682,Z3935,(R u18 Z1290 18)⟩⟩,⟨⟨Z335,(R u34 (R Z1729 u2 2) 34),Z3087,Z4081⟩,⟨Z631,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3578,Z631⟩,⟨(R Z965 u87 87),(R u112 (R u110 Z2367 110) 112),Z3854,(R Z965 u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),(R Z3957 u56 56),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1407 32),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3984⟩,⟨Z486,(R Z1794 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4119⟩,⟨Z735,Z2102,Z3691,Z735⟩,⟨(R u82 Z1121 82),(R (R Z2537 u97 97) u114 114),(R Z3897 u8 8),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1484 95),Z2958,Z4013⟩,⟨Z542,Z1880,Z3339,Z4149⟩,⟨(R (R u80 Z824 80) u96 96),(R Z2195 u59 59),Z3756,(R (R u80 Z824 80) u96 96)⟩,⟨Z1260,(R (R Z2642 u119 119) u123 123),Z3918,Z1260⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u95 Z1592 95) 127),Z2994,Z4051⟩,⟨(R u80 Z597 80),(R u110 (R u98 Z1936 98) 110),Z3496,Z4167⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u110 Z2309 110),Z3813,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u18 Z1303 18),(R Z2696 u114 114),Z3939,(R u18 Z1303 18)⟩⟩,⟨⟨(R u80 Z384 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3096 u59 59),(R Z4095 u56 56)⟩,⟨Z638,Z2064,Z3594,Z638⟩,⟨(R u82 Z1010 82),(R u112 (R u110 Z2371 110) 112),Z3866,(R u82 Z1010 82)⟩,⟨(R u95 Z1368 95),Z2753,Z3961,(R u95 Z1368 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1430,Z2912,Z3993⟩,⟨Z517,(R u34 Z1802 34),Z3317,Z4123⟩,⟨(R u80 Z752 80),(R Z2112 u97 97),Z3716,(R u80 Z752 80)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3902 u8 8),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1501 32),(R Z2962 u123 123),Z4034⟩,⟨Z547,Z1888,Z3458,Z4155⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2218 u108 108) u111 111),Z3774,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1273,Z2647,Z3923,Z1273⟩⟩,⟨⟨(R u23 Z314 23),(R u32 (R u24 Z1617 24) 32),Z3001,Z4057⟩,⟨Z619,Z1958,Z3540,Z619⟩,⟨(R u23 Z936 23),(R u112 (R u110 Z2357 110) 112),Z3830,(R u23 Z936 23)⟩,⟨(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),Z3945,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1768,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4103⟩,⟨Z654,Z2076,Z3613,Z654⟩,⟨(R u23 Z1037 23),(R u63 Z2394 63),Z3875,(R u23 Z1037 23)⟩,⟨(R u95 Z1373 95),Z2781,Z3967,(R u95 Z1373 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1447,Z2932,Z3997⟩,⟨Z524,(R u98 Z1841 98),Z3323,(R Z4129 u56 56)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u34 Z2125 34),Z3724,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1242,Z2598,(R Z3908 u8 8),Z1242⟩⟩,⟨⟨(R u1 Z211 1),Z1510,Z2968,Z4040⟩,⟨Z557,Z1898,Z3464,Z4159⟩,⟨(R u82 (R u65 Z866 65) 82),Z2233,Z3791,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1282,Z2678,Z3929,Z1282⟩⟩,⟨⟨(R u23 Z319 23),(R u34 (R u1 Z1668 1) 34),(R Z3015 u114 114),Z4062⟩,⟨Z624,(R Z1984 u55 55),Z3560,Z624⟩,⟨Z952,(R u110 Z2362 110),Z3840,Z952⟩,⟨Z1343,Z2732,Z3951,Z1343⟩⟩,⟨⟨(R u1 Z426 1),Z1780,(R (R Z3198 u46 46) u61 61),Z4109⟩,⟨Z664,Z2086,Z3619,Z664⟩,⟨Z1058,(R u63 Z2401 63),Z3881,Z1058⟩,⟨(R u95 Z1384 95),Z2788,Z3973,(R u95 Z1384 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
