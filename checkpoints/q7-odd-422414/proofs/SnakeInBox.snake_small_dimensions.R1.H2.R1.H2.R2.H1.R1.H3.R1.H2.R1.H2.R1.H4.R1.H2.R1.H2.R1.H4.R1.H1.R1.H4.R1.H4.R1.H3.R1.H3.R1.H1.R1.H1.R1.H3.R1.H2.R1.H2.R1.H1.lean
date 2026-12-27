import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117659958689846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 5973352521) (lf 16443662547)) (node (node (lf 87420906365063) (lf 16107044965) (lf 87420906365063) (lf 87420906365063)) (lf 2287612463763440320526) (lf 133055269994707) (lf 139104664395965)) (node (lf 84023517438318590189256710) (lf 12148170901) (lf 68725987057749) (lf 3211601)) (node (lf 1302559) (lf 8389107771) (lf 8855486620552901755048) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 15772262603) (lf 136905641074869)) (node (node (lf 97316511015053) (lf 138554169589866) (lf 97316511015053) (lf 97316511015053)) (lf 3288719377) (lf 14832803989) (lf 778303)) (node (lf 7896026202252887867526) (lf 12416639155) (lf 4722803383716721393696) (lf 3252619)) (node (lf 18144022470673) (lf 1135011022429913260) (lf 129207784521898) (lf 128653464518686))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 14027415751) (lf 2039929)) (node (lf 5570256915) (lf 1080961229026328744) (lf 53332287348809) (lf 3260675)) (node (lf 32437673615379) (lf 101717107974297) (lf 958565) (lf 128652524994576)) (node (lf 6509830169) (lf 576494841190875168) (lf 8855504637150434525356) (lf 1335392))) (node (node (node (lf 42333143965709) (lf 16107044954) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 16174948557) (lf 8389615723)) (node (lf 117108525703317) (lf 133602810945683) (lf 136903761928345) (lf 3244331)) (node (lf 837756402512576650) (lf 4501284810151336165402) (lf 128108608413863) (lf 15369175064)) (node (lf 1482921) (lf 56630687899719) (lf 132507057856689) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 15638012103) (lf 1099011914909499570)) (node (node (lf 10671497359) (lf 16643981413) (lf 10671497359) (lf 10671497359)) (lf 4058562945234340462606) (lf 5973385299) (lf 139104597278908)) (node (lf 118207768879251) (lf 16443187381) (lf 139103053652125) (lf 3162467)) (node (lf 17044242358287) (lf 4094009373) (lf 61030076604459) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 7315497035) (lf 9150688575524852891828)) (node (node (lf 114910844559501) (lf 136355683172466) (lf 114910844559501) (lf 114910844559501)) (lf 7583703085) (lf 48934106587207) (lf 8658067553)) (node (lf 119309428007063) (lf 12282290327) (lf 1859683) (lf 85771570872336)) (node (lf 53328528793625) (lf 516143) (lf 68727060930605) (lf 138549069316126))) (node (node (node (lf 2885804043) (lf 15369683030) (lf 2885804043) (lf 2885804043)) (lf 129205167022219) (lf 13960298694) (lf 576527280542253112)) (node (lf 10403111059) (lf 1466419) (lf 66526963769429) (lf 3350935)) (node (lf 50031738740763) (lf 136901614182553) (lf 2007269) (lf 138548129792016)) (node (lf 352291) (lf 614467) (lf 7584211047) (lf 15435874339))) (node (node (node (lf 918828891648401546) (lf 827488) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 16174948497) (lf 8255332443)) (node (lf 30238247673875) (lf 6863008549520194945170) (lf 67626206978075) (lf 3326259)) (node (lf 86322065875085) (lf 103916399583387) (lf 15503777959) (lf 133051108442136)) (node (lf 1876149) (lf 14430052551) (lf 132506990739632) (lf 11677679662)))) (node (node (node (node (lf 1105927) (lf 133053121708086) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 14027399305) (lf 112434528969722038816768052)) (node (node (lf 11745222795) (lf 128658296356966) (lf 11745222795) (lf 11745222795)) (lf 96218744414351) (lf 7852499029) (lf 1056879)) (node (lf 100615582834823) (lf 9002857885867424759956) (lf 6510338135) (lf 3178861)) (node (lf 3468267126078467915790) (lf 103916399665309) (lf 4501501008774590709802) (lf 100066161770526))) (node (node (node (lf 7305658333200028598407) (lf 737347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747488267) (lf 14027432139) (lf 2039991)) (node (lf 936845489248256140) (lf 97318524526737) (lf 423386749323591702) (lf 1056889)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 133606435250403) (lf 100065222246416)) (node (lf 18143888220177) (lf 4228309039) (lf 132507057873101) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 13557612686) (lf 16712114361)) (node (lf 14161436819) (lf 63225878470707) (lf 66526963769369) (lf 3244315)) (node (lf 87421711769739) (lf 1116994424494424216) (lf 495453140528414790) (lf 95667712540696)) (node (lf 1400995) (lf 1679561) (lf 7449927727) (lf 16107044899))) (node (node (node (lf 17043571204103) (lf 16107044960) (lf 17043571204103) (lf 17043571204103)) (lf 1433647) (lf 1728595) (lf 8255135803)) (node (lf 47832447000599) (lf 1482805) (lf 4501428942933745811482) (lf 3195205)) (node (lf 121508719730843) (lf 103366643826842) (lf 66527500754985) (lf 10940022812)) (node (lf 56628540153895) (lf 118210990497927) (lf 1990771) (lf 126455514972206)))) (node (node (node (node (lf 2617434119) (lf 117660227125306) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 8560262142083443769480) (lf 139104664576213)) (node (node (lf 11745353871) (lf 138553901154406) (lf 11745353871) (lf 11745353871)) (lf 96218677297294) (lf 14832836821) (lf 1007711)) (node (lf 118208171532435) (lf 279253966913945638) (lf 6376054815) (lf 3285391)) (node (lf 10671571094) (lf 139100906021021) (lf 129758144512202) (lf 10603937822))) (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 14832771277) (lf 1892567)) (node (lf 1812127763) (lf 132503030849681) (lf 14430036119) (lf 3162371)) (node (lf 17044376608779) (lf 66524279136281) (lf 1876069) (lf 9664413712)) (node (lf 53328528777233) (lf 4094107697) (lf 139104396091597) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 827482) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 62128917192777) (lf 136905641238713)) (node (lf 117108257235091) (lf 102816619602099) (lf 136903762043081) (lf 3309861)) (node (lf 102815008776339) (lf 67624059232283) (lf 15638257891) (lf 117657945423896)) (node (lf 1384611) (lf 1876173) (lf 62129856913489) (lf 16643981347))) (node (node (node (lf 9961448974183116652550) (lf 15435874405) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 26941189316623) (lf 63227757748243) (lf 4722929499901061333052)) (node (lf 30238650327047) (lf 3825639445) (lf 53332555817037) (lf 3162439)) (node (lf 990895282651873428) (lf 1548349) (lf 136905372803273) (lf 117658213859356)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 549502933931933778) (lf 136351119769646))))) (node (node (node (node (node (lf 1138823) (lf 12214550582) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 7047159881) (lf 16443662515)) (node (node (lf 96216999387271) (lf 16108003440) (lf 96216999387271) (lf 96216999387271)) (lf 4058562945784431853606) (lf 117661972979858) (lf 139104127525053)) (node (lf 84023517546404981246148614) (lf 16443154611) (lf 68725987057741) (lf 3244369)) (node (lf 18144022454295) (lf 68723570860061) (lf 9150634525732254580904) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 15772246155) (lf 139104664330421)) (node (node (lf 114908697059469) (lf 133057014022256) (lf 114908697059469) (lf 114908697059469)) (lf 7583703087) (lf 16443416725) (lf 576527829895462974)) (node (lf 7896026205551422750854) (lf 12416639143) (lf 4722803383716721328160) (lf 3187075)) (node (lf 2214846493) (lf 1135011022027194524) (lf 1941613) (lf 131951999451166))) (node (node (node (lf 1138699) (lf 14362034262) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 14027415695) (lf 66528306077785)) (node (lf 10134659219) (lf 1080961229026328720) (lf 66526963769431) (lf 3285391)) (node (lf 50029859659795) (lf 136901614297269) (lf 1876195) (lf 131951059927056)) (node (lf 6509830161) (lf 576494841190809632) (lf 9298226494919463764140) (lf 1876003))) (node (node (node (lf 86321394720907) (lf 16241279066) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 14027432081) (lf 8389615707)) (node (lf 954862087519248530) (lf 102816619585683) (lf 1117012018962530504) (lf 3326251)) (node (lf 1286173) (lf 4501284809600976371738) (lf 15504007367) (lf 126454038577176)) (node (lf 1876137) (lf 56630687883271) (lf 132507057660081) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 13490512009) (lf 2007157)) (node (node (lf 11745239183) (lf 16644874360) (lf 11745239183) (lf 11745239183)) (lf 97318524510375) (lf 6241820755) (lf 139104060407996)) (node (lf 87421443301511) (lf 12685058197) (lf 138553297895628) (lf 3260771)) (node (lf 3468267126628559306774) (lf 8389107757) (lf 4501501009324950700106) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 6241787981) (lf 2040051)) (node (node (lf 792713258540826760) (lf 138554706460786) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288670225) (lf 48934106587159) (lf 1056893)) (node (lf 828746454143238280) (lf 828762948696850582) (lf 63229100089443) (lf 86871082516496)) (node (lf 2214846481) (lf 516127) (lf 110016382146554406048989228) (lf 11677319203))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 114362766901390) (lf 576527279736946744)) (node (lf 12013723795) (lf 32439284441139) (lf 53332287332377) (lf 3326217)) (node (lf 50031738707979) (lf 1116994424628740264) (lf 1892455) (lf 85772107743256)) (node (lf 417827) (lf 680003) (lf 7584210991) (lf 15436374118))) (node (node (node (lf 918828892453707914) (lf 1876064) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 132505178579089) (lf 8255332411)) (node (lf 47830433718291) (lf 8929043885775664726162) (lf 4501428942933745877066) (lf 3277117)) (node (lf 121506572230805) (lf 102816351084699) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 1026919682631073954) (lf 15503794375) (lf 132506990543024) (lf 11677728814)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 15638143177) (lf 112434676543674628493180980)) (node (node (lf 96217938911367) (lf 131956831289446) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688294) (lf 14564368595) (lf 1056863)) (node (lf 118207768879239) (lf 1499191) (lf 6510338079) (lf 3244397)) (node (lf 87421577519247) (lf 139100906021045) (lf 130307900334283) (lf 102265185058846))) (node (node (node (lf 9740205152083657170950) (lf 786499) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827831894059) (lf 14832738507) (lf 1990887)) (node (lf 936845489248256136) (lf 132503030849709) (lf 423386749323493398) (lf 8657969249)) (node (lf 972878684850667656) (lf 3825655833) (lf 1053968771944571042) (lf 102264245534736)) (node (lf 2214830105) (lf 4228309023) (lf 132507057873069) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 1712209) (lf 16712016089)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 102815008792731) (lf 1531963) (lf 495453140528414758) (lf 100065759117336)) (node (lf 1466531) (lf 1745097) (lf 13503521126143666995246) (lf 16107462768))) (node (node (node (lf 25840603766799) (lf 16241279072) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 50033618231379) (lf 2072701)) (node (lf 30238650327059) (lf 3825639475) (lf 4501428942383386017818) (lf 3227973)) (node (lf 121506572181645) (lf 103366643761306) (lf 136905372803303) (lf 95667980976156)) (node (lf 30239724199943) (lf 15503909063) (lf 67627817787443) (lf 128654538260526)))) (node (node (node (node (lf 4764917767) (lf 12482986042) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 1663051) (lf 139104664576181)) (node (node (lf 6420178585566483398790) (lf 131957099724906) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1450033) (lf 16443449557) (lf 1007679)) (node (lf 100615985488007) (lf 279253966913945622) (lf 53332555800657) (lf 3342703)) (node (lf 10671571086) (lf 139100905971869) (lf 129758144512170) (lf 10603986974))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 15906513101) (lf 1892535)) (node (lf 3422740499) (lf 132503030833297) (lf 972895731106496662) (lf 3187075)) (node (lf 32437673631771) (lf 8120639541) (lf 827491) (lf 9664462864)) (node (lf 6509830173) (lf 3825606689) (lf 139104396091565) (lf 737315))) (node (node (node (lf 13624369291) (lf 1876058) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 53331750363153) (lf 136905641107641)) (node (lf 99516339626131) (lf 100617462112403) (lf 119311441666201) (lf 3326245)) (node (lf 102815008776331) (lf 32439015923739) (lf 128108608643239) (lf 10201284632)) (node (lf 1417379) (lf 1876181) (lf 62129856913457) (lf 16644333688))) (node (node (node (lf 87420906365067) (lf 15436914790) (lf 87420906365067) (lf 87420906365067)) (lf 61026184060967) (lf 63228026183699) (lf 4722929499901061201980)) (node (lf 47830836371463) (lf 7852204085) (lf 68725987057755) (lf 3211591)) (node (lf 990895282651873420) (lf 4094124085) (lf 136905372803241) (lf 10469720092)) (node (lf 96218610196615) (lf 1646665) (lf 549502933931933746) (lf 138550143057966))))) (node (node (node (node (node (lf 1204359) (lf 12214599734) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 14027399367) (lf 16309313747)) (node (node (lf 9731956871) (lf 16241279077) (lf 9731956871) (lf 9731956871)) (lf 4058562945784431853582) (lf 133055135768722) (lf 139104597410012)) (node (lf 87421443301523) (lf 12685090997) (lf 68725987057693) (lf 3211609)) (node (lf 18144022454287) (lf 4094074909) (lf 9150666052578913616040) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 128656552321162) (lf 9298276040563618513108)) (node (node (lf 114910844559503) (lf 136355548954736) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 1253401) (lf 100617327796375) (lf 4722803383716452892704) (lf 3219847)) (node (lf 53328528793629) (lf 516155) (lf 68727060930667) (lf 133051511095326))) (node (node (node (lf 2885787659) (lf 14362083414) (lf 2885787659) (lf 2885787659)) (lf 129205167055019) (lf 14027382927) (lf 576527280542384216)) (node (lf 10403094675) (lf 1080961229026295952) (lf 53332287348761) (lf 3293443)) (node (lf 32437673615371) (lf 101717107875993) (lf 1908965) (lf 133050571571216)) (node (lf 1335331) (lf 576494840922374176) (lf 9298240007367613317292) (lf 1335397))) (node (node (node (lf 95118293082253) (lf 16643981402) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 16174948553) (lf 8389615675)) (node (lf 1237015) (lf 133603213631667) (lf 51133398278219) (lf 3277107)) (node (lf 3394471143134332141588) (lf 103916399648939) (lf 15504007335) (lf 128653061865496)) (node (lf 1482925) (lf 12027664485213765386246) (lf 132506789224625) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 128655075131446) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14564335817) (lf 68727597867123)) (node (node (lf 96217938911371) (lf 16912449637) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510351) (lf 7852433491) (lf 1139544861982818492)) (node (lf 100615985504407) (lf 16443220149) (lf 121510263619740) (lf 3309923)) (node (lf 3468267126628559306766) (lf 8389107741) (lf 4501501009324950700074) (lf 10940039198))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 7315529805) (lf 2040039)) (node (node (lf 936828446616682632) (lf 138555109113976) (lf 936828446616682632) (lf 936828446616682632)) (lf 7583703081) (lf 52232641470535) (lf 8658034801)) (node (lf 972861642219094152) (lf 1515577) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 53328528793617) (lf 4228341815) (lf 110016824881924623227781164) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 8633913991695816810658) (lf 13960298638) (lf 16712114409)) (node (lf 12013756563) (lf 63225610018867) (lf 66526963769417) (lf 3244303)) (node (lf 85232590831888008332066826) (lf 1116994424628740248) (lf 61029942616135) (lf 86871619387416)) (node (lf 811043) (lf 811075) (lf 7449960551) (lf 15704342563))) (node (node (node (lf 1171471) (lf 15435874400) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 132505178546321) (lf 8255266907)) (node (lf 30238650343447) (lf 8929061900174174208146) (lf 3468402267056396386330) (lf 3350935)) (node (lf 103914386186381) (lf 846779546229620890) (lf 1908841) (lf 138548666662936)) (node (lf 1368103) (lf 13490512007) (lf 132506722107568) (lf 11677769774)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 14564270217) (lf 112434676557187076642734132)) (node (node (lf 10671480967) (lf 133056342933606) (lf 10671480967) (lf 10671480967)) (lf 96768768688270) (lf 14832804051) (lf 1056831)) (node (lf 118209782161559) (lf 31339772796951) (lf 6376087639) (lf 3309933)) (node (lf 87421510402190) (lf 103916399599773) (lf 130307900137643) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 1876035) (lf 84122371432583) (lf 84122371432583)) (lf 58827831861259) (lf 15906480331) (lf 1990871)) (node (lf 936845489248239752) (lf 97318524493969) (lf 423386199232135190) (lf 1056881)) (node (lf 972878684850651272) (lf 8120639543) (lf 1089997568963535010) (lf 9664225296)) (node (lf 53328528777241) (lf 4228243487) (lf 139104127639757) (lf 1335363))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 62128917192781) (lf 16712016057)) (node (lf 86321931657363) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3227941)) (node (lf 102814874558611) (lf 33539064487979) (lf 495453140528185382) (lf 102264782405656)) (node (lf 1859747) (lf 1876169) (lf 1974385) (lf 16241279011))) (node (node (node (lf 25840603750411) (lf 16643981408) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349391) (lf 63228026216531) (lf 68727732084797)) (node (lf 47830836371475) (lf 7852171315) (lf 1810525) (lf 3293509)) (node (lf 846763051944411276) (lf 846779546229620890) (lf 132506789404873) (lf 100066027552796)) (node (lf 56628540203047) (lf 14430036103) (lf 64329148424243) (lf 131953073193006)))) (node (node (node (node (lf 4765048839) (lf 12483035194) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 58829979607051) (lf 139104933028053)) (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 14564368533) (lf 909407)) (node (lf 118208171532423) (lf 279253966913847318) (lf 53332555800609) (lf 3309941)) (node (lf 10671538318) (lf 139100905906333) (lf 1062978719843958954) (lf 15369224222))) (node (node (node (lf 110512261177481) (lf 16241279043) (lf 110512261177481) (lf 110512261177481)) (lf 129204361732267) (lf 14027432077) (lf 1761463)) (node (lf 5570224147) (lf 132503030800529) (lf 1777753) (lf 3195139)) (node (lf 50029859676187) (lf 8120639529) (lf 860261) (lf 15369109520)) (node (lf 2214797329) (lf 279256166004293664) (lf 9298240007368016167116) (lf 1335386))) (node (node (node (lf 13624500363) (lf 15435874394) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 62128917192721) (lf 1121530463204868280)) (node (lf 117110136283283) (lf 102816485367955) (lf 136903762043033) (lf 3309863)) (node (lf 711654513434574986) (lf 4501284810151336230954) (lf 15638257863) (lf 10201333784)) (node (lf 1482915) (lf 125358554317000) (lf 62129856716849) (lf 16912449571))) (node (node (node (lf 96216999387275) (lf 15704342629) (lf 96216999387275) (lf 96216999387275)) (lf 61026184060943) (lf 118211795902611) (lf 139104664527069)) (node (lf 47832447049751) (lf 12416622771) (lf 53332555816989) (lf 3162443)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 132506789159081) (lf 10469769244)) (node (lf 127005338443943) (lf 5436416071) (lf 549502933931802674) (lf 102266795671606))))) (node (node (node (node (node (lf 1335431) (lf 12214640694) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 14564270279) (lf 16309313715)) (node (node (lf 96217938927759) (lf 16242221170) (lf 96217938927759) (lf 96217938927759)) (lf 4058562945784431820814) (lf 1744981) (lf 139104597409980)) (node (lf 100615582834835) (lf 12416622741) (lf 139103053717661) (lf 3318163)) (node (lf 18144022421519) (lf 8389107765) (lf 1925227) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 5436448843) (lf 9298276040563618513076)) (node (node (lf 97316510998665) (lf 138554572243056) (lf 97316510998665) (lf 97316510998665)) (lf 3288702993) (lf 1761367) (lf 8658067569)) (node (lf 48932092846103) (lf 12282388647) (lf 4722803382616941264928) (lf 83572547584016)) (node (lf 2214846489) (lf 516151) (lf 68727060930637) (lf 136350046027806))) (node (node (node (lf 1812062219) (lf 14362124374) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 13624729743) (lf 576527280542384184)) (node (lf 12013707411) (lf 1080961228892078224) (lf 66526426882073) (lf 3326211)) (node (lf 50029859659787) (lf 136901614280857) (lf 1941733) (lf 136349106503696)) (node (lf 319523) (lf 581699) (lf 7584211051) (lf 1876131))) (node (node (node (lf 112710479126669) (lf 16912449626) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 14027399313) (lf 8255332459)) (node (lf 17044108140563) (lf 133603213598867) (lf 51133398278171) (lf 3309875)) (node (lf 3394471143134332141580) (lf 103916399648923) (lf 127008828350631) (lf 131951596797976)) (node (lf 1876141) (lf 12027736542807803314182) (lf 132506990739664) (lf 117659421818926)))) (node (node (node (node (lf 89070240874630) (lf 131953610063926) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 15638077641) (lf 66528306159669)) (node (node (lf 10671480971) (lf 16913309820) (lf 10671480971) (lf 10671480971)) (lf 97318524477583) (lf 5973385237) (lf 1056891)) (node (lf 118208171548823) (lf 16443154581) (lf 6510338139) (lf 3342691)) (node (lf 3468267126628559273998) (lf 95509714816837451367415836) (lf 4501501009324950503466) (lf 95668115193886))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 5436448781) (lf 2040023)) (node (lf 7674638247921714299016) (lf 7583703057) (lf 423386749323591750) (lf 8658034785)) (node (lf 972878684850667668) (lf 3825655861) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 6509830175) (lf 4228341791) (lf 139104396091627) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 131955757547606) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 13960265870) (lf 16712114393)) (node (lf 14161240211) (lf 32439284424723) (lf 53332287234073) (lf 3162391)) (node (lf 87421711769747) (lf 1116994424628641944) (lf 61029808365607) (lf 10939990040)) (node (lf 1368227) (lf 11953940565911115726914) (lf 7449960495) (lf 15704809578))) (node (node (node (lf 17043571204107) (lf 15704342624) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 1080978823225868432) (lf 8255266875)) (node (lf 47830836387863) (lf 8929061901273685835922) (lf 4501428942933745877018) (lf 3178821)) (node (lf 121506572230797) (lf 103366643826858) (lf 66528037642343) (lf 86871887822876)) (node (lf 30239724216359) (lf 127008023060679) (lf 1085497268139327664) (lf 15369355310)))) (node (node (node (node (lf 4764852231) (lf 12482797626) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 15638012041) (lf 139104933028083)) (node (node (lf 11745222791) (lf 136354877866086) (lf 11745222791) (lf 11745222791)) (lf 96768768655502) (lf 16443416787) (lf 1007727)) (node (lf 100615985488019) (lf 31339772698647) (lf 6376087583) (lf 3211631)) (node (lf 87421510402190) (lf 139100906021037) (lf 129207851638955) (lf 117658348077086))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 90068884478223274941366282) (lf 13758980237) (lf 1990839)) (node (lf 1204243) (lf 132503030849705) (lf 14564384967) (lf 1056865)) (node (lf 1269787) (lf 66524279136297) (lf 1089999767986790562) (lf 117657408552976)) (node (lf 2214830097) (lf 4228358201) (lf 139104127639725) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 786522) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 53331750395921) (lf 136905641238745)) (node (lf 99516071190675) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3260709)) (node (lf 102814874558603) (lf 33539064422427) (lf 495452590436827174) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 1745101) (lf 62129856946257) (lf 16241680498))) (node (node (node (lf 25840603750407) (lf 16912449632) (lf 25840603750407) (lf 25840603750407)) (lf 61026184060971) (lf 50033618214931) (lf 4722929499901061333084)) (node (lf 47832446984211) (lf 4094107701) (lf 53332555817045) (lf 3342661)) (node (lf 990878240020267148) (lf 102816283967642) (lf 132506789404841) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 15503777927) (lf 67627683438643) (lf 133052584837166)))) (node (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 12175328511995280900106) (lf 139104933028021)) (node (node (lf 1771031555610981269512) (lf 136355146301546) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3288719401) (lf 16443482325) (lf 909375)) (node (lf 118209782210711) (lf 279253416822489110) (lf 4722803383716721393744) (lf 3342709)) (node (lf 87421510402190) (lf 851282596235411612) (lf 129758144315562) (lf 126454441230366))) (node (node (node (lf 110512261243017) (lf 16643981379) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431499) (lf 15906611405) (lf 1117025763931635894)) (node (lf 3422773267) (lf 797232803100295312) (lf 53332287348821) (lf 3227907)) (node (lf 50031738724379) (lf 8120639513) (lf 893029) (lf 126453501706256)) (node (lf 53328528744465) (lf 576494841190875184) (lf 9298240007368016167084) (lf 786467))) (node (node (node (lf 7453250302387237781643) (lf 15704342618) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 12396716465226405969936) (lf 8389615731)) (node (lf 99516339658901) (lf 133603213615283) (lf 136903762026649) (lf 3162411)) (node (lf 837755303000948874) (lf 4501284810151336230938) (lf 15638257831) (lf 10201374744)) (node (lf 1417385) (lf 1630279) (lf 132507057856721) (lf 16912769148))) (node (node (node (lf 9731956875) (lf 15705350250) (lf 9731956875) (lf 9731956875)) (lf 61026049777679) (lf 133604958691475) (lf 139104664527037)) (node (lf 47832446984199) (lf 12685058227) (lf 68725718605853) (lf 3342667)) (node (lf 990895282651824268) (lf 4094124061) (lf 136904835670185) (lf 15369207836)) (node (lf 100616656707719) (lf 5973286983) (lf 549502383035138098) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22be15782a30e5d 0x1132458c40d07b9 0x1fc2459c451080a 0x1fd245ac8930b96) (w 0x22d645a85c90ba2 0xf1245bc0730509 0x7d42ab48b98542 0x22f626887629177)) (q (w 0xeac45fc1490315 0x20ac28781af1183 0x26a461c8650f4e 0x118c22648c580aa) (w 0x21b2464c08b118f 0x207245ec897117a 0x136c1ee48cb8292 0xea41d387e089b7))) (q (q (w 0x233e1d5818e919b 0x2346449845d0e7d 0x234e3d1845d0e55 0xc6246ac5c90d45) (w 0x154a46bc3a7066a 0x10c445848d983da 0x149246ec44f11b7 0x119c1ee48df8386)) (q (w 0xf7c25748e188c6 0x2396122829891c7 0x1492473c1f50505 0xa8c1e248e988a6) (w 0x218427e878491d7 0x6bc07e88be91db 0xdfc3c248ef8a22 0x23ce1ef844e91e3)))) (q (q (q (w 0x23d60ce80c90335 0x23de3c782450f25 0x206a47cc10b0339 0x1ff247dc66d0cde) (w 0x224a47ec3a5074e 0x210a47fc5c70b9a 0x215a480c50f0a22 0x2404481c8450a2a)) (q (w 0x24160a4818c9203 0x23742284907835e 0x143c289879891bb 0x215c28b879a9213) (w 0x8cc14249099212 0x6bc0d5873a9217 0xea41d287e2921b 0x1cdc1f9873e921f))) (q (q (w 0x74c173800e9223 0x245608f819e9227 0x245e20485610b05 0x155248cc381077d) (w 0x15bc32545558ade 0x6a4076818e9237 0x994343491d8766 0xe041e0491f84c6)) (q (w 0x248e35481af1243 0x1662492c5af0bcd 0xeac1e149278b5e 0x24ae1cc83709253) (w 0x662496c10f0339 0x1e3c3f3892f821e 0x43408788009263 0x2640cd49338332))))) (q (q (q (q (w 0x24de3dc800e926b 0x2643f04939811a 0x1ec4046800e9277 0xd14095493d8fc2) (w 0x25061d283c2927f 0x1e624a1c6b70f35 0xeb43c949458a2a 0x206c331882c875b)) (q (w 0x252635b881c928f 0x215a4a5c6ab10ed 0x1ef4007494d8d6e 0x206c0aa8157129f) (w 0x254e497890092a3 0x3a4aac7df001d 0x1ecc00749578f82 0x25660a781510f67))) (q (q (w 0x1b6c1e786c90ded 0x136e26b84da92b7 0x253a4aec0990fd1 0x23c4ab495f811e) (w 0x1ee4047800e92c3 0x43c4b0851112c7 0x25960cd8199020a 0x1f9a4b3c0990fd5)) (q (w 0x25a64b385110132 0x216a3e3c7c7001d 0x219a4b5c86b0a1e 0x1a124b6c8770a1e) (w 0x48a4b7c5470a92 0x1ec400749718192 0x200419a88528f63 0x2004261881292e7)))) (q (q (q (w 0xcd443a4975900a 0x23c0cd4977900a 0xa524bdc15b12f3 0x56c007497d8132) (w 0x260632f867a92ff 0x1b5c16b86c30dc9 0x21243dc81ea8d87 0x261637783ce9307)) (q (w 0x261e2a385490d0d 0x1f7e44787df03d5 0x1b260eb86c90db5 0xbe61e782f90dee) (w 0x66a36dc3a70f21 0x4140cc4989811a 0x25fa4c6c1591317 0x5644a7497f8f72))) (q (q (w 0x914149498f82b6 0x264e046819e9323 0xe9c49d499582b6 0x56400749978752) (w 0x9142cf499982b6 0x267604c819e9337 0x1e9a4cfc5310b35 0xfa422749a18d62)) (q (w 0x269623a84ee9347 0x269e35b86b110e9 0x23ec412867110bd 0x25164a2879691f7) (w 0x251428c85171085 0x1e8c2e387a0928b 0x26ae10182989353 0x26b644a847510b9)))))) (q (q (q (q (q (w 0x26be1c0837f0f15 0x20a24d8c65f0d45 0x1e3a4d9c78706fe 0x3a4dac3ab0752) (w 0x5ac07149b78f5a 0x1e824dcc0c50942 0x21ba4ddc7a50a56 0x4f442b49bd8a56)) (q (w 0x90c14a49bf8efa 0xa1a4e1c0911383 0x103c2c149c5876a 0x226a4e3c5eb0bd2) (w 0xdba4e4c5cd0b92 0x104c2f649cb85b2 0x173c3fa49cd881a 0x171c3f949cf9136))) (q (q (w 0x14da4e7c9cf0b96 0x1fe24e8c05b0b3e 0x21ba4e9c7e70986 0x275e3f589d58b9e) (w 0x1df443b84ff10ad 0x11942ba841893b3 0x2776306864893b7 0xf024efc3f7089d)) (q (w 0x7841a649e1871a 0x1a4c45c434d869e 0x131c324434f8d42 0x2796253890093c7) (w 0x17ea4f3c2d106bd 0x21b429589e98d32 0x21d443b860d10de 0x1144218842493d7)))) (q (q (q (w 0x16324f7c44f13db 0x17a443849f18b4a 0x27c24f9c5a30b4a 0x1e6a4f8c69d0d32) (w 0xe340d5877d02a6 0x1a8434983bf078a 0x27c443882b90e76 0xdbc1158059049e)) (q (w 0x21b429587c106e2 0x18d4439886f0c72 0x20724fac29b108a 0xbf418289f51232) (w 0xa6c10f834b03ca 0x18f419686a10d26 0x8944e349f5908a 0x163443885a313e6))) (q (q (w 0x21ac34e869913e2 0xe8c0a9890893e3 0xddc182834b03be 0x8ac4f849f386de) (w 0xb24168881d13e6 0x21cc29589f513d6 0x18e431a880510da 0x211443b886f0c7a)) (q (w 0x10ec2e149e593ca 0x78c11285ed0bd2 0x77c0f2834a93d7 0x27ce0dd83c093e3) (w 0xafa4fac00502bd 0x86410449f7843e 0xd3e0e1834e8413 0x17e24fcc4db0975))))) (q (q (q (q (w 0x134432449fb88e2 0x1a6416885fa93fb 0x280616485fa93ff 0x27944afc50f12bd) (w 0x662501c909012a 0x27fc40d8a0582b2 0x2174431860d0a56 0x2794287885f1006)) (q (w 0x46431a86390c7a 0x1062501c9091406 0x280c4804a07844a 0x282608c800e9407) (w 0x151c2e14a0b823a 0x18e431a88948b87 0x212c3198850941b 0xc141b84a0d941a))) (q (q (w 0x27f43ad4a0f85fa 0x18d4431860d125a 0xcb43498a031202 0x25b448489e50a1e) (w 0x27964f2850f10ca 0x1a74501c2330511 0x98c1274a118d42 0x2402509c37106ee)) (q (w 0x284a4f2c9e50c5e 0x284e04780951332 0x1c8c35c4a158f82 0x75c00086d3142f) (w 0x286e2b686469433 0x284440e8a151211 0x2856164827100da 0x28763c980890e65)))) (q (q (q (w 0x287e4c780810e71 0x143c50e83771212 0xa24115834f0a26 0x1b4350869d1422) (w 0x20921a7ca150592 0x144c16887a11426 0xd3c43787cf113a 0x24021a7c2c904e2)) (q (w 0x17b21a7c34f0c6a 0x18343d34a158886 0x1a841a78318943b 0x259c287895c869f) (w 0xd3c510c90912cf 0xd3c0fa8a20869f 0x21b431c8902869f 0x2645094903869e))) (q (q (w 0x14444a287b91032 0x143c31c885c8f73 0xd3e1a789031202 0xd3c481c63d1005) (w 0x7b45014a138a1e 0x17ec164832b0f72 0x212c08b860d0a56 0x18ec49b885310a2)) (q (w 0x23c04a86310c6e 0x213442a89691002 0x1a642888a13128a 0x1b44f286a10d3a) (w 0x7b42ab4a03869e 0xb24256832b1427 0x1a7434c85fb0bf2 0x23c04a8957022e))))))) (q (q (q (q (q (q (w 0x2514422860d0a56 0x18f443a887310da 0x201431886370c76 0xd3c501887710de) (w 0xce43ae434f93ca 0x25da256c87512ca 0xd3c480863d0c5e 0x127624e80e292cb)) (q (w 0x24221a7c335069d 0x18e442949e58332 0x212a510c8971407 0x2884511c62d0c5e) (w 0x27fc50087b89443 0xd3c510852b0d32 0x21923dcc9650a22 0x259428787b90c5e))) (q (q (w 0xa84143434f869e 0x280619a889e8f73 0x2896432860d12d9 0x162a50eca1d0f51) (w 0x1ee439b4a278836 0x25144b4808903ea 0x2894320862f1442 0x1b4350869d069e)) (q (w 0x2594287851110be 0x18ac3178850869f 0x22a431a88528f73 0x18d443149698f72) (w 0x143c1a78a259202 0x18dc428434f92ca 0x18d44084a299002 0xa12514ca290c7a)))) (q (q (q (w 0xe0c4c04a2b8542 0x240e4818900945b 0xd3e4b2850f069e 0x1ae635d86b90001) (w 0xc7a35dc40507f1 0xce44fe49658592 0x28be016844e93fb 0xc72518c60d0bf9)) (q (w 0x1aec2264a338672 0x8ac1b046bb88a2 0x28de1308250946b 0xa5a51cc9730781) (w 0xf0a51bc299146e 0xde41e04a3b8536 0x28fe14d83c4947b 0x29060e781d10531))) (q (q (w 0xcd43b54a37946e 0x14ac2c84a438666 0x20ac11987f8948b 0x292619a87e0948f) (w 0x24b4525c9fd0eb5 0x18f44018693149b 0x218c31788650c1a 0x27a2527c6350a1e)) (q (w 0x14ac31788750c1a 0x21cc31c886d10de 0x24044b68a4f0c6a 0xfd44f749e9869e) (w 0x255a528c99902b6 0x47408c845100ba 0x29440cf83770972 0x27fc40e89e90592))))) (q (q (q (q (w 0x21b4439852b0c1a 0x1f04437880510ea 0x18f41a7896d149e 0x240431a86390c5e) (w 0xce4324434f9212 0x27fe23283dc93d3 0x1a8434c82d106c5 0x29460fa8288949f)) (q (w 0x1a4c28283830cf5 0x25450446998d32 0x24240cd819900aa 0x293c09b890103a2) (w 0x2545264a098456 0x21943068693131e 0x292a526c62f0a1e 0x1834526895392a6))) (q (q (w 0x18bc4b688651036 0x143c3498a091202 0x289428789031212 0x143c5124a098a1e) (w 0x7542a185349497 0x294e04a819c949f 0x1a643bd814f129e 0x21943068a4d1036)) (q (w 0x143c3de8a0b0c5e 0x1684306842312a6 0x18bc31c853510ca 0x25ac4b687bd1206) (w 0x282452585f11202 0xd3c349850f1212 0xb441bb881c8d33 0x108c22849538592)))) (q (q (q (w 0x47408c8a0b12c2 0x16824b6c7c10972 0x1df2504c05900b6 0x255c0a789d9145a) (w 0x1f043498999103a 0x672349c90910ee 0x1a641a7890912da 0x282434980951202)) (q (w 0x21cc306896d13ca 0x18e431a8875149e 0xd3c48089090c5e 0x19e21a7c69910ee) (w 0x183443946938b46 0x1a66317863510ea 0x21cc31e89531009 0x15c2d049538c6a))) (q (q (w 0x7d414349e580aa 0x292e19a83c4945b 0xc62526c5af0b35 0x295635087eb03ea) (w 0x295e480896d0331 0x143c3de8a0b0331 0x295e480842314ae 0x29660f6822b0531)) (q (w 0xf0252dc02f052d 0x91414a4a5d86fe 0x2664168881c94bf 0x67404c809514aa) (w 0x18e4436863d100a 0x1f04505863510e6 0x24244808a5700b6 0x2404317863d12ee)))))) (q (q (q (q (q (w 0x33c4fc875a8f83 0x240c432894f0672 0x108404a844712d6 0x295c02d89010c5e) (w 0x6743e0850f1212 0x295c02d89011416 0xb4418c49f99212 0x263c0fa881b14ab)) (q (w 0x240c512885d12ba 0x27e431c86a1012a 0x143c3de8a0b033a 0x240452b805b0f82) (w 0x165434547bd9212 0x25762d786848f83 0x27e6402863110e9 0x17fa512c06d0509))) (q (q (w 0x18ac29a4a5785a2 0x18ec29a4a618c5a 0x75429a4a638c6e 0x2644c7824a94cb) (w 0x164505819d012a 0x23c5054a6783a2 0x744533819b0332 0x16dc2d089090a1e)) (q (w 0x18e431a8a650b32 0xd3c3de896b1202 0x2644cc824a94cf 0x6640ce8059012a) (w 0x7444848a6712da 0x29942cc85b70b42 0x25ac48086390c6a 0x17e23dec34f0f7a)))) (q (q (q (w 0x18a448f46438c86 0x126c314496d83ca 0x299e076831a94cb 0x42425d4a698672) (w 0xb4418d4a6b89b6 0x28460fa8a1094db 0x29be345830d0d09 0x29c613182670529)) (q (w 0x82a539c2170529 0xa5414c82170056 0x242425c819c94eb 0x28dc02c82988973) (w 0x1a14186862894ef 0xf5c21984350d16 0x1ef41a7896b084a 0x25ae02d86350c5e))) (q (q (w 0x240e402850f1205 0x25ae484896b0335 0x114253cc4710bfd 0xba225cc4b912d6) (w 0x18dc344860905fe 0x25ae232844e85d3 0x240253dc5e30b81 0x15d42f344b98972)) (q (w 0x149e22e852694fb 0x217253fc3790785 0x18e4540c86d0a1e 0x2a1608c81989507) (w 0x206a543c9091202 0x24242878a87131e 0x12b418c4a87800a 0x2a1c40e899912a6))))) (q (q (q (q (w 0x1431786a103ea 0x24045418909001a 0x12b6480863d1206 0x242404a895f12c1) (w 0x12b625689538972 0x257e437850f10bd 0x257c25c806d1421 0x18f43de8a811206)) (q (w 0x12b625689010c72 0x25b4481c49f0d15 0x79c131891f04ca 0x2400684ad049e) (w 0x18d431787bd069e 0x259c4a982711202 0x1bf21a7c4b91212 0x25447c44ad8e46))) (q (q (w 0x102c20482288973 0x1fd415087428dfb 0x23e613882a30f7b 0x191a3dec8af0f79) (w 0x12641ee48af8ade 0x242604c844c9203 0xb1a48fc3e90891 0x88c2c1495383ca)) (q (w 0xf724afc5e70bd6 0x18342fc4961880e 0xb140ef82c292cf 0xb1612382988587) (w 0x3a4b6c09908a1 0x182c324474f8e9e 0x450b86ee9423 0xb3c50c46ef879e)))) (q (q (q (w 0x7640074a178596 0x2a0603d819a83b3 0xdda541c0c90339 0x256c0eb4a8785ca) (w 0x2a2624d868492b7 0x1de2545c1f51095 0x1fa2546c843027e 0xfe2547c7e70a2a)) (q (w 0xc341d146fd8dfa 0x150c2994a918d02 0x78c01e83dc8a67 0x2a4e22e8524807b) (w 0x2a5634d868f0781 0xc6a54bc62b0ff1 0x1a243fd4a999492 0x17cc36181d69537))) (q (q (w 0x19c443045f385ea 0x2a7633688608d87 0x2a7e28c80ef0315 0xd7a2b3c567149d) (w 0x1a8a550c3af0702 0x14d2551c50f0d52 0x269229ac6350c72 0x1aac4f04aa58ce2)) (q (w 0x2a9e35883c093c3 0x2334554c6b50d45 0x16441ad85fe9557 0x15b43058644955b) (w 0x2ac62b985ec955f 0x1bba559c14909e1 0xdba239c47708e6 0x62a23bc303061a)))))))) (q (q (q (q (q (q (q (w 0x192a55ac3af0276 0x13c255bc56f09a2 0xa6255cc66309f6 0x14c2264a7394e6) (w 0xcfc3254abb80b6 0x2afe45a86a2957b 0x2b0621085b50b31 0x2a4a561c089089d)) (q (w 0x12ca562c72f0386 0x1ec0ca4ac781e2 0x2b2e09e818a9593 0x1a943fa85af0ff5) (w 0x13f42904acd8d5a 0xecc07e818a959f 0x2b4e1248a8695a3 0x148256ac4d10a41))) (q (q (w 0x13d42904ad789f6 0x2b6e27d867695b3 0x1dca56ec5050a41 0x13ec27e87fb0732) (w 0x13d427d8a9b15bf 0x1bde37b83ce9537 0x1542570c3b30fc1 0x1fd445a8ae38ade)) (q (w 0x182c2d18ada95cb 0x2b9e30c87fb0cc6 0x299a572cae50fe1 0xecc54c4a678766) (w 0x114c2914a998fc2 0x1fec27d851e95d3 0x2bb60d6852095d7 0x1492575c5af15d5)))) (q (q (q (w 0x139c28f4aef835a 0x3f41d981910962 0x2bc6229806d0f1e 0x2bc40448aeb08dd) (w 0xf5c4e986370fc2 0x112422984510fce 0x2a3c3f5862b07f2 0x1a8a575c7e90c6a)) (q (w 0x2b9c3f54af18cc6 0x274c3f54ae78fd2 0x1e3c07e8a9895e7 0x3c06680cb0332) (w 0x108c16487e10f5a 0x1fe431a87e70c6e 0x292448d4a998c56 0x182257bc7f515eb))) (q (q (w 0x2bac2c98ae71532 0xe0c09f835e9533 0x2be60e0852095d7 0x2bee22680290891) (w 0x2bf657d84530a3d 0x21422883df0aa1 0x1fd42b78afb08de 0x27a626389e895ff)) (q (w 0x9941258a9b15f9 0x22d457f85290b42 0x1fac00187f10f5a 0x67c016845095ff) (w 0x2c0e08581989603 0x16bc3fd84fb15f9 0x2b9c54789d315fe 0x2a6431a862b0ff2))))) (q (q (q (q (w 0x2bf63f487eb07ae 0xf7c386852f15c9 0x21437a844f0e0e 0x117422a872f079e) (w 0x1eac3f2845308b2 0x2b963fa85870fda 0x13ec54d82e90ff5 0x147a174c7ad09ea)) (q (w 0x12e43a84ae595ca 0x14840d781c10f1e 0x18d431589d3151e 0x1fac57e859305d2) (w 0x1fa454c8ae7000a 0x2a66524864a85d3 0x672573caf70fe1 0x18cc1744af7805a))) (q (q (w 0xba45668a9685d3 0x1cbc044878e85d3 0x112457d83f8952f 0x10ec21a863515fb) (w 0x18cc3f782e907ba 0x2bfe1c0835c85d3 0x1a8a582c14909dd 0x274c2904b078a2e)) (q (w 0x1bce37983ce9613 0x2c2e21a843b15f9 0x2b1400789991591 0x1e3c3f18a9b15ca) (w 0x2aac07280fd0ce2 0x1f843d689d30962 0x1fd445a8acd0fce 0x1fa454787eb0ff2)))) (q (q (q (w 0x2c2c1ee848708fe 0x180423885f10fde 0x18d431b863305d2 0x15422849998c56) (w 0xfe400784230b42 0x2c0c09b84ee9537 0x3c407e87510f1e 0x1f843d68a9b0962)) (q (w 0x274c27d86630fce 0x11fc3f48a8f0fd6 0x16bc2d887fb07ba 0x18d431586051332) (w 0xba423886330c6e 0x70429242e98fde 0x181630b868488ff 0xf3a4ccc42115f9))) (q (q (w 0x13ec3f446f58dea 0x2aae3318b069537 0x2b162b786ad0c89 0x2a5e0d781c3152d) (w 0x6740a78081001d 0x1dcc39781511416 0x6ec0e189310f1e 0x1eb625387ad035e)) (q (w 0x2aca498c6af0a3d 0x4fc2784a0b8ce2 0x1a40be4ab38ce2 0x2b963318abe959b) (w 0x1faa570cae10f1d 0x1a143fd4b038d5e 0x24c649884f509f6 0x274c3fc863715cd)))))) (q (q (q (q (q (w 0x2b9e31a862b0fd6 0x1fac4e984531261 0x18ac4af86350ff2 0x1fa457387ef05d2) (w 0x274c524864885d3 0x18dc174860b0fd6 0x18d4547862b0ff2 0xba631587f91606)) (q (w 0xba2498c5730bcd 0x1a9c35142e98c66 0x2a3e19f8aa69493 0x14ca573c3330789) (w 0x74c176453383aa 0x81e0e7820685db 0x1892106c1cf0419 0x152431446258a92))) (q (q (w 0x14de0ea85368c53 0x92a175c1d305d5 0x744126424b83a2 0x9460e88250849b) (w 0x82a127c1d1049d 0x74c177420b839e 0x245e2a2891685df 0x1702313c5490c4d)) (q (w 0x15142c045c18a8e 0x16162a285848b03 0x16f22e2c5470b89 0x151c2df45bd8a8e) (w 0x160e2a285828b7f 0x2992104c1cf0411 0x7545304a658a92 0x298e0ea8a6294c3)))) (q (q (q (w 0x8da29ac1d50a69 0x150430942378392 0x107e1e4841e8c27 0x185211cc1c90471) (w 0x150430846158a82 0xb5e0e582d68c23 0x16b216ac1cb05a9 0x14fc2d545ad8a7e)) (q (w 0x71e0e381f68b57 0xf920fbc3c707cd 0x73429643e5878e 0x14b60e6852e87cf) (w 0x276a297c5131239 0x1abc4fe491d87d6 0x27f62a38a7a93b7 0xb12460c5171181))) (q (q (w 0x143c55c42c5811a 0x24661d2891894f7 0x2a4a520ca4114e9 0x144c4834a758d66) (w 0x23be1d988ee920f 0x17ca549c6631545 0xeac49145f38a82 0x27460ea89d09247)) (q (w 0xc6a534c3b314d1 0x14442594aa38766 0x2c0e33184ea9573 0x2a82583c6b70a41) (w 0x143c56b4aa18cca 0x11ce1e584729617 0x13ba289c5130315 0x1aac4d84b0d8a1e))))) (q (q (q (q (w 0x2ade3578ab69363 0x149a563c4c5158d 0x1b1400045278d66 0x1b1e36380008d8b) (w 0x235ec6bd0001 0x1b0400046bf8d7e 0x1b0636981d68003 0x75a369c6d503ad)) (q (w 0x1b640eb46d58dae 0xf3e37883ce83af 0x174a36bc7170ba5 0x1c8c38445d38e36) (w 0x1bc639186f88db3 0x1b7a367c7230d9d 0x1c9435e46df8e46 0xf3e39283ce8d7b))) (q (q (w 0x1b4a35fc7210d7d 0x1c8437946d38e42 0x1be638c870a8de7 0x1b52000c7190001) (w 0x1c1c36246d58e32 0x1bd638386f48d8b 0x1b8a365c6ed0d95 0x1bb437446e38dda)) (q (w 0x1b1e37686c68dd3 0x3a0e7c1cf001d 0x75400741dd83ba 0x7160e2800e83ab) (w 0x3a0e8c1d1001d 0x76c00741d383a6 0x1bb63da800e83b7 0x3a383c7c5001d)))) (q (q (q (w 0x1f2c00747098f1a 0x1c5e3eb800e8e17 0x3a38cc7d3001d 0x1f6c007471b8ee2) (w 0x1c8e3e7800e8e43 0x7aa007c72d001d 0x2c0f54007800e 0x3600681ea8017)) (q (w 0x14b20f5c3cd07cd 0x14ec0f543e7879a 0xf9e29d83e683d7 0x245a296c5430a6d) (w 0x10ec4fe4537843a 0x1cb635589188e4b 0x241a3b8c51915a1 0x72c2f9478d875e))) (q (q (w 0x1ed628b8a0a8be7 0x2c2a3e2c05913a1 0x145455247cb8d52 0x1f4e3548aaa8f9f) (w 0x1a8a3ebc3df0891 0x160c2f647db8b9a 0x241e2e1826903be 0x245e005800703a5)) (q (w 0x17aa48cc66d0d45 0x16412749d1887e 0x282e0ae837093fb 0xd7a552c3811281) (w 0x1b143734aab8292 0x2b4607884b08dcf 0x257a587c13d0ee1 0x3f45514b118b72))))))) (q (q (q (q (q (q (w 0x2c4e4e786a29547 0x113c22480570849 0x17b413485c2962b 0xcfc1e04b178bce) (w 0x2c6e0a983709633 0x63c07d80f50d8d 0x2c7e1c586c8963b 0x244a590c055049d)) (q (w 0x17aa591c3731576 0x1c4db4b25947e 0x17b2593c00b001a 0x63a594c5731476) (w 0x19bc3514b2b81fa 0x2cbe09f84ee965b 0x15c00183f9089d 0x2cce57e84251663))) (q (q (w 0x12c259ac6690d45 0x19ea59bc4c701de 0x183433484ff071a 0x2cee1cc86889673) (w 0x73a59ec639157d 0x182c2fc4b3f804e 0x1c525a1c5291683 0x1c5612f85ab0dea)) (q (w 0x2b125a2c0810339 0x199c3514b478c1a 0x2d2e19683c49693 0x256a5a6c66b0d45) (w 0x17e22d3c5a90b4e 0x4dc3b845a988ea 0x2d3e2d985e892b7 0x18a25a8c30d0d15)))) (q (q (q (w 0x19a42754b53861a 0x1a145a9868a96ab 0x2d5e219859896a7 0x2c1a593c7ef164d) (w 0x2b7c3454b598376 0x14241ee4b5b89ea 0x2d7e3458b5d8a0e 0x1a2a5b0c47109d5)) (q (w 0x12645444b6384ce 0x2d9630686769513 0x26da3d6c7ad0ea1 0x97c2d54b67829e) (w 0x257a12fc6771302 0xc0c1b845ab8c72 0x1bcc389825e96d3 0x1c4e0e087ac84bf))) (q (q (w 0x101620484050bcd 0x1eb62f5840f0bd1 0x184a5b5c29b1281 0xbee322864b05f6) (w 0x168c2d7858f0fe5 0x2db60d783c08b1f 0x2ca5b7c105136d 0xbfc1754b718536)) (q (w 0xddc5bac37316e7 0x1034209892496ef 0x2dee19c8ab696f3 0x2df637a871d05f5) (w 0x9245bfc15706e5 0x44c08489b69703 0x2e1607d84b49707 0x2d4a5c3c24106e5))))) (q (q (q (q (w 0x30c0714b898b72 0x148a5c5c133026a 0x2ba45944b8d8a0a 0x1b4c37082369653) (w 0x1b862dc86848da7 0xf725c7c5b10b31 0xf7226ac4d909aa 0x22c226cc4e109be)) (q (w 0x1a2a458c4990872 0x1a225c8c5b7072e 0x2e5630f8b938726 0xdbc1b980cd05d5) (w 0x16dc1ce868a972f 0x2e6e0e185229733 0xafa5cec0390265 0xe745934b9f84c2))) (q (q (w 0x2e643b94b278736 0x2c1a5d0c4f509fa 0xaec2f74ba38382 0x2ca61c08b288bdf) (w 0x2aa289c0e50a25 0x6ec2914ba580ca 0x2ea62dd8686974f 0x66a3ebc41b0fad)) (q (w 0x1f5c2754bab8112 0x11d425747d7895e 0x11242038afc975b 0x2ec64588684975f) (w 0x26da5d9c42107b9 0x107a5dac08500fe 0x1852256c985095a 0x2ede2fc85ff05ea)))) (q (q (q (w 0x1f6a568c4c515a1 0x2eee3f98bb98cce 0x130425f804f0959 0x13e3eb84eb09de) (w 0x13aa256c8b51669 0x1fb4291804f084e 0x13e2c387e70fca 0xfe401680230261)) (q (w 0x11d4334804e8047 0x672027c62f0fce 0x1e3c21184b916de 0x2a5c0d78751089a) (w 0x1cba027c04f0382 0x114c25684691736 0x2cd2027c62d009e 0x1fc402787f30b9a))) (q (q (w 0x1fac3fb87e90c5a 0x12bc00d81f6809f 0x11d43eb4b6f8962 0x2e6e02a844c8faf) (w 0x138a5dec4230b42 0x2efe2d78b791512 0x2e3a5b2c65f16c9 0x3640694b8f8842)) (q (w 0x260630689809783 0x1fa25e1c7db0fe1 0xf4c2864bc58cd2 0x1fac3898520978f) (w 0x2cf65e28b3c8e27 0x12ec1f4844112bd 0x1fa45c184eb08e2 0x168c21485990846)))))) (q (q (q (q (q (w 0x1fb43f7867704be 0x18342ea85870fca 0x1fbc29a87fb0ff2 0x11042d5425f8c72) (w 0x2d8425d442987d2 0x106c2118b830852 0x97c2d785990fd2 0x1d4426484cd097a)) (q (w 0x1fe43898b3d09a2 0x14d43f587f7009e 0x2eec3fb8bc50fde 0x97e3fb86390fe2) (w 0x183428f85d70ced 0x114c3eb87e88853 0x274c3f387f70a3e 0x2f143f5804f04be))) (q (q (w 0x10cc480404f8fee 0x175e57287e884bf 0x3940ce81af0f1d 0x2b96211844c8e27) (w 0xf92463c421118d 0x179a00ec553003a 0x17343f943e5886a 0x11844ff4b3d8d46)) (q (w 0x247e232891e93ff 0x2d863f986610fb5 0xf724ccc3d11331 0x2e0e2d78b791512) (w 0x2eee1e883d709c5 0x11445e2c05b0335 0x2f2e07e88c09793 0x2c5a483c435120d)))) (q (q (q (w 0x241c4af43e587ca 0x2c5e1738376920f 0x1fec3f882e916c1 0x18ac5844bcd8c66) (w 0x1fac0278b098c6a 0x6bc47a878e979f 0x11341f68423136e 0x11945e78a97089e)) (q (w 0x18cc3fd85d7179a 0x1fec5b087eb009e 0x175e02786330fe2 0x18d44e986371531) (w 0x18cc3f887f50ade 0x148247ac62b0ff2 0x1014232844f152e 0x18d44e985af05d2))) (q (q (w 0x16e42124a998c56 0x1fbc57e895f1662 0x1134028842496c3 0xf4401d8a97015a) (w 0x70c397846916c2 0x2a6458481c10ea2 0x18d431585d711ea 0x13e3f5804f0c66)) (q (w 0x11422ebc2c90bfd 0x183432248f587ee 0x1fac54d87fa9533 0x18e43f347fb809e) (w 0x166c211824a9537 0x2e845ad8b098b32 0x12b459e8b5b8b5e 0x19a454d87f1149e))))) (q (q (q (q (w 0x1fec3f587e90fee 0x2d6c55f44ad809e 0x2dba59eca4f1537 0x1f943f689850de2) (w 0x11642924b6188ea 0x152c27b84f916c2 0x1fdc3f484ad0fea 0x25725b0c7eb009e)) (q (w 0x2d845ad8b439686 0x1fac027866909ea 0x1fa43fb84ad08ea 0x19a43fd8b3d0ff6) (w 0x1fa43fb87eb009e 0x2d6e1eb8b88967b 0x13d45ad88e31629 0x13c3348b130c5a))) (q (q (w 0x1fdc3f48475167a 0x1fac47487fb095a 0x19a459e87f31786 0x2a6a471c7e90fee) (w 0x13c3f587fb0cd2 0x1fcc2958bb69537 0x18b43f88a4f1536 0x274c26086f50e3a)) (q (w 0x129c23a88e30986 0x13e427b8669095a 0x1fac3f287ed0fd2 0x1fdc3fd8673009e) (w 0x81e10b8206895b 0xba42be84651249 0x13d42d7868b164e 0x2df2471c4fd0ee6)))) (q (q (q (w 0x1fc43fc83fb0ade 0x1fd4319862b05d2 0x19cc3f287ed11c6 0x13e43fd84ad0be2) (w 0x1fac02787e909ee 0x16e4302895e85d3 0xf5c212460587ba 0x18d457e86051662)) (q (w 0x124022809e8c0b 0x15c42c784730066 0x139407880ff0536 0x12cc2f682fb08be) (w 0x1b2c38e8701095e 0xf3c1ef84050812 0xfec58a86f70dea 0x2bd43fa860507a2))) (q (q (w 0x1fe42e6852508a6 0x18ac3f087f10fce 0x19b431b86330c6a 0x1fb43f782e90fe6) (w 0x19cc27a87ab0fca 0x13e425685f10ff6 0x1fac02787e909ee 0x7600e85508067)) (q (w 0xcc31a862b13a5 0x1702019c4ad0fd6 0x11d4258409f87ae 0x18e43f3871305d3) (w 0x1fac019804f0a3a 0xbee3f58033152e 0x1fda256c14f032d 0x2c9a17dc7e905f6))))))))) (q (q (q (q (q (q (q (q (w 0x5ec05880ad0442 0x2afa2c7cabb00c6 0x1fa43fb866905f6 0x18ac57a87f885f7) (w 0x13c019851d0c6e 0x1fd431987f10fd6 0x12e45b342fb85f6 0x6bc2c7878f1756)) (q (w 0x11a40e08751152e 0x1fa427e877305f6 0xcc02784f50ff6 0xcc0e1872f0fd6) (w 0x244c1b840338fd6 0xbee08b8198809f 0xf442038b791629 0xb5437486f68b1f))) (q (q (w 0x1b2e09f87ce8c0b 0x1a12374c61b0d11 0x11d45aa47018bbe 0xce35b80328e27) (w 0x16e42f386570d09 0xce01987ea8e5f 0x1a1a38ec6c50e39 0x1a5433c47ab84d2)) (q (w 0x4340ce46798d36 0x1fb6044819c8f9f 0x1f9a3f7c43700d1 0x66c3c847f3898a) (w 0x238e33188028ff7 0x1dd24e9c24906e5 0x13ec27e88150732 0x2a6e336880c952f)))) (q (q (q (w 0xdca55fc4fd160d 0x123c17c4af58486 0x59410a825d085e 0x53c3d8416582ce) (w 0xbe6115828484bb 0x24ea217c505160d 0xcfc409448f8b96 0x2c9e27e85229627)) (q (w 0x74259ec24506ed 0x8ac14a4b5580b2 0x2d9e2688a7496c3 0x9725b7c4fb1005) (w 0x1444292425d82a2 0x9241bb4b89898a 0x2f0e15783c29743 0xa525e6c6650ff9))) (q (q (w 0xa8c1e14bcf9476 0xa7414f86c097a3 0x2f560458a5e97a7 0x2f5e0a181470d89) (w 0x23225acc4fd16b1 0xbfc1bb48c98842 0x113a5edc37317b3 0x2c3d84bdd8bc6)) (q (w 0x113a5efc809001a 0xa3c2b54be1891e 0x202c31988dd0a5a 0x27342e785cd0fc2) (w 0xf4c4048925101a 0x2f8e20684070826 0x1cc45f2c1ad14e9 0x2f84045879117cf))))) (q (q (q (q (w 0x1a7425e880911ba 0x172c3f0840d07a6 0x2dbc40a8be3101e 0xa3c1034b6f880e) (w 0x2bb43984207804e 0x237449d808b0f22 0x203c10385ec851f 0x203429685c70ad6)) (q (w 0x20043eb8802840f 0x202c31986391022 0x103434e8697097a 0x20241474aed96de) (w 0xf4c34e8691097a 0x17443f08b6f080e 0x81a147c80515da 0x20342e6880b0c66))) (q (q (w 0x2eec58a4207889e 0x202c10385730c72 0x20342e3880f0b9a 0x2bb627e8b0c840f) (w 0x25725b7c00717bd 0x15cc32b8a4f16ae 0x2d5e49285af1706 0x1f5a5ddc6530bcd)) (q (w 0x1354402880109f6 0x2d5c40a8bbb0b62 0x1a7434b84bd1012 0x2b6a3ebc811040e) (w 0x201430686970d22 0x81c2d185af102a 0x12f454c4adb9022 0x179c2b688110d22)))) (q (q (q (w 0x2a663eb881315b6 0x2a6440a85ab177d 0x20243eb881315b6 0xa4a2d5c207051e) (w 0x16ac40147d78abe 0x17b410e82928b57 0x18241708bdf056e 0x257c2d985930b2a)) (q (w 0x1ec424d84930c56 0x1084211809707ba 0xa3c4048449089e 0x17443f082070b56) (w 0x81e2d586331016 0x2dba170c3990d15 0x2e642ca839b14e6 0x20543ba8a890d12))) (q (q (w 0x126440484fb09fa 0x20122d5c8030936 0x22c3c8873117ca 0x1a7425e844f17c2) (w 0x81c40785cb0fc2 0x2a660d68ad6840f 0xa5256dc083052d 0x9141b94b578572)) (q (w 0x1a7434888de97bf 0x1cc440284bd08a6 0x147a46fc20708d2 0x1a7434884bd0b56) (w 0x114410384530a3f 0x123c46e85cb0fc2 0x201440488df101e 0x1cc454c8814891f)))))) (q (q (q (q (q (w 0x172c407846912ba 0x12f4221851f0fc2 0x22c4229869d0d22 0x1cc228fc49b1012) (w 0x1a74348846915de 0x22c3f045ab88a6 0x16ac407846f0b96 0xa3c25e851f08a2)) (q (w 0x20142478791040e 0x293c2d0451f87ae 0x237e2f182948b57 0x11842318be7101d) (w 0x1a7425e880907ba 0x123c3c88207051e 0x118e40188050a3e 0xa52247c5e5052d))) (q (q (w 0x12f4577451f8566 0x2014229869d0d22 0x171c40784690e62 0x2a66231880d040e) (w 0x24ec4b68bc50849 0x173c3f08a990f22 0x20342e3880f08c2 0x123a103c20708c6)) (q (w 0x24422844638abe 0x2a665d68810891f 0x2bbe539820b0531 0xa625f0c2ff0d11) (w 0x18cc54c4be38ad2 0x2a661ef869d097a 0x81c1ef84bd1759 0x257a5f2c8010d3a)))) (q (q (q (w 0x2e3c23085b114c2 0x202440585c9101e 0xf5c31684e297cf 0x81c1478be707e6) (w 0x20445f2880297cf 0x81a5f2c207096e 0x6bc29044b7896e 0x12f427d869d0d22)) (q (w 0x17244078b83102a 0x200c5f286331016 0xfe25f3cbe71012 0x1e4425b893b15ee) (w 0x202c2e8880517ce 0x81c1478be50c66 0x12de2f88566851f 0x202c1f98a991001))) (q (q (w 0x81c147880d0b9a 0xae414b42079006 0x2a660a9819a851f 0x18fa5f2c099089d) (w 0x2f925f3c5330c12 0x2fa612289ed93da 0xa623fdc3ab0ff5 0x1ec4015802d17d2)) (q (w 0x23f43fd815b0192 0x24ec1d58791119a 0x1fee1d587910752 0x1ec249dc0990339) (w 0x1e425f4c15b02b2 0x23343fd83ab1276 0x2dbe4048b6e8ff7 0x25825f5c2e706e1))))) (q (q (q (q (w 0x2586226844f0866 0x2fb61cc815502f1 0x160a5f7c08b052d 0x15742048afd0c5e) (w 0x2fc62b4820a8abb 0x82a5f9c2690d15 0x7f41494bf5843a 0xdcc066836e97ef)) (q (w 0x2fee13385ea97f3 0x2ff609e85170319 0x125e30084970c51 0x1632300c1b90edd) (w 0x2142274bff8466 0x11942244c0187ea 0x30162d1858c9807 0x301e1e183790d0d))) (q (q (w 0x154a604c30305d5 0x8ac2c84c0b8ada 0x32c01281d2981b 0x77c15989c6981f) (w 0x304e199875c9823 0xe8a60ac3330781 0x32c0e94c1785fe 0x306e12b8a189833)) (q (w 0xc7a60ec24316ed 0x73c14c4c1f83da 0x23c5e44c2183a2 0x47408c894e9793) (w 0x30960e0875a9847 0x1cea613c11d0339 0xa8c150887108d2 0x30ae4b983c49853)))) (q (q (q (w 0x1a24343843f0a19 0x1b7e36f86c0985b 0x2862617c2a315cd 0xd7250cc3cd0a76) (w 0x9ac2e24c318466 0x30d615182849867 0x30de00180090241 0x21b261cc1ed0505)) (q (w 0xfb44b54c3b83ea 0x30f6204844e92d7 0x253a61fc46507f1 0x674620c1050216) (w 0x28ce0788a329887 0xf0a622c09513bd 0x2540cd4c478542 0x312e21984249893))) (q (q (w 0x66a626c40907f1 0x14ac2fd4c4f82a2 0x314e2bc85e698a3 0x31562cd84350b41) (w 0x315e1da83b10f21 0x24a261dcc3b1009 0x54c0cc4c598546 0x31762d9859a98b7)) (q (w 0xdca62fc0b51219 0x30ce62a859b1866 0x1c5a57fc66515fd 0x3186443800b000e) (w 0x2c00381d10525 0x318e0058007039e 0x208400580070f65 0x2c003894e98cb))))))) (q (q (q (q (q (q (w 0x42c049819c98cf 0xeb61d6879098d3 0x9c0298bf90e11 0x8ec1b982950526) (w 0xa4c0298b3e98d7 0x11d45864b3f852a 0x31960068c6498db 0xdca570cc5715c1)) (q (w 0x2fe459f4c5782b6 0x318e0068c6298df 0x8ec637cc6f06e5 0x31ce1d586da98e3) (w 0x1c2263ac4950909 0x343ce80070016 0x127c3144c778f3a 0x31ee3458c798d0e))) (q (q (w 0x99c63ec32106dd 0x31fe63b879304c2 0x8ec63f83230525 0x26d41d2879318ee) (w 0xeac63983450682 0x17b421d85c298ff 0x5640cf4c818bd2 0x66463f4c83820a)) (q (w 0x321e182836e990b 0x322610f82190525 0xe5c2db8c791721 0x322e34d8c6c98f3) (w 0x120a646c397172d 0x240c3144483892a 0x323e2dd8c109207 0x8f4648c5b70b35)))) (q (q (q (w 0x3256049819e9927 0x325e11d8a7106e5 0x42c082893d0335 0xea463f8c85021a) (w 0xbf46434c85874e 0x1ff46348be8990f 0xe9c1d28c7f119a 0x240c3134c99990a)) (q (w 0x13ec27e878a8c4f 0x326e10082989207 0x20740ad815912ad 0x31fc3e78c98993b) (w 0x327e63f80991933 0x5640ad8095136d 0xea46428c7f121e 0x322a63fcc99193e))) (q (q (w 0x2adc3fa4c8589fa 0x1fe43a887f10fd6 0x327e55b88269933 0x328640e84fd0eed) (w 0x2a12651c5af0bd1 0x5645424ca5829e 0x21c046800e950b 0xe9c49e4ca78126)) (q (w 0x2c3249ec2710126 0x14144334ca989f6 0x1484481c9030ef6 0x1d2430687449957) (w 0x32be34a8648995b 0x56c0cd805506e5 0x20041d887e69963 0x66c60783709967))))) (q (q (q (q (w 0x32d630b8686981f 0x202a65bc62b05d5 0x32c46074cb98a56 0x4cc24e812a981f) (w 0x170224ec10b006e 0xe4c1b74cb1887e 0x32f6062812a9977 0xa5a65fc15b0335)) (q (w 0x5640cd4cc18432 0x33161d387529987 0x331e466893d0335 0x2394016815b13d9) (w 0x23345f4819d0056 0x332e015819c9993 0xe9c6644ccd91ca 0x24f666388cd127a))) (q (q (w 0x2f9a663c2450b41 0x330c49e4be78c66 0x240c4ec493d932e 0x19e62d2867893b3) (w 0x182412286330a65 0x2fae5f580cf17f2 0x32c63438cb10d11 0x9146404cc38612)) (q (w 0x81414b4cc98526 0x33460fd8ada999f 0x8ec12181d118ee 0x20c03e81ce99a7) (w 0x334e66982950526 0xa5a49ec93d18e5 0x31da66ac0250056 0x143266bc2b70566)))) (q (q (q (w 0x336624f8b5d0872 0x31ae135826918d5 0x317266dc79d14c5 0x87c2f44cdd847a) (w 0x1fc042870899bf 0x1ea4331879899c3 0xa5c02a825099c7 0x8640ef8c8919cb)) (q (w 0xaf463b4ce7843e 0xec0964ce98576 0x33b6334879899d7 0x2d444ae4cef8f4a) (w 0x33643454b518b5e 0x15cc2f44cd98d0e 0x70c35b852299e3 0x2cbe3388b2e99e7))) (q (q (w 0x33d630f83930d0d 0x31cc67bc6b70d45 0x2e8a67dc34f19f3 0x173467d4cfd869e) (w 0x18b43d2879f0cce 0x1e843cd86310c56 0x33fe67a85af19f7 0x17b433e821f0cb9)) (q (w 0x1d32680c57b0bce 0x179c2dc84d919fa 0x15ec3ce84bd1162 0x1caa681c79b09ea) (w 0x33ce2298ce919e6 0xd243a684c519f9 0x33cc2f4867d0cba 0x18bc3cb8d031a02)))))) (q (q (q (q (q (w 0x15ec27a834f0f36 0x199c3188cf899e7 0x1e842e6862b0f4a 0x18b43cf857b1946) (w 0x1e6c31787970a22 0x24945a487a099f3 0x1e6c35b89ff0f4a 0x19742e8861d069e)) (q (w 0x335c10f878f15c2 0x18ac2bd879d19f2 0x1e3e316879f0c62 0x6ec19986b70781) (w 0x1dbc639874d0f36 0x16e41bc839909b2 0x1e3c32786850d12 0x33cc3ce86310f22))) (q (q (w 0x2b864dd85fa8f1f 0x1e3e67f878f18ed 0x92a679cae10f49 0x1664651805d19ae) (w 0xb4467985af0b36 0x298431687910f3e 0x15ec0f0879d0c62 0x185c3d2866b0c16)) (q (w 0x1e82679c78f0f26 0x328c33586b70fb6 0x18ac3cf821f0f4a 0x1e4c679862d0cba) (w 0x1e3c2bd8631075a 0x29b2679c79b069e 0x1e5c3d2874d01e2 0xcb41a38791075a)))) (q (q (q (w 0x1974318862f0c56 0x129267cc61f0f26 0x16bc34344a594f2 0x1dbc23a8b2e94f3) (w 0x1e7427a8b5d0f32 0x12941ee4cfd8f4a 0x1a144dd830b0b72 0x144467e895d0d12)) (q (w 0x1e6c3d2866b0f3a 0x1e443cb87a505a2 0x15e4318862f0c56 0x187c316879f19f2) (w 0x1e3c3c98cf318ee 0x33ce23a85fe894b 0x1e6c67cc34f19ed 0x25743d085cd0cde))) (q (q (w 0x33f62b9879f0cae 0x2d743cc8b590edd 0xd3c3cd83a519fa 0x1e3c3c9879d0af2) (w 0x33ea67ec4a5097a 0x12943ce88b1124a 0x1adc5734cfb99fa 0x33a439581c319ff)) (q (w 0x17b43c883ad0536 0x13643a6879b0c62 0x193c3ce86850b72 0x1e7454489fe875b) (w 0x11fa544c3ad0bc6 0x1d341a7879b0d6e 0x2a242f485b909b2 0xeb422984bd0f3a))))) (q (q (q (q (w 0x33ec67e84a50f1e 0x1e7c35b87da875b 0x1e6c1a783a50c5a 0x187c4ae87a10cde) (w 0x1e3c3c98cfb075a 0x11fe3368798875b 0x2be2252c46d07b9 0x1e9c3cd89a109a2)) (q (w 0x1a2427a874d075a 0x13ec3cc478f8726 0x2a2627a868a9343 0x2be63c986650f51) (w 0x33fa4a5c6b71295 0x131c3a94cfb8382 0x103c2c24cfd9026 0x130c263875c99ff))) (q (q (w 0x1dac26288749a03 0x13443ac4d019a02 0x34066808853108a 0x24da597c4fd165d) (w 0x26ec2fc4d038c7a 0x13144394d05943a 0x1541494d078ed2 0x34260fc8c7680ab)) (q (w 0xa5a46cc69f11b1 0x18cc3d2405580aa 0x88c10e82969a17 0xf4421288b29a1b) (w 0x34462bd8c809a1f 0xb8c0cf829106ed 0x2344e04d13822e 0xdcc1218c189383)))) (q (q (q (w 0xe9c4004d1586e2 0x1b8e37186fe9a2f 0x243439581c30f35 0x24362da868a8dff) (w 0x4ca68cc05100d5 0x4ec1af4d1b81ca 0x347e06f81349a3b 0x348637b80750d8d)) (q (w 0x242a691c62307b9 0x6ec1e1490b8b9e 0xd1c68f4d2586fe 0x42c3d84d2789b2) (w 0x105c09a4d29820a 0x2982209c5830826 0x150c5314a618a86 0x14d62a1853494c7))) (q (q (w 0x31d2392c2690e49 0x1443f740cf819e 0x265e4cb8c728fdf 0x2fc25dac08b1769) (w 0x2246704bf1805e 0x33860868d2898eb 0x245a694c6ab1549 0x11946294917801a)) (q (w 0x2606352898098a7 0x2d12695c51505d1 0x79c6474d2d8216 0x147e11e851e991f) (w 0x2baa3e2c5430f89 0x145c4824aeb8cc6 0x163e206858e920b 0x2862595c5191655)))))))) (q (q (q (q (q (q (q (w 0x79463c4a19839a 0x2ffe3378bfe98f3 0x2772563c511158d 0x12644b049dd8d4a) (w 0x30be1d38c2e92c3 0x10ba697c3a91869 0x78424e442f8376 0x34460ef8d10893b)) (q (w 0x1a8a693c1e91a4d 0x1a9c33b4d318d4a 0x2ce63528b389a67 0x19ea59bc519166d) (w 0x14fc2d34d358d56 0x169e3578b188a7f 0x148a58cc51509e5 0xea41424d378a1e))) (q (q (w 0x2b9e1d38ae69a73 0x292257fc3a515fd 0x1abc2924a498b8e 0x33ee1d38cfa9a77) (w 0x23aa28cc5191639 0x19ac5564b1d8752 0x10a634e8428955b 0x2ca234ec6b11649)) (q (w 0x143c2904b29874a 0x14462888ad09a7b 0x2eb21d7c3af1209 0xecc59549058a2a) (w 0xb9e1738bea95a3 0x2d62595c5cf17fd 0x22c44b04b598a1e 0x2fae0f38c10975b)))) (q (q (q (w 0x30ba5ffc0091839 0x172c6974c118d6a 0x1276002849c983b 0x2e32617c65f1a61) (w 0x1adc5524b8d8d52 0x169e0e085a6954b 0x29224f6c09913d9 0x14543894a498cc2)) (q (w 0x1c4e35a8b1c8a2b 0x2ca2214c6910851 0x16c2124b1d8d6e 0x31964108c649653) (w 0x2b8a697c38d1a69 0x4fc6364ae38b92 0xc4fa4d3f89fa 0xbc2b08bf493eb))) (q (q (w 0x350e13282509a83 0x350a6a2c59500ba 0x170a6a1c29300aa 0xe0c4c04d4787a2) (w 0x322e27d8c8a8707 0x30fe4848c3f12d9 0x35262a285470bd1 0x352e10181f9138d)) (q (w 0xbea6a3cd470b05 0x343c1fc4d4d829e 0x1aea6a8c9ed1a9f 0x106c58c4d5380ba) (w 0x313a6abc44d1aab 0x18dc4514c4f811a 0x356e08681989ab3 0x35762cc805d0495))))) (q (q (q (q (w 0x6726afc09512d5 0x46c6104d61810e 0x35960ce8d63822e 0x1c2258cc4751631) (w 0x1ea26b3c0970122 0x34ac3cc4d69968e 0x35b631d879e9ad7 0x35926b7cd6b0f2d)) (q (w 0x17126b2c28d048e 0x22a22e2c59b18aa 0x30826b8c8950ade 0x343904d73801a) (w 0x35d644580070016 0xc6bbc4230d75 0x215c69588449af3 0x183442a4d7b90e6))) (q (q (w 0x3240ae4d7d90a2 0x360611e82929aff 0x322e38b8c8b12a9 0x16626c1c1f90655) (w 0xdc26c2c5eb0886 0x13fc4c04d878192 0x362e2dd868a9b13 0x36362dd86271751)) (q (w 0x222c443860d111d 0x25543068c60911f 0x1c005800d0e42 0x140ae488f911e) (w 0x2c00681d49b1f 0x245a6c8c543000e 0x340e74d9385b2 0x365e29585fe9b2b)))) (q (q (q (w 0x3666453860d1145 0x114236ac6d50dd5 0x572375c09714b6 0xdc41888243018a) (w 0x16c0ae4a5b86de 0x20026cdcbf906e6 0x2fe465b4cfd99fa 0x25c47a4cb786de)) (q (w 0x36761228c6e91eb 0x16826cfc205149d 0x7fc1954da18846 0x19e633c87a09b47) (w 0xa626d2c9ab149d 0xad46c94da78106 0x804041832b052e 0xb941b74da98222))) (q (q (w 0x36b668085209b57 0x293a6d7c2010e11 0x336c2cd4db18c76 0xe943c9824518d6) (w 0x336e66b89b498d7 0x1c226d9c0830e11 0x940648db580a6 0x1a2431886289b6f)) (q (w 0x7842e083d7087e 0x359a2e0c63703be 0x1e4c12288e517f2 0x31cc0fc85c1074a) (w 0x17122e0c9b5056e 0x17042df824514c6 0x31cc0ef83a50f26 0x16322e0c9b5056e)))))) (q (q (q (q (q (w 0x169434f869b1376 0x33543844db98f42 0x36e66dc87a89b77 0x1e8a6b5c4c71ad5) (w 0x192c50e856f0f1e 0x1e4c35086950c92 0x1e9c63f832d074a 0x18ec3cf87a50612)) (q (w 0x18c43d384c70c6e 0x18f43cb8c7f0e9a 0xe943c9823b18ee 0x1e8a350cc73136a) (w 0x16342d185e91236 0x1e8434f869b0d2a 0xe943c989911376 0x89410f89b50f3e))) (q (q (w 0x18dc31d8323065a 0x1d3431e8797098e 0x8ac35087a718fe 0x1a860f28cc28647) (w 0x321c1a88c891369 0x1e4c36d86310646 0x31da191cc7f074a 0x27c3144351872e)) (q (w 0x13ca04fccb118f6 0xa4a3c7c41b08ea 0x18c436d491b99ae 0x1ea41c983509987) (w 0x18dc0fc87a51b12 0x554195876f0f32 0x2fe41bb83790192 0xb8c66187a70646)))) (q (q (q (w 0xd461d287930db6 0x26d26dec2e306dd 0x36bc4da435186a2 0x1b6c1d2879302ae) (w 0x1ea46c487989b5f 0x1e941bc8cc30f4e 0x36bc3b786db0c6e 0xd441d2879306ee)) (q (w 0xe4c1cb8d089b13 0xe943c98d89136a 0x946da4d098db6 0x362414c89b49b13) (w 0x1b6c1918d090656 0xe943c9837706a2 0x36be4f288e49a13 0x364c0fc8d670531))) (q (q (w 0x1b6c1a8879d072e 0x36d61d287931a12 0xde45318c330cf1 0x36d450e87a906ce) (w 0x1e8c66182e50f4a 0x1b6c68482d91236 0x2b8233cc3a50f26 0x80c6c9879f18d6)) (q (w 0x36d450e867903f2 0xb24661869b0f3a 0x1b6c68482e50f4a 0x19e64da83a50f26) (w 0x246e1d2879306de 0x342604f826918f5 0x36d62e282690b35 0x364c2cd85c1167d))))) (q (q (q (q (w 0xd4436d879d18d6 0x19e41d2879306e6 0xb2457085c1936a 0x1a6c2a58a4f1236) (w 0x1b6c33c8dab0f4a 0x1b6a48dc3a50f26 0x246c6b64ae18c76 0x342459f491b8db6)) (q (w 0x26d45708a4f0b82 0xb641b983510baa 0x1e9448d8a1d06de 0x1b6c33c8cc31b56) (w 0x26d22e0c3a50f26 0x17043d18cdb167e 0x19e41b7837305b2 0x1b6c1d2879306a2))) (q (q (w 0x1e8c04f8db886a3 0x1e4c122823b0456 0x1e7c3188351074a 0x8a22e0c6db0c76) (w 0x170466d8297003e 0xb8c6c983270e12 0x1b6c191879d05b2 0x1e4c1a882430476)) (q (w 0x36dc1954679874a 0x336c0fc82971237 0x8ec36d832318ee 0x2b861d2879306a2) (w 0x1b6c19182911235 0x106c228491b86a2 0x1a7c34d859118d7 0xb4661c3510456)))) (q (q (q (w 0x1b6c19182010656 0x1e4c4da82450f42 0x27fa66dc351074a 0xa2c64085ed0c46) (w 0x3240aa832b14b6 0x1e745708cdb0e12 0x90c11d86db0646 0xdc448d8351048a)) (q (w 0x296e4da83a50f26 0x36a43a6833f13c5 0xa5c06482c70e12 0x32c430588d90656) (w 0x17046dc856f03c2 0xdc448d8a5b0f46 0xc8c34a879d0cf2 0x1e9c121823b0456))) (q (q (w 0x26ec31e87970c62 0x91436d863b0f3e 0xd441d28793136a 0x32446c832a8b83) (w 0xdc448d8cdb0e12 0x26d412186db0646 0x1e7c1d2879306a2 0x25c68646798ada)) (q (w 0x19e41718d930e12 0x18ec3cf89bb0b82 0x90c11d86db0f3a 0xe943c989b5048a) (w 0x26ec66145c186a2 0x18ec012802d0f3e 0x1b6c19182010656 0xd944da82450f42))))))) (q (q (q (q (q (q (w 0xe943c983510b82 0x23666a38c808cf3 0xe4c6dc87a31a96 0x1e740fc828b18ee) (w 0x1e4c122823b0456 0x18c42a58351074a 0x35ac3a6491b8db6 0x246c19580e5020e)) (q (w 0x1b6c19186310f4e 0x1c242e083650f4a 0x1e4c4da82430cf2 0x1e5c6b68351074a) (w 0x1b6c31b86db0c7a 0xd4616c809e8647 0x17b22e0c5c90f3d 0x130c290467995d2))) (q (q (w 0x321c6448d908db7 0x26ee1c983709237 0x1c8a4f1c60d1a5d 0x21fc006800b000e) (w 0x2b8611d8bf894b7 0x2ba6006800703a1 0x2242661c3a506c1 0xca66dc5d10b9e)) (q (w 0x4ec3bd4d2f921e 0x2cae2958b2a9a8f 0x2712618c3a51861 0x19bc1b04d6b80e6) (w 0x279e33589e69adb 0x29526a3c1491a8d 0x34aa6d4c3b103ea 0x20926dbc0f1098a)))) (q (q (q (w 0x1d626dcc66b0cce 0x148a6dfc0fd01da 0x1abc56a4dc18d5e 0x2b561a788730ed2) (w 0x1c6c4ab84fd129d 0x3400389569b87 0x6e40074dc58016 0x2c00680070e36)) (q (w 0x6e40da87269b8f 0x29561d28a549b93 0xc01382510529 0x4fc0a4876e9b97) (w 0x373e09e87769b9b 0x8641048dcb0415 0x1d4c07788008413 0x2c0074dbf9b7e))) (q (q (w 0x37164358dc49ba3 0x2c00680070e15 0x346304dd390f6 0x204c0fa889698c3) (w 0x375e23485ec9bab 0xd7a6ecc0fd0639 0xb2446b4ddb874a 0x32461208c909bbb)) (q (w 0xf026efc1f51465 0x7426f0c333034e 0x269a6f1c1090226 0x21c26f2c94b0c3e) (w 0x233a6f3c86f0b8e 0xeac1914de980e6 0xed61da83229bd7 0x24926f6c3a50d45))))) (q (q (q (q (w 0x1a8a312c62513fe 0x7d44484def869e 0x242e143890b101a 0xb026f8c21f0581) (w 0x37ce05880ad0442 0x13c26fac08716ad 0x171c4274df78ce2 0x2e665cc85bb109a)) (q (w 0x9b613682690161 0xeba6fcc1fb052d 0x35f43234dfb80da 0x2c7e1c38b1e9bfb) (w 0x31a46ffc151126d 0x380e6ff819a9c03 0x303e0a98c0f0331 0x31ba702c6691085))) (q (q (w 0x12411c4e0784d6 0x210a11cc283050e 0xb741b84e0989f6 0x71e00c81c69c17) (w 0x24da706c1531755 0x53c4c54e0f82aa 0x384e04289de9c23 0x210a70ac0870335)) (q (w 0x8f44cf4e178292 0x386e04882949c33 0xa5a61cc22b1871 0x2a0270ec0970402) (w 0x24c49b4e1f82a2 0x388e0a286b89c43 0x1aac712c3a50781 0x9946404e278702)))) (q (q (q (w 0xacc4c14e2999e2 0x19946f64e2b856e 0x10842cf4e2d8d56 0x38c61d28dee9c5f) (w 0x18ac4b989231089 0x2aac42149238f2e 0xe043328e33874a 0x1e5c400885105a2)) (q (w 0x6bc42249239246 0x38de35583c09c6b 0x2062308c71f0c21 0xc540c549239246) (w 0x1e5a18ac3a51bb6 0x18ac4b94e339c66 0x38ee09b899c9c73 0x28d271ec1371269))) (q (q (w 0x6740cd8a41026e 0x389c40c4a35874a 0x1d6470887789c7f 0x1cdc49b81bd036e) (w 0x39060438093011a 0xe043328e3f146a 0x24da51ac9231032 0x38e451a4e3f80b2)) (q (w 0x12b608284ac946b 0xa5251ac6331469 0x34a4721c22b0536 0xb4440c809915fe) (w 0x2bfe400881910a2 0x66c722c1371bb5 0x206440082d11c82 0x2bfc40c83810cca)))))) (q (q (q (q (q (w 0xcd47134aff90a2 0x248c51a8afe9c8f 0xa5466a8e3e9247 0x38043bc4a358192) (w 0x3240de81b70eb2 0x2bfe720819d0336 0x6341b0806d16c1 0x1b414b4b61874a)) (q (w 0x38fe319884a9c03 0x210a546ca8d1bb5 0x3e435c4e4189fe 0x392e60a87589c93) (w 0x36fc726c8c11085 0x32c06681989c9f 0x213c2e48a0c9ca3 0x39562f882b71ca7))) (q (q (w 0x395e1cd839d1305 0xf0272cc69716c1 0x39761d28e5b9c72 0x82272fc5771945) (w 0x21542d78d43123a 0x1eb45ae4e619246 0x3862731c5bb0d16 0x1724426884b0b6e)) (q (w 0x2124731884f0b8e 0x17340fe884a9c33 0x39962d7884d1a86 0xe9414d8e390789) (w 0x2062733c6b71032 0x2d2c1884e699cba 0xacc4c1861b01be 0x395c14d8691074a)))) (q (q (q (w 0x2d2e2f88e531caa 0x2d74342861913fd 0x212473285eb0f5a 0x17b272ac5f11ca6) (w 0x3984208c4170822 0xc445ae8e53139a 0x186c06f86890d0e 0x395472b8e191306)) (q (w 0x17c440c88491696 0x211220bc92310aa 0x2db44224b4b9cce 0x18ac4b489730d62) (w 0x17c43cb8819074a 0x19c44214e1986f2 0x4d406a81229ca7 0x273401f8dcb0266))) (q (q (w 0xf744c18d4319ce 0x186430d85b90b5e 0x215473186890d16 0x19e201fc8491246) (w 0x372c319867997ea 0x21142d786b71a86 0x13d45ae89450f5a 0x21544248e63007e)) (q (w 0x1ad46f6403f9246 0x213c42189450ce2 0x105c5a58e19007e 0x2fc4227403f9032) (w 0x211435b83c2882f 0x1adc5964ce7874a 0x2cb61d2834f108a 0x4ec1bf8e5316c1))))) (q (q (q (q (w 0x2fd25b0c779069e 0xdfc72e4e19804e 0x2d8440c4e558ef2 0xfe5a58797007e) (w 0x1e5c6df8e4d1031 0x1734426403f807e 0x212c2e4884f1946 0x2ca5a5c1fd043a)) (q (w 0x1ba44c14b618076 0x1ad41e246e99cae 0x398635b8d249c9b 0x1852673c29b19cd) (w 0x153c510448d891a 0x1240c6454f8c82 0x3e450c814506c6 0x17ec2a7831f01e6))) (q (q (w 0x2144168866b074a 0x25cc19886890c16 0x215440083a5078a 0xdec1be83790536) (w 0x37b442286b7069e 0x19ac1a788450d6e 0x19ac6f6414590a2 0x5143cb454f90a2)) (q (w 0x385c72c414599ce 0x339e2e6884a9433 0x17b250cca191031 0xf74425857508ca) (w 0x260c42686230b9a 0x212473285b90b5e 0xf142ed86469cb3 0x18b4348885312e6)))) (q (q (q (w 0x396442785c91096 0x248c42a83a51732 0x286a2edc60b1032 0x176c3454a1b92e6) (w 0xde449188550d12 0x19ac71945db9432 0x2064400885105a2 0x2e6635b88449433)) (q (w 0x5142ed88190a9e 0x1e5c4918819069e 0xdfc68e4145807e 0x1e5c1d281450ef2) (w 0xfc42882d10cd6 0x28620a2c8191002 0x18ac50c454f9cd2 0x153e2a786b110a6))) (q (q (w 0xbbc06680c702f1 0xbbc301868885df 0x153c1bc837f0ef2 0x248c42a8819028a) (w 0xb4401f8850828b 0xfe40088190592 0xe9442186711555 0x1241b142ef8f2e)) (q (w 0x63407980f90d72 0x52433883a50316 0x20bc19886c10a9f 0x176e40087b7108e) (w 0x1cdc427846d16c1 0x1b436082ab055a 0x211c417818d0a9e 0xa6c0a483a50f6e)))))))))) (q (q (q (q (q (w 0x211435b85db078a 0xdec3bc8b5d1086 0x2124177837d06fe 0x25143cb8801074a) (w 0x206401f81451c9e 0xfe3cb892310aa 0x51615882b50dd1 0xfe3cb8e35007d)) (q (w 0x20041688e5d10a1 0x3540bc42ef9032 0x2345a589371cae 0x8ac14a82930126) (w 0xe941af835d026e 0x2dac42a88430ce2 0x2064491803f05de 0x66c082893885df))) (q (q (w 0xbbc351435f8332 0xe944218671069e 0x20641d28e4b1032 0x39140bc42ef9002) (w 0xccc1df454f81be 0x19ac168854f0eb2 0xad44288e571306 0xe9414d81450562)) (q (w 0x51657f87371732 0x153e2568c691c05 0x35842edca350335 0x51457f8737010e) (w 0x215401f8b9905de 0x51640c88011246 0xd7c046814f126d 0xfc177cc690a9e)))) (q (q (q (w 0x153e1d28a3e86bf 0x1ba63ac83331732 0x295249cc60b12b9 0x176c0ce4a1983da) (w 0x6740a78e208bb7 0x19ac7184a358332 0x53c0618178947f 0x24c0468937146a)) (q (w 0x20041af86e90bb6 0x20640a28379007e 0x1d640e088448187 0x126c344414585de) (w 0xfc0a280c286bf 0x5161d289e68187 0x39522edc1bb1089 0x2a32374c8190186))) (q (q (w 0x1ba4428866b05a2 0x30c3bc837f1002 0x1de45cc85db1032 0x2e9c42240c38186) (w 0x13d42f58453069e 0x19ac46a45db8ef2 0xe943dc8a210dd3 0x7042a749e78c82)) (q (w 0x153e1778759108a 0x15e431682090cb9 0x16ec6a185211a02 0x27343d6867d0b5e) (w 0xd3c4248b5d09ea 0xccc2a788450382 0x30c40082ef0eb2 0x20644918855007e))))) (q (q (w 0x7041a78dac8413 0x28fa2a7c759108a 0x19043dc8a210b92 0xbbc104884f0a9e) (w 0x30c27a803f1032 0xe946928844807f 0xa6c40c803f0ef2 0xe944f988448413)) (q (w 0x206401f877906fe 0x372c33c42ef92e6 0x176c2d785bb1a86 0x21544f3884f0c5a) (w 0x206406184f51246 0x6ec1a782ef0412 0x2e6401f8779108a 0x7f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,98531513050719486512644168),(17,569517707961641409315949715604),(25,95663820357678),(30,954875282531164297),(31,963872587053916246),(39,8965964399367460831366),(42,96768768655499),(79,626472622208523650349258932396),(103,133055739748507),(162,517946946456313882),(178,9135411188751258165245873797788206449078548275226),(226,80273610948643),(227,10847144907794660253719),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(251,1468229558448218118),(259,119309226336310),(261,1035927981128999046),(262,1035927981531652230),(283,10994736874783114616842),(284,6044430440735662447284741625708582),(293,837765199746654346),(294,1053944579064430763),(295,1053937981860438154),(296,1053944578930204810),(302,6715331001493094449206),(303,1026942225639629000),(310,1067467472507117710),(327,1085463728604979342),(353,131953275027600),(354,1058442130840871051),(362,11289668611578937106450),(363,11289920815357093109778),(368,1139540462862295197),(371,9003105586046356021395),(372,4243174525351855054870),(373,1089971177462849682),(374,1089973376486105234),(380,6309281903255759478798),(381,100615985512595),(394,2474686722508953709968798517551130),(401,10603716638),(422,136351858475160),(423,95),(424,42041866003515193292071974043978719404),(431,1139531666568159420),(449,4612231017210392829981),(470,9335174030106943537182),(471,409860003831472142),(474,10603716655),(487,14499591248083033849922),(498,9298244509318241714379),(499,194621209395299),(514,132506990485703),(520,132504641470601),(521,74961998034774438123348116),(523,936848789326848142),(527,1486246156249423882),(532,2535603294400293739227754827317336),(535,563003286044213277),(561,8892380109248801398926),(569,2028466291749516060052333485178886),(571,134702725243050),(575,86869673861150),(577,121510397894802),(582,13724936103172250427444),(583,111063963394187),(587,136355885244596),(590,6789163014883785252999),(594,8892357580805304320145),(598,716158662683549838),(603,124807925784691),(604,10671562887),(618,1121521666105204940),(620,1121521666105114777),(621,1026940026482163865),(648,436896998114123801),(649,5571353593511147724826),(650,517964540790104138),(652,8295720949409932432608761187778570),(655,1085496714558021774),(659,4169401060405654323217),(662,16242262243),(663,436879402505281550),(665,15705358563),(666,1859799),(667,136355079839911),(671,2535581007851665260734022372622370),(682,4464621033075656671270),(686,1049453075944235176),(691,133056142303399),(704,1080992019110232232),(705,1117020816129196200),(706,1117024664621220008),(711,139104395927753),(723,544988885387018265),(724,4501528034770401583191),(725,1090000317876617386),(726,13429788193594314162220),(734,1135039063399416012),(735,1135039063399415980),(736,1035914783298019358),(737,1135037413930401964),(738,9298240006267967209642),(745,15053047628335269330990),(747,806211411226935378),(759,8892393620597372199057),(761,37178785752499914044407826),(768,5829873742162616893457),(770,16617053857906804222975521130776256530),(776,15053083660431359901748),(777,13724936101522781667380),(778,13724936103172250435636),(786,614092315121309640780723028180),(787,9150688575525389566132),(788,1117027414004367540),(801,36876702128283715625492562),(841,8744333220418295857212),(844,118205889552480),(846,72846488431799445792161824),(848,9335133493863080468661),(860,14351864145614343323654),(861,1035945575596540038),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,131949650640955),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,4243165518152532975645),(871,3186967),(873,2150183021712667094620374800023562),(874,11695686131284848214050),(875,14462751817976563679278),(876,3187043),(877,38690090776634818378260512),(879,11031603344631304355874),(880,1139544862318362829),(881,2711851),(883,11326598117525976858630),(884,38689869487768475837907003),(885,111062486999175),(886,80273610948675),(887,2028448957264014187361744988487686),(888,3187015),(889,14647165200672710262850),(890,14942313105852063088706),(891,15052993570294320398402),(892,3285347),(894,569517102945257209550647640198),(895,10604380193),(896,9335151512112900833489),(899,80273610948709),(900,711649014735487006),(901,1035908187906162790),(905,62126165450784),(906,2271899778577775247328590166507581),(907,1089951383434608754),(908,1080944184179867760),(909,702641815480746012),(910,13761568335255637671942),(912,1116972981198831736),(913,1053922586415644778),(914,130307833077937),(918,68723436617776),(919,76473745654662473696542925),(935,684627416971264024),(952,391843406298734618),(966,436899195593678862),(967,61357486868962056048664602),(981,1139544858761240749),(982,132506990485680),(984,819735405792378934),(985,837749804301860922),(986,414381198463688735),(990,131953073455153),(992,9335110968169368879275),(994,1090000867430719627),(995,125903880405126),(997,563003285842886688),(999,100615985504398),(1001,4612181467718820020255),(1003,1049465718582927530),(1005,4722915980854969483326),(1007,1135006073687965820),(1014,10671538321),(1015,111611974123661),(1017,7895990143215137570841),(1021,12214329398),(1095,76171477310752275358351477),(1111,4722911482203815600184),(1112,125359158403281),(1113,13557637262),(1114,131956831797359),(1115,33247747651866065744683025),(1116,4722645736836022140945),(1117,4058747620858488348719),(1118,1117019161626460249),(1119,28413114347620815381717014),(1120,409860003831472150),(1121,9150422816960100966422),(1122,6420237140058287759494),(1123,129206374768782),(1124,129206375014545),(1125,837722313356206107),(1126,12215238719),(1127,423355959239426062),(1128,8855473062466563088465),(1129,8855148803293056737310),(1130,4722915984153504366654),(1131,66524144877606),(1132,5111781311226231937892171847663784),(1133,1026940026280878283),(1134,1026940026280788110),(1135,8892398111550401233038),(1136,125358554357905),(1137,100063947743286),(1138,1058448728514674830),(1139,33249260347934903160397866),(1140,7711315536895518900256),(1141,4722875423716157022240),(1142,1080949679992873053),(1143,3579078225698459410463),(1144,1080949679992578107),(1145,13959807047),(1146,127007150432391),(1147,8670739917045080899614),(1148,131951059410991),(1149,15704998011),(1150,12483739711),(1151,131956831281259),(1152,1026942225639637192),(1153,138548934877277),(1154,517963990832963654),(1155,5111781311226121239412233716981960),(1156,114362766712991),(1157,4746653354682745509547569660157966),(1158,1139539913106628796),(1159,12483674175),(1160,896295497529737232),(1161,1094477525801844870),(1162,968374535870169230),(1163,1026919683100868776),(1164,4722861937658837033022),(1165,8375664084311025746090),(1166,1085494518286459016),(1167,132505581207753),(1168,4722929466911886868512),(1170,1139543212648366288),(1171,1139543212648317130),(1172,576493740873744415),(1173,1139513522008596634),(1174,118208171548814),(1175,118208171557017),(1176,1121528814205984976),(1177,716157013415608374),(1178,11745353882),(1179,963850593868234838),(1180,1139543212648267893),(1181,11745353878),(1182,12550848575),(1183,6752269523437428572296),(1184,576493741612072992),(1185,10604257310),(1186,14362591327),(1187,138550948356154),(1188,12483305530),(1189,2064513),(1190,1056858),(1191,80273610948698),(1192,707150362641645626),(1193,1080963428250878096),(1194,1134987379708313724),(1195,80273610948704),(1196,6862904954082770862138),(1197,698105774689484831),(1198,1139544862318485724),(1199,74962293209726508034818248),(1200,1026942225639669902),(1201,7895922616162386493526),(1202,806178421851078678),(1203,4612235524110098907218),(1204,8053997654),(1205,132504641192071),(1206,111063963394207),(1207,16980418780),(1208,7896026205551691227270),(1209,1117010367546572857),(1210,1117010367546597430),(1211,136351656443961),(1212,10671571083),(1213,12550660235),(1214,96768768688287),(1215,64684431147823790921138262),(1216,563016481593065532),(1217,963869287847886934),(1218,14315123807345938333762),(1219,16980418748),(1220,96217939001483),(1221,87421510426771),(1222,102815008759955),(1223,842260551895662682),(1224,1058448728581857446),(1225,788217356300238987),(1226,842269348257251467),(1227,12214984767),(1228,1058472370632261837),(1229,1062978718233223343),(1230,96217939001494),(1231,1094504467595583658),(1232,711637467111596062),(1233,118211460276366),(1234,36876480672772091640733722),(1235,2031745),(1236,1080992564033478686),(1237,1040432130981970062),(1238,1089997560506671187),(1239,138548934582331),(1240,563013182722654270),(1241,1089973374874959933),(1242,11678236735),(1243,783706608773414958),(1244,121508115734677),(1245,1139513522210095258),(1246,1053905541636317280),(1247,85768349671451),(1248,842269899086880907),(1249,102816149790859),(1250,4058499894839288782862),(1251,74962293209726508034556072),(1252,131957099716711),(1253,846779546565255338),(1254,132505715417264),(1255,131957100232815),(1256,1085489020191482032),(1257,1058449279075696779),(1258,128650310320175),(1259,128654538301536),(1260,16912711773),(1261,544999333096251417),(1262,563016481593032760),(1263,127007552815239),(1264,562984042040131613),(1265,4612235524110098858013),(1266,129207784038539),(1268,4722911482202070376473),(1269,76171219020309195453202601),(1270,1053951176201199754),(1271,128656149168266),(1272,136351858475181),(1274,102265051635847),(1275,833263249520951440),(1276,8053850166),(1277,950326599370039394),(1278,1053937981860438171),(1279,132506453704913),(1280,1117021357562339383),(1281,136354944974934),(1282,102815008735379),(1283,65289669010057027776749704),(1284,129207784136843),(1285,56826413405898744144216202),(1286,7651246166),(1287,102816753819802),(1288,1103452285570842680),(1289,752161617823416390),(1290,1085495067169652879),(1291,16616688732438838669006218255830958086),(1292,752164363649351735),(1293,614088687310567357556127072342),(1294,9298275992726473170974),(1295,6899798441129872670736),(1296,8053899350),(1297,16710942806),(1298,5276264235128024588330),(1299,7489927593561005318242),(1300,7651115062),(1301,4058562945234340290574),(1302,33249260347934903160397838),(1303,114359343890567),(1304,4612235524110098776114),(1305,4464503913093844484121),(1307,8633913992245169733770),(1308,614082943732089349876553842720),(1309,797207506949996576),(1310,851250702478409760),(1311,70376462598203),(1312,8486322025257252348046),(1313,136349642858551),(1314,36876480744837932821069866),(1315,9150422825756194070571),(1316,563012083009699902),(1317,4722911452513108885536),(1318,1139543212648317098),(1319,16242229475),(1320,33249260347934903093248014),(1321,10671538311),(1322,517946396499173414),(1323,4501523521823851372599),(1324,96216797241383),(1325,1053941280395296874),(1326,4722645738485893562397),(1327,1058448728581857422),(1328,2040035),(1329,1859767),(1330,1117027414004408500),(1331,252231819058208793),(1332,544965794837291033),(1333,68916704763853643288092819),(1334,4243030392569445408790),(1335,139104060407989),(1336,103915594293390),(1337,96218677321870),(1338,4169401061505165950993),(1339,8633913992245169840270),(1340,1139544862318485692),(1341,563003285842771994),(1342,1085497268072218825),(1343,851250702478344224),(1344,87421510361227),(1345,87421577486478),(1346,118210050646163),(1347,1094477526070542490),(1348,139104060145757),(1349,8486466091509342396455),(1351,544969643799085081),(1352,1103503417425625244),(1353,563010433071145022),(1354,67623992098848),(1355,57128644878783260614418486),(1356,102815008792718),(1357,1053942376617959478),(1358,131949650641003),(1359,3210012709596625584153),(1360,562982392370028570),(1361,391843957598208031),(1362,563003283695075360),(1363,544969643799281696),(1364,549501284328915006),(1366,284759458443721495151372623899),(1367,1103510010401333336),(1368,1121528813870252208),(1369,3468402267055859392541),(1370,3468253615829677219862),(1371,4464621029226963206169),(1372,436897548205604886),(1373,13959913611),(1374,576527279736946713),(1375,3579091738698310746141),(1376,139103993348301),(1377,114362498146449),(1378,544999334170386520),(1379,436896997308817433),(1380,716157013214765195),(1381,28413114347605971907616790),(1382,4462635249165255837419295248351370),(1383,38689205319406831901343773),(1384,391843406298734606),(1385,8966176068551893532811),(1386,8928908745346887942176),(1387,38690238350587407987572768),(1388,8154037394664548139040),(1389,792729752825897095),(1390,38690238350587407785787421),(1391,57128644842754463595454510),(1392,846779546028318867),(1393,544997684231815238),(1394,129206576070795),(1395,576490992094674969),(1396,8412526040113959207050),(1397,4612095880082298912797),(1398,4501442453182267760666),(1399,8486322025257252274310),(1400,4722929493302515032126),(1401,1117010367009726510),(1402,846779546028163211),(1403,109412078436487),(1404,1135009371282956318),(1405,13960298631),(1406,1035945575999684808),(1408,909814546239176839),(1409,4612109407376003186762),(1410,36875705900513246224801823),(1411,436900847076180000),(1412,8707921672960638042284),(1413,4722929486155488100384),(1414,4501442453732627988506),(1415,3357699264821437128733),(1416,626472622171585122908373622984),(1417,1116992766971658265),(1418,128656820764870),(1419,1094477525197996179),(1420,4501523517975896342554),(1421,846779546229530781),(1422,5050916748228279694519476251222048),(1423,15089999657227509891106),(1424,1053937981860438159),(1425,73449918233902931833602182),(1426,72846488431803294082859040),(1427,38689205319406831364472861),(1428,128656552321179),(1429,4243237584543737667631),(1430,963830800578166843),(1431,3579091738697908314141),(1432,8486466158589485056139),(1433,8634112172072069857480),(1434,4722884457306241327166),(1435,544983389170819097),(1436,563016481593057309),(1437,1139544860908806301),(1438,1058448728716075162),(1439,792729753094414482),(1440,1103448986633388114),(1441,626470506330026353220102545490),(1442,87421241925767),(1443,4612231017211802476632),(1444,4722884457307113766974),(1446,4722884457306241089595),(1447,1085496718383251629),(1448,1139543212648267957),(1449,9335169527061367455956),(1450,94018647244934),(1451,1085463728873414798),(1452,53332421574685),(1453,9335169527061703000269),(1454,1139536064882999453),(1455,9335115476166841434269),(1457,1139540462862213293),(1458,4722929499351238410332),(1459,36574175444404033942659089),(1460,1103485275349622938),(1462,4722803366122387603487),(1463,819754099772031030),(1464,936828446616649777),(1465,1089975025887764626),(1466,73146911988722182323912850),(1467,8929066404872709161106),(1468,1139543212648243401),(1469,4464621029226963197977),(1470,174245177351909003295848051172846326054978),(1471,846779545692643467),(1472,1058449279075721355),(1473,9335137998015148269772),(1474,3468379744109651550215),(1475,1058449279075852442),(1476,4722803379867624931353),(1477,65289816507438526236926088),(1478,4612122919273658318877),(1479,132506923581645),(1480,1139539913106481325),(1481,1139544860908806325),(1482,1139547609687875765),(1483,8929070911221921120426),(1484,14362353750),(1485,114362766680203),(1486,7969822195092963901585),(1487,797232803033186448),(1488,1058448728715903115),(1489,436900847076179993),(1490,6494033123002691993736),(1492,1139544862318100653),(1493,10671571089),(1494,125359158403214),(1495,1035947225669828810),(1496,9335151509363786195153),(1497,1058471270986375368),(1498,80274080784430),(1499,921064870430277027198275321938),(1500,4722884455657577889854),(1501,1121528814205870288),(1502,129207784571019),(1503,9335169526511544508630),(1504,64383048328715367900954771),(1505,4722875423716425334801),(1506,111611101692043),(1507,121509726724252),(1508,13288857739),(1509,3357699267022003896351),(1510,837769594638655542),(1511,52896777140706607632973856),(1512,4722875423716425457696),(1513,14315123789751940145186),(1514,1058448728581857425),(1515,122407096840658888262115334),(1516,851283146058317978),(1517,102816485294234),(1518,1085497815613186190),(1519,1058449279075868826),(1520,1139544860908757171),(1521,1040440927074992270),(1522,114362498277535),(1523,614092012926716688527107997874),(1524,6899902026121131114550),(1525,9150670557827942441133),(1526,9335043396029929128083),(1527,96768768655505),(1528,109413622153383),(1529,1139531664621707437),(1530,1049465169229701254),(1531,1040428282691272873),(1532,103366643761299),(1533,1085497266528559277),(1534,3357586662186302021646),(1535,8929066404873044705419),(1536,118211459817607),(1537,132504708784326),(1538,8744306190573187645482),(1539,76473561164653150526111776),(1540,1103514961828012178),(1541,1049399193229869094),(1542,6309335972843526832202),(1543,103366643671197),(1544,508936997617008665),(1545,83569326628919),(1546,4722645739035582267417),(1547,1135011021960085660),(1548,98416425255046),(1549,16616688737389691836617105506075492358),(1550,62125561430030),(1551,752135226322731030),(1552,788210208669253766),(1553,968361341193633882),(1554,83569394008097),(1555,118208171458695),(1556,114905407954991),(1557,614082943732089349876553744416),(1558,1139544860371943580),(1559,4612231017211601076286),(1560,4501487472134567903279),(1561,76171182131347188388020378),(1562,4169459590705384341518),(1563,963870386017198219),(1564,6309538634823738196015),(1565,1035927976296177703),(1566,128107064926350),(1567,72846267097936696846835846),(1568,716156463526002778),(1569,716156462922023002),(1570,127007552954503),(1571,4722645739035045396497),(1572,10671571079),(1573,128657693171850),(1574,1049465171377447046),(1575,96217939026059),(1576,4501528034771005661234),(1577,136905372827849),(1578,129207784546474),(1579,846779545692659851),(1580,4722875422616041291807),(1581,102815008792726),(1582,1085496717980573866),(1583,7674638245172531699743),(1584,8929251051358054056050),(1585,8412526042313250930856),(1586,837768498281513018),(1587,8412526040113757700186),(1588,96217938993287),(1589,13288718411),(1590,36876480686282890522845210),(1591,846779546095444138),(1592,846779546095444141),(1593,12215107647),(1594,80274080784414),(1595,810742502202261534),(1596,9335169527061300076717),(1597,9335169527061367193780),(1598,846779546699489450),(1599,12416393279),(1600,9298244509318241452204),(1601,842260551761551502),(1602,34760196392146287500435482),(1603,102816753819818),(1604,101716571013289),(1605,41875590571869138056984573562346528794),(1606,76473487157030168680571050),(1607,9335169526511208620205),(1608,1139539913509134509),(1609,1139539913509036205),(1610,788217356300238983),(1611,842269349196808334),(1612,74962256289185971424395310),(1613,824254950485901447),(1614,716157561896435770),(1615,594267438372170602137740836889),(1616,837755298839748666),(1617,1139543212648366256),(1618,118208171581587),(1619,788217355763310608),(1620,4612235510914348630042),(1621,76168082596386720312918048),(1622,9298248963432396005392),(1623,544999332492337208),(1624,9335151511563211866284),(1625,963870387493060671),(1626,1139547611231781052),(1627,9187325328253854843050),(1628,8486321992267675230262),(1629,1139513522210095274),(1630,6789099961190064480392),(1631,102815008669835),(1632,833262699832221838),(1633,549472143847800858),(1634,100065759191064),(1635,1058470170803527855),(1636,623994626140594960057253593254),(1637,91819892392071),(1638,8670811983991746445447),(1639,1040428282691043463),(1640,792729753027223687),(1641,463043982848657011876903919646),(1642,96768768532615),(1643,8892141388779454971934),(1644,9335115476167445512380),(1645,128658296397871),(1646,1085496717980590253),(1647,1085497268139139241),(1648,716156463526002742),(1649,138549069307934),(1650,70729023428980979902275750),(1651,1035945569489346646),(1652,8892141388778314014750),(1653,7969898747490334834833),(1654,86869673926686),(1655,133051511169054),(1656,1121528814205984944),(1657,4501523521824455581746),(1658,1139547610761617589),(1659,549499634189058110),(1660,67077592064062),(1661,53330005327897),(1662,9150548930945954291766),(1663,1117024664621293736),(1664,136353804386393),(1665,824239005419749462),(1666,41875712504040262615027199850635214878),(1667,1089954680358510679),(1668,626472622208523650349258932401),(1669,127004197142558),(1670,128104850071694),(1671,128656350494858),(1672,9298280541963685331113),(1673,56524034363536646295732371),(1674,6936818041062713122950),(1675,117659958689855),(1676,918845935957803149),(1677,972878684850552855),(1679,7969822201690302128264),(1680,136126905203972540194209550650157849239558),(1681,9335156008563756302517),(1683,9187397382547679944840),(1684,68723436552224),(1685,517963990832963606),(1686,87421443252359),(1687,102266259095598),(1688,4612235524109763330110),(1689,4612235521361185701980),(1690,563017031415988284),(1691,4722803382617142591520),(1692,495422350444281870),(1693,4464548966684519170080),(1694,4722803382617142657056),(1695,36876480686282340498366493),(1696,128106460790951),(1697,8744810635517526139046),(1698,130305752514731),(1699,85765866643483),(1700,16175112368),(1701,614091105974070521880817033383),(1702,100615985537171),(1703,70730646913609444308893830),(1704,579425459516180490733518667910),(1705,8486466138244425801862),(1706,7489927583114235363354),(1707,62869382044766838754787354),(1708,131953677189232),(1709,100615985512601),(1710,71335294344893546842390699),(1711,132504641331335),(1712,96217938968721),(1713,6752296548333794738314),(1714,8670793970693822570655),(1715,788216806007496734),(1716,623969536834336478325738504222),(1717,4058499894839288782865),(1718,3947882487940049616922),(1719,7895918095516637052950),(1720,9150675058121249792105),(1721,564555066033151200969620537478),(1722,1116991675178483832),(1723,8671005660215059243142),(1724,1058472370631721099),(1725,1089988764011003926),(1726,9298249001915302977622),(1727,711654513434615946),(1728,1058442681200779430),(1729,6789226075725204103318),(1730,8892393622247847624847),(1731,846779546229465235),(1732,5829869268257387700254),(1733,1139543211641372845),(1734,76473708765689468830515373),(1735,711654513434509447),(1736,124806650757288),(1737,8412557571359201657000),(1738,68915413320611904489603206),(1739,4501523526773063172146),(1740,9298249016208954138736),(1741,7490224873471770607772),(1742,1058449279075877039),(1743,1089995916138832007),(1744,129207784259723),(1745,6789226075724801294471),(1746,8929246549407895470222),(1747,788223404419457159),(1748,4243215040154167599151),(1749,1094478076094898346),(1750,614082942625284711503442444320),(1751,8670987630975357599883),(1752,16242204855),(1753,52896334436872588398510110),(1754,9298240006267967250602),(1755,4243188036150669795353),(1756,128655343706227),(1757,53199193135121246081597470),(1758,846779546565165203),(1759,963870386016215063),(1760,4464548966684787605536),(1761,702641815480746077),(1762,98967590600800),(1763,564555065922452715531917860897),(1764,684626314707345437),(1766,711654509138894875),(1767,6862891406993494630427),(1768,564555065922452710034360025104),(1769,1035926881885814886),(1770,9150620988537844391975),(1771,132506721845393),(1772,3210012722792375828511),(1773,549472143847866394),(1774,98414411309094),(1775,36573806464468972835561497),(1776,4722645739035582259225),(1777,968367938397724810),(1778,16443154561),(1779,131957099716704),(1780,3468199572634148716561),(1781,1294399),(1782,576527829895462971),(1783,70376932360254),(1784,1080965627274182828),(1785,72543223806133316550246540),(1786,1085463728873529489),(1787,3468402267055859392538),(1788,792729753027199111),(1789,644064778452729887),(1790,623994927707701334441653354552),(1791,64683398121148463931506774),(1792,96768768655375),(1794,117655999504470),(1795,8744598960837414461610),(1796,963839046244343894),(1797,846779546430816403),(1798,102815008792721),(1799,64684431138816591129526358),(1800,87421711753363),(1801,127007552839815),(1802,96217939001489),(1803,963817603216957467),(1804,1049465169229701263),(1805,96768768688267),(1806,100617126535303),(1807,87421711687819),(1809,963137300016918435382201303046),(1810,576493741612138528),(1811,68723436617760),(1812,623997044324487282614945054891),(1813,8892294512816187367510),(1814,68726859481147),(1815,129758144340138),(1816,70376932360251),(1818,117653515804703),(1819,562984042308763680),(1820,1094492369409720377),(1821,96217938968603),(1822,11745353755),(1823,133605024907350),(1824,963839045975851037),(1825,96216797290539),(1827,563016477834666016),(1828,963137299869344482792256454666),(1830,508940846511816736),(1832,12013789331),(1833,117655999266875),(1837,601703543339235547127562600480),(1839,9335137998015349260457),(1840,436883252675215389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2142061c6ad115d 0x212a104c66b0c56 0x174435142ef8c5a 0x2c722edc3a50a9f) (w 0x1744427884b1c12 0x385c18a46798b96 0x199440083a50782 0x1e5c71a83810d56)) (q (w 0xc564a2881910aa 0x2eac696814f1bfd 0x70c3bc87590e6e 0x38da3dcc1bb0382) (w 0x20641d288550702 0x108c2568936915f 0x11a47098089089a 0x70c3bc87590e6e))) (q (q (w 0x212c45781bb0382 0x173c2e8884f109a 0x22be42287e70b96 0xa242ab823307cd) (w 0x1b3c08080130036 0xb2c1678bd30db2 0x7d418c831d14aa 0x38b442a4101874a)) (q (w 0xc544b988af069e 0x19e2165c819007e 0xb2c71687e70f72 0xfc40c834f108a) (w 0xf72165c31510aa 0xb3e2f589cd087e 0x38fa18aca5510a1 0x7bc18c46798ba2)))) (q (q (q (w 0x22be13d8a548f73 0x1ee2491c3a506b9 0x50471147b9866e 0x3ce0798e488283) (w 0x211435b834f0bb5 0xfc3f388191ca6 0x206431983148bb7 0x52c42143159002)) (q (w 0x9cc1ae8361142e 0x211c41783bf053a 0x1adc40c83a50f6e 0x20040f781f3108a) (w 0xefa0f7c03f0fce 0x7bc18a494584e6 0x6bc3cb41ef9096 0x176c72981ee862b))) (q (q (w 0x27fa0f7c81912e6 0x12342ff49e78c3a 0x1b6438f81eb0bf6 0xcc419786c10d92) (w 0x12344a28318891b 0xb44618835d045a 0x1edc423862b10a2 0x1f9c4008819074a)) (q (w 0x1adc1658673007e 0x7bc1048641108a 0x184a0f7c8190bb6 0x13444ed8ba30922) (w 0x1b2403a871f0202 0xa0c009829f142e 0xc7452a83550512 0xe942e881f511ae))))) (q (q (q (q (w 0x38fc080c37b06fa 0x21140f7885312e6 0x1f9c1658673069e 0x1edc40c8801007e) (w 0x1892104c82f108e 0x1a1c2838b5d0aea 0x213c42685af0d16 0x1a8c42485cb0b9e)) (q (w 0x20bc080884b0412 0x20041d287b7108e 0xb2c339803f0fce 0xde442286b7069e) (w 0x20640f7837f0ef2 0x235a080c97310a6 0x394c080420983ea 0x33ec3ac41019032))) (q (q (w 0x1244586428989b2 0x2f42fe86151086 0x8c41ab80130d8a 0x1b2414182870e3e) (w 0xc7c19883b903ae 0x18ac42882d114aa 0x211c41785d103ea 0x211433983a50f6e)) (q (w 0xbbc320837b06fa 0x20640f781011ca6 0xb2c01f87e71002 0x7ac30785fa807f) (w 0x1b12080c70d03ae 0x1a220f7c07700ea 0x16bc2f542838c32 0xbbe6df87968597)))) (q (q (q (w 0xfa167c499059d 0x1adc5b643558c6e 0x123627d898086bb 0x21141c088511086) (w 0x214c42a83551032 0x12361c0848c8aeb 0x134a2edc3811301 0x167a269c3cf0e0a)) (q (w 0x1292309c26104d2 0x194058446b88d6 0xfc3188574894b 0x2d4427a87b48aeb) (w 0x185640c82b71306 0xb2c6a58443052d 0x166420d88430c2a 0x323c2e6884d0b5e))) (q (q (w 0x212431d8a631096 0x1a1a30ac797007e 0x2ee2312c309060a 0x2d345144705874a) (w 0xc4c40c83a50c2a 0xfc42286b7069e 0x1eb466c4615909e 0x359401f470d8bd6)) (q (w 0x271c04c8d0c8e3f 0x16bc526871f1946 0xfc531863b1092 0x1c7c3ed884c8e3f) (w 0x18ec514884b0cd6 0xc4c40c83a50c2a 0x211435b834f007e 0xfc318884f0aea)))))) (q (q (q (q (q (w 0xe9472986a28c2b 0x211435b834f1032 0x28a4374884a8e3f 0xc4c40c83a50c76) (w 0x211435b834f007e 0x1f6e08389368dd3 0x18563f386e90c29 0x301a374c66f1bd9)) (q (w 0x1adc40c83a50c36 0x293c6ae8a4c928b 0x7944e3829b128a 0x9c4422884903c2) (w 0x251630a85750b5e 0x17412582631b19 0xd545278a4d0b32 0x16bc30a8271128a))) (q (q (w 0x11b453e43558aea 0xd5431d803e8aeb 0x213c2e5871e86ab 0x20621aac61506aa) (w 0xd5442685cf165a 0xd5601f86310c2a 0x6746968053126d 0x4341898d4d1266)) (q (w 0x1c7e2ba8b5e8c2b 0x1de43ac86150e6d 0x6ec0e081c30f2e 0x211401f8355035e) (w 0x18561d288d486ab 0x257a499cb390ef1 0x289c5d74945987a 0x27ce0de875893b7)))) (q (q (q (w 0x184a513c3411a3d 0x6dc3bc4a3580ae 0x23fc4e48890951b 0x272619a83c091ff) (w 0x2aae330866310bd 0x218a57fc3350ee9 0x1b9c16b4b1d8cbe 0x2cb611d8c808dcf)) (q (w 0x2dfa59cc2a11495 0x15dc6eb4b4b8486 0x2d7e5878864969b 0x227a5b0c5cf1691) (w 0x25c14b4b6b9772 0xf1c1e584b496db 0x9e414b803296ff 0x9e614d806d03da))) (q (q (w 0x2fe0e580bf0dcd 0xf12373c097199d 0x2e9e1988ba38556 0x17063d186330b81) (w 0x29ca1c7c6d5071d 0x198c33d46d58122 0x198c58e4baf89f6 0x198432f889c963b)) (q (w 0x30c601c8130980f 0x369a61ec7711029 0x99c6784ccf848a 0xb641d14cf184d6) (w 0x22ac33488669a3b 0x357604b82989a4b 0x34926b2c5c710c1 0x130c4324b1d963a))))) (q (q (q (q (w 0x15ec15e85ec9a4b 0xac414a4da788d2 0x1d4a6ffc23b1b97 0x1d32589ca431626) (w 0x380e2538dbf01e2 0x2ba2704c3a90ea1 0x16d47174ae98016 0x28ae1158a2a9c2f)) (q (w 0x572710c4ab09dd 0x2272711c00d0016 0x1662716c6690cda 0x1dc44024bb39766) (w 0x38b45c087169c5f 0x16e43454e338cd2 0x371271acb5d07ba 0x28b271bc3970726))) (q (q (w 0x1dc6904a2d8ba2 0x2ff423d8489084e 0x148420084ef09e2 0x19a409e84fd0a46) (w 0x122619a8aa288f7 0x1e22690c6fb03ed 0xe240eb4b5f96be 0x23ac1e1833d0676)) (q (w 0x13f469e433b8546 0xcd447543898f06 0x1484710818a9c7f 0x62c27384b09c43) (w 0x19b44374e458a42 0x11a415e82ca9c93 0x393e22a86ee9c97 0x1cc2630c88718c1)))) (q (q (q (w 0xa84729c747066a 0x228a72ac3c30782 0xea43f54e578cce 0x26de1d489b69cb3) (w 0x38a72ec4fb1a6d 0x2182071c0c50946 0x1ce2731c8a709f6 0x1ea2732c74909f6)) (q (w 0x14c0ae49a19342 0x1c4635c87109ccf 0x39a648b8ae906ed 0x1e9a735c65f10a1) (w 0x2602736c7911392 0x19c47104e6f871a 0x5144394e718292 0x146628c86f69ce7))) (q (q (w 0x1ea273acd0b0f3d 0xe746c54e779a52 0x39e633288669b17 0x34a41b08275075d) (w 0x9d633881490702 0xd862a0853d0c89 0x14f642180fd1005 0x1c52322c22b1a71)) (q (w 0x10b633b867b085a 0x393a38ac3ab0d45 0x130471085230286 0xaec2524e4f897e) (w 0x1adc1d583c4894b 0x109c2784e7b835e 0x218a213c4f90a46 0x38b6716885f0cce))))))) (q (q (q (q (q (q (w 0x1edc421847b0ef1 0x11ee428882f108e 0x5ea3dbc1571c1d 0x130c3e5417b80ca) (w 0x39f658e86a29c1f 0x26ea6c7c0031b1d 0x374273fc00b1b26 0x1e1a6e8c007001a)) (q (w 0x140b04e818a0a 0x11a42524e838006 0x3a1e3e588149d0b 0x5ea744c1490ff9) (w 0x10409a417b873a 0x3a3606f812a9d17 0x3a3e06f839b02f1 0x117a73cc6711cf1))) (q (q (w 0x227a22fc6f30e06 0xcd473d46f3948e 0x291e1a28b9c8e07 0xdc25cec6b11c7d) (w 0xaf45a6495b92b6 0xaf42be8dd6969b 0x55c0aa89569c7f 0x9d61d582749d23)) (q (w 0x215a749c0630159 0x16cc1374e958ce2 0x4aa74bc0650482 0x8243cf4e998072) (w 0x6ec0e187288413 0x3a7659a88a89d37 0x34ca74fc1070e11 0x198444d45a58b4a)))) (q (q (q (w 0x19b44504d33914e 0x192a555caab10ce 0x3a8635b83350986 0x200a54eca9d1135) (w 0x2040ca4a9b9536 0xe4463b41958216 0xe444c14ea3872a 0x2bfe57f87889d4b)) (q (w 0x3a9e5b783351ae9 0x2c003800d0e35 0xe741cd8c649d53 0x2b260a88ac89d57) (w 0x2c003800d0e31 0x33ce1688cf29d5b 0x3202757c6710f31 0x217a758c5e904d6))) (q (q (w 0x2eca759c8a109f6 0x148275ac3dd0b6a 0x243c3514e4f9c9e 0x1b1c21386f69d6f) (w 0x1d403b81870312 0x51c20e84f2830f 0x9845744eb98cda 0x2144333884c9d77)) (q (w 0x3afe33388a09d7b 0x3b063d0866f0f25 0x6b60d281ad0e51 0x3b0e44f866d10c9) (w 0x3b16448866d10b9 0x20b2763c6651049 0x2032764c66f0cc2 0x1ea2337c7fd0cde))))) (q (q (q (q (w 0x1caa765c7a10cc2 0x1e920d6c1ad0c02 0x39e44a346018cd6 0x39e67578792928f) (w 0x22aa757c5471611 0x20a2766c66b0cca 0x3b36766882d0cbe 0x217217cc2f906dd)) (q (w 0x6843be4ecf8cc6 0x3b465fe88608343 0x1e6a471c8e31029 0x7043b34ed38ee2) (w 0x19a433888289dab 0x206c33588629daf 0x7043a64ed99dae 0x19c43aa4edb835e))) (q (q (w 0x19a43b44edd8eb6 0x19c43fe4edf8eb6 0x3bc7224ee19006 0x346334e45898a) (w 0x3ab64418eac98cf 0x20aa633c85b18cd 0x1cf46e84ee389a2 0x1d2c0df87289ba3)) (q (w 0x3b8c3aa41bf9b92 0x3b8e28287889b93 0x398e7328a751cc5 0x1d8a771cee31159) (w 0x6d43c24ee5898a 0x54c1b941b58ece 0x3b1e7648ec69dcf 0x35e2584c5af1611)))) (q (q (q (w 0x3afc45549e593ca 0x2c2c44c4c07980e 0x3b1c4504b0b90ba 0x17445854ebf9d92) (w 0x20b40a488669d8f 0x3a0674088aa9d93 0x3ba64538c2f1145 0x3652775cc070d45)) (q (w 0x1a8a6cac00b000e 0x1eac6584eed99b6 0x1b0e36188268f57 0x327e4158c9f1045) (w 0x206a777c1491051 0x15dc6404ca19942 0x3bce76686a29de3 0x228c44d8d9918a1))) (q (q (w 0x2ad4460877a98a3 0x3bd632f87de956b 0x39f2754c77f1d51 0x366c2d04ef7916a) (w 0x1d9c262884e9df3 0x25e60a889789df7 0x13163aa84c51031 0x16fc2de843b04d9)) (q (w 0x16f603d8bc484db 0x26022dfc11b1689 0x327c3aa4bc58a0a 0x25541d28c2e993f) (w 0x30be38b87210f66 0x2ca277ec1510331 0xc3c0714b298866 0x359e04c8d6681c7)))))) (q (q (q (q (q (w 0x380a6c4c1931b11 0xe647554e038626 0xd8e1d283629d57 0x35b2575c3a515d5) (w 0xc143504d6d874a 0x2cbe2878b2e8d43 0x361a28bc5171d71 0xe9c6f04d878196)) (q (w 0x22e61d488b89bc3 0x3a5a5d3c3a7174d 0x35244e34e978576 0x36360f28d8c938f) (w 0x3b5a689c1591a25 0xea459c4e339c66 0x28b61d88a2c9673 0x2e726f4c1ab1bd1))) (q (q (w 0x19a46794b9d8762 0x3ae6357864899e7 0x191a485c3a51215 0xe9c5254eff8d4a) (w 0x285e0e58a169497 0xba2565c50f1595 0x199c6cb42e98a1e 0x39b61918e6c8a1f)) (q (w 0x2df219dc6b50675 0x3246c44b7d86c2 0x37661d98dd89b13 0x1ee2536c3a514d9) (w 0x1aa45d747b98762 0x3a5e1ca8e96975f 0x10a259cc6b11671 0xe9473044298d2e)))) (q (q (q (w 0x242e66d890a9cc3 0xd72525c6b11495 0x3524167435d8756 0x2b2e0d28aca859f) (w 0x3142780c1a517f9 0xea419d4c519a66 0x46c08b81d08677 0x229462888929a67)) (q (w 0x20f4482882e98a3 0x4346d64f03878e 0x3c161328ae89b5b 0x370c49b8c6d0e2d) (w 0x3c1e0ad8137131e 0x14341e8843912bd 0x7a43458687093e 0x33b43514f0998f6))) (q (q (w 0x1ccc338873899db 0x3c3631d88b49e17 0x294a787ce1f12ad 0x3b643514f118236) (w 0x2dfe5bf882e9e27 0x217278ac26b0b89 0x67a78bc781027e 0xb8c0e94f1986d6)) (q (w 0xcac0838a0a9e37 0x32b42938d989417 0x2072293ce63195e 0xe94413873314ea) (w 0x3c762e48b0a9cc7 0x206640c84c31039 0x34aa78fc3a51cc6 0x2ee444c4f218986))))) (q (q (q (q (w 0x173444a4f239142 0x173444c4f25913a 0x339c4264f279142 0x236646c89c699cf) (w 0x3ca614a85950d75 0x22aa020c4110081 0x6843cd44119e46 0x35e20d0c1ad0e76)) (q (w 0x185441541ad8122 0x3c8e4528615912e 0x3cae43b84c310a9 0x3cb641285cd1045) (w 0x3cbe3c085cd0f05 0x3cc642e85cd10bd 0x3cce451865f114d 0x113279acded1045))) (q (q (w 0x3ce62cf8f37851a 0x1d5440e8b670e65 0x217427d842896cf 0xa9615288b69e77) (w 0x217245bceed1a5d 0x208a79ec8230ce2 0x21b279fc8270b92 0x248a7a0c8710b92)) (q (w 0x33941494f438456 0x35d42618dc499cb 0x18043c94f459306 0x213c26188708c03) (w 0x19ac4154f47914a 0x206640c882a9e93 0x2b8a7a5c4fd10c9 0x8ec5744f4d87be)))) (q (q (q (w 0x22942e488969e9f 0x20ac5b388269ea3 0x208c5a3882896cf 0x17127a9c82d104e) (w 0xcfc3894f5583a2 0x3d6619f874e9eaf 0x38241d4833f1931 0x56417d4c999dee)) (q (w 0x22d44878ef29eb7 0x32fe0468cbe9de7 0x326468085271eb2 0x3d7653a800e8a4f) (w 0x66c7afc1531e0d 0x326429380870d36 0x344c19545279bd6 0x3662689c2e3022e))) (q (q (w 0x21c75c8cad14ea 0x45c0ac832d033e 0xeac19185271a26 0x329a293cc991a02) (w 0x7043a74ca78386 0x329c0cd815b195b 0x3d8676d8f5b1db6 0x39f447f82451865)) (q (w 0x36d459f4f63949e 0x3d8c73e88ff048a 0x9ac5fc4f63949e 0x9142cd85c51ecb) (w 0x149c7b18e7d11fe 0x149e64c8a4f1ec2 0x1ddc70f8d4d185d 0x20b45b3832315ba)))))))) (q (q (q (q (q (q (q (w 0x34041d2869f0756 0xe045d74b678a4e 0x30be4538d9910c2 0x2d9c7a986a31e3a) (w 0x2d9e2938ecd1a02 0x1d8a64cc1c10ea9 0xe940e086a30b92 0x3b345b38ed51932)) (q (w 0x32aa293c6370a4e 0x18f42934b6782ae 0x1c642e4870a8a4f 0x26d40ad81989cfb) (w 0x3d8c4c689b69ec7 0x25524dbc9b5021a 0x265438b870b168e 0x37ac63f810d1a26))) (q (q (w 0x265438c4b47936e 0xc8c0868f639a26 0x26dc5a38c7f0756 0x329c0ce4b478a4e) (w 0xea45794f67821a 0x26546814af38c7a 0xeac191810d1a26 0x31fc5a384c315e6)) (q (w 0x35a43d24b478a4e 0x2d1c77b4d698f3e 0x30ce5048c329def 0x3c7458e8b470d45) (w 0x3da64c68f669e3b 0x149c78e81af1ad2 0x90c6194d699dee 0x17147b287189867)))) (q (q (q (w 0x30ce61982450b36 0x35a461988ff1dd1 0x30ce5a38a4f1dee 0x18f4514865f1e55) (w 0x172431e884a9ad3 0x35a61898d689dd3 0x130c6b48ee90d45 0x3ba631e8f469ad3)) (q (w 0x18dc5a38c331ad2 0x3c7a619cef3168f 0x358439981c30c7a 0xe941d58323021a) (w 0x226479d88949ad3 0x35347b34ef38b92 0x3b3477986a29def 0x149c5a38c331ad2))) (q (q (w 0x149e5a38f53185e 0x30be261863d06a9 0x35e2293cb470a4e 0x18dc2934b4780fe) (w 0x15bc55e8e088a4f 0x2bcc4db83a90fe2 0xdcc1cb8e7e8fe3 0xddc1928298936f)) (q (w 0x90c4ca815b011a 0x3d6455b870a957b 0x2ade55e8f5b0e9e 0x344c4ca8d611eb9) (w 0xc8c55b8c7f021a 0x265449b4ab78756 0x340463f810d1a26 0x3d8255ec63d0986))))) (q (q (q (q (w 0x2af455b8c339ed2 0x1fc63f883ab0646 0xe943aa833f193d 0x4346b08e62956f) (w 0xeac191890f156e 0x18f440c4ab78fe2 0x53c3bb4c9f874a 0x32640dd8d5b1ece)) (q (w 0xeac1918c9f156e 0x1fc61d287f1121e 0x2ade08b8cbf0e31 0x2adc4ca8a050e31) (w 0xea41d587f50646 0x1fc61d287f1104e 0x30c23fac089033d 0x8fc73f4a05868a))) (q (q (w 0x8fc04f49b7936e 0xb6417281d31702 0xe641b9837105c6 0xcfc76f86a2956f) (w 0xcc45a86370e26 0xe646074c318fe2 0x70476d874b193f 0x30c62938c310376)) (q (w 0x1e9265fc64506ed 0x8fc1a84d139ade 0x8fe1b983710492 0x8fa1a8cced0f49) (w 0x217211fc2a314fe 0xca676c895166a 0x149c3f88637047e 0xe640e88372847f)))) (q (q (q (w 0x253c565cacb0e36 0x35a607281070e12 0x124422c81870509 0x2b142908d3b01ea) (w 0x1c5c4a786691596 0x340c38381c50dda 0xdcc1b8822b05c6 0xcc151835114fe)) (q (w 0x61e31b8ced0c6e 0xdcc1b882e303a1 0x61a1a8ca7f038b 0x149c45a8d5b047e) (w 0x38b20c3cc310fe2 0x16c45a86a30b42 0x1fc431b8059149e 0x19a47834491830e))) (q (q (w 0x263c0a9863d0e2e 0x30e45054acb82b2 0xa8c0ae82e31b7a 0x55471989509417) (w 0x1c4c351832d1416 0x29fc31b83530066 0xcc15186371596 0x1fc445a81870922)) (q (w 0x4543ed41879862 0xa8c11f8350822b 0x1e5a11fc7f10066 0x18dc31e835188f6) (w 0x11ee019815b02ae 0x18f40aa815906a1 0x8fc23d86371a06 0x1fc401981870986)))))) (q (q (q (q (q (w 0x356c55b876e830f 0x6bc0dd8c310a4e 0x55c3b7423f830e 0x43474f435182b6) (w 0x5640a9871a88f7 0x1dbc0aa87088923 0x6bc11f83510922 0x21820c3c1870376)) (q (w 0x1fc431b88a3166a 0x226a0c3c187116a 0x22fc42e423f8cce 0x18dc76c43518f3e) (w 0x22fe45a86a30fb7 0x3c2c505c07f15c9 0x2ade47d845308ba 0x2b2e3d98671129d))) (q (q (w 0x22fa572cca10a41 0x320c3c7f1030e 0x2d740bd81790736 0x22fe06a80390076) (w 0x2b2e73c82fb1595 0x1d3c384847b0331 0x544086874a9863 0x32423d874e9873)) (q (w 0x14c61c819c88f7 0x53c4764ca19cf2 0x35be6bb88fe99db 0x26da6bbcda111fd) (w 0x36bc2cd81f90a8e 0x1a8c7168da18486 0xddc1728a4f1aee 0x2a42374e338486)))) (q (q (q (w 0x1134459805f0b6a 0x108c2cf8091052a 0x149202fc8ff048e 0x18dc300446f956e) (w 0x1a8c617846e956f 0x1fc42938e3300be 0x1fc4351446f830e 0x14c31e8d6e9c67)) (q (w 0x18dc2d58e2c9adf 0x38cc2d5c05900b6 0x360a237c46f1ade 0xe5c1e0800d065a) (w 0x71408a89bb06f2 0x24dc3ac884905c6 0x91417183769b07 0x39408b83509cc7))) (q (q (w 0x18dc4d643518b92 0x35566aa86ba935b 0x26b46aa806d0f19 0x1e7c2e4885d0292) (w 0x17241aa8351133a 0xd4647f8e631e7e 0x177629285dd0789 0x38cc73e863d06a1)) (q (w 0xd4623781870fe2 0x253c33486370e2d 0x39fe31b8e2c9c67 0xd4471987db1cc6) (w 0x1a8a1a8c46f030e 0x1b3c0814e9f9cfa 0x2ff40c589850026 0x211c3bc8797084e))))) (q (q (q (q (w 0x1b6c42541039086 0x21743c084fd0c7a 0x11bc74f815511aa 0x3552367c3510fe2) (w 0x34ec468808b135a 0xd44617813710ba 0x61c36788d51096 0x177435146cf8fe2)) (q (w 0x1b3e31e86ce8bbb 0x340fc8c890655 0x166c1c983970a8e 0x293c716824517f2) (w 0x1b6e06480cd0c6e 0xd443678e330fb6 0xd460c3852708de 0x11be0dd81af0edd))) (q (q (w 0xe645a581af1861 0x3d847b4812508de 0x130c0d78d128d9f 0x17e02f86a291a3) (w 0x30c24d6c1af0f3d 0x17c0d78c318382 0x38ce1cc81c49a27 0xbec74fc8d51359)) (q (w 0x61c3f885271a26 0x55c2374d1386a2 0x1a8a779cf611ed2 0x1fc446a4d6f9ade) (w 0x6ec6a687809e0f 0x344c6b78f070e16 0x1c22689c7f106a2 0x11bc0aa8f07835e)))) (q (q (q (w 0x1fc46898e9e9e3b 0x3d9c6564d1386a2 0x30ce61987da995b 0x2436781af156d) (w 0x38cc0d78aca8d9f 0x3282367c46f0d9e 0x2ade0b18ef3035e 0x1b3c55b8f1d0fb5)) (q (w 0x30cc76d846f024a 0x61c29383511a26 0xf7c2298be4824b 0x213c7a384b31a76) (w 0x2340cf891501ca 0x1f6e08b899c8d9f 0x4940c386cf0e32 0x29cc30982c68d9f))) (q (q (w 0x358435188ff167e 0xdfc2d38767021a 0x56c0a888270f0a 0x2402d805300b2) (w 0x33b46178520956f 0x2ade55b871902b2 0x16ac38c86db0d85 0x149c3678ab70db7)) (q (w 0x1b3e09281870fe2 0x1bdc366845b00f1 0x4c07a86c70d7e 0x1b3601d80ac80f3) (w 0x7e43b38d690655 0xd74756832d067e 0xb8c1bc8393072e 0x61c3f88527038a))))))) (q (q (q (q (q (q (w 0xd7609287190f46 0x355255bc4751ab1 0x213c55b8acb9bf6 0x1e8c430863d0292) (w 0x2ade09288270d9e 0x61c367805f06ba 0x8fa02fc5270fe2 0xb9452788a31b42)) (q (w 0x8fe361824306ee 0x398c44d86371cad 0x17c11f86c30e32 0x17e09281870a4e) (w 0x8fe02f87f11add 0x2adc0aa88ed0a41 0x17c11f87191dd2 0x149c02f86db024a))) (q (q (w 0x1e8a02fc125030e 0x6ec0d787851dee 0x61c092805f1daa 0x22941d488d480bf) (w 0x49602f88970ff2 0xba40c3c6371151 0x214c072810d1a02 0x1e9c31e8995047f)) (q (w 0x225c2e48cf70756 0x2194092805f114a 0x1f6c3d342e580be 0xb9439086a30756) (w 0x17c45288970b92 0x49602f8f23024a 0x61a172c08d1229 0x17c0c3c8650cd2)))) (q (q (q (w 0x2b4c4544125824a 0x3b0c33886691056 0x19c4432435d90ca 0x3ec72745279056) (w 0x20fc3ec88530316 0xeac27e863d1112 0x55c3d3878910ca 0x4dc02f88a502b6)) (q (w 0x229430a81250086 0x3884429461580be 0x21941d584fd0c7a 0x5640aa87a70f12) (w 0x17c30a8721026e 0x49602f8f23024a 0x18560ac815b0e41 0x49602f81870249))) (q (q (w 0x1e9c6a68e1f0e41 0x70c0d787890e8e 0x17e02f81250376 0x4960478dad033d) (w 0x114c482808f11e5 0x1de43c384c31a76 0xea45b0418789fa 0x61c3f4885f10c6)) (q (w 0x4964c48637024a 0xddc1b98c5d182d 0x293c0928249149a 0x49602f89790c6e) (w 0xf7c4f28b5b1629 0x114c27a89a1120a 0x1e942618d3b0a42 0x293c09287990f2e))))) (q (q (q (q (w 0x49631e805f0c6e 0xddc1b98c5d1a39 0x339a0c3c249149a 0x13f409e86cf98da) (w 0xeac3518f251e5e 0x61e31b8a4f030e 0x72e0e581cd0bfd 0x3d41f086f70d8e)) (q (w 0x11d4695890501f6 0x3d41fe86ee8db7 0x2254695890501f6 0xd8469d854f0f92) (w 0x1fc629084f909ee 0x1a2c48ac22b1809 0x2154295839906e6 0x1fc44258851109a))) (q (q (w 0x14843e58f0309ea 0x245463d47f199b6 0x26dc1cc837303c2 0x24543e98f2a922b) (w 0x2124428884d0a56 0x336c3f884c31096 0x60402189b50066 0x3c9c1cc8b4a8fa7)) (q (w 0x339c261852109f6 0x279431b87d30e2a 0x293c092805f030e 0x3cc435141878c6e) (w 0x217c7988b488e2b 0x61c43189e50756 0x4960928637149e 0x4920c3c05d1735)))) (q (q (q (w 0x276473741258c7a 0x14823e9c8670ef6 0x2bcc0e283a915be 0xff430786048fe3) (w 0x12bc05b85f90bfe 0x22644aa852b08ea 0x13e475988551156 0x1f2c781836109ee)) (q (w 0x1a8a302c5211a76 0x1e02307c1250fe2 0x2c2c69e8e3309fa 0x183c2e8884b0986) (w 0x4943f880330c7a 0x13ec17d89548c1f 0x2af41d583230a42 0x370a3f8c3ab0646))) (q (q (w 0xc8c719852105f6 0x183c09287f10756 0x1fc455e8dea8fe3 0x74c1bb47f18c1e) (w 0x1a8a48ace63048a 0x181630284c319ce 0x26de38585cd0e45 0x7e458a832d0df9)) (q (w 0x3aa422983c1056e 0x7144dd8d3b06f2 0x370c27e8b5b05c6 0x1814647852109ea) (w 0x24543f8831306a6 0x38cc307812500be 0x49448a87f10c0a 0x1bf6307831306a6)))))) (q (q (q (q (q (w 0x1bf426184d11b05 0x1fc41a983130c0a 0x18f4092860f122a 0x1f6c3f4460f8c6e) (w 0x1bf61d583a90646 0x217437e854f0fd1 0x1fc63078125129e 0x1bf43f889150e29)) (q (w 0x4963078125129e 0x67c23a80e50961 0xb9404683551032 0x243c41483ab0646) (w 0x49445b860f874a 0xf8c1fe84728dfb 0x34ac25984b10faa 0x2ef2239cd2b112a))) (q (q (w 0x130c69d8453149e 0x49437e863d06aa 0x1e845dc87a48dfb 0x1e603c83ae8e2b) (w 0x13dc36d88290faa 0x10c38a852109f2 0x1e4411471584e2 0x264c38a879f0f92)) (q (w 0x3c0c1b0847301ca 0x148469d84f709f2 0xd5426182710086 0xd8619e8ba280f3) (w 0x494307863d00f1 0x237c2ce40798dfa 0x91c2118091089a 0x1e431e81ac88e7)))) (q (q (q (w 0x243c2a740798dfa 0x34bc66d8f351a5e 0x2c441ee459d824a 0x1e631b80788c1f) (w 0x114c4ae8aaf1249 0x1bf62908d3b09ea 0x1c562618ec70d45 0x2c2452682631b19)) (q (w 0x225424688988fe3 0x34bc75b85d11046 0x16740928a4f0fe2 0x32ba2cec63700be) (w 0x20b43068baf076e 0x3c9a1dbc3a51052 0xc8a45bcf25091a 0xe943d983ab0fb6))) (q (q (w 0xf6421a895e91bf 0x243e58a844907a2 0x1e42ce88df0d45 0x52456548df824a) (w 0x17343ed87a1155f 0x1e44db8f2d0b3a 0x2ade092835508ea 0x2adc3ed8aaf0f3d)) (q (w 0x3cb479289b708ea 0xd542ce807911be 0x12344aa48df824a 0x20b2246c7b30e2e) (w 0x268255bc4c315ae 0x2abe23a8521155e 0x2adc261848d0fb6 0x4941aa80790b3a))))) (q (q (q (q (w 0x1e456b88aa80f3 0x1e609283550986 0xadc0fc8d85052d 0x16bc5a8896f001a) (w 0x1e255ecad90b3b 0xd5426188df0dfa 0x183a03cc05f024a 0x34d2307c3d708c2)) (q (w 0x1bf627d860d0702 0x1e631b863d00f1 0x206c1d2854f10b9 0x2b2e6f6881a91bf) (w 0x253c56584731e61 0x17c46f8d2f149e 0x16ce2d98bea95a7 0x5f45f78b8f00d1))) (q (q (w 0x245c1d082b703f2 0x4ba16dc00905b6 0xb6c06984810926 0x19ec27a89d901aa) (w 0xcb419f875b020e 0x219c3068381154e 0x218c40d83a510b6 0x2b2c79885b3157a)) (q (w 0x130c46f8d2f15a6 0x49403c805f06aa 0x1e631b863d149e 0x130c7198abf0f0d) (w 0x38b45268a290492 0xc4c5278ed7163a 0x1e402f86370cd2 0xcfc0838ede824b)))) (q (q (q (w 0x125c2518aa701a6 0x2c1c27a895d16a6 0xde41c988430986 0x253c0e2863d05c6) (w 0x38b452685af0492 0x1a6c5278ed9163a 0x29341318b0885b7 0x49431b82da8743)) (q (w 0x71203cc05f00f2 0xc0c5f0412595ea 0x101c205813085b7 0x16ce1bf8cc2892f) (w 0x112233dce6b10a9 0x55465548df93fe 0x2afe5b38078957b 0x2b5e4a78c8b126d))) (q (q (w 0x4dc56b81591bd5 0x218c4a887d295af 0xd4c6038ad70c0a 0xc4c55f87d38c7a) (w 0x37ac4d8495180f2 0x130c7958ce710a2 0x254403c815b0c7a 0x1f4e03c83130fa6)) (q (w 0x2b4c1db87cb0821 0x104600487d3180e 0xede1d283b71035 0x10463e98c2f0821) (w 0x3baa246c48d129d 0xc4c30288b7076e 0x1f4c20883b7180e 0x301c7988aca8823))))))))) (q (q (q (q (q (q (q (q (w 0x181431e84108c0b 0x10463e98c2f0fa6 0x32a2302c5051a69 0x1c5c4aa893708ea) (w 0x4dc55e8b1d129e 0x21423e9ca4f1412 0x130c42187b71266 0x104431e87d31e56)) (q (w 0x282403c47d380f2 0x1c5245bc411149e 0x22aa38ac3551d9a 0x32ac0a787cb155e) (w 0x24ce1aa8ecd156e 0xa441458f291a95 0x2544349859a92a3 0xe04553832d0656))) (q (q (w 0x218c433881b0c1a 0x1c54697893310b6 0x3b3402f8411149e 0x123406480cd076e) (w 0x18f403c87d3116e 0x3cba1dbc7d3185e 0x37ac3518f31159e 0x1b6a208c15b02ae)) (q (w 0x1c2421384f70a2e 0x24dc7af852108ea 0x1c5c38386ed0e16 0x1044391894f0c7a) (w 0x742208c079026e 0x1042246ca4d1412 0x1e402f848d1c5a 0x1a8a208c3b7149e)))) (q (q (q (w 0x18f436746939bd6 0x3cc47928f2f09fa 0xda478446938d26 0x1b3e52785af149a) (w 0x5543678e2d0d25 0x4dc02f841102b2 0x13ba208c3b700f2 0x40c27e818b017a)) (q (w 0x210c41787790f2e 0x55c081cdeb0c7a 0x4dc1898d0302b6 0x132426884c300f2) (w 0x40a277c411099a 0xc4c277815902aa 0x13442618079026e 0x40e20884cd0992))) (q (q (w 0x293c24681550d9d 0x104471681028823 0x40e1db807900be 0x3b6435183a515c9) (w 0x2d6479744118206 0x243a208c4111e62 0x11d422984af07be 0x1c5c681848d8a4a)) (q (w 0x1e42088151129e 0x37ac789441180be 0x5844748aba89df 0x30bc08180790822) (w 0x32143bb44118206 0x1a8c1d288291036 0x3cba349ced906aa 0x3cc47928f2d1a7e))))) (q (q (q (q (w 0x53c31e83550d26 0x1e42088ed9026e 0x104608184ef0206 0x13be3cf85cd0f41) (w 0x1044798848d1e49 0x17c0818c2f06aa 0x130c56c44118c7a 0x18f40e883550b3a)) (q (w 0x29343f88a0917d6 0x293c03c84110b5e 0x1e6081805f076e 0x40e02d80530d75) (w 0x1e21dbc49707f1 0x70470440798c6e 0x10464da8199021a 0x12360e181c10e4d))) (q (q (w 0x3bb224bc10d1502 0x356c18a459d9c5a 0xca18ac4c31a02 0x167603c84110b3a) (w 0xbec0cc84971861 0x291c57442fb8302 0xe4424083db0926 0xb8c0e2837701a6)) (q (w 0x125e06a81071d2e 0x6bc3cc8a930f51 0x3c1c24b87f10d27 0x293c02f859d168e) (w 0x174423786ff1db6 0x104401982fb135a 0x1242208c63d00f2 0x30e2248c15b0376)))) (q (q (q (w 0x14c0ce81bb0382 0x3c23d87ec892f 0x125c0c081c30382 0x70c044872888f7) (w 0x3240a7819d0376 0x11ee208807908f6 0x167623781571e39 0x101c20580c50259)) (q (w 0x40c4878f0707f2 0x39434984690fe2 0x3b6c527835511a2 0x26b42e8859d0dfe) (w 0x11ec31e89b50066 0x31603c805f0822 0x282a205c1af1cf1 0x18dc062441188d2))) (q (q (w 0x11ee0dd871a818b 0x18c03e84690161 0x2c637f82b908de 0x11c40d78d050f49) (w 0xb8c7198c0701a6 0x35408389ad122a 0x1a4e2378edb1e0e 0x2414045846911e5)) (q (w 0x18f437f8355062a 0x1a4c0d787a50f32 0x1e406282fb0162 0x3a6a058c63700be) (w 0x3240a7819d010e 0xfe217dc497195a 0x113c05983158076 0xae476d808b08d2)))))) (q (q (q (q (q (w 0x22c5ab44978dfe 0xbec31e84968d27 0x17c06280790162 0x2c60d7879c80f3) (w 0xea4390835d0d45 0x1e444b87f90ba2 0xb9411f8992818b 0x1e44328721018a)) (q (w 0xea474e8864847f 0x1e444b87f90ba2 0x8fe11f87db0c6e 0x1aea17dc41b1489) (w 0x2daa1aec8530f1e 0x293c390889708e6 0x31411f8deb1152 0x31631b807900be))) (q (q (w 0x8fc6f58b3510c9 0x22a444b87f90ba2 0x2e12239c63700f2 0xb54372800107c6) (w 0x17e428b85ff05ea 0xd4c48a889f0a56 0x19a441f87d90626 0x1b41ae400188ea)) (q (w 0x20ac0a486690f1a 0x1e9c44b88530002 0x31405b8009047e 0x1e443288a908e6) (w 0x22e2000c6370c7a 0xe0466140c5867e 0x80404b8a36847f 0xa6410f8f4e85ab)))) (q (q (q (w 0x79c75742f5852e 0x264610435d8a86 0x11ce121837687c7 0x35b202bc057089d) (w 0x40c0cd44978466 0x241c2a283e48bf3 0x1a8e12282be87cb 0x1b3e2a285470bcd)) (q (w 0xbba36dc0e514d9 0x4745a242ef9c06 0x1c560878d608e0f 0x67a38dc1db1ea9) (w 0x278c44c478d986e 0x1c6e0ea871a8f1f 0x30523e9c3331171 0x98435147db86f2))) (q (q (w 0x17ac2cd85e70446 0x9440ef8bf08d47 0x18b457e47f9946e 0x5640ad8718916f) (w 0x23a61218aee91a3 0x29b2479c88307b9 0x24ce19c890781e2 0x67a4a8c15b1501)) (q (w 0x1a9445349b5812a 0x350c2f54a458d5a 0x1ff45168822955f 0x2ad61a78ab4956f) (w 0x1a9e35286a71149 0x21ba55ec34f1609 0x69c3ae4abf835e 0x2b3e0e187389597))))) (q (q (q (q (w 0x2482569c1c30e81 0x6bc3cc4921874a 0x2b6655f87a095af 0x2b7e3cc81a30ef5) (w 0x2aca572c1a70e95 0x7043b24ab3869e 0x14861a7852095e7 0x1aac40183351241)) (q (w 0xf441e9850a8d57 0x2486569886e8a17 0x12343ae81bd0e75 0x2b4e56b8856891b) (w 0x2bd615e82bb18cd 0x10cc309843913a1 0x274670f87228c27 0x148a522ca451159))) (q (q (w 0x68c5724523869e 0x2bce579886e95cb 0x11bc3be81a30f35 0x62e1a7818a960b) (w 0x42606a81090259 0x38923d6c5af0f59 0xf445e34b0b86fe 0x2af63388abc9623)) (q (w 0x1a7259ac1bb0ef5 0x6cc3b74b45866a 0x2f42572cae50e9a 0x1a9c5224b478752) (w 0xb7c11d89168d4f 0x2d5e0ef8ef0948b 0xdc2027cb4b009d 0x2b6a522c373148a)))) (q (q (q (w 0x74459f4adb840a 0x6325adc15702aa 0xadc6fc418d869e 0x2d9e45c873a96c3) (w 0x1612275c34f09d5 0x5540ea4b6b9a1a 0x2e6e70f874e970b 0x244c0aa81d106dd)) (q (w 0x2e12027cb4b009e 0x4dc0c64b8582ae 0x2ebe12181d09747 0xf0414d837918dd) (w 0x10fc219899a977b 0x224c0fa880e978f 0x301659c873897c3 0xf12603c1bb0f05))) (q (q (w 0x6ec4384bbd977a 0x2e744384c2f8f0a 0x6bc3d34c3190ea 0x6bc3c84c3390ea) (w 0xd3c48c4c39900a 0x1d94336875a9233 0x16bc66c895e98db 0xd3c0c74c8b930e)) (q (w 0x12be1a784ae831f 0x642292c34f0a49 0xd3c2784191869e 0x13b61a784ec89e3) (w 0x12d2259c34f0965 0xd3c25844b5869e 0x13ce1a784f28963 0x26c2467c34f119d))))))) (q (q (q (q (q (q (w 0xd3c58149b1869e 0x2c1e1a78b069607 0x34c253ac34f14e9 0xd3c5c64ca1869e) (w 0xce1a78032971b 0x2922217c34f085d 0xd3c5dc4a49869e 0x32a61a78d3a9773)) (q (w 0x1ba25a4c34f1691 0xd3c69746e9869e 0x32b61a78df69957 0x3702578c34f15e1) (w 0xd3c3824caf869e 0x2c9e1a78b268e0b 0x9e2676c34f1ce1 0xd3c2134279869e))) (q (q (w 0x33de1a78de8884f 0x2aa2681c34f1c89 0xd3c46a4aa9869e 0x26961a789a491ab) (w 0x2b722a7c34f0a9d 0xd3c5bf4add869e 0x1e61a7807896ff 0xd4202fc34f00bd)) (q (w 0xd3c2ee4351869e 0x61a780008bbb 0xc940e980250531 0x9464d434f85c6) (w 0x341609b84f29937 0x2bf2689c5cd1bdd 0xbbc3c84d1d9262 0x3c425842ef9b7e)))) (q (q (q (w 0x34c6177818e9a5f 0x34ee14a80270415 0x34fe1498e190529 0x350e0c588c11b9d) (w 0x3be26a5ce231cd1 0x3b44674d55848a 0x356e27a85229ab3 0x1bda6b4c06302ed)) (q (w 0x63a267c4cb099e 0x1b44674d6d80da 0x360e0de88b89adf 0x2c0a6d0c8c110c5) (w 0x114c2914b038836 0x36fe5ae817e9b5b 0x1492073c0e70d8d 0x3043774dc188a6))) (q (q (w 0x84c60d40c18916 0xa1405c804d0032 0xbdc0c7818d050e 0x2fea00cc3c50786) (w 0x3c043c340b98b76 0x6640a787168427 0xa1e5648d2d050b 0x122e040807b0e2d)) (q (w 0x228c377c5cb1bdd 0x70c143874497f7 0x7043b481bb0f0e 0x1b3260dc1af0f4a) (w 0x370e2838b5d08d6 0x4140858e1f0e2d 0x1e1c3a28c1b1b9f 0x6ec0e187a50ed2))))) (q (q (q (q (w 0x225260dc1af0382 0x41438b4de98c5a 0x22c409a4ded8216 0x380e0b780ac9bef) (w 0x2e8270cc0a902fd 0x5244314ba182b6 0xa1e6e782869c43 0x1bba03fc07f1d25)) (q (w 0xe6476c4dcf8d6a 0x306c4394e238d12 0x2c7424d8e229837 0x303c1cc8b1c8937) (w 0x1f041b94e239db2 0x38b4227806d1746 0xe6446d869b1836 0x101c71187a51db2))) (q (q (w 0x2434443849b07ba 0x2c7476c83991c5a 0xc0c3278a648f83 0x2bea327c68906e2) (w 0x243444383dd081a 0x38b432781550e2e 0x126c3e08b1d0732 0xe644e9440d9db2)) (q (w 0x38b476c8157163a 0xea4554440d881a 0x193e3e588628937 0xcfc3b480890f9d) (w 0x306c5ce85dd1022 0x3b623e0c3a90d62 0x1da46f6819b02b6 0x22460d87ed1eae)))) (q (q (q (w 0x1fdc45487c10fee 0x130c5ce8a288f83 0x1fdc4548c1b0f82 0xb862d782e08f83) (w 0x21423e7ce2d1bdd 0x13444b4490d897e 0x2aa672f8a4e93a7 0x228c711c4690595)) (q (w 0xa6c15082a30e8a 0x22a2712ce2d163a 0x39162618e338c5a 0x130c727c63910a1) (w 0x166c5308c789caf 0x2c742db8ed90482 0x172c24d4e639c5a 0x370625e8dc08937))) (q (q (w 0x2e0c29086b31145 0xa92734c887097a 0xa960c083b50b96 0x117422780850e89) (w 0x21cc359852308a6 0x1a8a735c3ed1836 0x16bc4ff896b010a 0x55438b8e6b1146)) (q (w 0x141c4438b5d09ea 0x2da463d4e6f8492 0x2da62d78c530d0e 0x63c076812d0ed1) (w 0xb740638c61007a 0x6041da83711b0e 0xf63fb83991836 0x1ae41f4890d1309)))))) (q (q (q (q (q (w 0x1b403a8077089e 0x2dc4088745007a 0x714229845d08aa 0x39a4290852303a2) (w 0x2da445186b31cd6 0x1f5441e88851cde 0x21cc283850909ea 0xe644438b5d07f6)) (q (w 0x9143fb82490482 0x1acc291403d9836 0x300c22488a308a6 0xf4527859707d6) (w 0x221c5ae84f51836 0x364c65d403d90e6 0xa621dac88718c2 0xca408d8d631aa6))) (q (q (w 0x80447243298c76 0x357404881d287f7 0xb8c0648376921b 0xa4c51a829896d3) (w 0x28d612183251b26 0xb8c0e983271ab9 0x32ee1228aee9807 0x90c5398c970015)) (q (w 0x39ae01789ee9cd3 0x37ba737c4531951 0xc143444e718cd2 0x3a761d687a69d27) (w 0x14522d6c7110b59 0x1c6b947118836 0x147e28f800b8016 0x99c6b9c6b71b89)))) (q (q (q (w 0x1adc35a88709d3f 0x21cc6d488048d6b 0x35ca6d4c6b710da 0x3aa60f481e303ce) (w 0x33d434383971ae5 0x18bc4d34eaf9296 0x109479b824e9d6f 0x2ba2763c261030e)) (q (w 0x187432e821f0c4a 0x9842f285e313fe 0x16e42198d1c9daf 0x3aa476b8ec707a2) (w 0x1b8268ec94b0d6a 0x1ad42dc85e70c9a 0x3b5a370c94b1d8e 0x1ad4774c94b1d52))) (q (q (w 0x269c75b8d1d0dc2 0x21cc365877c8dc3 0x32d44a486cb8d6e 0x77c2dd82631d5e) (w 0x3bae27a894b0c3a 0x94400180911aa5 0x15ec757424d849a 0x34c474e4eaf8bd2)) (q (w 0xa5c03680990dfe 0x34c675b894b0d2a 0x93c59080031aa5 0xd1c1a48d729643) (w 0x1bac35d82911a62 0x197459089c3084a 0x93475785df0c62 0x11943208b5d1dd6))))) (q (q (q (q (w 0x253475b8b9908c2 0x35244ff862d0c3a 0x269c35a894b0dc2 0x354e35b886c9a63) (w 0x3bae2dd82630d19 0x1bfc74e82ef1ad9 0x1bac61f83490d76 0x177c31884250cba)) (q (w 0x2e5475789c318c6 0x34c4775824d1642 0x35244ff861d0c5a 0x252c34a86b508c2) (w 0x1b844d386411d6e 0x15e42128afc8dd7 0x17ac2f681870b72 0x1b8437586b51562))) (q (q (w 0x61e4a58eb7134e 0x1b861a4834715d1 0x27fc1ee89311331 0x3ba475746eb98a6) (w 0x106c55989490d46 0x1df44a68a610b32 0x18744ae84f516ba 0x269c35b8c530dd6)) (q (w 0x252c35a85af1d6e 0x3ba43674187830e 0x269c35a81871a92 0x189474f8cd8830f) (w 0x1c942f2865d043e 0x1adc43746a39296 0x253431586ca9a63 0x3aa44a58b5d09ea)))) (q (q (q (w 0x38be35b8e2e8d97 0x3adc5cc86cb0d09 0x252c30e8eaf1292 0x11841ee861d0d46) (w 0x269c75484651296 0x123461483bc8d97 0x32241a480330d6e 0x197419683051ae6)) (q (w 0xde436585bb0bbe 0xf7430e81870d2a 0x269c754846508c2 0x321c5cb43bd9296) (w 0x18ac6d489490d97 0x33626d4c32d0c62 0xa4a74fc65d0bbe 0xcc6448d3b9a76))) (q (q (w 0x3a7c34a86311b52 0x18740c386a3077a 0x119423083dd0c5a 0xef64a589a71d52) (w 0x252c1de8a611499 0x17b21dec187134e 0x2cca351c57b043e 0x2ac42f685b90af2)) (q (w 0x35ca558c2cb0bd6 0x2cce4a580b9060a 0x2ac42f086590d0d 0x250c0a48e2e8cb3) (w 0xa644a480990dfe 0x18c417e8bf106de 0x16e415f8d73162a 0x196449285e70b76)))))))) (q (q (q (q (q (q (q (w 0x61c5cc894d1666 0x1a8c4a58eb71562 0x2a8a32cc9a7077a 0x1adc439494385a2) (w 0x1a3c2c6852b1c5f 0x34c41198d530d22 0x35cc15b80331292 0x18b430f867f172e)) (q (w 0x16bc2f0865d0c62 0x18ac34a85a30b76 0x2e46b9458d9296 0x19fe4a5868b14de) (w 0x2cc452684250866 0x179c57e8a4f0af6 0x18ac2c68c531262 0x252c1de8ab10cb2))) (q (q (w 0x61e0c389a71d6e 0x1ef21deca610b35 0x1ad22c6c29b12fa 0xd1c32e4187830e) (w 0x269c3518b328cb3 0x252c2c786b48d47 0x22dc4d34931830e 0x1c7245bceb71262)) (q (w 0x34bc3ae401b8036 0x61c25e86b713f2 0x3adc5cc8e2f08ea 0x118426c8641129a) (w 0x61c75489a7116e 0x1c7635a89a70c56 0x252c2108b830d69 0x109245bc71d030e)))) (q (q (q (w 0x6a397cb310e5e 0x34ac4828bb701d6 0x18ac717852b08ea 0x137c212875d0086) (w 0x1a3c46d8461090e 0x1ac425e894b0ce6 0x3adc5cc86b5134e 0x1efc4198d53129a)) (q (w 0x22dc43781870e3a 0x22dc39786b71d52 0x269c35a8ea904be 0x24c40c38eb71296) (w 0x18b44d3401b8e3a 0x13544ed401b8036 0x168c4b786910d1e 0x18ac717852b0b72))) (q (q (w 0x18b46a985af1a62 0x1ad46d3894b0cfe 0x2ac2075c9a70036 0x3ac32e85e10c5e) (w 0x35cc6f286890d46 0x1ad46d3867f0b76 0x3ae4a5801b134e 0x61e00d84690d69)) (q (w 0x178468e8da90cb9 0xae401985af0d06 0x35cc6f2862d0d2a 0x252c0c38ab10576) (w 0x269c35a801b1b4e 0x10941258a4c84bf 0x18ac5988433149e 0x97c6298cf515fa))))) (q (q (q (q (w 0xaec15c8d730c5a 0x61c075894b1562 0x269c00d86b51b4e 0xf7200dc9a70c5e) (w 0x3aa44a585b90b1e 0x61c075801b0932 0x1ad400d8bbb0d6a 0x16b200dc187134e)) (q (w 0x2f9a075c235045e 0x5120c3c60914c6 0x187432e422f86fe 0x92e09e8788846b) (w 0x17b212fccc118c5 0x2e8c1b945ad8af2 0x19fe380865c8c13 0x2ada351c0730319))) (q (q (w 0x336c6f746b59216 0x37ba38eccab0e03 0x145440d472f8036 0xbbc5728ab51052) (w 0x8c4fa899d075a 0xa342278c4d005a 0x2ba467a83550742 0x10941ee8a4d0942)) (q (w 0x10cc27a8b5d0172 0x1a14343841b1662 0x193432a85e115fa 0x18ac36785790af6) (w 0x18bc5588a610c62 0x111c14c871c8cab 0x3b6c565471d8036 0x1b438e844c916f)))) (q (q (q (w 0xeb417788b7031e 0x2fc42dd862b1c5a 0x23f41a38b1503c2 0x16e47638c870c62) (w 0x18bc55889250bce 0x1c7630f86550cba 0x1134594878d0849 0x26404482be8f1b)) (q (w 0xd1c344871d0f1a 0x78430f865d060a 0x24943178ab10c62 0x19542f385b90b76) (w 0x1c0638080328e3b 0x1e3600d89970132 0xadc048800d136d 0xa46f78cdb0066))) (q (q (w 0x16ec3158e2d0d9e 0x16e458a862f1562 0xc57787008053 0x31cc014844d084a) (w 0x18ac71686310036 0x18bc55885b91d8e 0x2bbc46687008053 0x1e3422684250006)) (q (w 0x16e4763871d0052 0x195449285e71c5a 0x18c4315801b1562 0x1eca014c62d0c5e) (w 0x1c5c38587231656 0x3c1508a2c8cab 0x3712380c70b0f62 0x1bfc6d6471d8a46)))))) (q (q (q (q (q (w 0x27e23c6c01b08d2 0x21cc1ce8d47028a 0x371471b879b103a 0x19041bc862b0f1a) (w 0x29743be478d8052 0x148c3d9c01b103a 0x79c2dd8cd8916f 0x114c00d871d08ca)) (q (w 0x1a2238ec4690dfe 0x11944ff8b5d0c3a 0xa43c6871c9217 0xcb400d88b68e3b) (w 0x2c846b682968f1b 0x114c485878d172e 0xeb46f584690dfe 0x328c10c862b03be))) (q (q (w 0x19741a482ef043e 0x27fc30e862f0af6 0xf023c6c63103c6 0x28f43c648b78036) (w 0x27fc30e865d065a 0x6c38e81e30af6 0x18b401484690dfe 0x148c614471d9bd6)) (q (w 0x9341e18d3f0066 0x62a3c6c5e508a6 0x1ed442b4931937e 0x350c40d4949903a) (w 0x106c29189489297 0x18bc2ef878d0b32 0x18ac32e8a4f0c62 0x6c1bc83050726)))) (q (q (q (w 0x37ac23486ff08a6 0x177e0f283ad0c3e 0xbba4a4cab51295 0x36b4498494b8c5e) (w 0x3a7c1a383431296 0x187c1d685df1216 0x6c38e81e503d2 0x37ac23486ff08ca)) (q (w 0x279a1a1c0290c5a 0x37843ae45df8a92 0x22da38ec01b100a 0xcb46f586ff06f2) (w 0x177c344867f08d2 0xd0e014834309ea 0x1cf427a81c30a45 0x1cf600d896f10d6))) (q (q (w 0x242e2bd8cdf0cb9 0x37145ae8dc70a45 0x6c29149318036 0x3a2a4a6c4531297) (w 0x11a44a681bf0972 0x106c65641bf88ca 0x1e3442b8599027e 0x1cec3be881d036e)) (q (w 0x23f4527862f037e 0xc2c1c9862b0cba 0x6c49883050736 0x11a4318873d08ca) (w 0x1a04485837908a6 0x173443741bf8d06 0x4fc3158e728d03 0x20143be881d10ae))))) (q (q (q (q (w 0x23f674d85228f1b 0x6fc1ce83970f1a 0x11a4318801b06f2 0x23f461441bf88a6) (w 0x2543808bf90d6a 0x6c229806d011e 0x19540af8b008d6b 0xc2fc415f884a)) (q (w 0x57c00286ba8bf3 0x1ad436585f9084a 0x336474f85a30c5e 0x233401985df16ba) (w 0x11a439e846108ca 0x293c526863108a6 0x33620afc1bf0c56 0x57c232897d0bc6))) (q (q (w 0x6fc22984690e7a 0x19562d78cd882bf 0x17e410c8bf113dd 0x177c76b8e9f052e) (w 0x195431880990c5e 0x18bc59046b588ca 0x195435a85df1752 0x1cf423281bf02be)) (q (w 0x1a220afc45308d2 0x38b439741bf8bbe 0x18ac13888cd19b6 0x233401946b58c62) (w 0x16ec2f1825e8d97 0x19fc18286510d0a 0x257212fc0990bbe 0x97c36586b50bbe)))) (q (q (q (w 0x18c439e815f037e 0x1f3a0afc45308d2 0x177c4ae8cdb0c56 0x6fc12f88cd0d96) (w 0x18c439e815f09ea 0xd0c23484530036 0x125a014c62d0052 0xacc638415f827e)) (q (w 0x97e0d38ae6837f 0x22621a1c3a91bdd 0x9145de44979d9e 0x107c37182368ca3) (w 0x107e11e8dca846f 0x19fe66782df1b3d 0x38e235ac4690bd5 0x6ec29146e38c6e))) (q (q (w 0x156c5a789828e03 0x914715829317ee 0x20c01a80b28ab7 0x24dc3db8e0a8e7b) (w 0x387c4c689368f1b 0x254449b47b79a5a 0x68c3cb898d1a5a 0x1edc3cb47cf86aa)) (q (w 0x21140e081af0eb2 0x6cc3e787588f6f 0x233657888428f9f 0x1de247ecdf10269) (w 0x1ede1aa87cf0f6e 0x42c0cc815306a9 0x1f3c0d587968f9f 0x1cdc54687b70e6e))))))) (q (q (q (q (q (q (w 0x1edc39b89f30f6e 0x26344b18a988f9f 0x6ac3ac87790f2e 0x1f3c1aa81bd036e) (w 0x2c1a3dbc7b70e6e 0x44449f47cf89ea 0xd7c2714037806e 0x6321afc40716ba)) (q (w 0xc241a5440780da 0x94096490b8cb6 0xd405a80b302d2 0x24fe1ca8ea49263) (w 0x5da4a8c5770bd9 0xb420c417781aa 0x265e3db852292c7 0x269e0f081e50581))) (q (q (w 0x1acc4dfc45d0a45 0x246648c884293b7 0x37ba4f3c7b71855 0xa8c12f49f39a2e) (w 0x34b44bf819a93f3 0x13f44cb497f9906 0x18ac4b9871294bb 0x1edc24d866910a2)) (q (w 0x210a537c8430fce 0xbbc4674a8d9ce2 0x34606882ea9533 0x37ba558ca8d10a1) (w 0x17cc3234ab59966 0x15bc1e282ad0552 0x1edc05d862b10a6 0xc6418e884b10a2)))) (q (q (q (w 0xd4c42585c91bde 0x200442886330dc6 0xaa668b801b007e 0xab651085c91519) (w 0x213475e85c71bdd 0x200419a82ac8be7 0xab6154801b1a2e 0x1942546c2051ab9)) (q (w 0x17c415685f30f6e 0x29bc00d8d170552 0x6343cb42a9807e 0x6c2e38918855b) (w 0x29fc5cb45f39a2e 0x6c3db8b950c56 0x914149829b1a2e 0x213415481ed007e))) (q (q (w 0x36d248cca6f0be6 0x91414985d514c2 0x213415481ed007e 0x24da55bca6f0be6) (w 0x36bc3418bf9012e 0x298447282450b36 0xfc5378ab71232 0x17cc42682a903da)) (q (w 0x4dc0ac82ac8553 0x25cc32842ad8f6e 0x345c2f9884d0552 0x1edc01f8a6f0036) (w 0x17b4222856a8553 0x15dc0fe8445852e 0x3b1a2f9c9831c56 0x1a1a48cc2970bc6))))) (q (q (q (q (w 0x292a537c39308ee 0x9145264ab78f6e 0x2ade55b88009597 0x2462580c62518f5) (w 0x2b2c04c896d0ad2 0x15a422849198b72 0x10409645698522 0x30b424c856917de)) (q (w 0x213c47a878d12e2 0x1a240f089c30552 0x2ca448c803f0726 0x283c18483070d12) (w 0x17cc1c98625190e 0x213c565834d13e2 0xc42020c03f0552 0xe4c16e862301ba))) (q (q (w 0x17a44ff85bb0be6 0x8142af89370bda 0xdc21a6c9c31092 0x24dc1c982dd055a) (w 0x8ec03680970be6 0x1041a68293052e 0x213c32089c31a2e 0x2adc14d803f0552)) (q (w 0xab66738dee8083 0x3af400d8d170082 0xfc154884f1596 0xd3626c865c8083) (w 0x18b468b801b0559 0x2b2c75e804110a6 0x106154884f007e 0x30aa2b4c54b1441)))) (q (q (q (w 0x3bfa2f9c29b1a2e 0x23d6320856d12e6 0x16842f1844314bd 0x17ca48cc2450b36) (w 0x17ce35286410f6e 0x17cc47a89190bd9 0x17ce154884f007e 0x23d62f48e071901)) (q (w 0x1e3649f8b4b0f19 0x20043db829b1495 0x246450d88f49233 0x1904154884f007e) (w 0x21542f988550d4a 0x1edc4b989e092e3 0x2644f8cc730c82 0x27b44f84a1b90aa))) (q (q (w 0x1de450d82970a6e 0x2d5c32088550f1a 0xfc154884f0dce 0x2d5c4c18c810486) (w 0xfc11d82a9109e 0x35f42f989711232 0x14de02088550ad2 0xfc1228ce713e5)) (q (w 0x18fa2b4c8550d4a 0x21122f9c5370c82 0x11dc2f0865d0512 0x212462a859b190e) (w 0xab41228e2b0536 0x1682144c853109e 0xa5468885ed0886 0xaa44278d3b1a7e)))))) (w 0x1e3412282ac8f1b 0x200400d8d170512 0x10433d82a9007e 0x1062f988530a6e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961887142624318423302241),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(12,174242850776866923076974242088860648726542),(13,129),(14,98531513050719486512644168),(17,569517707961641409315949715604),(20,139104932995288),(25,11677450286),(27,824251650810216583),(30,5132048863735432946818898486771743),(31,117660227911766),(32,8929242062851168133206),(39,8965964399368870273158),(42,96768768655499),(43,114362834010251),(47,74962256289190918019350625),(60,74961887142613322904313953),(63,936835043887767688),(79,626472622208523650349258932396),(88,125904685375521),(92,1139543210836074669),(95,282270278373146871828672757766),(96,16617236416925606785221221818539524102),(97,544999334170386488),(98,4722911444265227984913),(103,133055739748507),(104,1089987120515678387),(113,134700644655253),(115,1012654900665982928595003195398),(117,168798665395774055638519414805783537401862),(121,117570471175457090184601610),(128,549916578125628597215060713394414268252194),(129,1035945572442398854),(132,7969961800084342595720),(138,6752197464743073595478),(146,6936818045462168944774),(160,117570471193471488694116358),(162,517946946456313882),(175,3948013092329243402269),(178,9135411188751258165245873797788206449078548275226),(187,8117274542246364078220),(189,9335043388333347782801),(195,74962403921718345767469234),(197,279240771163602966),(198,279240771163602958),(199,279240771163570190),(200,279240221072211982),(202,716157013416091783),(208,86871888756769),(214,1058472370631991435),(218,8855139800492855271457),(223,1085470876840091821),(226,6936818045460759527558),(227,10847144907794660253719),(229,67077927485475),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(247,122406174417886809864421391),(251,1468229558448218118),(259,119309226336310),(260,69519064343934264601337886),(261,1035927981128999046),(262,1035927981531652230),(265,599210131327383571590562439182),(279,517946396431851546),(282,9335174025162094452920),(283,32039338462682140754927626),(284,6044430440735662447284741625708582),(287,563017027590373402),(293,9150287688078612226075),(294,8634112172070593200299),(295,1053937981860438154),(296,1053944578930204810),(302,6715331001493094449206),(303,576490992094666777),(310,9298240007368015487118),(314,4612095878432226017311),(316,34088149114895),(321,1139544311153205436),(322,73145878858448118838509682),(323,8928940290338106515570),(327,1085463728604979342),(338,508932599234945041),(340,117659958911062),(353,131953275027600),(354,1058442130840871051),(357,1139543212648169648),(359,1085489020795486384),(362,8633913996643820191879),(363,11289920815357093109778),(365,139102986346675),(368,9335137998014611153053),(370,7932924206644854997131),(371,9003105586046356021395),(372,4243188036150737166358),(373,1089971177462849682),(374,1089973376486105234),(375,963870386419859479),(378,68915671633582329186009230),(380,465521978620906287563681423374),(381,61357486868970853215559722),(394,69521130730605173451858054),(401,10603716638),(404,7896030718497435869326),(413,1000292125918045151112928165917),(417,70376932360239),(422,75264635327079107953885337),(423,56524034381555443589898378),(424,41210936217144999832746000981840109600),(426,14362820694),(430,129207985717422),(431,626472621691911222499583951005),(432,4722911452512169230353),(433,549471593488007194),(449,4612231017210392829981),(452,579403091215366856953171738656),(455,2515266397298923014271456770277404),(464,76473450479738993235148974),(470,9335174030106943537182),(471,409860003831472142),(474,626470806790395641032617558130),(475,569517102945257196904988704902),(478,136905037275306),(487,14499591248083033849922),(497,788217355763269766),(498,623996742093032377856596467912),(499,194621209395299),(509,8670811988390866698375),(514,132506990485703),(515,644048833722179610),(517,837756400364691489),(518,8929215042900993204338),(520,132506922918027),(521,74961998034774438123348116),(523,936848789326848142),(527,1058442131310518414),(531,38690127670121315522838554),(532,309521584070648515997811310680),(534,1427417854162500322854617336213607913999630402),(535,68725987016733),(546,72846340961487379557114022),(559,277328795044833385046067396624),(561,8892380109248801398926),(565,1085492868750647441),(567,86871888371745),(569,842270998598467723),(571,134702725243050),(573,5756041752418271895585),(575,86869673861150),(577,121510397894802),(580,544983387359035423),(581,8928940284290255675506),(582,10201727009),(583,111063963394187),(584,6899798441129268748321),(587,138553901146214),(589,8188207151),(590,6789163014883785252999),(594,8892267487368790024334),(598,716158662683549838),(599,48384350765126),(600,48384350765078),(601,48384350666774),(602,47834259308566),(603,124807925784691),(604,10671562887),(610,7896044216647773003834),(615,123314123386405014953541657),(617,2434136767347830231678982132613144),(618,1121521666105204940),(620,1121521666105114777),(621,1026940026482163865),(629,549489738181656650),(630,414381199000682522),(631,1053968767246000158),(632,549489738181591066),(633,549489187821797402),(645,16913244361),(647,517972787932577842),(648,436896998114123801),(649,5571353593511147724826),(650,517964540790104138),(651,481935193410887691),(652,1115155692148655240816880581105804543116034058),(655,72846451628415734097707150),(656,576514084792107040),(657,576514084792041504),(658,576514084523606048),(659,136351925100664),(662,16242262243),(663,436879402505281550),(665,15705358563),(666,1859799),(670,963870381855465495),(671,2535581007851665260734022372622370),(679,576527829425438767),(682,4464621033075656671270),(685,4888642616122358569327925799542870),(686,1049453075944235176),(691,133056142303399),(692,5111736737222538974210603267072086),(698,1085497268072161425),(704,1080992019110232232),(705,1117020816129196200),(706,1117024664621220008),(710,1080957379728769073),(711,139104395927753),(718,6899793937529641377825),(722,4612235521361185693788),(723,544988885387018265),(724,4501528034770401583191),(725,1035928530012168315),(726,1121528812326690992),(729,549471592951029786),(734,111611101716619),(735,100615985438855),(736,1094506661450473502),(737,1135037413930401964),(738,9298240006267967209642),(745,15053047628335269330990),(747,806211411226935378),(749,563016481593065531),(750,316949526463956654768890773536),(751,1139547611366039761),(759,8892393620597372199057),(764,1035945572710858891),(768,1089973375009251358),(770,4612235521360111566877),(772,56826413369817162244677646),(775,76473708761179824573751496),(776,15053083660431359901748),(777,1085496717645291693),(778,9150427321111833264248),(786,139104060121269),(787,9150688575525389566132),(788,1117027414004367540),(801,36876702128283715625492562),(802,770176012641493006),(807,8928787144307517358112),(808,71031291772843339081515040),(810,76473450479740094089068732),(812,9187577554574280925337),(823,1053944579600900150),(828,1094492364644991023),(829,1135040161366630486),(831,581900431904289392926215250055),(832,128650310377568),(841,132502896590993),(844,118205889552480),(846,72846488431799445792161824),(848,1139542662825058485),(849,2287607951916737445905),(851,138555110064257),(853,6715177859310191861792),(858,132506990280849),(860,14351864145614343323654),(861,1035945575596540038),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,131953878589552),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,12215238702),(870,7674750842310646415500),(871,16175112400),(873,2150183021712667094620374800023562),(874,96218677321867),(875,14462751817976563679278),(876,3187043),(877,680106769611423799),(879,11031603344631304355874),(880,9187505471138766872729),(881,133605024776249),(883,127005405601927),(884,70376127029307),(885,75264524664632914107613396),(886,80273610948675),(887,576527830096527407),(888,3187015),(889,9150639005139001606187),(890,14942313105852063088706),(891,15052993570294320398402),(892,3285347),(894,37783433413509930180894779),(895,10604380193),(896,576514084792041501),(897,544988884917157919),(898,576523981403512891),(899,118208171483271),(900,711649014735487006),(901,1035908187906162790),(902,9335137998564903846064),(904,914293952449568855),(905,62126165450784),(906,968370137823649937),(907,1089951383434608754),(908,1080944184179867760),(909,9298240006262598221958),(910,819738701508083743),(911,626470506366937860168507170961),(912,1116972981198831736),(913,1053922586415644778),(914,130307833077937),(918,68723436617776),(919,8188182590),(926,7674638264415126954119),(935,684627416971264024),(952,391843406298734618),(967,623991297536010052495511093277),(981,9335151511563211866289),(982,1139543212648112304),(984,819735405792378934),(985,6862891409742542340128),(986,414381198463688735),(987,14362001441),(988,544965794837422121),(990,131953073455153),(992,614091405917818391128955560033),(994,1090000867430719627),(995,125903880405126),(997,563003285842886688),(999,121502545149984),(1001,4722614206689821532177),(1003,1049465718582927530),(1005,6973445754703065645081),(1007,1135006073687965820),(1014,10671538321),(1015,111611974123661),(1016,626472622208528154501192302766),(1017,7895990143215137570841),(1018,87421510402193),(1020,579416089308092343225110610058),(1021,12214329398),(1036,1117010367815032890),(1095,76171477310752275358351477),(1111,34760712756848120325087279),(1112,125359158403281),(1113,13557637262),(1114,131956831797359),(1115,34088887451680),(1116,576491541783379985),(1117,4058747620858488348719),(1118,1117019161626460249),(1119,626466574443091730571835089033),(1120,409860003831472150),(1121,9150422816960100966422),(1122,6420237140058287759494),(1123,129206374768782),(1124,129206375014545),(1125,837722313356206107),(1126,7895782993026850930750),(1127,17594266599438),(1128,8855279415932480438384),(1129,8855148803293056737310),(1130,576527830096863294),(1131,66524144877606),(1132,623996742093032377854448730280),(1133,1026940026280878283),(1134,1026940026280788110),(1135,1085492868750590150),(1136,125358554357905),(1137,138550679920694),(1138,1058448728514674830),(1139,33249260347934903160397866),(1140,69520134529876093897367686),(1141,4722875423716157022240),(1142,1080949679992873053),(1143,3579078225698459410463),(1144,1080949679992578107),(1145,1080980472493310064),(1146,623994626214584604382704558250),(1147,8670739917045080899614),(1148,131951059410991),(1149,15704998011),(1150,594276507382172844923626356872),(1151,131957100691567),(1152,1026942225639637192),(1153,138548934877277),(1154,517963990832963654),(1155,4243142982560129671193),(1156,114362766712991),(1157,1103501218134016168),(1158,6604722601792438943887),(1159,9150670556728431083718),(1160,896295497529737232),(1161,1094477525801844870),(1162,71031291808897980798419078),(1163,1026919683100868776),(1164,963870387694674006),(1165,8375664084311025746090),(1166,1085494518286459016),(1167,132505581207753),(1168,128652524994593),(1169,549472143847866410),(1170,1139543212648366288),(1171,1139543212648317130),(1172,576493740873744415),(1173,1139513522008596634),(1174,118208171548814),(1175,118208171557017),(1176,534852967607865303783185719431),(1177,4464630027627574779929),(1178,11745353882),(1179,963850593868234838),(1180,1139543212648267893),(1181,11745353878),(1182,12550848575),(1183,7896057746692873887830),(1184,576493741612072992),(1185,4243142982560129671199),(1186,614091105974093065720967069838),(1187,16912957563),(1188,6862891391048831197206),(1189,53332488618016),(1190,114905475416096),(1191,80273610948698),(1192,1085494517749383337),(1193,1080963428250878096),(1194,1134987379708313724),(1195,80273610948704),(1196,6862904954082770862138),(1197,56826413405859704702500895),(1198,1139544862318485724),(1199,74962293209726508034818248),(1200,1026942225639669902),(1201,70125667467947568205463687),(1202,806178421851078678),(1203,4612235524110098907218),(1204,8053997654),(1205,132504641192071),(1206,111063963394207),(1207,16980418780),(1209,1117010367546572857),(1210,1117010367546597430),(1211,136351656443961),(1212,10671595659),(1213,12550660235),(1214,96768768688287),(1215,64684431147822691342467158),(1216,563016481593065532),(1217,963869287847886934),(1218,14315123807345938333762),(1219,16980418748),(1220,96217939001483),(1221,87421510426771),(1222,102815008759955),(1223,842260551895662682),(1224,1058448728581857446),(1225,788217356300238987),(1226,842269348257251467),(1227,7895782977632480182352),(1228,1058472370632261837),(1229,1062978718233223343),(1230,96217939001494),(1231,1094504467595583658),(1232,1134993974026280990),(1233,118211460276366),(1234,4501523518525920698394),(1235,131953543487662),(1236,1080992564033478686),(1237,1040432130981970062),(1238,1035914782559707169),(1239,138548934582331),(1240,68727195156542),(1241,1089973374874959933),(1242,87421510402183),(1243,8634112134683976319087),(1244,121508115734677),(1245,1139513522210095258),(1246,1053905541636317280),(1247,4722875442960026304529),(1248,842269899086880907),(1249,102816149790859),(1250,4058499894839288782862),(1251,9150670557827942449320),(1252,4722911452513444487200),(1253,846779546565255338),(1254,132505715417264),(1255,131957100232815),(1256,70728027219216661935603818),(1257,513463689807577113),(1258,128650310320175),(1259,128654538301536),(1260,16912711773),(1261,508960090381090833),(1262,563016481593032760),(1263,127007552815239),(1264,562984042040131613),(1265,4612235524110098858013),(1266,1058472371437617291),(1267,74961296842296063217352752),(1268,4722911482202070376473),(1269,76171219020309195453202601),(1270,1053951176201199754),(1271,128656149168266),(1274,102265051635847),(1275,833263249520951440),(1276,4722875419867262214169),(1277,950326599370039394),(1278,1053937981860438171),(1279,132506453704913),(1280,1117021357562339383),(1281,136354944974934),(1282,65288746528713412862705809),(1283,65289669010057027776749704),(1284,129207784136843),(1285,129206576095371),(1286,7651246166),(1287,102816753819802),(1288,1103452285570842680),(1289,752161617823416390),(1290,1085495067169652879),(1291,2028404386284037923462673126735878),(1292,752164363649351735),(1294,9298275992726473170974),(1295,6899798441129872670736),(1296,8053899350),(1297,16710942806),(1298,5276264235128024588330),(1299,7969817698090674757768),(1300,7651115062),(1301,6309281903255692124174),(1302,463901001410535438),(1303,114359343890567),(1304,4612235524110098776114),(1305,4464503913093844484121),(1306,4766930814040091064588401508540555),(1307,8633913992245169733770),(1308,614082943732089349876553842720),(1309,797207506949996576),(1310,851250702478409760),(1311,70376462598203),(1312,8486322025257252348046),(1313,136349642858551),(1314,73450656103665879947215002),(1315,7969817691493336531089),(1316,68727060914238),(1317,66524144861216),(1318,1139543212648317098),(1319,16242229475),(1320,33249260347934903093248014),(1321,10671538311),(1322,517946396499173414),(1323,4501523521823851372599),(1324,96216797241383),(1325,1053941280395296874),(1326,64682254152764727898013725),(1327,1058448728581857422),(1328,2040035),(1329,1859767),(1330,1117027414004408500),(1331,252231819058208793),(1332,544965794837291033),(1333,68916704763853643288092819),(1334,517946396499173398),(1335,1139540460647653546),(1336,103915594293390),(1337,96218677321870),(1338,508960090112655377),(1339,8633913992245169840270),(1340,1139544862318485692),(1341,563003285842771994),(1342,1085497268072218825),(1343,851250702478344224),(1344,87421510361227),(1345,87421577486478),(1346,118210050646163),(1347,1094477526070542490),(1348,139104060145757),(1349,8486466091509342396455),(1350,127005338452103),(1351,544969643799085081),(1352,1103503417425625244),(1353,563010433071145022),(1354,67623992098848),(1355,57128644878783260614418486),(1356,64684246675877797279555598),(1357,128655075270710),(1358,131957099815024),(1359,3210012709596625584153),(1360,562982392370028570),(1361,391843957598208031),(1362,563003283695075360),(1363,544969643799281696),(1364,76473487400253688770855081),(1365,16913350779),(1366,284759458443721495151372623899),(1367,72846414644858892733243558),(1368,8929187972371807125566),(1369,414381198463688733),(1370,64684246747922203218395222),(1372,436897548205604886),(1373,13959913611),(1374,414381199000559647),(1375,128649974259743),(1376,139103993348301),(1377,114362498146449),(1378,544999334170386520),(1379,436896997308817433),(1380,716158662482206859),(1381,9335137998015013806255),(1382,4462635249165255837419295248351370),(1383,79171347496993),(1384,391843406298734606),(1385,10603937825),(1386,8928908745346887942176),(1387,86867928891425),(1388,128653464518689),(1389,1040428282691068039),(1390,4722929486155286315037),(1391,86871888314401),(1392,846779546028318867),(1393,544997684231815238),(1394,86871888822305),(1395,576490992094674969),(1396,1026919682631098536),(1397,562999985160208413),(1398,4501442453182267760666),(1399,8486322025257252274310),(1400,576529479162880062),(1401,128653061865505),(1402,1085466478122246234),(1403,109412078436487),(1404,1135009371282956318),(1405,13960298631),(1406,1035945575999684808),(1407,1116992773615460380),(1408,9335169527061367193785),(1409,914299450007707730),(1410,10604478497),(1411,53332488683552),(1412,76473450479738993033724076),(1413,576493191654801437),(1414,4501442453732627988506),(1415,3357699264821437128733),(1416,14832705692),(1417,136351656902713),(1419,1094477525197996179),(1420,4501523517975896342554),(1421,846779546229530781),(1422,16913416315),(1423,15089999657227509891106),(1424,8634112172069787893931),(1425,73449918233902931833602182),(1426,72846488431803294082859040),(1427,4722803382066648186909),(1430,623994626214584604382704558251),(1431,436899197137412125),(1434,85768417263649),(1435,544983389170819097),(1436,544965794635972625),(1437,1139544860908806301),(1438,1058448728716075162),(1439,792729753094414482),(1440,1103448986633388114),(1441,626470506330026353220102545490),(1442,72846488431799445792153632),(1443,576522878737309728),(1444,576523981604872254),(1445,846779546028187787),(1446,132506654679185),(1448,1139543212648267957),(1449,9335169527061367455956),(1450,94018647244934),(1452,53332421574685),(1453,6899875013319594303622),(1454,1139536064882999453),(1455,74959156740737793943404575),(1456,1085463728806281351),(1457,1139540462862213293),(1458,4722929499351238410332),(1459,5313238806760970903584),(1460,842273747041968275),(1461,9150666052577034363022),(1462,96768768655495),(1463,819754099772031030),(1464,936828446616649777),(1465,1089975025887764626),(1466,73146911988722182323912850),(1467,8929066404872709161106),(1468,1139543212648243401),(1469,4464621029226963197977),(1470,21270163250965454503833656164096737346),(1471,14361845782),(1472,1058449279075721355),(1473,9335137998015148269772),(1474,1022419930287661190),(1475,1058449279075852442),(1476,4722803379867624931353),(1477,65289816507438526236926088),(1478,563003285104230429),(1479,132506923581645),(1480,1139539913106481325),(1481,1139544860908806325),(1482,1139547609687875765),(1483,8929070911221921120426),(1485,48060594291948071934803992),(1486,544997681010171936),(1487,797232803033186448),(1488,1058448728715944075),(1490,6494033123002691993736),(1491,576490991624912913),(1492,1139544862318100653),(1493,10671571089),(1494,125359158403214),(1495,842269349062525062),(1496,9335151509363786195153),(1497,8707921674062834335944),(1498,80274080784430),(1500,576523981403512894),(1501,1121528814205870288),(1502,56523739193092021818949664),(1503,9335169526511544508630),(1504,64383048328715367900954771),(1505,4722875423716425334801),(1506,4612231017210728382493),(1507,1058467422225785007),(1508,13288857739),(1509,3357699267022003896351),(1510,837769594638655542),(1511,52896777140706607632973856),(1512,4722875423716425457696),(1513,14315123789751940145186),(1514,1058448728581857425),(1515,122407096840658888262115334),(1516,851283146058317978),(1517,102816485294234),(1518,1085497815613186190),(1519,1058449279075868826),(1520,8855473083357954695207),(1521,1040440927074992270),(1522,114362498277535),(1524,6899902026121131114550),(1525,9150670557827942441133),(1526,9335043396029929128083),(1527,96768768655505),(1528,109413622153383),(1529,1139531664621707437),(1530,1049465169229701254),(1531,1040428282691272873),(1532,103366643761299),(1533,73148867100368275818135599),(1534,3357586662186302021646),(1535,8929066404873044705419),(1536,118211459817607),(1537,6899906540717217235082),(1538,5313207278264977317920),(1539,1053928081825996833),(1540,1103514961828012178),(1541,1049399193229869094),(1542,6309335972843526832202),(1543,103366643671197),(1544,508936997617008665),(1545,83569326628919),(1546,4722645739035582267417),(1547,1135011021960085660),(1548,98416425255046),(1549,16241279009),(1550,62125561430030),(1551,752135226322731030),(1552,788210208669253766),(1553,968361341193633882),(1554,83569394008097),(1555,118208171458695),(1557,614082943732089349876553744416),(1558,1139544860371943580),(1559,131951865233441),(1560,9150665977250756026400),(1561,136350046027809),(1562,4169459590705384341518),(1563,963870386017198219),(1564,100066161770529),(1565,1035927976296177703),(1566,76169041809058652980764698),(1567,72846267097936696846835846),(1568,716156463526002778),(1569,716156462922023002),(1570,127007552954503),(1571,4722645739035045396497),(1572,10671571079),(1573,128657693171850),(1575,96217939026059),(1576,623996742129952889802278699058),(1577,136905372827849),(1578,129207784546474),(1579,846779545692659851),(1580,4722875422616041291807),(1581,102815008792726),(1582,1085496717980573866),(1583,7674638245172531699743),(1584,1089970077414260850),(1585,8412526042313250930856),(1586,837768498281513018),(1587,98967590600794),(1588,96217938993287),(1589,13288718411),(1590,128653062004760),(1591,846779546095444138),(1593,12215107647),(1594,80274080784414),(1595,810742502202261534),(1596,9335169527061300076717),(1597,9335169527061367193780),(1598,846779546699489450),(1599,12416393279),(1600,9298244509318241452204),(1601,842260551761551502),(1602,34760196392146287500435482),(1603,102816753819818),(1604,101716571013289),(1605,76473708761182573486997692),(1606,76473487157030168680571050),(1607,9335169526511208620205),(1608,1139539913509134509),(1609,1139539913509036205),(1610,788217356300238983),(1611,842269349196808334),(1612,837753100084658209),(1613,824254950485975175),(1614,716157561896435770),(1615,139100771573917),(1616,563017031751680062),(1617,1139543212648366256),(1618,118208171581587),(1619,6457076578413041164321),(1620,544988887132012576),(1622,414381198463688730),(1623,544988887400448032),(1624,9335151511563211866284),(1625,963870387493060671),(1626,1139547611231781052),(1627,9187325328253854843050),(1628,8486321992267675230262),(1629,71032878246906568029356166),(1630,6789099961190064480392),(1631,56523849801488973494083598),(1633,549472143847800858),(1634,100065759191064),(1635,1058470170803527855),(1636,623994626140594960057253593254),(1637,91819892392071),(1638,8670811983991746445447),(1639,8670811983992216232071),(1640,792729753027223687),(1641,463043982848657011876903919646),(1642,96768768532615),(1643,8892141388779454971934),(1644,9335115476167445512380),(1645,128658296397871),(1646,1085496717980590253),(1648,716156463526002742),(1649,138549069307934),(1650,8633913992795529773222),(1651,1053968771004096598),(1652,8892141388778314014750),(1653,7969898747490334834833),(1654,2596388617443686728443721152725023),(1655,133051511169054),(1656,1121528813870096557),(1657,4243192539750297198647),(1658,1139547610761617589),(1659,25840603807761),(1660,67077592064062),(1661,53330005327897),(1662,9150548930945954291766),(1663,1117024664621293736),(1664,136353804386393),(1665,316941969865882273801390252057),(1666,698125018559299658),(1667,1089954680358510679),(1668,626472622208523650349258932401),(1669,127004197142558),(1670,128104850071694),(1671,128656350494858),(1672,9298280541963685331113),(1673,576527829694210110),(1674,6936818041062713122950),(1675,117659958689855),(1676,918845935957803149),(1677,972878684850552855),(1679,7969822201690302128264),(1680,1765467133854670854),(1681,9335156008563756302517),(1682,1116946039942357079),(1683,9187397382547679944840),(1684,68723436552224),(1685,517963990832963606),(1686,87421443252359),(1689,824252750724522122),(1690,563017031415988284),(1691,4722803382617142591520),(1692,495422350444281870),(1693,8486322025807343861928),(1694,4722803382617142657056),(1695,8597218666330316988586),(1696,128106460790951),(1698,130305752514731),(1699,85765866643483),(1700,16175112368),(1701,68915671611059932532818076),(1702,100615985537171),(1703,70730646913609444308893830),(1704,579425459516180490733518667910),(1706,71032730677460326759514268),(1707,62869382044766838754787354),(1708,247715573772001294),(1709,995365892903272480),(1710,96218677297287),(1711,132504641331335),(1712,96217938968721),(1713,6752296548333794738314),(1714,131948845293658),(1715,96217066496030),(1716,8117274542246028517515),(1717,4058499894839288782865),(1719,78617229123606),(1720,9150675058121249792105),(1722,1116991675178483832),(1723,8855473107551103574127),(1724,1058472370631721099),(1725,1089988764011003926),(1726,9298249001915302977622),(1727,711654513434615946),(1728,1058442681200779430),(1729,576491541783322641),(1730,8892393622247847624847),(1731,103366643605651),(1732,85222285762590),(1733,1139543211641249949),(1734,9335169527061702738093),(1735,86871888846983),(1736,124806650757288),(1737,8412557571359201657000),(1738,1026919682631073959),(1739,4501523526773063172146),(1740,9298249016208954138736),(1741,7490224873471770607772),(1742,1058449279075877039),(1744,8928737574470683975702),(1745,6789226075724801294471),(1746,8929246549407895470222),(1747,136905372278929),(1749,1094478076094898346),(1751,8670987630975357599883),(1752,16242204855),(1753,52896334436872588398510110),(1754,9298240006267967250602),(1755,4243188036150669795353),(1756,128655343706227),(1757,53199193135121246081597470),(1758,846779546565165203),(1759,76472970706746196960116876),(1760,977396026695229472),(1761,5132046385739734056614862401945740),(1762,98967590600800),(1764,9150422813660022513722),(1766,711654509138894875),(1767,67077793103919),(1768,810742502202146832),(1769,1035926881885814886),(1770,9150620988537844391975),(1771,132506721845393),(1772,391843957598109727),(1773,549472143847866394),(1774,98414411309094),(1775,36573806464468972835561497),(1777,968367938397724810),(1779,131957099716704),(1780,136905438937190),(1781,1294399),(1782,8928940288138948984946),(1783,70376932360254),(1784,1080965627274182828),(1785,72543223806133316550246540),(1786,1085463728873529489),(1787,68916926120267930039124104),(1788,792729753027199111),(1789,644064778452729887),(1790,623994927707701334441653354552),(1791,842269349196734606),(1792,96768768655375),(1793,66800826086393288456257672),(1794,117655999504470),(1796,95667712679960),(1797,846779546430816403),(1798,102815008792721),(1799,4612231007314721300512),(1800,87421711753363),(1801,127007552839815),(1802,96217939001489),(1803,139103993176234),(1804,66498631664601462463430801),(1805,96768768688267),(1806,100617126535303),(1807,87421711687819),(1808,1089933785946120219),(1809,1139543212647907473),(1810,1089938737439580207),(1811,68723436617760),(1812,623997044324487282614945054891),(1813,8892294512816187367510),(1814,16242262139),(1816,70376932360251),(1817,133056410091634),(1818,76473450448206100000374941),(1819,1139514622124294240),(1820,1094492369409720377),(1821,96217938968603),(1822,11745353755),(1823,132504641413265),(1824,963839045975851037),(1825,96216797290539),(1826,8929264525868018638935),(1827,563016477834666016),(1828,128651115626587),(1829,1139543212647850129),(1830,508940846511816736),(1831,133056410042454),(1832,12013789331),(1833,1116992772810154000),(1834,614073270923579870046956412960),(1835,8929264529717450252377),(1836,11677728831),(1837,601703543339235547127562600480),(1838,4722929486155488034848),(1839,9335137998015349260457),(1840,53330273763357),(1841,16241762427),(1842,1134986277444886544),(1843,711654513434574991),(1844,68915671611061580860604555),(1845,1053934131556204679),(1846,74960116142588953004081182),(1847,941318849084194848),(1848,576523981604741182),(1850,86869069840414),(1851,9297870614329553059870),(1852,102265185591326),(1853,53330072436767),(1854,8855473063568490938479),(1855,15704973435),(1856,9298248970028995846237),(1857,102265185853575),(1858,1085462628489371790),(1859,76169041687463665823301664),(1860,6863008500583537827867),(1862,6789217056979600720008),(1863,9335043392731394293913),(1864,842259452384034912),(1865,1139544860908789941),(1866,8255176763),(1867,8892389092256384262289),(1868,6789163011584847675537),(1869,85771571437601),(1870,9335137963375833579550),(1872,544992736026746935),(1873,6973711525362110013470),(1875,9150404814659709632569),(1877,1139514620849135674),(1878,1080962878159519856),(1880,9298244509318241558704),(1881,1135035756072149085),(1882,9335110972568959090888),(1884,544999333096521784),(1885,1026919682966642856),(1886,1089999767046414422),(1887,138554170097787),(1888,1053944577990287390),(1889,136355146326136),(1890,128658296496230),(1891,1053956675705643179),(1892,1135009369000501275),(1893,1135035759562022942),(1894,138554706968699),(1896,72539681526791032585560078),(1897,5829603520688892936218),(1898,1080947480969617441),(1899,626472924403031012769409671339),(1900,16241868923),(1901,86871619936289),(1902,102264782938136),(1903,133051108515864),(1904,102266796204086),(1905,9298275991627162722397),(1906,8486186877131357364311),(1907,846779545692659869),(1911,8929061863884383838235),(1914,9297969755651815989363),(1917,8855401009271242760281),(1918,87421711728779),(1920,3579078211952684802062),(1922,1067478468093370536),(1923,5829828728713110102049),(1925,102264246067216),(1926,131953677680751),(1927,5866771760855215292512),(1928,12282224775),(1930,76171182140359338062487722),(1931,1035913683047768091),(1932,6899888521919587336334),(1933,842273747645841542),(1936,4464630033127280664598),(1938,1089999768120082543),(1939,1135035764393869423),(1941,1135024762164027481),(1942,1053968769125048378),(1943,1053968767111782428),(1944,128658296397914),(1945,1135040163111460976),(1948,8707921663066107158703),(1950,126456320450662),(1951,1080990366889271354),(1952,131956831281248),(1953,770182610516664370),(1954,9150548929847785488473),(1955,1117024663345430617),(1956,1116994970424639603),(1957,1116958684795871261),(1958,896282853884354658),(1960,1117024664419237999),(1963,544997680473178137),(1969,4868241350068433632791428345151600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34d2144c91910a5 0xde449f87791c82 0x19ec6be828918de 0x18b442981e110aa) (w 0xaa44278a4f0ab6 0xfc020852d048a 0xa242d78a6e8513 0x14b4527855b048a)) (q (w 0xaa4427803f0082 0xa2600d83c28083 0x336423582bf0f59 0x260c30f8973164a) (w 0x6c65988490f6e 0x16bc343868b093e 0x260c1c982a9109e 0xce475c42ad807e))) (q (q (w 0x156e19a8aa68a6f 0x2ad22f9cb390e6d 0x114c4cb467b8082 0x3974421478d908a) (w 0x215442284530f6e 0x213423288490caa 0x1043f3867b0b9e 0x1e3233dc2a9109e)) (q (w 0x1de41cc885509f6 0x114c01f884314ba 0x2144702867b108a 0x1046598ab08cf7) (w 0x10465989e68f1b 0x1e342e8884b0c5a 0xaa442785ed0536 0x1e3633d80410fce)))) (q (q (q (w 0x37ba48cc7b71649 0x213475e89718b9e 0x24646fe87e70b5e 0x19ec0208cb312e6) (w 0x1e342b988530ada 0x2ac233dc2a9109e 0x32cc33d884b0ba2 0x27f2020c0410fce)) (q (w 0x18946438a0f0b5e 0x10600d80408cf7 0xb9c16f8483030d 0x1e3604b8df88907) (w 0x38ac6378243126e 0xb9c2d784831306 0x17b2173c6890d0e 0x16e41ee857d13fe))) (q (q (w 0x186c71586191092 0x186c4c18e2b0e1a 0xfc020884905ce 0x10431582a9109e) (w 0x1043db8e5a85cf 0xb9c1bc8d170036 0x120e3db8a3c85cf 0x1edc592846b0be5)) (q (w 0x11ac2f645f39092 0x2ce41e287370536 0x16e41ee857d0e1b 0x186442989730be6) (w 0x212440087b70c2e 0x6c02082a9109e 0x185e17387e71a2e 0x15f442487b70e19))))) (q (q (q (q (w 0x1a2421f884907ba 0x2a2a21fc7e70d0e 0x114c14d831912a2 0x61c16485231496) (w 0x190421f8495108a 0x16bc34484f50f6e 0x25a419a87e70d0e 0x6c68b84830be2)) (q (w 0x2004154884f0082 0x1044c186171c72 0x27f41b7443f85ce 0xe4c15689bb0907) (w 0x10421f81e105be 0xdc2156c2e7007e 0x25cc2f942e78906 0x32d430c87e710a6))) (q (q (w 0xe5c2dd8ba9037e 0xaa44278801055a 0x345c00d803f0082 0x1edc2bd8a38855b) (w 0x10fe154884f0036 0xb5c1f386f90dc9 0xc6418e85530176 0x1edc4f040bb83ea)) (q (w 0x1b8c49f877910aa 0xfc1568041087e 0xb5e01f893d06f2 0x10fe00d87b71471) (w 0x120e122863311b1 0x6c02086791199 0x125668b82ad10aa 0xcc0df848318dd)))) (q (q (q (w 0x213c1568041092a 0x345c16b803f0552 0xab42b48c6e8907 0x15dc42982d7007e) (w 0x15a624182a9109e 0x1f9c68b801b0a9d 0x213c2bb884b0ad2 0x2ea2b4c4830552)) (q (w 0x36743f3843f070e 0x15a434b8661109a 0x120c2bb884b12e6 0x1042f883531002) (w 0xaa442782ad10aa 0x345c16b856d007e 0xb5e31580408177 0x174447340bb8176))) (q (q (w 0xa6c16b8c2a887f 0x6c3db8d170176 0x18ac52588528177 0xa6c02088010f6e) (w 0x120e199831885af 0x1de22b4cb2d11e9 0xddc0aa88431e02 0x24dc3cb8c73108a)) (q (w 0x1b44e1897d1226 0x9141498295004e 0x10415680bb0ad2 0x1f9c16b82a9109e) (w 0x318a01fc03f092a 0xdba020c3950722 0x72436f40bb9646 0xf1421f82390662)))))) (q (q (q (q (q (w 0x164c57e423983ea 0x29842a1853312be 0x330c3fe42a98a6a 0x4dc1bc822b06d2) (w 0xb5e3168812855b 0x239459e802b1831 0x14ce6958802892b 0x113a2bec6a915b9)) (q (w 0x1eb42328593851a 0x2ffc3d845f387d2 0x185e31a811d0232 0x90c5ff86331481) (w 0x2643198d508cc3 0x1aec2e682fa8cf3 0x199c1bb822b1016 0x185c60c86791022))) (q (q (w 0x2643308495101a 0x14ca17dcbe9133a 0x204417d862d19fa 0xfc24a8ce10cf2) (w 0x267407286170cc2 0x15aa17dc09917d2 0x33fa299c6330a5a 0x18b42b585e51a1a)) (q (w 0x205454484f08c2f 0x4dc66182ad0702 0x16543fe8ee10456 0xc40189ed048a) (w 0x106c0158d5d126a 0x67404c802d08a2 0x2f8c57742ad8132 0x1743fc46798132)))) (q (q (q (w 0x264227844d0cf2 0x1fe402c89888dbf 0xab417d80990cf2 0x10c45e484248dc7) (w 0x26436f86e308a2 0x24d2218c2ad05f6 0x200c77084751a0a 0x1144408803f0836)) (q (w 0x2bbc33c86330c72 0xbee15682fb0132 0x91c3d880991505 0x66c156843105f6) (w 0x13f455942ad8132 0x10c609f85b285f7 0x16ce6948e431985 0x66236fc25d0331))) (q (q (w 0x24c61346e399c2 0xec0538dbe8dcb 0x1c362d7899a8df3 0x17ec30587ab18dd) (w 0x16ac2d0889b0a56 0xb244518a4f00b6 0x2fe41b78dab0e32 0x80409282031126)) (q (w 0x37ac54e8dee8b57 0x91447f87378036 0x80409288d10b56 0xe5c75645ab8406) (w 0x16ae0fc85ab0726 0x1c6429589fb01a5 0xddc59e82431136 0x2ee444d47799126))))) (q (q (q (q (w 0x37ac3bc83690b8a 0x228c6cc8f331ec6 0x18c431b8a63114a 0x3ab4182830b0036) (w 0x8040fc88831b26 0xc2e10188930b56 0x68c538806d1da1 0x1e8c6f583950f0a)) (q (w 0x1716185820111a2 0x228c45388ff1361 0x1de44ce8dea8ef3 0x17145438a4f0b36) (w 0x80c185826b04c6 0x804092426b8b56 0x55c38c412584d6 0xc9c1b7430b82aa))) (q (q (w 0xdba193c26b0476 0x23fc73845c580b2 0x18dc12286a71146 0x1c644308dbd0c62) (w 0x220c1938d930b8a 0x9ac2d581f90406 0x23446f58201024a 0x1cda092c201024a)) (q (w 0x293c6d789951aee 0x90c09286370c76 0x32241338eac84d7 0x494182c3050526) (w 0xc9c1b4899c864f 0x24c6f543279bd6 0xb8c1b287190532 0x9ac09283270656)))) (q (q (q (w 0x224c6cb889a864f 0x1c6404989ab11ca 0x1a6c13582c905c6 0x18f4427886108ea) (w 0x16ae09286371146 0x16ac2e2cc7d0655 0x1c622d5c327024a 0x9ac171836b192a)) (q (w 0x277435088a68d4f 0x2344263809305ea 0x18c43b38371114a 0x1a9c195832d18fe) (w 0x18f442785ab048a 0x18dc45188831bd6 0x314217ac327024a 0x26441498365013e))) (q (q (w 0x3424628409f8592 0xc9c04b88e4864f 0x1e8c0d583c28b57 0xde41b282990126) (w 0xa6c15a87430b56 0x27e16481df013e 0x99c134859b064d 0x27c756823b0526)) (q (w 0x18dc31d8a4f0c62 0xb6416482f5024a 0x6c13582e30e32 0xcac18285c4813f) (w 0x2d2204fc125013e 0x18dc45181258036 0x91447f889b05ea 0x11ca04fc63b013e))))))) (q (q (q (q (q (q (w 0x45c08d871911a2 0x14c38c4269813e 0x9ae04f82991936 0x1e8c6f581a30315) (w 0x9ac100830b0f0a 0x3941348377026e 0x24a20d1c09f16d2 0x1d0c00d87a30356)) (q (w 0xd3c03e829b011a 0x68c19282990526 0xd3a03ec09f06f2 0xdcc192829900a6) (w 0x1f604f807d06de 0x18ec0d1c8ff1bdd 0x34cc6f5801b048a 0x199c04f807d0486))) (q (q (w 0x91444d86371146 0x14f43cc407d80fa 0x20aa04fc9050966 0x26a46f74269866a) (w 0x2b42135cdeb0036 0xbd640887a51836 0xc164308149104d 0xc2e4088b9d1151)) (q (w 0xc965d0824916e9 0x271a193c06d1459 0x2fda1a7c1df0b76 0x2e0c0144473856e) (w 0x1716044892c8b57 0x199e2e48e571129 0x395c44a8d710039 0x1bc436c84c307ce)))) (q (q (q (w 0x221441e84c9130a 0x22a433384550802 0x199e2d886ea803b 0x2144350c4c30a41) (w 0x306c72b85208d4f 0x1bc619a8e328dd7 0x168239bc0fd1c9d 0xf123bcc423048e)) (q (w 0x3f425a46f18de2 0xece1d983228f57 0x3c942e48a4d1145 0x38b23fcc895149e) (w 0x200676c83991702 0x213616582231249 0x319a466cc9f1db1 0x3b7a473cc610cd2))) (q (q (w 0x18c445448f59822 0x304419f89199022 0x3b7c494cc1b0e26 0x23942b28a4e927f) (w 0xa5410b88e492a3 0xb6c1b74217848a 0xe6410949698726 0x218c58e869b1b3a)) (q (w 0x84e76c8e2d10e6 0x20045fc80970e2d 0x85c78087870732 0x218c58e869b18c2) (w 0x3b64716824510e6 0x25cc1cb8bf292e7 0x84e76c8b1d0426 0x1a6c10983930c11))))) (q (q (q (q (w 0x3b647168245163a 0x2042109c873035e 0xed41b788a91bba 0x2c740f28393172a) (w 0x23940f68245042e 0x3b64716821300da 0x324c6d28c8c8c13 0x1b410b86090016)) (q (w 0x9144438b1d0426 0x85a109ced91c5a 0x182676c8e2d0132 0x2c7476c8b9111cd) (w 0x1e9430489691c5a 0x2c7476c82450426 0x13f44df42139c5a 0x1d140e188cd0f0e))) (q (q (w 0x1f04304c7a50d1e 0x3b645a88b951146 0x21cc4318e2d163a 0x21ca4b4c7a50426) (w 0x20424b9c2130f82 0x18b444a8631087e 0x1a6c10980331c4a 0x265c4b98608932f)) (q (w 0x1e944398863163a 0x13f438046098456 0x114c1cc87870e03 0x228c2d7884d0d16) (w 0x1a3c1208ae90c12 0x221c7168b1d1db2 0x18264b4887310c6 0x21343c384530e01)))) (q (q (q (w 0x2e443458c610732 0x2c7476c868f0b5e 0x25ce43988631c5a 0x23345c8806b1be5) (w 0x1d145058e170112 0x38b458e845308ba 0x3b643d2821310e6 0x25a44b988a30c12)) (q (w 0x25a61cc8ee680d7 0x13f40dd806b0a45 0x1e9430489690f0e 0x218c58e8ed90d1e) (w 0x1a3c593406b90e6 0x21cc03581af10c6 0x1a6c34783c28c13 0x1c5a4cdc1af132f))) (q (q (w 0xdcc5fc8d8f1576 0x1824229899b06f2 0xcc7128ed902c6 0x1ac0c0869b0426) (w 0xfd4428460990e6 0x13b403684ab089e 0x2bec20d818d0316 0x21cc43181af0d36)) (q (w 0x2fe409b87170a42 0x3b641cc868f06e6 0x1e1c4008873035e 0x18240358453163a) (w 0x1ac0d7868f0a46 0x37c47344ab90e6 0x1da4099812f0072 0x62c29280e5024e)))))) (q (q (q (q (q (w 0x1a8c206832d0e8a 0x38b43478b91078a 0x1a6c10980331c4a 0x1e1c439806b035e) (w 0x49e76c8b1d0c12 0x15fc01d83ed0831 0x18a41ee8c610e2e 0x221c07080df01aa)) (q (w 0x24c405388fc89db 0x2fb40bc817f0e2e 0x24fc053c39909da 0x1174400840d0e8a) (w 0x1a242da85af1146 0xcc7168b910d16 0xe64439869b0426 0x5fe2298ed9163a))) (q (q (w 0x1e1c43184e9024e 0x2e2a093c4ab0c12 0x1a242da80a70c3a 0xde437080390d16) (w 0x20444fc83c30ed2 0x2c745ca863118c2 0x1a6c0198e25110e 0x3b6409382410492)) (q (w 0x1a3c1098e2d1146 0x12f4439806b035e 0x1d142298587003a 0x21cc4518e2d08ba) (w 0x6bc3478520803b 0x13f40bf8786814f 0x1ac431801d014e 0x2d444b9401d90e6)))) (q (q (q (w 0x74053ce2d163a 0x130c0888114803b 0x3184454830b140a 0x188c30e84a30a4a) (w 0x11343b48dc111c2 0x1a2c34485951252 0xa9403683790e8a 0x228c00e80190786)) (q (w 0x8ac1248241014e 0x389403581af024e 0x1a6c34782130066 0x38b458e8ed90d2e) (w 0x221c442883d0faa 0x2f543fb401d90e6 0x228c22e87451c4a 0x2c7476c84530596))) (q (q (w 0x1ae14d88731c5a 0x31842cd8bf7149d 0x36741c983970d06 0x1ac29140a7848a) (w 0x7427a88730d1e 0x21cc347852280d7 0x113208ac01d09ea 0x4542298127944a)) (q (w 0x1ac71686970b2a 0x5fe115869b0066 0x143466c8433024d 0x3b6434b803d1622) (w 0xcc03588871c5a 0x1a1c24f822b0d36 0x2eca01ec01d163a 0x2c744668b1114c2))))) (q (q (q (q (w 0x1e9400e88871c5a 0x127c0f08c7b007a 0x7458e817f0d0e 0x2c7400e80a7024f) (w 0x1e92109ce2d1db2 0x11743a2803d0f82 0xa960bf8873022a 0x228c16587ad19b1)) (q (w 0x29c0bf8cf5054a 0x84c5748b1d003a 0x221c7168ed90482 0x1a6c035868f14fe) (w 0x1a6c3478a7e82ff 0x2e5a152c06b0427 0x12ae76c840d8c62 0x5740b78085015d))) (q (q (w 0x2fe41b980390e2e 0x12ac3e089290ed2 0x318422e87451416 0x114c1658e631146) (w 0x74053803310e6 0x1a6c76c8b1d1c5a 0x1a3c29182a502fe 0x2be00e84f510e6)) (q (w 0x5760f281e10769 0x225421f82570471 0x1a3c1e1830b0c5a 0x22142c383530d2e) (w 0xbc434d803300d6 0x74053815d1022 0x38b458e80af1db2 0x1eb432a40a782fe)))) (q (q (q (w 0x29c451815d8596 0x2c7476c80af0726 0x1da2053c8871c5a 0x56419f81d11a5a) (w 0x11ac1b888a9164a 0x2ba424f83030c3e 0x1a3c0938687057e 0x29c00e88870d36)) (q (w 0x38b41248b1d0b5e 0x84c01e87a51db2 0x2c7471685af00d6 0x18b437588a8807b) (w 0x1a3c01e8a4d149e 0x38b400e84f510e6 0x184c2d5403d963a 0x3b6401e83971b1a))) (q (q (w 0x744438e2d163a 0x49c4d384aa807b 0x29c01e8e630582 0x5be25e865c815f) (w 0x2bc1cc8a91160e 0x13d44398b1d1db2 0xb041118df1003a 0x2be053803d1cc6)) (q (w 0x26e431d803700bd 0xcfc093876906e6 0xf0c1e2830b06f2 0x398c16080af1152) (w 0xcc01e88a3134e 0x21cc76c869b0d1e 0x76053806b003a 0x239a01ec06b132d)))))))) (q (q (q (q (q (q (q (w 0x16bc15b82b314de 0x3b647168245163a 0x293c546871680bf 0x1ae122859b0f8a) (w 0x2ed41da841711c9 0x114c22e8745056a 0x228c03585b7022a 0xde45ef8bf900be)) (q (w 0x741388245007a 0x21cc7168b1d1db2 0x1dea00ecc1b014e 0x6ac0db879912d2) (w 0x34b44c78e14807b 0x2c7401e873915a6 0x38b4122801d0cd2 0x13d44df406b9db2))) (q (q (w 0x14c60140a78d1e 0x1a241638c09042e 0x2c7403580a71722 0x9145fc836f17be) (w 0x38b46ce805f10c2 0x27400e86691db2 0x17e00e866910ae 0x25a4095851319dd)) (q (w 0x2c7434d8b110076 0x19a442b81371db2 0x126409a40a7803a 0x321c18080a707ba) (w 0x2f1c42d806b17be 0xad415888e705b6 0x19a46ce805f0e72 0x9141b78b1d003a)))) (q (q (q (w 0x33ba057ced91c5a 0x4bc4c780e50316 0xf7424c80af006a 0x321c1808bc7014e) (w 0xad415888e705b6 0xdbc09b805f0e72 0x216c34d8d9d17be 0x74334806b048a)) (q (w 0x17e76c8b1d1c5a 0x2182053c08b042d 0xa4c10e8ca31786 0x1ac122869b0d1e) (w 0x239c053873906f2 0x2c7402f8393072e 0x743348ed91c5a 0x1a3c02f83791476))) (q (q (w 0x239a02fc06b0d36 0x2c7476c8393072e 0x1ce4157886080d7 0x1ac10e80a71946) (w 0x2c7414d8d9d0526 0x38b4122801d0cd2 0x103443240af9db2 0xf0c1e28379067e)) (q (w 0x7840538739037a 0x74334869b0d1e 0x3b7c76c8e2d048a 0x253a053c0af00be) (w 0x743348053012e 0x29c0358bf917be 0x2be76c8e2d048a 0x364c1018a4f1925))))) (q (q (q (q (w 0x4542418802822b 0xb2405788e503da 0x1a6c053806b06de 0x74334885b163a) (w 0x3b7c76c8e2d048a 0x334733405f80be 0x1ac5c388e6814f 0x1c4a057ce2d1db2)) (q (w 0x1a6c02f803315a6 0x21840cc801d0cd2 0x2bc10f82251946 0x19a47168b1d019a) (w 0xbf417580cb003a 0x2182057c321065a 0x298c2cd40cd8e26 0x2c7447382410b6e))) (q (q (w 0x1a8a08aced91c5a 0x1a439c82c318be 0x31542d080850886 0x253c00f8a63149a) (w 0x1a6c019813700a6 0x2d1c430412783be 0x1a3c5318a4d02ff 0xdcc1bc839915be)) (q (w 0x19a47168b1d024e 0x1a6c02f8033003a 0x3b6416c82e3022a 0x3074430411599de) (w 0xd943188c7b0b5e 0x49e16c806d0456 0x1a6c02f8033022a 0x2c74716801d0cd2)))) (q (q (q (w 0xf462341159db2 0x1ec1b9873906f2 0x3b64347894f131e 0xcc00e8669163a) (w 0x45404a869b00be 0x2c7476c82e3024e 0xcc00e86691c5a 0x218208ac69b00be)) (q (w 0xf4093c12b11ea 0x287c0c985af003e 0xdcc1808a6f131e 0x2c7476c8b7305d6) (w 0x1a6c02f80331c5a 0x19a408a8803015e 0x316201ece51003a 0x392c43041938d1e))) (q (q (w 0xe640358adf0326 0x245fc809b06f2 0x38b458e8ed9000a 0x17c019801d0cd2) (w 0x26e01e8cef0d36 0x2b5c0958d591dbd 0x253c42b8025003e 0xbac1b9830100a6)) (q (w 0xf4677809b16e6 0x200c057806d1db2 0xf600e8669022a 0x26e0d3812b1dbd) (w 0x24020c9c33314cd 0x84e095812f082a 0x29e404088f91a71 0x2c7434b8c0903a2)))))) (q (q (q (q (q (w 0x1b434d805f0066 0x38b4124822b022a 0x87676c803d06ca 0x1a6c01986971869) (w 0x17c01e822b00da 0x29e42ef8c7a8473 0x8e443085af109a 0x2c7410e82dd001a)) (q (w 0x90400e866910b6 0x3b6401e83651c5a 0x3474c88c4843b 0x1416e80cb018e) (w 0x904057805f10b6 0x3b7c7168ed9007a 0x200c10e8cef0326 0xb2400e8669022a))) (q (q (w 0x29e461a8860815f 0x8ac1b280af1812 0x3b6434b8115007a 0x743348e2d163a) (w 0x1b434d805f0066 0x743348ad2807b 0x1a5c34d82f8815f 0xa8c0578018822b)) (q (w 0x20c442c86970d1e 0xcc00e86690f76 0x33bc036869b00be 0x87614d8e5e815f) (w 0x16641158a4f1a72 0x1ac42684430b3e 0x1a6c02f80330d2e 0x2c7471685af00da)))) (q (q (q (w 0xb2c14d81148473 0x1a2c53c849f13fe 0xcc42d8ed90472 0xf4036869b00be) (w 0x19a405788610b5e 0x2be58e8e2d003a 0x1ac07184df1859 0x1274095813310ca)) (q (w 0x7c58e832d066a 0x19a4620898d129e 0x38b401e8ba1003a 0x7e76c80af02a6) (w 0xcb400f832b1005 0xa8465f8027078a 0x26344a780810e72 0xcc7168ba11882))) (q (q (w 0x1a3c036869b00be 0x3b640578697007a 0x1dea00fc01d0cd2 0x7c0cc81b702a6) (w 0x26344a780810e72 0x2e8400e86691882 0x3b6471680af007a 0x6cc64f877a803f)) (q (w 0xa961cc8b1a84af 0xdc41b78a2b143d 0xb6603686970d36 0xb641bc823902fd) (w 0x2bc00f8edf04ae 0x2c7476c868f007a 0x17c019801d0cd2 0x2aa4526401f8d36))))) (q (q (q (q (w 0xf614d82a310c2 0x1a3c76f82570785 0xda401ec03d06f2 0x17c019806b1db2) (w 0x38b400e86690d36 0x19a400f8c43163a 0x31040cf40af803a 0x1a6c3478bd082ff)) (q (w 0x328c2bd863e8473 0x308c699829b1cbe 0x8e4430819f132e 0xddc0bf8edf04ae) (w 0x19a47168ba1015e 0x1a6c02f8033003a 0x3b640358379003e 0xd9401e40af963a))) (q (q (w 0xcc0358ed9015e 0x74334869b00be 0xc9201ecb1d1c5a 0x5fc641819f021a) (w 0x38b40578367007a 0x3b6400f801d0cd2 0x2be1248c56807b 0x5fe1a2834118cd)) (q (w 0x7c00e86691885 0x3b64716803d015e 0x322c232869c8473 0xcfc7ab88610b5e) (w 0x18c43bd88650366 0xcc58e8d93054a 0x8e476f869b00be 0x38b4120803d0c76)))) (q (q (q (w 0x74334885b1db2 0xcac0ff898e85b3 0x34cc16c8f1906e2 0x2bc00f801d0cd2) (w 0xb6676c8e2d007a 0x253c08d801f0339 0x7433482d917f2 0x3b64716803d015e)) (q (w 0xb6634788ea8237 0x29e424f8d5f1765 0x2182178c5af0d16 0x1a6c02f80331822) (w 0x46c40182391dbe 0x249217cc01d0cd2 0xa94588855919b2 0x29e41788c09149e))) (q (q (w 0x2c7417c85af0d16 0x19a44a7811b10b6 0x38b401e80af003a 0x95c76c40af9db2) (w 0x3b7c00e8669163a 0x361c0cf411b8472 0x46c05781590473 0x2be01e8ed9003e)) (q (w 0x29e4580865b0051 0x2c7408d80cd0b5e 0x17c019801d0cd2 0xcb4716803d0d36) (w 0x29e44d3403d815e 0x2fe45cb8c09015f 0x2bc175411b86de 0x29e409340af9812))))))) (q (q (q (q (q (q (w 0x743348e2d163a 0x26c34d805f0066 0x1362093c03d19de 0x3b7c0988a65118e) (w 0x38b443082c31822 0x1a6c02f803310b6 0x743348803003e 0x26e01e8cef0136)) (q (w 0x213463d88b11dad 0x49c04d85af0d16 0xb740638ebb0442 0x200c42d80af1b0e) (w 0x17c08d801d0cd2 0x2be76c8b1d1c5a 0x33d443283351649 0x1cc39c8af508d2))) (q (q (w 0x19a476c868f022a 0x1a6c02f8033003a 0x16bc14d803d19de 0x19a45698b1d1c5a) (w 0x26a08ac03d003a 0x26e44708e031afe 0x216c343868b093e 0xdc4124803d003e)) (q (w 0xb0411082c3134e 0x19a440180af022a 0x17c08d8241003a 0x95e7168ed9163a) (w 0x92401e8d7f024d 0x380a093ce2d1db2 0x26e4093850711c2 0x19a442d8b1d0cfa)))) (q (q (q (w 0x269c1b8801f003a 0x45416082210586 0x38b476c824100be 0x23842518e18824f) (w 0x19a400f885b089a 0xbc658e8689003a 0xbc46bf80e30135 0x95c2ca81270d12)) (q (w 0x269c16182c10442 0xf40578371022a 0x92400e86691006 0x2c7402f811b0482) (w 0x2bd204dce2d1db2 0x26c6f889f70cf6 0x46c120801d0cd2 0x38b476c8b1d00be))) (q (q (w 0x2be5ce88648137 0xde41cc8adf0785 0x3b64347829b0136 0x19a401e869b163a) (w 0x35ac39c409b803a 0x38e1a482290072 0x187c5ca8bad0cb9 0x7bc0eb825318ce)) (q (w 0xc7c197833105a6 0x210c29e8dd9138a 0x216c34b869b0c5e 0x200c3dd883110b2) (w 0x19a463383470cd2 0x16d41a641159922 0x46e1a38cf50c3e 0x152c527801f0229))))) (q (q (q (q (w 0x21844fc8edf0546 0xf4677809b1946 0x1a6c02f803303ea 0x7433488030d1e) (w 0x45676c8b1d1c5a 0x231c47084d90469 0x27140398739089e 0x27e476f81150692)) (q (w 0x1a3c65188610546 0x7c42d8e2d0d2e 0x7d404d803d19de 0x200c34d805f0066) (w 0x45658e801d0cd2 0x1a6c18f85f70aa5 0x14f2093c1f50d2e 0x4542b681270c5e))) (q (q (w 0x17c019803d19de 0x7433488030d36 0x49e34788b8822b 0x49c39c8e230199) (w 0x4544328ad3066a 0x17c0198e2d163a 0x19a4401803d0d36 0x2192066c09b003a)) (q (w 0x1c4c08ac3350c5a 0x2b5c34d805f0066 0x217400e8669007a 0x200c066801d0cd2) (w 0x19a442b801d0cd2 0x1ac66c4127803a 0x16bc16587ad1cbe 0x33442e812710c2)))) (q (q (q (w 0x19a442d8e2d163a 0x1662066c09b003a 0x1ac72f8a4f0882 0x16bc16587ad19b2) (w 0x19a442d8e2d163a 0x49e066809b003a 0xde41cc8adf168d 0x17c0198b1d1db2)) (q (w 0x49c430803d0d36 0x75e00e86690d1e 0x1a2431784a10045 0x3ad426f861d0692) (w 0x218442d8ad3015e 0x3347168b1d149e 0x17c01989f91dbe 0x218401e8cef0d36))) (q (q (w 0x75c401868f024e 0x3232011c01d0cd2 0x1552057cc670482 0x7d406683df0d2e) (w 0x218434d805f0066 0x743348803024e 0x83407180ae83af 0x1a5c20483ed0236)) (q (w 0x216c7168b1d1db2 0x27e476f80cd0136 0x7d40eb88650d1e 0x2184151880310ba) (w 0xcc00e8669024e 0xf4677869b00be 0x160408d80ae8137 0x38b458e8ed90046)))))) (q (q (q (q (q (w 0xcc4fc8edf10b6 0xf4677869b00be 0x200c347812710c2 0x19a442e81d710ca) (w 0x2182011c09b003a 0x74334812705b2 0x26e34d805f0066 0x74334803d15a5)) (q (w 0x2bc08a809a815f 0x8c00e86691006 0x8a04dc6310047 0x18ec01140af94c6) (w 0x1ac1b28da2819b 0x322a035ced90046 0x1e4088806b12d6 0x219400f868f10ae))) (q (q (w 0x8c04d8c7902fe 0x2bc526801d0cd2 0x3347168ed9163a 0x2be261852480d7) (w 0x113c25d84531086 0xf4c42d83ed11ba 0x7c34783d3090a 0x74334803d15ae)) (q (w 0x38409840cd800a 0xcec1bc877b06be 0xd422786f5168e 0x1ce4229845908aa) (w 0x210c2618a750a4a 0x33475a84870c7a 0x2b5c31d83510222 0x216442d868f10ae)))) (q (q (q (w 0xf400f87bb1062 0x26c63c817f10ca 0x8c76c8e2d163a 0x74334806b10c2) (w 0x1ae34d805f0066 0x1aa04dc69b031d 0x2192035c0231b62 0x7433486311eae)) (q (w 0x8c34d805f0066 0x33bc0358edf034e 0x69c04d40cd807a 0xf4677806b1dbe) (w 0x33d431d89448137 0x1ad42348af5124a 0x216c76c80730e72 0x7c34d805f0066))) (q (q (w 0x16bc011803d19de 0x7433480cd10c2 0x8a00fcb1d1c5a 0x3bc04d40238c7a) (w 0x3b7c00f80231086 0x33bc00e866900d6 0x22c4167401d807a 0x8e1598916803f)) (q (w 0x37ba01ec01d1bdd 0x69c3cd405f916a 0x21b2035cedb0eba 0x10dc68c409b937a) (w 0x38e00d803c819b 0x382472c83a90fe5 0x45600d834281df 0xba208dcefb10e1))))) (q (q (q (q (w 0x1f9c01987eb01de 0x1bfc0ab8d6881df 0x2c44354127960a 0x5fe2e588708163) (w 0x1dca0ebc38d0e51 0x9142cd41ef990a 0x8a623a850e841b 0x6460c083b30321)) (q (w 0x294a11ac3131279 0x2a0c49a42498056 0x158c15442578132 0x2e3c210846111be) (w 0x7ba154c3d107ae 0xe943f1813702a6 0x7be3f4863d0fce 0x3bc160c0e50331))) (q (q (w 0x18ec318800081df 0x1a54086819f012a 0xb0c31e80ee8587 0x1fdc0f787e90fee) (w 0xc8c3f086370fd6 0xc8a077c3a9074e 0x7be07783a7055a 0x358c0d682471355)) (q (w 0xdb2161c099023e 0x26419442cf94e2 0xc8c0f7893b023e 0xc08140ef81de) (w 0x1644d58102823f 0x3bc0c08dea8207 0x7be045844e81df 0x2f92169c0ef1bdd)))) (q (q (q (w 0x323216cc46507d6 0xe5c63042f183ca 0x1a6c34789c885f3 0xc862bd85ec8617) (w 0x3ae2194c5471e09 0x19b4603433b8986 0x392442b4343966a 0x2b5c3368ad8868b)) (q (w 0xd1447d8343054a 0x90462e43439556 0xd261d8843e868f 0x25fa03cc6af00f1) (w 0x1ac41b0434d925a 0xd7e3188cb686a3 0x257a00fcd49003d 0x261c66c43618d9e))) (q (q (w 0xed635985248767 0x1b4a206c5d114a1 0xf6415444158392 0x40e02981028553) (w 0x33b21ecc0991aa1 0x6a46814417874a 0x10de356864a8353 0x39a2060c3cb0181)) (q (w 0xea472a443f82b6 0x27e253809e8753 0x1772192c0090649 0x72407544418d6e) (w 0x661d5801881d7 0x1e21d5c6b11bdd 0x197c51840798c82 0x121635688d48907))))))))) (q (q (q (q (q (q (q (q (w 0x2d92206c3b10819 0xc081449d8d4a 0x10fe046843e8207 0x38b2250c10b1929) (w 0x305463644a38c56 0x1a3c1b883791536 0x12ae1a18e7f0d36 0x131c25983df13d9)) (q (w 0x38b40ad862b1d86 0x137e73f8a9b01e2 0xdba276c66d0e45 0x137c636450f8fb6) (w 0x28440c344ab8956 0x131c19c84b108e2 0x93c1328cb51d86 0x129c716868f06d2))) (q (q (w 0x39fc54d80f10956 0x143c555815b18da 0x2a6c34d83430d1e 0xdc20c3cc6d1cfe) (w 0x31b454d81870fb6 0xd0c73f869b0d1e 0x564276898e830f 0x1a3c336838888e3)) (q (w 0x31a423843898686 0x12ae12181870332 0x414620810b09d9 0x12ae0c382430956) (w 0x29cc52d866d18cd 0x11c41cb83930126 0x2aac1bb836f02b6 0x18ac1d444ab8956)))) (q (q (q (w 0x130c1c48c0489bf 0x2a6c55582a50686 0x34b434d80331cfe 0x12ac1b8815b08e2) (w 0x32d41a28ec3030e 0xb9c1328aab1c5a 0xde418542658956 0x38b43158ec304ca)) (q (w 0x99673f8a9b0686 0xd0c716868f09bd 0xde434d80331cfe 0x56c2388d2d06de) (w 0x61c255826506ee 0x1dc4409418791f6 0xc2e2518ec284cb 0x2fa1c4c3350f21))) (q (q (w 0x2a8c1c28047002a 0xf0456887711bb2 0x11c623f87a0802b 0x1e0c23fc39912b5) (w 0x23ec5558343161e 0x61c2388e7f1536 0x20c400a44a38cda 0x17c4347869b066a)) (q (w 0x23ec1a983431c5a 0x11c41858e7f1536 0x1dea00ac4a3030e 0x2aac1a1801508fe) (w 0x2a6c0c3847111f6 0x380200ac4a31cfe 0x18d401f41878536 0x567168e7f002a))))) (q (q (q (q (w 0x120a185c13f0ef9 0x199440e434388ea 0x14946bd447f90ee 0x128e64c881c8907) (w 0x12ae3ad80ed1005 0x34ea027c399009d 0x14c0b0423d847a 0x13b61c487a689bf)) (q (w 0x2292134c2690ff9 0x1e8a287c80f066a 0x1e443d3874d16f6 0x422289c79b0f3e) (w 0x13b4726410989b6 0x20b2291c2a31bd6 0x15564d78777071a 0x8a2acc205146d))) (q (q (w 0x18d400e4023856e 0x15fe48682988af7 0x10322c0c2a10e71 0xca42d0459f80da) (w 0xb4445543298b32 0x16d666183630702 0x297c4be8d450bd1 0xa2c30b45b78132)) (q (w 0x15942cd45dd8b2e 0x16dc2f185dd0532 0x2645f2846312da 0x202c07e879e8b6f) (w 0x1ff433588108bbf 0x18266ad868a8bef 0x2082309cbcd1029 0x1cea30ec85b0ce2)))) (q (q (q (w 0x6de74d877d036e 0x4b2190c2b70641 0x3a542514641806a 0x7232dcedd0382) (w 0x149e29386698c56 0x105221bc56f086d 0x376c491804d04aa 0x596200816484ab)) (q (w 0xfa44ff8057123d 0xac415a8c7680af 0x10061cc8ae487d3 0x338c2008d9d08e1) (w 0x362465e440187d2 0x3224669801d162e 0xfa41388a5f11ee 0x11c401c8e7906a6))) (q (q (w 0x4aa200ce790802 0x32c06383651912 0x22c404580b286cb 0x3546c38bed025a) (w 0x334c33dc3990f3a 0x1ac01c83e9160a 0xc8c52487a08cfb 0x23dc149468f8f46)) (q (w 0x8641128cc90d1e 0x1ea41a981df04e2 0x16741b28b3c844b 0xe452f808319a6) (w 0x12143d3468f87d2 0x15a426c879f0f46 0xa5c686843d03fa 0x22c09a80b30156)))))) (q (q (q (q (q (w 0x1e741918cd301aa 0x8943478b050072 0xfa4200867d0f36 0x8646fb8178844b) (w 0x334c14b815501aa 0xfa401c80b30f3a 0x86658282250116 0x862112c3231bdd)) (q (w 0xa6210cc06b03c2 0x2bc43cc4401840a 0xc8e3d4801b0646 0xdbc384867f1b69) (w 0x2e045fc82b907d2 0xd4c13888f71b3a 0x89600d8224887b 0x3a8c21e89a91d96))) (q (q (w 0x1cf22b4cb050432 0x19f615c8b5b08d2 0x19c16e8dbb0425 0x5d41b88a0f02f2) (w 0x37c2b482b90cfa 0x3a8c5a5806b0f3a 0x9b20bcc219160a 0x9bc57081bf1b66)) (q (w 0xfa463b823b00ca 0x3a8c21e8b4b02f2 0x9aa0bccb050432 0xac667421388e2) (w 0x2fe464387090256 0x84c1a9827111ee 0x2d2c3ce82b90df2 0x892109c0df1d46)))) (q (q (q (w 0x36744d48303002a 0x8966ce81e51962 0x1cf433d8de30245 0x11ac01d8ceb144e) (w 0x1e742838b5d003e 0x11ac39e401f81be 0x2cec5f686230e12 0x84c1128c6f003e)) (q (w 0x3a8c5a5879d01be 0x20c01a8ba4803f 0xfa463b8ae10e12 0x3a8c0bc8b4b003e) (w 0x7e0358219160a 0x21ea0bcc639007d 0xc4f742138b92 0x209c2e388248433))) (q (q (w 0x9ae09f84f0844b 0x9b609983070259 0x29e1b980a706dd 0x78c0f386cf058d) (w 0x4f46e6877684df 0x33ca181cd471036 0xccc3ad43078a52 0x15a67448802887b)) (q (w 0x38a33dc2b71cbd 0xc24749467d81de 0x19fe0dd88748613 0x1a3e43a81c30e8d) (w 0x1a5671682df0029 0xa0a1ebc3d70ccd 0x1aa433b42838a0e 0x1d2c0dd875c8ccf))))) (q (q (q (q (w 0x7040d9877c8cef 0x32e4406469b8cee 0x1aa676988048d4b 0xa64577802f0431) (w 0x8cc1a442198132 0x361414680328467 0x1b41158595081a 0x31a40828b54881b)) (q (w 0x1ab66b08e151bea 0x1abe165884d057d 0x155a358c9131679 0x123a359c1f50ba2) (w 0x130c737448f8846 0x13e40c485188d6f 0x12d428e84c1028e 0x11d448284f309d6))) (q (q (w 0x1476788806a8a33 0x11d4369c14909e5 0x1bae2618ca88dc3 0x621fdc09707f5) (w 0x32a237ac2a100e6 0x1be645288711e8e 0x1ca644c838d0f01 0x216444285a9108d)) (q (w 0x16a600e85410a76 0x13ec3c082e11131 0x130c69e84f509fa 0xb8642e889710da) (w 0x1d2e00d80ef00bd 0x68a3b9cf110dfd 0x7400d80ef07f6 0x3bc02f863b0c6e)))) (q (q (q (w 0x18dc31d801d0036 0x336c170884a8347 0x21b2170c01b0ba2 0x2be4258897015e) (w 0x18dc07782e101c5 0x3bc01986310ee6 0x2bea071c1a30c76 0x3acc35043e587ca)) (q (w 0x2bc2e6889f10de 0xf94229872f0036 0xfec3b9863b12d6 0x7407181a3012e) (w 0x1cbc67380ef0c6e 0x18ec31b801d01de 0x296a1f2c0e307f6 0xecc1c98dd30b9a))) (q (q (w 0x1c9607787250e5e 0x1c94137860f1d8d 0x18ec31b801d07ca 0xadc6ae823b12d6) (w 0xfec04b8201052e 0x38e31881a301c6 0x68e47f8e7f0e5d 0x1d72137c18b0f49)) (q (w 0x149437c88751eae 0x114c234851d1a02 0x3bc01980e30036 0x6a42df87a687cb) (w 0x1dac0d387a687f7 0x18dc00e874a8df3 0x10ac27b845e8e4b 0x2414292852107c2))))))) (q (q (q (q (q (q (w 0x1da428e8d010eba 0x1d643af87630eae 0x38c04e801b0eb6 0x153c3cf409d8baa) (w 0x241459b83df1586 0x22521f0c47501de 0x3bc1f0845f8a9e 0x742a7885c87c3)) (q (w 0xf842a7884a8e97 0x6c0778d010e96 0xf8604e801d01c6 0x214c43283fb10e9) (w 0xf94392809d07c2 0x3bc01980e30036 0x12fc28c409d8c6e 0x1f6443a87a7120a))) (q (q (w 0x222441f88a910ca 0x621f0c01d10a6 0x12d40c4818316e2 0x21cc3cd84751632) (w 0x60e00e88330f7e 0x183c1cc8c8b0849 0x1f2c27e88ab0f0e 0x24144438c1b0d42)) (q (w 0x6c2d481830986 0x113c1ef841b07c2 0xb820c1c0ef08d2 0x60c2e8886d135a) (w 0x11a457d896b006a 0xc0718d2d010a 0x60e077801b0e96 0x16bc42a84fb0939)))) (q (q (q (w 0xd842d18435084a 0x60c4288843108a 0x34b41ef841b07c2 0xc4b5844f15f6) (w 0x18dc0778033010a 0x2760718469013a 0x60e3d181af10e1 0x27402f42e19b9e)) (q (w 0x3bc00d8637003a 0x18ec0d1409d8c76 0x2741008ccf051e 0x18c407780e3010a) (w 0x2a60548174813b 0x2172071c025145d 0x3a320d1c79f04ea 0x126470c42758682))) (q (q (w 0x2b447080e1025a 0xd065d2806504ce 0x138a176c63705d9 0x291c01880e107da) (w 0xd0400381ff006e 0x3c4458280b104ea 0x1dcc04280350c7a 0x243a01bc1110c62)) (q (w 0xbb419541ff93fe 0xbb631b801c84eb 0x207216ac00305a9 0xdc28e43419d2a) (w 0x1d6c331876c806f 0xc04888e887c3 0x2cf460b8bde87cb 0xfee0f0895287db))))) (q (q (q (q (w 0x166a24cc56f1d41 0x464390449d9e2a 0x53c3904119823a 0x90c5ec44bf82a2) (w 0x21b221fcd15087e 0x18bc01f44e39dca 0x1bcc49a87a68a33 0x1c40a0451d826e)) (q (w 0x1c61d2818f0316 0x1c5a2a7c0910e41 0x36d46ce45a982b6 0x1c5a379c245093a) (w 0x23438b472582b2 0x74169474b8126 0x1d7e1fb87168eb3 0x122c69685a90335))) (q (q (w 0x74377448b931a 0x22722d4c7f701de 0x3bc3fb877392e2 0x1f0600d82d28f7f) (w 0x1dca3dfc01b0f7d 0x1bbc45184690596 0x1f1600d80ef0fee 0x22ac3e2829b19f5)) (q (w 0xe1c30847c589f6 0x22ac2d18b1f0cce 0xa6c14f80290d6a 0xf0445484bd0996) (w 0x1f5456a852119f6 0xccc37788a3110a 0x6c0e080ef0fee 0x743b488630f8a)))) (q (q (q (w 0x3bc31d845e870f 0x117e00e801b0fee 0x2042265cd0713a5 0x38ca1c3c38708be) (w 0x1fdc2e88895067e 0x1da40e0801b1172 0x117e3fb83870e8a 0x2042062c1c10189)) (q (w 0x117c3e082ed0fa6 0x1d143b481c10036 0xf121c3c7f7070e 0x21ca22fc01b01de) (w 0x38b41694387870e 0x62c05e84f285a7 0x148600d85a8817b 0x204205ec1430179))) (q (q (w 0x21442d4c0fd0c76 0x1744308c8950c72 0x3bc13e818f0fee 0x193a377c7f71836) (w 0x214443984c31836 0x37a23e2c6390c9f 0x4ba3e9c7f70ba2 0x1a74630832d01ae)) (q (w 0x21345df85af0576 0x3bc3e288ab0596 0x1c5c31c88a91836 0xe1c20884691c26) (w 0x41c381881081af 0x1bbc3e988a901ae 0x10442348e130e2e 0x173c2e8889d112a)))))) (q (q (q (q (q (w 0x228c1c388730fee 0x1bd206bc67d0a42 0x20f43ea889d0b9e 0x306c00d87f7110a) (w 0x1aba290c0d70e8a 0x1bbe2d782cb16c6 0x1abe35780b91b19 0x1abc455864f1151)) (q (w 0x228c2e888950c5a 0x1d1437a85210b96 0x221400d8c1b01ae 0x18e43fb87d5107a) (w 0x1d1437a85d1112a 0x221400d8c1b01ae 0x193e3fb87d5107a 0x19541cc8eef0d45))) (q (q (w 0x3c043c38e5d1156 0x228c327845308ca 0x148443186f50b96 0x1f5406b874500e6) (w 0x3bc4438885107a 0x306c439801b0fee 0x6c07783c281af 0x1822327cc1b0a43)) (q (w 0x306c439801b0b5e 0x1fdc0778bfb08a6 0x193c1bc87730036 0x6c3fb80ef0542) (w 0xa12304c01d1156 0xa1c1c342859bda 0x1e1a143c0d70f4a 0x18243a28287164e)))) (q (q (q (w 0x114c60d88730036 0x303c3c3460990c6 0xde41c0838d1052 0xf0c327c0d70f4a) (w 0x11a43a282a10d47 0x1fdc07785cb1146 0x19f43048c1b0036 0x306c07786a28c13)) (q (w 0x311c3a246a38036 0x6c3fb80ef050e 0xf0237ac64f1836 0x14142be8b8d02ca) (w 0x1d142458829027e 0x1e1c43186a30542 0x20f43ea864f0dea 0x6c3fb80ef110a))) (q (q (w 0x1e941c38c1b10e6 0x57c414416581ae 0x2274143848b0f0e 0xa6c15082cb0e8a) (w 0x182406b87a5070e 0x228c43181651156 0xf0c3fb801d0936 0x57e60d801b01de)) (q (w 0xe1c143848b1365 0x35e0af80d70f4a 0x1aba143c01d0f7d 0x2fec4928a790c9a) (w 0xde400e80d7050e 0x18240b288ab02be 0x35e07787f70036 0x1c5a0afcae71021))))) (q (q (q (q (w 0x2f7c0ac874b199a 0x165c30b416581ae 0x81454689df08a2 0xa1e04b86e707ee) (w 0x1a4460d8e570a49 0x172444a862d1152 0x130c5be43879146 0xfcc1ee8851090e)) (q (w 0x22c464844f07d6 0x116422a85d90e8a 0x20f41c3845308ba 0x22a43488673110e) (w 0x228c2e488950c5a 0x1f041c3c87301ae 0x313c14243c1803a 0x14ca142c0d718d2))) (q (q (w 0x35bc10b43c38bca 0x2cf45bb8a3508ab 0x90c00480e5110e 0x18e4091448b81ae) (w 0x15f606b8f251356 0x15dc0fe82b70889 0x15ac2f288a2888b 0x14b479285c701c6)) (q (w 0x3354015802d113a 0x94472457781ae 0x32459e45978056 0x35c2cb87171832) (w 0x10fc24587a48bb3 0x176406b8597110e 0x14c4a88a08887f 0x306c06b85d9087e)))) (q (q (q (w 0x4dc0ad826e80a7 0x9be0728c1b01de 0x14c048819b0af9 0x9bc06b82430012) (w 0x90e0298e2d0f82 0x9be00d805305a5 0x18b440889c91151 0x6c1378f250c76)) (q (w 0x1c5c0648d1506f2 0x306c06b80ef0486 0x14c2bb424380a6 0x14c716872f0486) (w 0x306c6d0405381de 0x171c22288a28487 0x8ec296889d18c2 0x3182137c0d7048a))) (q (q (w 0x171c45184450566 0xb4e06b852d113a 0x8da21fc13f10c5 0x13c412c804500c2) (w 0x11da022c1671986 0x6343d24061848a 0x8de1c982f882cf 0x3bc036809902cd)) (q (w 0x199411f416781ae 0x3bc39b818a847f 0xbe60778a3a84b3 0x20445f282590f49) (w 0x2abc79282030ac2 0x122e06b82cb0bda 0x19544548e571e49 0x12f444384650052)))))))) (q (q (q (q (q (w 0x21cc24584530a4a 0x188c346448b86f2 0x13c623289ff16ba 0x158631d86f11021) (w 0x318444385e309e1 0x13c606b82b70566 0x18ec4548b451021 0x2d443468f250c3e)) (q (w 0x164c3fc457781de 0x15dc5ae8a7d080a 0xadc1598c61110e 0x1584792457781ae) (w 0x26cc27885770b5e 0x330c1bc848b0536 0x8fc455835301de 0x15865ae868c8917))) (q (q (w 0x7400d848b1c61 0x8fc1e088aa8afb 0x171c71843c18afa 0x228c1e08e2d113a) (w 0x1d621e0c01b0afa 0x15f445188950b92 0x388441445938036 0x9141378f248bb3)) (q (w 0x1744f7426f81ae 0x132c3b4460988a2 0x39e07384ce8997 0xa544be806d05e9) (w 0x15cc71442f581ae 0x15ce58f89c8899f 0x806100820300f1 0x185e14b8d41089d)))) (q (q (q (w 0x159e4b685670b41 0x57a311c29b1cc1 0x35c79280991356 0xa6c33e801b1836) (w 0x29342b185b682bf 0x228c58984408ac7 0x132c4d585630c5a 0x3bc69488ab0ff2)) (q (w 0x26433e86971836 0x1da40af829b01ae 0x8ac3118787050a 0x15da0afcc1b0782) (w 0x306c2d7839b09e2 0xadc1598c610cfa 0x54c5ef428581ae 0x26540b243c18722))) (q (q (w 0x6720b2c0d700a6 0x8dc1f681590e96 0xacc63083c102ca 0x59602980d7056e) (w 0x22544ce8a8d0e49 0x9140b288a30b92 0x35c02989950cfa 0x5643af89ee82cb)) (q (w 0x5947928099133a 0x19f406b8053132a 0x4dc49a80d682cb 0x57e0b2882902be) (w 0x53c2c986e70e2d 0x91c1158c1b026e 0x35c4be82451052 0x5960af80d7126a))))) (q (q (q (q (w 0x8fc24583871155 0x20a40b28787087e 0x1a5c00d8c1b048a 0x35c33e897d0456) (w 0x1c944ce416582be 0x14e06b80531382 0x15f211fc6170bd9 0x228c02988291c7a)) (q (w 0x227479285c70dce 0x35c4be822b02ca 0x14e0af867d1836 0x306c4148e210af9) (w 0x13ec353415f8456 0x133c43186391152 0x9bc16e89bb1156 0x1e9400d8c1b02be))) (q (q (w 0x22742e388a300a6 0x19f479286e70e2e 0x391455c415f81ae 0x204442883df0e6e) (w 0x174101863908a2 0x35c0af80550122 0x19f479280530f4a 0x80c17a8a0c80ab)) (q (w 0x3c942e680550526 0x15633e80d7113a 0x63c0368a5f0bb1 0x283440880fd0ee2) (w 0x306c06b80ef0c76 0x152c02a80530f4a 0x218c0a4859282bf 0x35c14a81658456)))) (q (q (q (w 0x57c02987a51836 0x9c5fa8a148407 0x9e4c88a5f198e 0x10342218d3f0bd9) (w 0x9bc0b285a084df 0x204401388290406 0x1e9460d80d701de 0x17244518a4f00a6)) (q (w 0x15433e815f112a 0x387403c88a880ab 0x35c0af80550c62 0x8ac2c9882880ab) (w 0x306c06b829514be 0x4dc60d8f2502ce 0x20420afc67d00aa 0x1e9460d863b04b2))) (q (w 0x15409b816580a6 0xcf448c405582be 0x3bc60d83c50662 0x57e00d80550536) (w 0x16bc34380611365 0x61850a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961887142624318423302241),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(10,15704932475),(12,21269879245223012554406362475783249934),(13,129),(14,1982587),(15,6899870500373311791134),(17,8892357563211104788655),(19,596758131813975842204123791535),(20,139104932995288),(25,11677450286),(27,12282028065),(30,133049497796670),(31,14362787926),(32,68915745429563624255717533),(34,166075409194569127064610619286742699819025),(39,9335146978822566682758),(41,133051578204257),(42,133052719054945),(43,8892357582454773063819),(47,8855473078960982540350),(48,42041744306580178449072166047438487613),(53,10604445729),(56,963137300016918435932225585169),(60,1035928528602734689),(62,1080966727188471920),(63,936835043887767688),(77,1053968764360220768),(78,117660295028871),(79,6715326474799226216518),(83,6936818038314202529935),(84,63173310847859545213141137),(87,74961887282221611072749600),(88,15369224225),(92,1139543210836074669),(93,8966054471911978909830),(94,36875595138968064400547859),(95,282270278373146871828672757766),(96,2028471242300489109506482273075206),(97,544999334170386488),(98,4722911471754025312273),(102,111611974221965),(103,133055739748507),(104,1089987120515678387),(107,16241770610),(113,13959880839),(115,136129065463146919049809389030130734678022),(117,20605305834445075151186452002658992134),(119,63),(121,117570471175457090184601610),(128,549916578125628597215060713394414268252194),(129,963870937316548747),(132,68916704736806203980669064),(138,8188182575),(140,9150553421901131235448),(141,1080981568514555993),(143,126458199761035),(146,63229301448766),(147,8117409652433872838689),(160,117570471193471488694116358),(162,517946946456313882),(174,9335137998015148032176),(175,133048558166057),(178,1089998111067873306),(183,1121530463204606041),(187,8117274542246364078220),(188,15503638614),(189,9335043388333347782801),(191,131948845203503),(193,131951999451169),(195,96218407903247),(197,279240771163602966),(198,279240771163602958),(199,279240771163570190),(200,247715023680618510),(201,30239925461017),(202,716157013416091783),(208,86871888756769),(209,69519064361974502238052384),(212,38689205305893832251138073),(214,1058472370631991435),(218,8855139800492855271457),(219,10470162465),(223,1085470876840091821),(226,6936818045460759527558),(227,10847144907794660253719),(229,67077927485475),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,702640715096104976),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(247,114362498277521),(251,1468229558448218118),(255,74962293200719308780110022),(256,824254950284402785),(259,119309226336310),(260,69519064343934264601337886),(261,1035927981128999046),(262,1062978719843836079),(265,126459206049903),(267,1058448728514699406),(268,8634112154477668941983),(270,9335137998015349202993),(274,1080992565912526906),(276,4243233078744281964594),(279,517946396431851546),(281,3948067134974747607087),(282,12549873719),(283,9335142476323256336498),(284,6936818032266620067982),(286,71032878224385271357874344),(287,8892267492317867663502),(289,1089933785946120214),(292,11208482951),(293,9150287688078612226075),(294,8634112172070593200299),(295,1053937981860438154),(296,1053944578930204810),(298,20272877118744098060168285864786772008),(299,11745353875),(302,6715331001493094449206),(303,576490992094666777),(306,74960115971429625296576538),(308,1116994974383554617),(309,4501419935183594283037),(310,972877035583225992),(314,56221839838157080735432850),(316,34088149114895),(321,1139544310683238557),(323,129208119844999),(324,34088887386144),(327,1085463728604979342),(338,1139513522008613021),(340,16175161549),(342,100067303481398),(352,10671570967),(353,1058446529491361943),(354,1058442130840871051),(357,1139543212648169648),(359,56523849896099208473297038),(361,73148646203342042988167279),(362,1053944579668435079),(363,127005807804470),(364,1085494517279613087),(365,139102986346675),(368,8855148791196079743009),(370,7932924206644854997131),(371,8633923006042299809964),(372,4243188036150737166358),(373,1089971177462849682),(374,1499259),(375,963870386419859479),(376,9335142475223409205418),(380,97315369484320),(381,436899196600541213),(385,837756402578743323),(386,1080966172666748955),(387,8375339773454902059063),(388,139102986379445),(389,702614324535320603),(394,69521130730605173451858054),(400,1121528812326477993),(401,138549069201438),(402,73148682898672905106964619),(403,644071375254192175),(404,1058470170803470504),(413,544999333096513592),(416,12483256416),(417,4612231017210325950514),(418,15704481888),(419,1085496717980688557),(420,463901001410535466),(422,6899798440030495686742),(423,9335169526511208628397),(424,544969642524016657),(426,14362820694),(430,129207985717422),(431,1121499673859096746),(432,9150670557827942711496),(433,549471593488007194),(434,467997858736663329067597193352),(449,4612231017210392829981),(452,819742001720664094),(455,2515266397298923014271456770277404),(464,76473450479738993235148974),(468,74960116079538558221017120),(469,67078330368062),(470,9335174030106943537182),(471,409860003831472142),(473,1139540462124204220),(474,508960090113048608),(475,569517102945257196904988704902),(478,136905037275306),(481,72846414748454330022895782),(487,14499591248083033849922),(491,9187564045425471832269),(492,70730646913596251310211206),(496,138548666654744),(497,788217355763269766),(498,1035930730847658123),(499,194621209395299),(500,6641625099887354978334),(509,131953543487632),(512,1040427732599685255),(514,132506990485703),(515,644048833722179610),(517,837756400364691489),(520,132506922918027),(521,74961998034774438123348116),(522,262473513392659557448776220682),(523,316941969902793790093026131999),(527,1058442131310518414),(531,38690127670121315522838554),(532,309521584070648515997811310680),(534,1427417854162500322854617336213607913999630402),(535,68725987016733),(536,549489186278031389),(539,544997684231733304),(542,83568923975735),(544,36876406899304394714972192),(546,1085494518957334697),(554,71031291772865877056413718),(559,3758489632),(561,8892380109248801398926),(565,1085492868750647441),(567,86871888371745),(568,128653464657950),(569,1085494515534741673),(571,134702725243050),(573,5756041752418271895585),(575,138550948356192),(577,73147907869657748941832214),(578,549505682576826430),(580,544983387359035423),(582,10201727009),(583,129205905252491),(584,6899798441129268748321),(586,71031291772857638706069642),(587,138553901146214),(588,4464621029226963460151),(589,8188207151),(590,9298240006267967348906),(592,788217356300263559),(593,102264782405665),(594,8892267487368790024334),(597,819738701105192983),(598,716158662683549838),(599,48384350765126),(600,48384350765078),(601,48384350666774),(602,47834259308566),(603,124807925784691),(604,10671562887),(607,9150301219222755262584),(610,7896044216647773003834),(617,2434136767347830231678982132613144),(618,1121521666105204940),(620,1121521666105114777),(621,1026940026482163865),(623,837756402512576655),(625,1035911484024758359),(629,549489738181656650),(630,1116992773749678110),(631,1053968767246000158),(633,549489187821797402),(645,16913244361),(647,1117024661197946937),(648,436896998114123801),(649,74962256289190369874346014),(650,517964540790104138),(651,481935193410887691),(652,16711598166),(654,74962034730069009176444955),(655,72846451628415734097707150),(656,4026925088),(657,74960116142580705794457630),(658,576514084523606048),(659,12483256440),(662,16242262243),(663,436879402505281550),(665,1053969871657287846),(666,1859799),(667,4464634536726706446361),(670,963870381855465495),(671,2535581007851665260734022372622370),(679,9150373270768673931384),(682,138550948626493),(684,70730683680983608022089863),(685,544969643799273504),(686,1049453075944235176),(688,76473561164708135369670813),(691,73148682966223051965128863),(692,837769589873172507),(697,67959377742454674933037880620374835232),(698,1085497268072161425),(701,1761403),(703,806240551976616082),(704,79170877399087),(705,1117020816129196200),(706,1117024664621220008),(710,1080957379728769073),(711,139104395927753),(715,1058448728514551943),(718,6899793937529641377825),(719,644071375254183978),(722,4612235521361185693788),(723,544988885387018265),(724,8929264525867347075095),(725,9335174030111171969228),(726,1121528812326690992),(729,433321935228714906121631170586),(730,76171255409324907253022746),(731,8892389116447317942431),(734,111611101716619),(735,100615985438855),(736,1094506661450473502),(737,1135037413930401964),(738,118208171548817),(745,15053047628335269330990),(747,806211411226935378),(748,1089973372055707675),(749,563016481593065531),(750,4766938248330156740082952647827598),(751,8486322015906839584791),(759,8892393620597372199057),(761,76473450479732946726412459),(763,1089973376619864118),(764,1035945572710858891),(768,1089973375009251358),(770,4612235521360111566877),(772,128656149405838),(775,76473708761179824573751496),(776,1089933788831801367),(777,1135009372893569078),(778,9150427321111833264248),(782,15369453691),(786,139104060121269),(787,9150688575525389566132),(788,1117027414004367540),(800,7969682573058819367047),(801,36876702128283715625492562),(802,770176012641493006),(808,71031291772843339081515040),(812,9187577554574280925337),(813,102264782938145),(816,56523997470041351514079371),(819,4612235521360850067548),(820,2039931),(823,1053944579600900150),(827,85772107784216),(828,7342623892687260213382),(829,9335137998015349252265),(830,1982574),(831,136347495178269),(832,128650310377568),(839,136349106503713),(841,132502896590993),(842,128655411290235),(844,118205889552480),(845,10470228001),(846,72846488431799445792161824),(848,4722911471757045719072),(850,8634112154473641828406),(852,6715326464353798193178),(853,6715177859310191861792),(854,1085463728135282833),(856,73450914353572713774268550),(857,463924642386993199),(858,132506990280849),(859,941318849084186656),(860,14351864145614343323654),(861,1035945575596540038),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,131953878589552),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,12215238702),(870,7674750842310646415500),(871,16175112400),(873,4501415426636164587551),(874,96218677321867),(875,14462751817976563679278),(876,3187043),(877,680106769611423799),(879,6715331001492758904886),(880,36876480659258542838472735),(881,716157013416034358),(882,118209245339783),(883,127005405601927),(884,70376127029307),(885,544988887064903712),(886,80273610948675),(887,76473450479735695975235728),(889,9298240006267967332527),(891,15052993570294320398402),(892,1116979579208007713),(894,37783433413509930180894779),(895,10604380193),(896,576514084724932637),(898,576523981403512891),(899,118208171483271),(900,711649014735487006),(901,1035908187906162790),(902,9335137998013403193519),(904,914293952449568855),(905,62126165450784),(906,968370137823649937),(907,1089951383434608754),(908,1080944184179867760),(909,9298240006262598221958),(910,819738701508083743),(911,626470506366937860168507170961),(912,1116972981198831736),(913,1053922586415644778),(916,1135033560404377661),(918,68723436617776),(919,8188182590),(926,7674638264415126954119),(935,684627416971264024),(952,391843406298734618),(956,129207784300683),(966,96768768680071),(967,623991297536010052495511093277),(981,391858252256043039),(982,1139543212648112304),(984,819735405792378934),(985,6862891409742542340128),(986,414381198463688735),(987,14362001441),(988,544965794837422121),(990,131953073455153),(992,999534),(995,125903880405126),(997,563003285842886688),(999,121502545149984),(1003,1049465718582927530),(1007,1135006073687965820),(1014,10671538321),(1015,111611974123661),(1016,626472622208528154501192302766),(1018,87421510402193),(1021,12214329398),(1036,1117010367815032890),(1062,1139543212648169641),(1095,76171477310752275358351477),(1111,34760712756848120325087279),(1112,125359158403281),(1113,13557637262),(1114,131956831797359),(1115,34088887451680),(1116,576491541783379985),(1117,4058747620858488348719),(1118,1117019161626460249),(1119,626466574443091730571835089033),(1120,409860003831472150),(1121,9150422816960100966422),(1124,129206375014545),(1125,837722313356206107),(1127,17594266599438),(1128,8855279415932480438384),(1129,8855148803293056737310),(1130,576527830096863294),(1131,66524144877606),(1132,623996742093032377854448730280),(1133,1026940026280878283),(1136,125358554357905),(1137,138550679920694),(1138,1058448728514674830),(1142,1080949679992873053),(1143,3579078225698459410463),(1144,1080949679992578107),(1145,1080980472493310064),(1148,131951059410991),(1149,15704998011),(1151,131957100691567),(1153,138548934877277),(1154,517963990832963654),(1155,4243142982560129671193),(1156,114362766712991),(1157,1103501218134016168),(1160,896295497529737232),(1161,1094477525801844870),(1162,71031291808897980798419078),(1163,1026919683100868776),(1165,8375664084311025746090),(1166,1085494518286459016),(1167,132505581207753),(1168,128652524994593),(1169,549472143847866410),(1170,1139543212648366288),(1171,1139543212648317130),(1173,1139513522008596634),(1174,118208171548814),(1175,118208171557017),(1177,4464630027627574779929),(1178,11745353882),(1179,963850593868234838),(1180,1139543212648267893),(1184,576493741612072992),(1185,4243142982560129671199),(1187,16912957563),(1188,6862891391048831197206),(1189,53332488618016),(1190,114905475416096),(1191,80273610948698),(1194,1134987379708313724),(1195,80273610948704),(1196,6862904954082770862138),(1198,1139544862318485724),(1200,1026942225639669902),(1201,70125667467947568205463687),(1202,806178421851078678),(1203,4612235524110098907218),(1204,1139513521471742109),(1205,132504641192071),(1206,111063963394207),(1207,16980418780),(1208,576527829693874223),(1210,1117010367546597430),(1211,136351656443961),(1212,10671595659),(1213,12550660235),(1214,96768768688287),(1216,563016481593065532),(1217,963869287847886934),(1218,14315123807345938333762),(1220,96217939001483),(1221,87421510426771),(1222,102815008759955),(1224,1058448728581857446),(1225,788217356300238987),(1226,842269348257251467),(1228,1058472370632261837),(1230,96217939001494),(1231,1094504467595583658),(1232,1134993974026280990),(1233,118211460276366),(1234,4501523518525920698394),(1236,1080992564033478686),(1237,1040432130981970062),(1238,1035914782559707169),(1242,87421510402183),(1243,8634112134683976319087),(1245,1139513522210095258),(1250,4058499894839288782862),(1253,846779546565255338),(1254,132505715417264),(1255,131957100232815),(1256,70728027219216661935603818),(1258,128650310320175),(1259,128654538301536),(1260,16912711773),(1261,508960090381090833),(1263,127007552815239),(1265,4612235524110098858013),(1266,1058472371437617291),(1268,4722911482202070376473),(1269,76171219020309195453202601),(1270,1053951176201199754),(1271,128656149168266),(1274,102265051635847),(1279,132506453704913),(1280,1117021357562339383),(1281,136354944974934),(1282,65288746528713412862705809),(1283,65289669010057027776749704),(1286,7651246166),(1289,752161617823416390),(1291,2028404386284037923462673126735878),(1292,752164363649351735),(1294,9298275992726473170974),(1296,8053899350),(1297,16710942806),(1299,7969817698090674757768),(1300,7651115062),(1302,463901001410535438),(1305,4464503913093844484121),(1307,8633913992245169733770),(1311,70376462598203),(1313,136349642858551),(1314,73450656103665879947215002),(1316,68727060914238),(1317,66524144861216),(1318,1139543212648317098),(1319,16242229475),(1321,10671538311),(1322,517946396499173414),(1323,4501523521823851372599),(1324,96216797241383),(1327,1058448728581857422),(1328,2040035),(1332,544965794837291033),(1333,68916704763853643288092819),(1334,517946396499173398),(1335,1139540460647653546),(1336,103915594293390),(1337,96218677321870),(1339,8633913992245169840270),(1340,1139544862318485692),(1341,563003285842771994),(1342,1085497268072218825),(1344,87421510361227),(1346,118210050646163),(1350,127005338452103),(1351,544969643799085081),(1353,563010433071145022),(1354,67623992098848),(1355,57128644878783260614418486),(1356,64684246675877797279555598),(1357,128655075270710),(1358,131957099815024),(1359,3210012709596625584153),(1360,562982392370028570),(1361,391843957598208031),(1362,563003283695075360),(1363,544969643799281696),(1365,16913350779),(1366,284759458443721495151372623899),(1372,436897548205604886),(1373,13959913611),(1374,414381199000559647),(1375,128649974259743),(1376,139103993348301),(1377,114362498146449),(1378,544999334170386520),(1379,436896997308817433),(1380,716158662482206859),(1381,9335137998015013806255),(1382,4462635249165255837419295248351370),(1383,79171347496993),(1384,391843406298734606),(1385,10603937825),(1387,86867928891425),(1388,128653464518689),(1389,1040428282691068039),(1392,846779546028318867),(1393,544997684231815238),(1395,576490992094674969),(1396,1026919682631098536),(1397,562999985160208413),(1398,4501442453182267760666),(1399,8486322025257252274310),(1400,576529479162880062),(1401,128653061865505),(1403,109412078436487),(1404,1135009371282956318),(1405,13960298631),(1406,1035945575999684808),(1407,1116992773615460380),(1409,914299450007707730),(1410,10604478497),(1411,53332488683552),(1412,76473450479738993033724076),(1413,576493191654801437),(1414,4501442453732627988506),(1416,14832705692),(1417,136351656902713),(1419,1094477525197996179),(1420,4501523517975896342554),(1423,15089999657227509891106),(1424,8634112172069787893931),(1431,436899197137412125),(1434,85768417263649),(1436,544965794635972625),(1438,1058448728716075162),(1439,792729753094414482),(1440,1103448986633388114),(1441,626470506330026353220102545490),(1445,846779546028187787),(1446,132506654679185),(1448,1139543212648267957),(1449,9335169527061367455956),(1452,53332421574685),(1453,6899875013319594303622),(1454,1139536064882999453),(1455,74959156740737793943404575),(1456,1085463728806281351),(1459,5313238806760970903584),(1461,9150666052577034363022),(1462,96768768655495),(1463,819754099772031030),(1467,8929066404872709161106),(1468,1139543212648243401),(1471,14361845782),(1472,1058449279075721355),(1473,9335137998015148269772),(1474,1022419930287661190),(1476,4722803379867624931353),(1479,132506923581645),(1481,1139544860908806325),(1483,8929070911221921120426),(1485,48060594291948071934803992),(1486,544997681010171936),(1487,797232803033186448),(1491,576490991624912913),(1493,10671571089),(1495,842269349062525062),(1496,9335151509363786195153),(1498,80274080784430),(1500,576523981403512894),(1501,1121528814205870288),(1502,56523739193092021818949664),(1503,9335169526511544508630),(1504,64383048328715367900954771),(1506,4612231017210728382493),(1509,3357699267022003896351),(1511,52896777140706607632973856),(1513,14315123789751940145186),(1515,122407096840658888262115334),(1516,851283146058317978),(1517,102816485294234),(1518,1085497815613186190),(1519,1058449279075868826),(1520,8855473083357954695207),(1522,114362498277535),(1525,9150670557827942441133),(1527,96768768655505),(1528,109413622153383),(1531,1040428282691272873),(1532,103366643761299),(1534,3357586662186302021646),(1535,8929066404873044705419),(1536,118211459817607),(1541,1049399193229869094),(1542,6309335972843526832202),(1543,103366643671197),(1545,83569326628919),(1548,98416425255046),(1549,16241279009),(1551,752135226322731030),(1552,788210208669253766),(1554,83569394008097),(1559,131951865233441),(1560,9150665977250756026400),(1561,136350046027809),(1563,963870386017198219),(1564,100066161770529),(1565,1035927976296177703),(1566,76169041809058652980764698),(1567,72846267097936696846835846),(1568,716156463526002778),(1570,127007552954503),(1572,10671571079),(1573,128657693171850),(1575,96217939026059),(1577,136905372827849),(1578,129207784546474),(1581,102815008792726),(1583,7674638245172531699743),(1584,1089970077414260850),(1585,8412526042313250930856),(1586,837768498281513018),(1587,98967590600794),(1588,96217938993287),(1589,13288718411),(1590,128653062004760),(1591,846779546095444138),(1594,80274080784414),(1595,810742502202261534),(1596,9335169527061300076717),(1597,9335169527061367193780),(1600,9298244509318241452204),(1601,842260551761551502),(1603,102816753819818),(1604,101716571013289),(1605,76473708761182573486997692),(1607,9335169526511208620205),(1608,1139539913509134509),(1609,1139539913509036205),(1611,842269349196808334),(1614,716157561896435770),(1615,139100771573917),(1616,563017031751680062),(1617,1139543212648366256),(1618,118208171581587),(1619,6457076578413041164321),(1620,544988887132012576),(1622,414381198463688730),(1623,544988887400448032),(1626,1139547611231781052),(1629,71032878246906568029356166),(1633,549472143847800858),(1634,100065759191064),(1635,1058470170803527855),(1637,91819892392071),(1640,792729753027223687),(1642,96768768532615),(1643,8892141388779454971934),(1645,128658296397871),(1646,1085496717980590253),(1648,716156463526002742),(1649,138549069307934),(1650,8633913992795529773222),(1651,1053968771004096598),(1652,8892141388778314014750),(1653,7969898747490334834833),(1656,1121528813870096557),(1657,4243192539750297198647),(1658,1139547610761617589),(1659,25840603807761),(1660,67077592064062),(1663,1117024664621293736),(1664,136353804386393),(1669,127004197142558),(1670,128104850071694),(1671,128656350494858),(1672,9298280541963685331113),(1673,576527829694210110),(1677,972878684850552855),(1679,7969822201690302128264),(1680,1765467133854670854),(1681,9335156008563756302517),(1682,1116946039942357079),(1683,9187397382547679944840),(1684,68723436552224),(1685,517963990832963606),(1686,87421443252359),(1690,563017031415988284),(1691,4722803382617142591520),(1692,495422350444281870),(1693,8486322025807343861928),(1694,4722803382617142657056),(1695,8597218666330316988586),(1696,128106460790951),(1700,16175112368),(1701,68915671611059932532818076),(1702,100615985537171),(1703,70730646913609444308893830),(1706,71032730677460326759514268),(1707,62869382044766838754787354),(1710,96218677297287),(1711,132504641331335),(1714,131948845293658),(1715,96217066496030),(1717,4058499894839288782865),(1722,1116991675178483832),(1724,1058472370631721099),(1725,1089988764011003926),(1728,1058442681200779430),(1729,576491541783322641),(1731,103366643605651),(1733,1139543211641249949),(1734,9335169527061702738093),(1735,86871888846983),(1736,124806650757288),(1738,1026919682631073959),(1741,7490224873471770607772),(1747,136905372278929),(1755,4243188036150669795353),(1756,128655343706227),(1761,5132046385739734056614862401945740),(1762,98967590600800),(1764,9150422813660022513722),(1768,810742502202146832),(1769,1035926881885814886),(1770,9150620988537844391975),(1771,132506721845393),(1772,391843957598109727),(1773,549472143847866394),(1774,98414411309094),(1775,36573806464468972835561497),(1777,968367938397724810),(1779,131957099716704),(1781,1294399),(1783,70376932360254),(1786,1085463728873529489),(1789,644064778452729887),(1791,842269349196734606),(1793,66800826086393288456257672),(1797,846779546430816403),(1798,102815008792721),(1799,4612231007314721300512),(1800,87421711753363),(1801,127007552839815),(1802,96217939001489),(1804,66498631664601462463430801),(1805,96768768688267),(1806,100617126535303),(1807,87421711687819),(1808,1089933785946120219),(1811,68723436617760),(1814,16242262139),(1816,70376932360251),(1818,76473450448206100000374941),(1819,1139514622124294240),(1821,96217938968603),(1823,132504641413265),(1826,8929264525868018638935),(1827,563016477834666016),(1831,133056410042454),(1833,1116992772810154000),(1840,53330273763357),(1842,1134986277444886544),(1845,1053934131556204679),(1846,74960116142588953004081182),(1848,576523981604741182),(1850,86869069840414),(1851,9297870614329553059870),(1852,102265185591326),(1853,53330072436767),(1854,8855473063568490938479),(1855,15704973435),(1856,9298248970028995846237),(1857,102265185853575),(1858,1085462628489371790),(1859,76169041687463665823301664),(1863,9335043392731394293913),(1864,842259452384034912),(1867,8892389092256384262289),(1869,85771571437601),(1870,9335137963375833579550),(1872,544992736026746935),(1875,9150404814659709632569),(1877,1139514620849135674),(1880,9298244509318241558704),(1881,1135035756072149085),(1884,544999333096521784),(1885,1026919682966642856),(1887,138554170097787),(1888,1053944577990287390),(1889,136355146326136),(1890,128658296496230),(1892,1135009369000501275),(1894,138554706968699),(1898,1080947480969617441),(1901,86871619936289),(1904,102266796204086),(1905,9298275991627162722397),(1914,9297969755651815989363),(1918,87421711728779),(1920,3579078211952684802062),(1923,5829828728713110102049),(1925,102264246067216),(1926,131953677680751),(1927,5866771760855215292512),(1928,12282224775),(1931,1035913683047768091),(1933,842273747645841542),(1936,4464630033127280664598),(1938,1089999768120082543),(1939,1135035764393869423),(1941,1135024762164027481),(1942,1053968769125048378),(1943,1053968767111782428),(1944,128658296397914),(1948,8707921663066107158703),(1950,126456320450662),(1951,1080990366889271354),(1952,131956831281248),(1953,770182610516664370),(1954,9150548929847785488473),(1955,1117024663345430617),(1956,1116994970424639603),(1957,1116958684795871261),(1958,896282853884354658),(1960,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306c0b3c0ef0319 0x3182101c0530f4a 0x35c15982b700c2 0x2f72030c37900aa) (w 0x1c5c527859b005e 0x2d2c0aa88e50a96 0x1e1c2e9824517be 0x34a41c68b1f1052)) (q (w 0xbe41bc80611156 0x306c13888850faa 0x161c14d867d0036 0x1b402a80d70baa) (w 0x2d42030c15f0406 0x59444a415f8f9e 0x19f403088a30b92 0x99c5ef85d880c3))) (q (q (w 0x15402987a501ae 0x18420b2c061026e 0x14c3d2867d0b92 0x14c71087a48407) (w 0x2f645ef425980c2 0x318412c8829048a 0x35c10188a3056e 0x594030813700aa)) (q (w 0xbfc22a8c608407 0x35c1228bdf06ee 0x4dc02987a51836 0x1764101816500c2) (w 0x18603080530f4a 0x8dc1c88e81160d 0x3c9416981e11836 0x59602a867d00c2)))) (q (q (q (w 0x1c5c1fb83c313bd 0xa2c0b2837105ba 0x21447228bdb051a 0x35c31d863917fe) (w 0x228c02a8f2505a6 0x19f4030889d0b8e 0x21442d4818b026e 0x1e9460d80ef0c72)) (q (w 0x19f40308f2500a6 0x154121882880ab 0x3c9402987a50b52 0x3c94727867d00c2) (w 0x14e439867d00c2 0x14a02ac5e11a7d 0x13fc13540618c6a 0x15e1e9805681af))) (q (q (w 0x26040a284e70bf9 0x596332860d05a2 0x384c3a7814f1755 0x1d8c3b284690822) (w 0x172c2e885cf0ece 0x177422842038ea2 0x1d9c2e487631586 0xb415c8299146e)) (q (w 0x54c3a78cd50056 0x3854043819d0192 0x14a101c203189e 0x53c0e842378c66) (w 0x13e44c2424382a2 0x35345cd425989ee 0x327c1f0426b8b7e 0x19dc3ae8edb0cb6))))) (q (q (q (q (w 0x9ac6628cf884df 0x19dc13782031db6 0x80e246875d1db6 0x248a135c62b00a5) (w 0x9be1688a5504e6 0x9ce3b380f1101d 0x2192142cd2b10c9 0x12d423a875b098e)) (q (w 0x35ea145c3df0966 0x219a169c75d01e2 0xecc2f542f59b6e 0x7fa17cc3d10b72) (w 0x7fe2c183d30812 0x17ea19ec3af0f21 0x1e221c3c5410a76 0x182209dc51d0276))) (q (q (w 0xf061fa8097048a 0x3bc44f8e2d1a25 0x22921e1c01b0c6a 0x83400e85e311aa) (w 0x2cfc29a86350786 0x1407788970782 0x6c1fa8097089e 0x58408c8a528783)) (q (w 0x1cba0b0c0050006 0xf040b043c38b9a 0xf06077840682c3 0x6c0778bcf0f4e) (w 0x56409b8bf906f2 0x1e240d2887487db 0x5643d383ed034b 0x69413243ed82aa)))) (q (q (q (w 0x1e9c0ab810310a6 0x2a3430a87210c72 0x2741324103826e 0x4dc253811f0e42) (w 0x331c44f42658206 0x18dc0298a4f1772 0x225c077805b07ca 0x99442944078036)) (q (w 0x40c203872102c2 0x2640c787a68207 0x2f3a0b0c0ef00da 0x58400d837901de) (w 0x22944e5851e84cb 0x222c2e685c9113e 0x3bc6f789ab112e 0x101e00d826505da))) (q (q (w 0x1c841f682e306d9 0x9942038091012e 0x58460f82988123 0xb24048881301de) (w 0xdba1b6c26506da 0x204c13280ef12ca 0xa62048c1ed0122 0xfb40488d5d0a9e)) (q (w 0x6ac0b0409186da 0x22c3a380990f4e 0x172401e416194e6 0x229458b80ef112e) (w 0x1c841f68293056e 0x6c53986d5012e 0x204c07e8a02807b 0x1e9c0b0803d0c76)))))) (q (q (q (q (q (w 0x1daa01eca730132 0xb2418f80ed06ca 0x1e9c0778bf906ee 0xfb410d81ed0132) (w 0x1b5453980970e42 0xf601e81f91026 0x18e404880fd10a5 0xe543d38d3b034a)) (q (w 0x35d4409899d04ce 0xddc5ed82e31832 0x1400483ed17f2 0x25c0ed4091807a) (w 0x35d41338a711c36 0x24401e8bdb06e6 0xe440d2810282c3 0x2cfc01e82671aea))) (q (q (w 0x24408141f98122 0x8409586f884cb 0x6945a587210056 0x35d417e830104ca) (w 0xdbc2bf8181007a 0x86048816103f2 0xac43a381ab0205 0x2440b08b3f0042)) (q (w 0x185412482988043 0x58401087a71ace 0x198c43240218122 0x914010403d915a) (w 0x40e58b80528123 0x2bc20b0c3370a7d 0x6bc1f441a58036 0x1cac0d3872683f3)))) (q (q (q (w 0x6f40d5874c834f 0xe040a241a7834e 0x92631b803e837b 0x952132c47512cd) (w 0x85610a82d1065e 0x38c212ac2b31b01 0xec439742fd8036 0xd964cf8052866f)) (q (w 0x14a1b6c01b147d 0xb7c02943b18c6e 0xfa630d805285bf 0x18a21f6c53100a5) (w 0x244c02944078be2 0x10fe2f8852c881b 0xf1222ac60700a5 0x6c1df43c58036))) (q (q (w 0xbae2f882ea877f 0x14a245c01b0a49 0x6c32444cb8c32 0x139e00d864a899f) (w 0x1202278c01b0c8d 0x17c431f44818be2 0x13e6301805289ef 0x293a27fc01b1281)) (q (w 0x17c45a9451d8be2 0x149600d89e88a3f 0x34f2296c01b1a6d 0x6c57345318036) (w 0x14fe2f88bfe8a77 0x33a2a0c5f10c4d 0x6c5dc40cf8be2 0x158e2f88c788a9f))))) (q (q (q (q (w 0x36322bbc01b0dd1 0x17c4447457d8be2 0x16a665a80528b27 0x1c122dfc5f118f5) (w 0x170402945d38036 0x176600d8e6c8b83 0x22e220bc01b082d 0x6c21645dd8036)) (q (w 0x109e00d8426885b 0x6a22fec01b174d 0x17c476641a98036 0x181e2f887f08c07) (w 0x2300c5f10c01 0x6c5de40018036 0x185652280528c23 0x39c200cc01b0031))) (q (q (w 0x17c45cb46178036 0x97e00d825e8c33 0x2c2a30dc01b1b05 0x6c1d446238036) (w 0x189e00d8b888753 0x194205dc0bb00a5 0x17c419246298036 0x18ae00d86a0864b)) (q (w 0x2dda00ec5f10039 0x17c471646338be2 0xbc62f882f08c6b 0x17da027c04f00a5) (w 0x17c42da45f78be2 0xa0e14180528b6b 0x2d9a062c01b0189 0x6c05746378036)))) (q (q (q (w 0x17e00d805e815f 0x25c231fc6b100a5 0x17c406846478036 0x6c2f8848281a3) (w 0x192600d87008907 0x159a00dc01b0ae5 0x17c416945678be2 0x14e124805285a7)) (q (w 0x92677083350a4d 0xf722b9c8f1104d 0xca421088f30426 0x53c0db421391fe) (w 0x17c60ce81990112 0x1cba325cf4b10e9 0x77c4f5464d874e 0x5640ad83e28c9f))) (q (q (w 0x1b941f146518dca 0x2343304655950a 0x194432a82e5132a 0x2341238aee85cb) (w 0x5444c946518006 0x198600e872e8cab 0x1a2c34485b91a45 0x349442b467783d2)) (q (w 0x1a360a483628cfb 0xca06dc0db02f9 0xca348c69f0b9e 0x13f431546a181de) (w 0x1a9e6b2885e8d47 0x1abe40685c7101d 0x3c3a358c1c10405 0x338436f46d58e0e))))))) (q (q (q (q (q (q (w 0x12ec06780608dbf 0x1fec30b8802819f 0x13f458346e5840e 0xe0e28283828dd3) (w 0x2c62378c36d0ff9 0x1ae40a3818d0096 0x32a458383fd04b2 0x12e69580f501f6)) (q (w 0x7f415a8087052d 0x1d4c0e08804831b 0x1be60dd88048deb 0x1ec2380c1c31009) (w 0x1c0e5648ceb01aa 0x1c0c382ce1f19c1 0x33aa381c80916ba 0x1c0c0ca810b02d6))) (q (q (w 0x380a0b5c80916ba 0x3382381c1950102 0x1c1e0cb80ad00c6 0x974383807b0dc5) (w 0xec0b588b10e06 0x1cc461c880916ba 0x1bd437c87750e02 0x9740bb87b082d7)) (q (w 0x66c051807b0102 0x5de696825c8147 0x87c48540a38146 0x3384320812b0d12) (w 0x18c12e816902da 0x28c05980ad0e0e 0x1ec04086de8147 0x3a3c5b740a38146)))) (q (q (q (w 0xd401c825d02f6 0x28e0b58c390146 0x28c0b5c6f90ee9 0x1c0439840a38dea) (w 0x200a051c0a302db 0x5ee40a87fb034a 0x5ac61c81770335 0x1ec04087b082ef)) (q (w 0x4ac6708c388103 0x48c37280608c83 0x94320800900f6 0x1ee0bb81350256) (w 0x35409ac0811871 0x1ee0b5817700f6 0x30e462d86130e5d 0x81c0b580a30ff6))) (q (q (w 0x1ec2094c07b0252 0x4b406a8169032a 0x5ac031812919c2 0x1c1461c41699872) (w 0xe041df419582d6 0xa6c61c8c5b0ffa 0x28c40a87fb0156 0x6540b4807b065a)) (q (w 0x4b406a813502d6 0x1ee0b58129032a 0x30e4040825d1315 0x5dc03d803502d6) (w 0x16b203dc6f502da 0xab43c840818572 0x172433040ab8fc2 0x170c21a844a8253))))) (q (q (q (q (w 0x11a46eb86b51a82 0xd3a09ac08b052e 0x11b42f74169846e 0x17a432b802882d7) (w 0x5de09b814482db 0x1e220cac2bb0d69 0x1ad40db42078cfe 0x6540db425d84ce)) (q (w 0x112e1ce857c869f 0x16b60f283970b7d 0x16ec2be839d04b9 0xd040e18f0a84bb) (w 0x113c193886c8bdf 0xf744ff8a7d080a 0x29f42e8873e864f 0x70c1ee89ff0e5e))) (q (q (w 0x1a1c26581e7064e 0xe9c14d825d0b76 0x17bc18982b30d96 0x77c0f28ebb12d2) (w 0x16ec345850903ce 0x6dc37f825d02d2 0xc9c15d8168864f 0x99c0b4432784ba)) (q (w 0x207212ec25d064e 0x1932193c7770376 0x16ec1a745ef803a 0x5ae2bc816a869f) (w 0x79c0b58b5d1b15 0x1364014416b8b76 0x5ac2468d8b0a12 0x5ae12e81e7069e)))) (q (q (q (w 0x136401f8b0705a5 0x142401484bd09aa 0xc4c2d48d8b09ea 0xe740b585bb03ce) (w 0xcea169c44b04bb 0x15ec1a2803f066a 0x1a1c305872f0626 0x336c1d385bb073a)) (q (w 0xc4c12e8c8f0d96 0xcbc119838e869f 0x1d1c2ee82a10bfa 0x227c44b81950752) (w 0x1b2c1a788890fb2 0x94c1898673191e 0x16ec12e816302d6 0x6541698236832b))) (q (q (w 0x27fc60585e6832b 0x292c44b8dd50ba2 0x1b2c52683650a52 0x57414d82b31d76) (w 0x77c0f28313032a 0xa0c12e816b03ce 0x6562dd839d05a6 0x252c375864b0f11)) (q (w 0x94e2b684e68467 0x34ea12ec6910e5d 0x1b2a169c1df0476 0x32441cb8cdb037e) (w 0xb4c79641bf9046 0x174436582b319ba 0x147418985ef037e 0x17ac5d88028837f)))))) (q (q (q (q (q (w 0x1b2c1598beb02da 0x5b62dd81e70ba2 0x5b478b822f0f01 0x5b60df81950626) (w 0x5b60b6836d037d 0x1eca0dfc62d0af9 0x1a1427a894b12ee 0x114c29485fb0c16)) (q (w 0xd961d3855a869f 0x4ea225c33509e1 0x248c1a78a4d06ca 0x33c413180b9028a) (w 0xd4c16881bf06f2 0x6540b585bb0626 0x2e61d3801d02da 0x215a09dc269116d))) (q (q (w 0x4fc43241bf8616 0xde405c813a827f 0x5b431685ad0afa 0xc4c2dd816b074e) (w 0x4ee09f87888173 0x2e413580b902d1 0x10e411b8360827f 0x143405c8b110b52)) (q (w 0x99c3458687093e 0x2e60ca85bb027e 0x4fe18d81c70631 0x1e0412b8c4f0e15) (w 0x5a643681bb135a 0x26b40e084b90ec5 0x17b20b4c16910da 0x21b424584530ca6)))) (q (q (q (w 0xa425e869102d2 0x18c4405416b9122 0x5a434f83c50666 0x1a4447f816b0536) (w 0xe6c2b041699122 0x16e442e8b590f02 0x1d8c27084d910da 0xacc6e9861f02d2)) (q (w 0xa425e816b056e 0x224434888ff10f6 0x1ff419e880282d3 0x7fc05085ec82d7) (w 0x247406481750d76 0x34693858f04da 0x16bc2dd8683084a 0x141c2358009000a))) (q (q (w 0x142401d810901aa 0x32050cb5d1c7e 0x314c15d84130c4a 0x2842ba86b50bce) (w 0x2c42358b5d1c7e 0x1ac06a85070dfe 0xaec03280b48143 0x2860508b0482db)) (q (w 0xc741f781f51359 0x178420c802d0246 0x255a016c62501ca 0x5cc031812d0226) (w 0x44c74884de832b 0xe6c06f826d02ea 0x317c6e182bd1b8a 0x1ac01d816d032a))))) (q (q (q (q (w 0xf7437f846b035e 0x2c1428385090142 0x48c2f0896282eb 0x289c1368d1f0c4a) (w 0x5b405082bd1b8a 0x255a091cb050076 0x5cc031812d004a 0x5d40918c5f0166)) (q (w 0x11ac0d7806b0076 0x142405083dd0dfe 0xf742c78b050a0e 0x18e58285090a0e) (w 0x1bfc6f582b904b9 0x27345bc87a108e2 0x2c14283850907ba 0x31d4059412380c6))) (q (q (w 0x28c276802c82e7 0xcc513826d1a3e 0x48c0b982b919d2 0x11ac01d816d075a) (w 0x2846f586ff00d6 0x142403183dd0f36 0xb60588b050a0e 0x1dfa031c28707c5)) (q (w 0x1e02050c7610366 0x2a051c86d0376 0x124c24041239a1a 0x24c653895682db) (w 0x1834292408d811a 0x5d66808d2a82e7 0x255a0cac15b0a7d 0x1e120d9c00f0386)))) (q (q (q (w 0x10020e3c827165e 0xccc2ee40938126 0x97631d86ca83ff 0x5645fc82910471) (w 0x320c05088b68473 0x37741bb40a18522 0x3a9c6ca8d750142 0x8e41bc83931d56)) (q (w 0x6541a981cf02b2 0x7f410281ed074e 0x28631d82ad0c5a 0x8e6050809911c9) (w 0x15ac2f2822319fd 0x27b2111cc4507ee 0x5640cf80e50516 0x88c5d782639906))) (q (q (w 0x10fc04c8299052e 0x65431680a10472 0x28612e863b007e 0x8e60ca809904c5) (w 0xf8c37382050445 0x654316843f0472 0x16dc37941958c76 0x239404986790aca)) (q (w 0x65431d8099048a 0x1cba0cac63b007e 0x2840ca42238b8e 0x216a11cc6a1032b) (w 0x98e135825d8c2e 0x2c1a145c9350f39 0x18ac4c142919e8a 0x21ec31686391116)))))))) (q (q (q (q (q (q (q (w 0x79c0f181e90b9a 0xa2c1ae42bb90d6 0xca420d8cad0292 0x13d40f1854303d2) (w 0xa2e42d882112de 0x1a4415d89350161 0x5c4145887f0e5e 0x7a41cf861d09ea)) (q (w 0x151c2a4868703ce 0xcb40b7417192de 0xde42a288b7160e 0x1dfc0dd896f09ea) (w 0x151c2a486870732 0x22da0b7c17110d6 0x1dfc0dd83791d4e 0x151c2a486870732))) (q (q (w 0x7a40f1817110d6 0xa42145c16f03ce 0x13d40b7828b0c7a 0xe643bf81bb12de) (w 0x21ac2a385490d0e 0x79c0f481e302e2 0x834552882082df 0x21fc6a480330536)) (q (w 0x150c2e682130ba2 0x21ac2a383db07aa 0x79c6e9816f0fbe 0x98c0b8c1e903c6) (w 0xbdc0b042638c5a 0x132406189810cce 0x3bd42c98ac50a36 0x5bc3ef88350f86)))) (q (q (q (w 0x222c0f481e703c6 0x114c367888308b2 0x1f2c42d40c390d6 0x374c06180611e8a) (w 0x79c0f1816f0fbe 0x30e435826303d2 0x18e40b0c6eb1305 0x21ac0f381e303d2)) (q (w 0x582145c2631116 0x98c445886b00c2 0x5860f381e903c6 0x3a9c00d857109e1) (w 0x133437b863d1012 0x122c28085031092 0x5842c98caf0dd6 0x1f0c29c828b1ba6))) (q (q (w 0x5bc3ef886b106a 0x7a40f182631116 0x30c404401b83ce 0x6c12e82370762) (w 0x10a427d885a8037 0x84c11b86391e8a 0xf6c1ea85431106 0x79c0f187df10d6)) (q (w 0x32a2061c88b03d2 0x78c0f381e91e8a 0x151406185e708a6 0x586435888b0a8e) (w 0x5820b8c1710035 0x98c00d81710c72 0x12b43e3401b82de 0x37440528d2d1c3e))))) (q (q (q (q (w 0x7040e1877f0ec2 0x179c6a480b1085e 0x151c2a280c31e8a 0x78c0b787df10d6) (w 0x29600d81e903ce 0x179c0e184691ba1 0xf542a181e90426 0x15141ed81e703c6)) (q (w 0x6e00d886b0a8e 0x6c31686390149 0x5bc0d287de8037 0x7a40f181e70036) (w 0x1e200dc0ef10b6 0x130c22040a585aa 0x3c1c4ab40b1866a 0x336c211870a8187))) (q (q (w 0x1a0443641618ba2 0x2174460882282df 0x78e3de828882e3 0x21720f3cf2b1159) (w 0x22620f4c8610b92 0x217444b886d1c1e 0x97621284508427 0x199a131c9770c6d)) (q (w 0x6c1ee428b89f6 0xaee00d88da8523 0x29aa15ec01b09b5 0x6c00642f78036) (w 0x1e00d8006801b 0x22c2185c01b1705 0x6c26c43298036 0xd3e00d8b5c867b)))) (q (q (q (w 0x27fa1aec01b122d 0x6c631439f8036 0xf6e00d871e87ab 0x183a1eec01b15d1) (w 0x6c30a43ef8036 0x104e00d846a8803 0x352a005c01b0015 0x6c02044198036)) (q (w 0x10e600d89608083 0x16aa22cc01b11c1 0x6c71a446b8036 0x8e00d80228903) (w 0x5721ebc01b07ad 0x6c02b415d8036 0x124e00d88be80af 0x48a084c01b0211))) (q (q (w 0x18401f401b8036 0x135632788d88247 0x1bfa26cc5d11ce9 0x19b441844db803e) (w 0x138607e8b7e89bf 0x130c41944f1905e 0x20bc257862d107e 0x14061e583c70c72)) (q (w 0x140e1e583cd14ad 0x2af2278c4f10f29 0xe042ad450789f6 0xa6c1bc815c8a13) (w 0x143619a83c50ab6 0x15b41a789390895 0x112e2d785e90f5a 0xf2c1e6801d14ad)))))) (q (q (q (q (q (w 0xf2c1e486d28a37 0x131c55c88328a4b 0x1bb407284b90eae 0x2641e38257033a) (w 0xc4c328826b107e 0x19c429244c78a02 0x131c27087948a4b 0x1e52263c061105e)) (q (w 0x138629284f31c76 0x2392292c51b098d 0x14e604c8be517e2 0x1e520d5c1ab0c21) (w 0x1cd415b81ab0a72 0x83402a85ed0572 0x91428084c70a3a 0x1561898525102e))) (q (q (w 0x9a0d5c51b102d 0x9e28e820d0bc6 0x8361e583c909c1 0x131c02a80270355) (w 0x1f9202ac5010626 0xf341e380550d66 0x1aca02ac501106e 0x140441b83cd078e)) (q (w 0x9c030882e898f 0x17b43ca86ff15a2 0x34fc4be806d0116 0x914280831314be) (w 0xef62f183bc804f 0xc4c317853909e1 0xadc19a883f077a 0x131c3f28245004e)))) (q (q (q (w 0x140c135402780aa 0x9e0138669102e 0x1540138335107d 0x137c1e14027874e) (w 0x20e42808837074e 0x172c19b4027804e 0x1f9400e80271076 0x2b8a19bc26b00ab)) (q (w 0x9c41d83cd078e 0xe9c11b8836874f 0x15602a8337107e 0x18fa19bc6710e5d) (w 0x13cc0f681371aba 0xf341e483c70aae 0x8321d3c2450796 0xf1c33884b501ca))) (q (q (w 0x303410c420d8796 0xf341e483a71072 0x20c4106881707ca 0x20dc2e48061105e) (w 0x15418980271076 0x20e450988e4874f 0x83440b83a70cda 0x17241e683c71062)) (q (w 0x20bc013883b106e 0x13c402a809900c2 0x4a441d420d80c2 0x20dc10680ef004e) (w 0x9c405084f08253 0x15418982f10252 0x197c42081290c72 0x19ac40b8635048a))))) (q (q (q (q (w 0x286094823700aa 0x8361d28235102d 0x2cf409b84f31061 0x20e211ac3cb0792) (w 0x9c41d82350446 0x175c02a80a1041a 0x6ac05083cb079a 0x12ba013c129046e)) (q (w 0x20fa02ac3cb078e 0x1ffc02a84c30c62 0x18f44174055804e 0x20cc01387ff00aa) (w 0x1565c081c4804f 0x2861e28187031d 0x4a61f584210521 0x2a0c3c3911c15))) (q (q (w 0x91410b8c9717b6 0x71623e8bc08357 0x8f2106c4691801 0x30425841df83be) (w 0x8d64ba8e868183 0x203c3a181c31495 0x130c01f423d914a 0x175447f84290c72)) (q (w 0x2aac2d2885f1526 0x3aca1d2c60d01de 0xe9607783a51492 0x2aac1d28223113d) (w 0x88c45043a581de 0x88e07783a51556 0x203c4528509104d 0x22d408a43a5914e)))) (q (q (q (w 0x9c402f43a784e2 0xf0e13e83c4877b 0x203c1e2c0fd02f1 0x143c08a83c3031e) (w 0x3f4695418f877a 0x69607781a4877b 0x1dc403681370355 0x3bc18d43c795a2)) (q (w 0xf260778bfc8637 0x9061ca82410c31 0x2c1a1cac5d10f81 0x3bc2a743cb9e8e) (w 0xfae47f87c0879b 0x22d20f1c99d03c5 0x11d40e34429846e 0x53c4768870895f))) (q (q (w 0x1fb43a144c79316 0x6e643887850372 0x3bc496809900bd 0x18e400288d10d86) (w 0x163202fc84f1316 0x9ac1e544df8456 0x17c25384af10e2 0x234408288610372)) (q (w 0x131c4c5814f000a 0x189c3b3405f90e2 0xf2e199861a8373 0x6d647681b5160d) (w 0x203a214c2570851 0x17c3b38d4d0a22 0x2184214884f08ea 0x5643fa44af90e2))))))) (q (q (q (q (q (q (w 0x46c17481c701ca 0x213c23a805f10e2 0x131e25788610852 0x78a03ec07d1e19) (w 0x45c03e857301de 0x17c3b387430362 0x1f625784c70f0a 0x1d0c0d883330c45)) (q (w 0xf2c01941e3901e 0x8ec167403381de 0x32c24a83d90472 0xcc138899d0132) (w 0x1f440781e3104e 0x17c3b38009000a 0x12bc26387430f0a 0x137c66140338852))) (q (q (w 0x15cc07786970512 0xcc09b88d1104e 0x1e1426387430362 0x17c3b38005095e) (w 0x95c31c88b48067 0x46c0da40338066 0xcdc430407d90e2 0x1cba0d8c0ef0066)) (q (w 0x6d6077857b0066 0x2c1c45382a511d9 0x21841718ed50f96 0x46c43881b1104e) (w 0x1f2a0f1c05f036a 0x1f415288a71daa 0x78c1398d2b081a 0x21c40da884f0236)))) (q (q (q (w 0x17c4308009000a 0x377a004c1b1104e 0x29b4413407d81de 0x62e077818a8363) (w 0xefa0dac0ef0501 0x3bc18e41e381de 0xa2607788b68503 0xc7a152c0ef0631)) (q (w 0x3bc54f42cf81de 0xc660778aa685c7 0x328218ec0ef1525 0x3bc34e431f81de) (w 0xefe01386be866f 0x1b1a1e5c0270d89 0x9c1e743d9804e 0x10a601386b8879f))) (q (q (w 0x169a24ac0270d79 0x9c5eb44af81de 0x4960778124898f 0x3ca26fc0ef1465) (w 0x9c50b40f3804e 0x506013814089c3 0x9e2216c0270859 0x9c05f427981de)) (q (w 0x6a607781a8817f 0x1212278c0ef1e01 0x3bc220448581de 0xeae07783aa8883) (w 0x62280c0ef0c21 0x3bc4a44019804e 0x142607786168a07 0xd42075c02701d5))))) (q (q (q (q (w 0x9c269435181de 0x1446077862889a7 0x2a3a170c0ef05c1 0x9c038451b81de) (w 0x2f607780bc80e3 0x962292c0ef0c8d 0x9c0734259804e 0x2c607780b081cf)) (q (w 0x4fa29cc0ef0cc1 0x3bc025413f81de 0x3bc2864027804e 0x28607780a08097) (w 0xf0a1d2c0ef0749 0x3bc0c743c381de 0x63e1a9835481df 0x1672181c1810605))) (q (q (w 0x17343e044918922 0x14fe2e487c08a1b 0x652120c1e50481 0xd5c69c419585ca) (w 0x1f021abc1670a42 0x36e41f5454399b6 0x26a407e86ae8a8b 0x152631a87c08a8f)) (q (w 0x15222a7ce47113d 0x19a43e0455799b6 0x94e12985ec8ab7 0x15863d481af10ed) (w 0xc6a2b8c13702cd 0x15d619a84cf0bea 0x117a2c6cf270f81 0x20c147458f8536)))) (q (q (q (w 0x9d410f800a8b27 0x31a438c45a5852e 0xd543b3892f02a2 0x1e8c05b80f701d2) (w 0xdec36080f30852 0x1f4444088270ae6 0x248c0268dda81d3 0x35401a8718809b)) (q (w 0x6c207bc12f0266 0xd52097c33301da 0x12420a45a78c72 0xc140a288268093) (w 0x1bc07b8742882b 0x39407984dd0086 0x59c3b8818b06aa 0xcc428786c10fa2))) (q (q (w 0xc4c3e88881065a 0xdec0978767060a 0x209c20a857306fa 0x3de21486c08087) (w 0xf8a097cccb07c5 0xc164bc84b904ae 0x12e400781050be1 0x3e0db86ff12f2)) (q (w 0x10562948cf307d9 0x70c0e0800f0405 0x5b60b680d2801f 0x2470f84b90e31) (w 0x143e18286a10b96 0xb1412385bd0acd 0x31a411b800b03ba 0x1a8412b841f031a)))))) (q (q (q (q (q (w 0x80c2878c2f0b96 0x63600780890382 0x4dc11b86971631 0x2cd423d81050fea) (w 0x31140e082030822 0x1edc044844d0836 0x6342348ac307e6 0x241411b441f801e)) (q (w 0x253c0ec862d1e8a 0x107c74284ad03ba 0x2b0c1ef83f30f6e 0x6342088469188a) (w 0x704101800f0112 0x11a47098f06831b 0x6bc3d1441f8822 0x15ac3168b6a88f7))) (q (q (w 0x2b5c08987b7060e 0x81403d84670062 0xdc70983f7006a 0x1e4c68581c10406) (w 0x11ec2e586a1003e 0x1682018c18d001e 0x2b5c3db807b082a 0x91c21183f31356)) (q (w 0x1e4c0188709091e 0x11ec2e586a1003e 0x6bc007818d083e 0x107c23d85cb176a) (w 0x1e4a018c18d001e 0x95c0314307835e 0x7e41cd8e1880c7 0x11a405943f388de)))) (q (q (q (w 0xadc76d86ff0072 0xe404586fe8073 0x107e07e8f208073 0xd8a211c2ed0f81) (w 0x29a2247c8d714b2 0xe0418c450f85a2 0x372429b87548633 0x2d4441645379056)) (q (w 0x19da2b9c4f509f6 0x62a2d4c39b069e 0xad437f45ab8286 0x44c01a826c8b5b) (w 0x16ee57c87c08b6f 0x13822decca50da9 0x376c661822d0462 0x138661d82808463))) (q (q (w 0x14e22ebcc3b059d 0x125437d45e18b96 0x179e1a087c08bcb 0x21b22f7c1ed059d) (w 0x294a2fac73f0386 0xfc4503411d823a 0x19c0328291000e 0x87c31e834a800f)) (q (w 0x16dc09980b50c5e 0x47437f8113006a 0x1aa032c11d00d6 0x38400343f1823a) (w 0xd42db8133025a 0x1941f881130dfe 0x1e08e8b05023a 0x2072032c9ad10d9))))) (q (q (q (q (w 0x28b403d4307860e 0x1a8431c863d00ca 0x2d403680830536 0x1bfc01a8067015a) (w 0x1c08e82bd160a 0x1bfa003c11d00d6 0xd40354067823a 0xb82033c11d00ce)) (q (w 0x87c66886a1003a 0x18f4030862f0696 0x38420981330b6e 0x1ac0338113025a) (w 0x1c08e86ff160a 0x88c34c8ac480cf 0x1a1403285990ac2 0x18f431c80610a6a))) (q (q (w 0x13746198329097a 0x60c15e843b0576 0x1ac03384d70826 0x20e08e80070dfe) (w 0x182056c40b0681 0x1374041830d080e 0x474035806709ae 0x121431c80648107)) (q (w 0x1a2c2b08ad30cc6 0x60c21d84dd1866 0x20c37f84d70826 0x19c00382bd0652) (w 0x6da003c11d00d6 0x1a6c087819d0112 0x1fb408786b080cf 0x6ca041c0670b7a)))) (q (q (q (w 0x43c77e8007194a 0x19e0338083091a 0x11ea041cdf50d41 0x2d631c80650a7e) (w 0x19405a853f10e1 0x19c37f84690c72 0x44e34986a0816b 0x1a8208ec63d12ed)) (q (w 0x34342c1412d8116 0x1a8415c808b0bda 0x1f042e485d10306 0x19c03280b50dfe) (w 0x1fc08480c28267 0x2c1409983d10076 0x19c05a86ff000e 0x1e317806700d6))) (q (q (w 0x1a8201dc1f90d41 0x18e400340678572 0x4144e840078af6 0x53c391407f8332) (w 0x1e0c696807f02a2 0x2b6457989210376 0x2d612b86a080ff 0x3ae2061c0f10635)) (q (w 0xa6c12941098c1a 0x226c245845308be 0x4ce31a807f0882 0x1dec433842f10ad) (w 0x7e611d86a082a3 0x1a82111cc970d41 0xf1c3504217842e 0x12bc33a833a8477))))))))) (q (q (q (q (q (q (q (q (w 0x1f02129c7c1067e 0x149c3e042bb868a 0xca647d87c0857b 0x1f021a0c5010d41) (w 0x1444350434b9d86 0x6ae0d586a0878f 0x12c21e8c5110f25 0x9c48243f18aea)) (q (w 0x11c21580c0804f 0x233c58383fd002e 0x120c42b84b30316 0x5e69587bb10b2) (w 0x3cc2060c2e91035 0x30440e42e99182 0xccc1e188ce8183 0xff60f682808787))) (q (q (w 0x10a2190c3210d41 0x232c42b44078a2e 0x8561dc82148817 0xfc414243b994da) (w 0x21820c7c18f01fa 0xee469442858162 0x104e5a88c768773 0x1e8a0c3c155030d)) (q (w 0x1f02214c4ed0882 0xf34436442b9e7e 0x173444f442f90de 0x1734406443b912e) (w 0x13bc2ef80fd0907 0x225c1e6889e8963 0xace15982d2879b 0x96407a80fb080d)))) (q (q (q (w 0x227c3ec8475082e 0x206433e88c30f4e 0xb4e1aa84c10986 0xa02203c4851865) (w 0x1254690441784f2 0xf4672383d0892b 0x202a174c4b105d1 0xe7a258c80f0b92)) (q (w 0xac40ef44b38996 0xac61bf85d883bf 0x29e21d2c0b10749 0x21c21f4c3e90736) (w 0x2aac3e044c1890a 0x14060b787c089af 0x1c3a288c3810bb1 0x1a821ecc3e707b2))) (q (q (w 0xeec6ec4295852a 0x15040f082be8777 0x15f40ae8a7907b6 0x8746ba42bf8b5e) (w 0xde41cd839d0a42 0x389c43b421d857e 0x2b605687c08737 0x62c07e806106a9)) (q (w 0x1d6a1edc149073b 0x2b4a28bc8650a36 0x20643e5451b8302 0x13d45a0895c8a6b) (w 0x7440e88190a62 0x15061aa84750a52 0x20ac2bac04b0ff9 0x20ac40c83f08afb))))) (q (q (q (q (w 0x1ff431c835501fa 0x23bc40945998c76 0x130c35445b790ea 0x1b435b8d568b7b) (w 0x16f41de8805075e 0x16f623a81490302 0x166431c83550b6e 0x20722ccc01d0c76)) (q (w 0x16f41aa45b78a6a 0x16662cc82368b7b 0xd522efcbcb1025 0x206c31c818f0cfa) (w 0x63e2cc863b1006 0x22c15c84a50269 0x18e440c413588d2 0x166626185a6894b))) (q (q (w 0x2072094c4870251 0x169e25282690882 0x117a2fec6eb06a9 0x11d43d542af855e) (w 0x1ec4bb89428c1f 0x1edc0c083070c76 0x8dc0c78007035e 0x184630187c0831f)) (q (w 0x205207bc38501ed 0xd521c2c98106ca 0x16bc28f46138c56 0x18562aa83648a3f) (w 0x15622d3c5a7104d 0x171c4524559812e 0x1abc0924617913e 0xc241954125901a)))) (q (q (q (w 0x2c2b98b068613 0x18f404b8b611032 0x206c3038cdd00f2 0x15f440e882b0a3a) (w 0x57c0054573831e 0x19f403c809716c2 0xd54370886510ae 0x106c3038cdd0c7a)) (q (w 0x57e28e8927003a 0xadc221801b1945 0x2d441e98b6f06c2 0x249c66e85af0a3e) (w 0x17cc1a7401b8a3a 0x16f428e8a4d0036 0x204c40182fb0eea 0x7420d8607100a))) (q (q (w 0x6e0af851d124e 0x74526822b0d19 0x21920afc2d10a3a 0x15cc00d815f0096) (w 0x3cb43e0401b831e 0x63c00d863502bf 0x162c05e80ea85f7 0x23041d780130b22)) (q (w 0x100c25384d2817b 0x121c2a882d301ce 0x114c1cf83df0916 0x106c20e844d08a2) (w 0x109c0368013017a 0x5241d788c10a56 0x219444b889f0876 0x63c0c088890fb2)))))) (q (q (q (q (q (w 0x17f2073c6350baa 0x1134228845307ea 0xc4b583ef084a 0xebc2c0835681d7) (w 0x336c075806d010a 0x39c03c82d50d42 0xbec00d8673031e 0x15442728642810b)) (q (w 0x114c1ef8caf1952 0x2f420d844d08a2 0x5ac2e6806d084e 0x200c2b4880d0d4a) (w 0x10bc07380851016 0x1754339818f0302 0x21617d801b0c6a 0x3cc05ec06f02cd))) (q (q (w 0x1d0409984cd04b2 0x37ec22684690f6a 0x21f416883350636 0x122075c1490f9a) (w 0x5ae46b836303e2 0x14402d80e102f9 0xfbc1a784250522 0x14402b8d0e80a3)) (q (w 0x1d940758dfb00a3 0x5240a283790a1e 0x3cc1a886c080af 0x1144234891100de) (w 0x1b4028806d089a 0x1d8c43c87c9075e 0x143c20f80570b9a 0xde416883350636)))) (q (q (q (w 0xdfc797837d06f6 0x1467988149028a 0x21f4448816b075d 0xdf41bd82d10c6a) (w 0xd8a02bc149028a 0xd5402880570b12 0x3cc466d8149083e 0x19cc0c780e70a92)) (q (w 0x214168801b0c6a 0x5bc17e405185f6 0x6c31a818f00a2 0x15dc44f401b85f6) (w 0x120c40540518876 0x6c0c7842a80af 0xb6c1844085803a 0x2c3407284f50b4a))) (q (q (w 0xd5426184751a56 0x80431e8005012e 0x123a070c14900f2 0x12c416883af00da) (w 0x22d4649801d01c2 0x3d0428e81e90292 0x63c04285391ea2 0x3d243e040858036)) (q (w 0x39e47f854881c3 0x6e0c7801b010a 0xe042d940858c22 0x21940a483af00da) (w 0x1a8441588ad0c06 0x3ae0c788970ba2 0x13242ea842d1295 0x9a427d8eb9099a))))) (q (q (q (q (w 0x183440f85350c7a 0x161c301882d1036 0x5ae00d808501d6 0x13d423083791599) (w 0x1db43c584ff01be 0x2d640058b0d1aae 0xa6c15b847505c6 0xd540f3859304aa)) (q (w 0xc7418e1d012e 0x60403c863d0402 0x79e76488670c06 0x235c2da82110091) (w 0xdf41bd82d1075e 0x79c40a8a4b028a 0x3b2444685d10d42 0x180c0c788671132))) (q (q (w 0x6c04280eb0b0e 0xbfc566404982d6 0x9d4195859301be 0x1a8410082a904aa) (w 0x1dec27a85d10222 0x260442e8517065a 0xd5470783190706 0xc0028e830c7a)) (q (w 0x1aaa002c38100f2 0x60402480050dfa 0x2140758603031e 0x1142002c16b0036) (w 0xedc370841b0782 0x38744ab810701aa 0xd540d68d290536 0xcb419f875d023a)))) (q (q (q (w 0x6f440285db13b2 0x174442b840b0d42 0x21dc042818f10da 0x180c002881d10ea) (w 0x6c43b8e270036 0x10aa002c005103a 0x14fc45340498c06 0x382042c6031132)) (q (w 0x7a43e040e19ea2 0x2140c780e10dfa 0x6c301818f0092 0x172418f4049800a) (w 0x21d4436887110ee 0x180c0c780050092 0x180c0af40058036 0x14301858c8093))) (q (q (w 0x122042c18f0036 0x63c00d800500a2 0x29605286a080a3 0x15a075c7c119b6) (w 0x14407587c11c8e 0x140248603010a 0x21b200dc18f0036 0x6c437881d0ba6)) (q (w 0x1f02002c18f000a 0x3d443e0401b8876 0x1403086128093 0x1403040518a4e) (w 0x206c2748050810b 0x2a52028c81d0f82 0x1441ac83b10492 0x1ff2028c7c1000a))))))) (q (q (q (q (q (q (w 0xa42075c3b1073a 0x3aa088c4591346 0xd82075c00500a2 0x1e4375896b08a6) (w 0x24942048360823b 0x18429e415f8b5e 0x1f0433883b10316 0x146028800501d6)) (q (w 0x1a82075c2d50d41 0xec42ba416b9c3a 0x3cb479f882b000a 0x16da0dec051031e) (w 0x6f4416881b00c2 0x132c4ae41bd800a 0x21343d6839f069e 0xfa46ba81e7856e))) (q (q (w 0x18447783548403 0xec4432881310ea 0x92635b83368423 0x1161bf84fd0089) (w 0xfa422582b718cd 0x5260a483030ad2 0x11639880450ee9 0x3a9a12ac2b90d69)) (q (w 0x200c02283e903ce 0x161c138833512ee 0x2012022c5af04aa 0x52402282490096) (w 0x6f41d886970b5e 0x63c647800500a2 0xd54174808506aa 0x6f41d88181010a)))) (q (q (q (w 0x1160c7800500a2 0x217443688ef1419 0x11435085d11016 0x1402881bd0762) (w 0xf6c2584045831e 0x8441d8804503d2 0x63c0028051037a 0x18461e8354808b)) (q (w 0x1402283b11d92 0xd541d885de808b 0x6f40028865010a 0x5264bb8e2680a3) (w 0x52426187cb0d55 0x11400280510762 0x160428355037a 0x2cc39e831503dd))) (q (q (w 0x1a8415c84690116 0x2b2022c5d11e82 0x1bfc02280050302 0x63c0c0806500d6) (w 0x1600281af000e 0x11641586651159 0x572028c0fd002d 0xe845268b0904c2)) (q (w 0x219c3068864810b 0x3d1c69540ad8bf6 0x1a4403f89d68167 0x1fe03f886e8293) (w 0x8fa0c0c1cd07b1 0x2fa045c4690116 0x1dc167828105e6 0x2f2023c04703ea))))) (q (q (q (q (w 0x11c46740bd8272 0xce427340bf8316 0x95c0978a768273 0x164097c9350132) (w 0xf8a02cc9350432 0x1e9a0dec2570ca2 0x383c4a741cd8c5a 0x15c3e041e78e42)) (q (w 0x846634872083df 0xb4400e8cf30159 0x8463288210815b 0x22f211fc2ad0d41) (w 0x242435042498c72 0x9662ac871884af 0x4e63aa81391055 0x22b2130c2f50ed9))) (q (q (w 0x1f0213ac76d1266 0x92468042a989de 0x6f44fa89348493 0x91e12386a0855b) (w 0x1a82122c2450d41 0x8143504097812e 0x7ee0fd86a0840b 0x1a82149c2930d41)) (q (w 0xadc3504297852e 0x93e138824e856f 0x22d214cc2990d41 0x21c35042b984e2) (w 0x26604c86a0810f 0x1a82146c28d0d41 0xad435041fd83fa 0xb4e13889ce856b)))) (q (q (q (w 0x1a8216aca770d41 0x29c435042e392da 0xb1616286a085d3 0x1a82179ca730d41) (w 0x1f5c35042f59192 0xbfe23186a085f7 0x1a82181caef0d41 0x27b435043099322)) (q (w 0xc7e61086a0862b 0x1a82195cbf70d41 0x31bc350433998d2 0xd4666b86a0867f) (w 0x1a821abcc890d41 0x2394350435999ba 0xd8e1ea86a086c3 0x1a821bfc99d0d41))) (q (q (w 0x30fc350438397ca 0xe8668686a0873b 0x1a821d7cae10d41 0x37fc35043b79236) (w 0xf5679c86a087a7 0x1a821ecc2710c0d 0x9c404243db9312 0x6b60d686a0810b)) (q (w 0x1a821f7c9150d41 0x1004350440396b6 0x102656d86a08803 0x1a82205c271173d) (w 0x3854350441d9a7e 0x109e1388b20883f 0x1a82005c00b0d41 0x2f7c350442d9aaa)))))) (q (q (q (q (q (w 0x112e59e86a0885f 0x1a8222cc97d0d41 0x1cf435040418082 0x120e49a86a088c7) (w 0x1a82173c27105cd 0x1de435044879596 0x13265f786a08917 0x1a82265c70d0d41)) (q (w 0x11cc35044cd8e2a 0x134e54686a088e7 0x1a82250c4a10d41 0xb0c35042d985b2) (w 0x13963c686a08587 0x1a8200fc01f0d41 0x8c35044e78afe 0x13fe66886a08047))) (q (q (w 0x1a82287c2710ddd 0xa1c3504445888a 0x86610c86a0850f 0x1a8228bc6ad0d41) (w 0xf94350428f851e 0x147e62786a087cb 0x1a82295c6f30d41 0x165c350453596da)) (q (w 0x24604886a08aa3 0x1a82010c0210d41 0x13c35045598ace 0x159e5d786a0809f) (w 0x1a82159c2b30d41 0x194435040818102 0x24e04986a08ad3 0x1a821f1c3e30d41)))) (q (q (q (w 0x65435042e585ca 0x15ce32a86a0832b 0x1a82046c08d0d41 0x136c350457599ca) (w 0x28605086a089b7 0x1a822bbccbb0d41 0x3a435043d187a2 0x15f62d686a081d3)) (q (w 0x1a82031c0630d41 0xfcc35040398072 0xc1618286a087e7 0x8722bfc67b0d41) (w 0x9c40a4421d84e2 0x22e04586a08293 0x1a82138c271057d 0x4bc35042118422))) (q (q (w 0x96612c86a0825f 0x1a820dec1bd0d41 0x16435041df83be 0x4d609a86a080b3) (w 0x1a82100c2010d41 0x123c350425584aa 0xab615686a0857f 0x16ea247c0070f6d)) (q (w 0x23c6bc45818b92 0xb5407285ee8b13 0x162e04c8483033a 0xfa2c6c4b10de1) (w 0x39e429f45919d42 0x164e002879f0f46 0x16bc12a86ff0095 0x143d3851d07b2))))) (q (q (q (q (w 0x33a435a45978b26 0x1e6c23786ff07d2 0x164c2cb804b0b5e 0x1e62237c0050f4e) (w 0x5963d4838102ca 0x19c14784630415 0xc742e88039025a 0x1d3428886ff08d2)) (q (w 0x1e9c3cd8799095e 0x1e4c3d483810f3e 0x11bc2c080050f46 0xa3e00283130f3e) (w 0x3a2231c01d0855 0x235c536814b03e2 0x441b2837d057e 0xcd42e480331cfa))) (q (q (w 0x1f0415c809905a2 0xfc49688bc8023 0x4444980b10882 0x3d040f485690132) (w 0xc4c23187c10572 0x4619a801d051e 0x3a64118485104d 0x3d040de84b90d61)) (q (w 0x3a41b6814b8572 0xc4c147801d0022 0x4dc1bf40e181c2 0x3a653682bf01ca) (w 0xc4c27b80070095 0x4640ce41f181c2 0x13dc2b4809903e2 0xa3c070851d07b2)))) (q (q (q (w 0x372409c40e18626 0x1ccc2c8881d099a 0xc4c134881d055e 0xa3c411882b0ade) (w 0x128c19c81bc8233 0x46614783130232 0x4e618982690e25 0x46409c8ea1091d)) (q (w 0x208c413882b0ade 0x2c40914119903a 0x126443041398626 0x19c4030803f1e7a) (w 0xc4c08c80e10f82 0x27d425041198bce 0x2b1c3b381f1860a 0x18401f8ea10a9a))) (q (q (w 0x4e401988931cfa 0x38408c86971e82 0x46614783130ad2 0x196c0e084c110d9) (w 0x4640de83390406 0x1b0a08cc28f0626 0x4e608c83a7173a 0x1b0c19a84371e79)) (q (w 0x179c24784c3074e 0x46608c82b90272 0x46608c8f510579 0x46209cc08d063d) (w 0x12e424642af8096 0x95612a82bd837a 0xce474d8e110271 0x4e60e082030a2e)))))))) (q (q (q (q (q (q (q (w 0x4642d78255055d 0x116212ac313051e 0x10c4730822b0536 0x80429388650f12) (w 0xa3c12a88751056 0x80608c80b901c2 0xabc44b85270729 0x57c22742558402)) (q (w 0xafe2348089055f 0x87c1108d1b0501 0x36442a9856d1946 0x6dc2e881f507d2) (w 0xa3c15f85f5091a 0x21429480b901c2 0x9540038bbf0402 0x1a3a070c3350232))) (q (q (w 0x46412a80e1057e 0xe9401f40e1851e 0xc4c070801100c2 0x38419a842b0736) (w 0x1f02008c0e1128e 0xc4c14780110296 0x122008c0e1128e 0x460708011008a)) (q (w 0x126030862b007d 0xb8c2c185950bd1 0x90c6af802f03f6 0x7b414080e506fe) (w 0xa6c2aa8459052e 0x440708a4b0512 0x4661478099066a 0xf7c38783e71175)))) (q (q (q (w 0xdec22786c914aa 0x11a4044829d053e 0x17443a48a4b0512 0x223444c85dd03ea) (w 0x52e19a882d0fba 0x52c72383951045 0x38414785870232 0x46607089470022)) (q (w 0x4dc1ad859f032d 0x65e2b481388297 0x39407f814b0461 0xa7c0fa88d70502) (w 0x5820a5c33503c6 0x22422684ad0972 0x3c2e880a308d2 0x65c0e082030f82))) (q (q (w 0xc4c14780110232 0x6da0f1c0e1128e 0x145c4ab81fb9c22 0xbc56142018672) (w 0x107c14b824308d2 0x1a6c0418067010e 0xc4c2b48201091a 0x11fc43b83810296)) (q (w 0x78c40e886910da 0x3841478119091e 0x389c456402f8022 0xc4c05a82108233) (w 0xc4c0cb81191486 0x20ac43a8011051e 0x225c1ca802f01c2 0x46070802f008a))))) (q (q (q (q (w 0x3f40b8402f8ab6 0xc4c008862f007e 0x172402181b0808b 0x18bc01f80fd008a) (w 0x1e8a021c3130022 0x9aa022c79f0b92 0xbc02280110086 0x19429f81828087)) (q (w 0x10e00886690086 0x10c18983050559 0x1d8c1998906816b 0xfc13585c9016a) (w 0x3cfc18980110c5e 0x34ac0f440b5805e 0x39f40f8811b04e6 0x15a401780b50012))) (q (q (w 0x10c317803f04d6 0x19a41d383130022 0x4dc3fa40438022 0x3862848ad2816b) (w 0xce43998959083d 0x207425183270386 0x52e09b82c08237 0x17aa0b8cac108d5)) (q (w 0x16c4230842107aa 0x6c63178010832f 0x70e229871115f9 0x1964034830d02f9) (w 0x37c2bc80810a16 0x114c1908c650386 0x140c0c581371296 0x30427d84bd098a)))) (q (q (q (w 0x20b440e83591036 0x10c0cb851d02e2 0x208c2e881ad0022 0xc4c01f80fd005e) (w 0x1dc2040c7930362 0xee20d6c7a91d92 0xfc07e858710b2 0xc4c01f8bcb0626)) (q (w 0x78e58185a08387 0xe0423a81e99e86 0x70c3cd89a10f32 0xfc168851d02e2) (w 0x5c433481ad0626 0x4402180810a3a 0x6b618981b1007e 0x6b42e881a31131))) (q (q (w 0x14740b8802f0102 0x14b2040c0110086 0x27d41fc838308a6 0x128408283e28347) (w 0x68e18281a306fe 0x1d5426280f10181 0x30640e8313007e 0x314c459859503c5)) (q (w 0x11d427d80c10346 0x26440e882d1036 0x14740b880810ad2 0x44317803f0086) (w 0x2cbc3c540c18626 0x219c23a8261060a 0x3d0c18141a390ee 0xc14620837f13ea)))))) (q (q (q (q (q (w 0x19a41c08e27087a 0x68c16885690132 0xc4c317803f0182 0x10c28e81710102) (w 0xe040f441ad8022 0x304a0d8c47509f6 0x6c43be8e27060a 0xb440d181ad15d6)) (q (w 0xc4c317803f0182 0x14740b880810cd2 0x2a92040c0430022 0xb441c0892304ee) (w 0x1744411886d1132 0x19a428e81710102 0x9ac01780110086 0xaf437f402f8022))) (q (q (w 0x22e033808a8103 0x174407040818102 0x174418e40c180ca 0x2074411882d1036) (w 0x22642e882fc81c3 0x310405a81448347 0xc746128acf0702 0x3840d180070b12)) (q (w 0x20428e81710182 0x19a41898043005e 0xd469340b58022 0x12b46e9870b035b) (w 0x28c10189991d0a 0x7042348da70112 0x162405a800f0ba2 0x10c00880810182)))) (q (q (q (w 0x28e01780070626 0xe040a2814b0bad 0x38416881a30146 0x19a428e81710182) (w 0x10c008802f0102 0x46008826b0626 0x34a2017c29b0a75 0x742d34043842a)) (q (w 0x1e6c26184288103 0xa1443240a38f4e 0x30661b8572816b 0xf8c0a786db06fd) (w 0xc4c1828b130182 0x2d442b40e1850e 0x2cbc0588788816b 0x19ac05a8475038e))) (q (q (w 0x8ba05ac313007e 0x2d605a877d037e 0x19ac01f80a301c2 0xc4c008818f0102) (w 0xa62040c0110c72 0x3861688a191e86 0x124c054843904d9 0xfca054c0d51d1e)) (q (w 0x4dc6ab8467069e 0x4b4247803b0152 0x286414b40a981aa 0x39407083790152) (w 0x2a62478475025a 0x2a4070c1650f4d 0x1f0401887991a56 0x1ac582879b0986))))) (q (q (q (q (w 0xe24040848f0dfe 0x18043c983130f4e 0xb12040c011031e 0x18c02d82470ab2) (w 0x16e00880810906 0xe2418c804b0f51 0x104a031c3130f4e 0x133a040c0b9005a)) (q (w 0x130c04080a9943a 0x1e6c031848f0072 0x1e4c18987a70712 0xe602d8011031e) (w 0x14dc497833912b1 0xcec01f4063903a 0x9a4415881d00c6 0x18143bb40638626))) (q (q (w 0x183403186030aaa 0x2074415804b105a 0x38444aa406380b6 0xc6413a851f0672) (w 0x12c31c803f066a 0x12c30a40818626 0x18c02d80110102 0xb642d440818072)) (q (w 0x51605c857f1aea 0xce425f898b0e41 0x51408c8a430a3e 0x219409d89a48233) (w 0x28845a884f50277 0x152c05c857f1aea 0x4a41e741458cd6 0x116c36b82570706)))) (q (q (q (w 0x1d1c4a5845308ae 0x3b8c7138a430a2e 0x21d408c8145115a 0x18c1b680811112) (w 0x1754008854b0b0e 0x90a031c03900b6 0x19c041841f0812 0x147c09c8201091a)) (q (w 0x6dc28b869a8103 0x16c00880630102 0x180424d40398072 0x2e74413405b8f46) (w 0xbf2031c0391056 0xcd4335845f115e 0x20e03180818072 0xe4041849b1149))) (q (q (w 0x209a031c0630cd6 0x5fa041c0390bc2 0x16c041836d031a 0x18c008818f0072) (w 0xe04137872c80b7 0x18e42a0881a80c7 0x4244164083810a 0x9a440e84a50106)) (q (w 0x33cc43240839056 0x14a40258639007e 0xe402d8083010a 0x2b0a08cc3130022) (w 0x2f4c694412988d2 0x7ac05641398db2 0xfc713832f0272 0x1f6444488ad0c72))))))) (q (q (q (q (q (w 0xc4c04181190102 0x16c008854b0b0e 0x63429c40818072 0xb3a041c307103a) (w 0x402056c0ff03e6 0x5340b182070f72 0x2b41df83cb0da2 0x248c02681c9045a)) (q (w 0x182c53c83791bb6 0x17fc20a85fb08f2 0x123c2a58587070e 0x214294866b05a2) (w 0x16c04080830072 0x21da026c011031e 0xcd4070818d00c6 0x20c026836d0cd6))) (q (q (w 0x440c780810072 0x1e9c0c688748073 0x63c041836d0072 0x4201cc0810022) (w 0xc1a01cc039046e 0x18b401c404d8236 0xe62a280118022 0xca202dcdb90f81)) (q (w 0x2c443740638022 0xc1406040818b8e 0x2412c80b50107 0x185c1128db90102) (w 0x18e401f818f1352 0x18c18980390022 0x1232004c0390c5a 0xe6043808d03f6)))) (q (q (q (w 0x162c4d481af1bcd 0x24031822505a2 0xb4c3e040098022 0x260088db90012) (w 0x21e07283fd05a9 0x1e7a046c01107d5 0x232056c7a3080e 0x8da046c01111f6)) (q (w 0x66a004c08d0012 0x4401c819d010e 0x26416a837e810f 0x16e008805a811b) (w 0x1ddc01f86a31035 0x207418983050c72 0xbc14a404d809a 0xfc2017c01104a2))) (q (q (w 0x1d5431c803f01e2 0x16c79684a5009a 0x1e4c41580110626 0x11942d4404d800a) (w 0x11142af8c770bda 0x2405c80110aea 0x13bc0028011087e 0x1dbc2c780050022)) (q (w 0x16c04586ff0562 0x24002831309da 0xb44074405b809a 0x10ec058c099066a) (w 0x16c02680111b72 0x28642ba40b580c6 0x13400880090172 0x30619a858f066a))))) (q (q (q (w 0xc143c4864b0275 0x20c3c440e19b72 0x2c4c3b58623005e 0x26431c803f01c2) (w 0x2e418980b50182 0x16c02680110012 0x147c28b81b6805f 0xb5401581cf0242)) (q (w 0xe40ce819b0192 0xc4c02d802f000e 0x1e9a015c0090022 0x8dc277402f8756) (w 0x140088ec1005e 0x93410c402f8056 0x8dc05c80110626 0xac017800900c2))) (w 0x280409982368057 0x275444f8599113e 0x440318cdb0b9e 0xbe2ad802b8056))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150620989089882620001),(2,16644522015),(3,1761313),(4,16107651127),(5,810742502202130478),(6,98967590600851),(7,9664471073),(8,15772106807),(10,15704932475),(11,64681774496884212155801622),(12,272377033559373145159623761934),(13,1117021365884371064),(14,1007731),(15,6899793932026177134622),(16,1116995523334570030),(17,1085466478256726062),(19,166077901963578938770312482758174221533215),(20,139104932995288),(21,139104865435703),(22,1139543211708235809),(23,139100704063543),(24,8671010126429210550305),(25,1080951331609247855),(27,12282028065),(29,54408192741708868270538785),(30,138555109105784),(31,14362787926),(32,6973711529760827613230),(33,20771662172869205277385516241163501600),(34,1080990365010223134),(35,2312449727995836954613073678876687),(36,6715159841063861714976),(37,9335137998007966294048),(39,9334894760748007702574),(40,64681774496884213699313695),(41,14362230870),(42,71031328720404924974973062),(43,1053968768856612918),(44,8634112156677161869358),(47,1080951332012187760),(48,1761394),(49,12483149879),(50,126454441230369),(51,132503030603822),(53,10604445729),(56,117570212826463366564462609),(60,1035928528602734689),(61,12214255649),(62,4464575984431777832985),(63,15704342561),(64,579392815087677248466957295648),(66,9335137998015013797935),(67,6862904898550722052129),(69,132503366148142),(70,8633913987296897712174),(72,1117021912754487342),(73,1040424983082360878),(75,9597673518),(76,10671480878),(77,1053968764360220768),(78,117660295028871),(79,6715326474799226216518),(80,6124571259341619060758),(81,614090801750051972747897339934),(82,70730646787499857239875630),(83,6936818038314202529935),(84,623996739030363891632945168414),(85,100059182383134),(86,74962256289177173317918750),(87,9150621006128822747168),(88,48059302880234275615465518),(89,614090802930449933184042459158),(92,139104395567159),(93,7674692314208865927282),(94,144132232452382731),(95,282281460936991815748733362198),(97,391843957598208025),(98,544988884380098577),(102,111611974221965),(103,8154433776309922652310),(104,950359589014364275),(107,4612235507614672707613),(109,66497856869814173953056908),(112,41210814413741401611632548035825197102),(113,13959880839),(115,131957100691571),(117,1053944579668107310),(119,614090801749889837661069508639),(121,14351814606019314769930),(123,2028392002349619767213411964895238),(129,842266599142613106),(132,4612231017210728611896),(136,968390481808597134),(137,132502560841774),(138,8188182575),(142,41210956514424090642065429737929105440),(143,126458199761035),(145,12214747222),(146,1080992565644124214),(147,8117409652433872838689),(148,132504440004753),(150,9731956782),(151,1053944578057519150),(153,70726625077493882205962296),(154,76171219020307544910471214),(159,88859811129698100147765288),(160,14351832620417824284678),(164,128650309918753),(168,138548934819928),(174,1139543212648005808),(175,76473708761182573487063239),(176,8486416584904092278831),(179,17594266632206),(180,9335174026262544769126),(181,100617126207534),(182,537330661148938949023587524723),(183,128658296397920),(184,1139547611097555170),(185,4612231017210057252889),(186,74961296707180927906406422),(187,698121168188039223),(188,15503638614),(189,138550679814198),(192,4206335084793312657414),(193,131951999451169),(195,102816485187731),(197,17594266632214),(200,247715023680618510),(201,30239925461017),(202,8523238029752802369582),(203,132506923409454),(208,86871888756769),(210,8389509211),(211,86871620321313),(212,436899197472727065),(213,1058448727105191982),(214,75263159357830594108203143),(217,657604719695413281),(218,216198623455920142),(219,10470162465),(220,72541157491532648604631072),(222,8671005642624014008366),(226,64987621918987124745617555),(229,67077927485475),(230,127004197191710),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,702640715096104976),(236,92918531571846),(237,95117554827398),(238,99515601338502),(239,8671005642624953622574),(241,71032730596361443035799634),(243,614062390369869465734733291552),(247,1053968768856703030),(251,1468229558448218118),(252,102815948431406),(254,127004935774254),(255,247723820176318481),(258,127004801294382),(260,69519064343934264601337886),(261,1035927981128999046),(262,132505580740743),(265,9298276032307884908576),(267,1058448728111824942),(270,42041866001037801945406582338802278432),(273,842268248410013742),(276,4243233078744281964594),(281,9150287675433960472608),(282,623996741096673937570281209888),(283,1892466),(284,69823362131476081516896302),(285,71031291376486438624559135),(286,74962256072996693952176176),(287,100066228879406),(288,8670811987840976789619),(290,129205167022126),(292,136349643227225),(293,9150287688078612226075),(295,1053936882281431087),(297,4612231014461949534233),(299,114362766581806),(302,1053954476279447690),(303,30239791243289),(305,9150404794863399067680),(306,37783433413509930248003671),(308,1116994974383554617),(309,2039922),(312,5132063720829809807805934358913071),(316,3288653839),(320,30790016876566),(321,1139527816330846322),(324,4026990624),(325,4612235521360850067547),(326,97318255845422),(328,14228750536),(329,96768433111086),(331,96768164479022),(332,93469629595694),(338,30790016974886),(340,1053968767246090270),(343,76473708761182573487063182),(345,8892366574258851520558),(346,97318121644078),(347,132503030800430),(348,131956831281199),(349,15704375392),(351,76473708761182573486661777),(353,1058446528417554478),(357,1139543212648169648),(359,30239925518358),(361,131957099716655),(363,127005807804470),(365,139102986346675),(367,102816485367922),(368,1080950780175179809),(370,118210050646062),(371,8633923006042299793455),(372,103915459821614),(373,819754100241612915),(374,1499259),(375,963870386419859479),(376,9334894774494520754291),(377,93469830922286),(378,129206374768686),(379,7933045819780329840787),(380,1139543210634739888),(381,1049465718582886446),(383,8892380109248801128494),(385,8486322022506594091054),(386,87421711753262),(388,1058448728581783598),(389,1139543212648243404),(394,1053951175127285806),(397,30790016974870),(400,1121528812326428718),(401,138549069201438),(402,71031291804385585078034547),(405,1040428282355720238),(411,8892393607397393236000),(413,544999333096513592),(414,136903761952921),(415,846779546095403054),(416,842266592565116960),(417,4612231017210325950514),(418,15704481888),(419,1085496717980688557),(420,463901001410535466),(421,136355146301550),(422,6899798440030495686742),(423,139103053611165),(424,8892141388778313203742),(426,14362820694),(427,101716235460654),(430,98968060395688),(431,1121499673859096746),(432,1058448727910498350),(433,810744701494034478),(434,66524480462880),(438,7718420539),(447,87421510402094),(450,76169041795563251288211488),(455,2515266397298923014271456770277404),(458,8188125231),(462,72846267097936695772889134),(463,16174973137),(464,128104447197230),(467,131956831371311),(468,9150404794860983148576),(469,8188272750),(470,9335174030106943537182),(471,846779545893888046),(472,1499250),(473,1139540462124204220),(474,508960090113048608),(475,8375664084310824402990),(477,3209981193745552646175),(478,4243161012903638130719),(480,78617229123610),(481,33549720847840844401811478),(482,1040431573171953687),(483,1058448720527736864),(484,409845160357371918),(486,1117021365884354675),(488,4766757483693952957049290386309150),(489,842268247806033966),(491,1121528814138736845),(493,87421510311982),(494,98967590625448),(496,138548666654744),(498,1035930730847363118),(501,131957100691578),(502,129208120270962),(503,71031291808886434852552750),(509,131953543487632),(512,6936818037214422122542),(513,6899875003423855263790),(514,132506990485703),(516,1040428280677720110),(517,797231153564221487),(518,842271545871089778),(520,132506922918027),(523,252231818991026191),(524,6899893026069574566044),(526,8597218666330316947502),(529,1499246),(531,8634112172069653667887),(534,71032730677460325618647086),(535,1058449279075696686),(541,1117021365884354671),(543,15705333875),(544,4501514514075243446304),(546,1085494518957285422),(549,1058448728715903022),(554,15235178610),(559,3758489632),(565,1139547611097555148),(568,128653464657950),(569,1085494515199189038),(571,134702725243050),(573,1080950779504500769),(576,9335137985368885264541),(578,67078330392679),(579,9335137998015013806126),(580,544983387359035423),(581,129207784005678),(582,10201727009),(583,704545),(584,842258351462817825),(586,30830265051093924579459078),(587,138553901146214),(588,4464621029226963460151),(589,8188207151),(590,9298240006267967348906),(594,1117019713663868986),(597,819738701105192983),(600,1080990366620835894),(601,1139545412074086514),(602,47834259308566),(603,124807925784691),(604,10671562887),(611,14942272545964605792262),(612,96768164503598),(613,9335137998013403193390),(617,127005002620974),(618,623996742093032377855052742828),(619,16913350766),(620,711631420736790558),(621,842259994824155166),(623,544983387358937113),(624,69519949675060362066911254),(625,1035911484024758359),(626,96768365748270),(627,806237802928947246),(629,549489738181656650),(630,1116992773749678110),(631,1053968767246000158),(632,436899193714614286),(633,549489187821797402),(635,1117019165787865203),(636,16443138162),(639,792726452881645614),(640,128658296488032),(643,4612122917624525316127),(644,7718420571),(646,8188158055),(647,76473450479735695974989871),(649,74962256289190369874346014),(650,517964540790104138),(651,1085454931639541806),(652,16711598166),(653,6040068127),(654,15436898419),(656,4026925088),(657,74960116142580705794457630),(658,8188157999),(661,9298240006267967332398),(663,436879402505281550),(664,436899747497443360),(665,1053969871657287846),(666,96768164421678),(668,942190),(670,963870381855465495),(673,128658296487983),(674,1080992568865931379),(675,72544183072846247602348055),(676,15704416366),(679,74962034455341736399396896),(680,1058448726903808046),(683,128658296430639),(686,1049453075944235176),(688,138549069316129),(689,9335169523209788039283),(691,842267148361449518),(696,85214298890254),(699,71032878246906565814698030),(701,1761403),(702,797230053380702241),(706,1117024664621220008),(708,1058472370631860363),(710,8855473085561676128310),(711,11878727712),(716,1040433776624935001),(718,6899793937529641377825),(725,409845160357314579),(735,9335169523759611019379),(736,1080950779638833182),(737,1135037413930401964),(738,118208171548817),(745,63229100089403),(748,9150404802557564420126),(750,30789479956497),(752,7718445103),(754,1472695771055865862),(760,87421241942049),(763,837769594504372278),(764,1035945572710858891),(772,128656149405838),(775,4243161012352741466143),(779,1117024664687673455),(780,6936818044912748806259),(793,6899902032168378056819),(794,15704481907),(802,770176012641493006),(804,53332421509149),(805,136347495669789),(823,1053944579600900150),(830,136345482371159),(839,136349106503713),(842,128655411290235),(845,10470228001),(851,131957099716698),(855,1080992565644091446),(858,132506990280849),(861,1035945575596540038),(864,14315123789751604543522),(870,7674750842310646415500),(882,119309226369078),(884,436899197539844125),(885,544988887064903712),(895,10604380193),(901,1035908187906162790),(905,62126165450784),(908,1080944184179867760),(909,9298240006262598221958),(910,819738701508083743),(912,1116972981198831736),(913,1053922586415644778),(916,1135033560404377661),(952,391843406298734618),(967,623991297536010052495511093277),(984,819735405792378934),(992,999534),(997,563003285842886688),(999,121502545149984),(1007,1135006073687965820),(1015,111611974123661),(1062,1139543212648169641),(1127,17594266599438),(1128,8855279415932480438384),(1129,8855148803293056737310),(1131,66524144877606),(1132,623996742093032377854448730280),(1137,138550679920694),(1142,1080949679992873053),(1148,131951059410991),(1151,131957100691567),(1153,138548934877277),(1167,132505581207753),(1171,1139543212648317130),(1173,1139513522008596634),(1179,963850593868234838),(1189,53332488618016),(1190,114905475416096),(1195,80273610948704),(1198,1139544862318485724),(1205,132504641192071),(1210,1117010367546597430),(1211,136351656443961),(1213,12550660235),(1222,102815008759955),(1232,1134993974026280990),(1234,4501523518525920698394),(1236,1080992564033478686),(1238,1035914782559707169),(1242,87421510402183),(1243,8634112134683976319087),(1245,1139513522210095258),(1250,4058499894839288782862),(1258,128650310320175),(1260,16912711773),(1261,508960090381090833),(1263,127007552815239),(1265,4612235524110098858013),(1266,1058472371437617291),(1271,128656149168266),(1280,1117021357562339383),(1282,65288746528713412862705809),(1294,9298275992726473170974),(1296,8053899350),(1297,16710942806),(1300,7651115062),(1302,463901001410535438),(1313,136349642858551),(1317,66524144861216),(1318,1139543212648317098),(1322,517946396499173414),(1328,2040035),(1334,517946396499173398),(1335,1139540460647653546),(1341,563003285842771994),(1344,87421510361227),(1346,118210050646163),(1355,57128644878783260614418486),(1356,64684246675877797279555598),(1357,128655075270710),(1358,131957099815024),(1360,562982392370028570),(1361,391843957598208031),(1365,16913350779),(1366,284759458443721495151372623899),(1373,13959913611),(1375,128649974259743),(1384,391843406298734606),(1385,10603937825),(1398,4501442453182267760666),(1403,109412078436487),(1405,13960298631),(1406,1035945575999684808),(1407,1116992773615460380),(1410,10604478497),(1411,53332488683552),(1416,14832705692),(1417,136351656902713),(1420,4501523517975896342554),(1436,544965794635972625),(1441,626470506330026353220102545490),(1446,132506654679185),(1448,1139543212648267957),(1455,74959156740737793943404575),(1474,1022419930287661190),(1479,132506923581645),(1481,1139544860908806325),(1486,544997681010171936),(1493,10671571089),(1501,1121528814205870288),(1506,4612231017210728382493),(1517,102816485294234),(1520,8855473083357954695207),(1532,103366643761299),(1543,103366643671197),(1560,9150665977250756026400),(1561,136350046027809),(1570,127007552954503),(1572,10671571079),(1573,128657693171850),(1578,129207784546474),(1589,13288718411),(1590,128653062004760),(1600,9298244509318241452204),(1603,102816753819818),(1605,76473708761182573486997692),(1608,1139539913509134509),(1614,716157561896435770),(1615,139100771573917),(1645,128658296397871),(1649,138549069307934),(1651,1053968771004096598),(1658,1139547610761617589),(1659,25840603807761),(1663,1117024664621293736),(1664,136353804386393),(1669,127004197142558),(1672,9298280541963685331113),(1684,68723436552224),(1685,517963990832963606),(1686,87421443252359),(1690,563017031415988284),(1702,100615985537171),(1703,70730646913609444308893830),(1711,132504641331335),(1717,4058499894839288782865),(1731,103366643605651),(1735,86871888846983),(1736,124806650757288),(1741,7490224873471770607772),(1747,136905372278929),(1762,98967590600800),(1769,1035926881885814886),(1770,9150620988537844391975),(1771,132506721845393),(1772,391843957598109727),(1777,968367938397724810),(1798,102815008792721),(1799,4612231007314721300512),(1800,87421711753363),(1811,68723436617760),(1819,1139514622124294240),(1833,1116992772810154000),(1842,1134986277444886544),(1845,1053934131556204679),(1851,9297870614329553059870),(1853,53330072436767),(1855,15704973435),(1859,76169041687463665823301664),(1864,842259452384034912),(1867,8892389092256384262289),(1870,9335137963375833579550),(1880,9298244509318241558704),(1884,544999333096521784),(1887,138554170097787),(1889,136355146326136),(1890,128658296496230),(1904,102266796204086),(1928,12282224775),(1933,842273747645841542),(1939,1135035764393869423),(1942,1053968769125048378),(1943,1053968767111782428),(1944,128658296397914),(1952,131956831281248),(1958,896282853884354658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3b401f84dd0ec9 0xb441898a6d1546 0x173413580291e5a 0x24015801102d2) (w 0x7b4072808c8073 0xeb40088a5514da 0x3cb466d80b90072 0x24015801104d6)) (q (w 0x16e42308bba8073 0xe41998765067a 0x440b485cd0052 0xbe017802b0012) (w 0xae017862d0055 0x3c9a017c27b08bd 0x44796802b1c4e 0x336c43e80428073))) (q (q (w 0x13603886c08087 0x13202dc2a71a51 0x504550404d862e 0x1b0402682cf01f2) (w 0x1f2443c873f00b6 0xcbc16880430b9a 0x35c79840438662 0x252c22982570836)) (q (w 0x1d941828f2f0a0a 0xe402184ef0666 0x3cb400483130116 0x336c0158ebf1e4e) (w 0x5dc1bf404d8022 0xc0c02e870a80b7 0x43c0858105073a 0x1342e6876300b6)))) (q (q (q (w 0xccc02184ef0132 0x3cb41c0808b0072 0x18c793816f19b6 0xac75f80090626) (w 0x145c3b140398022 0x17340e0800f135a 0x1fc031814902de 0x3e00480110072)) (q (w 0xcd452185170d1d 0x1642774039810e 0x18c66d8313000a 0x3e007826b0022) (w 0x42201cc0390011 0x20ac134881d094a 0x3c0158313105a 0x22b405887a88087))) (q (q (w 0x16631c800e809b 0x13b419a80e11485 0x13402c803f1c4e 0x440158ebf0626) (w 0x2282026c043000a 0x10c02685cf0a9e 0x10e031802b0022 0x52437f81351609)) (q (w 0xc4c02181490072 0x18c01580090022 0x2411b800e8013 0xdb2004c00f0c5a) (w 0x3e0028793008a 0x4616180990339 0x3c015c009047e 0x1e9c052879a801f))))) (q (q (q (q (w 0xe600280090f22 0x108a007c00f0a89 0x1400487910b82 0xec411f4043801e) (w 0x3e00780090086 0x1e42021c009047d 0x3c00280090c76 0x11431d8042808b)) (q (w 0x242c6400f801e 0x2c62021c00f0c62 0x9aa022c475155a 0x3c316800f0086) (w 0x4bc08f83da801f 0x18ec03d4043800e 0x1666a789ee809b 0x243c8862f0009))) (q (q (w 0x200c23a850680b7 0x11ac40a805b06aa 0x3c3c88005032e 0x9ac00488050ffa) (w 0x8fc0048791000a 0x14055405b8012 0x20342e987fc80bb 0x1413580091016)) (q (w 0x16e00480ab00b6 0x16c004862d00b9 0x25c2d7811c80b7 0xa6c73b87a700f2) (w 0x18f403c835502d6 0x1e4c3d3805b001e 0x18c4002879b000a 0x174c3c9400f80b6)))) (q (q (q (w 0x1400787a10f3e 0xac007c05b0c62 0x215c022886e8057 0x440e816f0136) (w 0x1aec02c841b023e 0x18f407582ed06aa 0x3c02d802b0132 0x16c1d8805b0c62)) (q (w 0x1e6a007c05b0c76 0x443d3803700f2 0x4402180388023 0x14004800f00f6) (w 0x24007807b0c76 0x24007807b0c62 0x247708114801f 0xe9a008c00f0572))) (q (q (w 0x46007801105da 0x3c3cf85d10845 0x1600280090f22 0x24015c3951015) (w 0x247704039801e 0x10e21180398072 0x11644b807910d9 0xe400780430ba2)) (q (w 0x18f422980ae80b7 0xe400780430ba2 0x21743e5889880bb 0x130c02e844f02be) (w 0x10c2e8889710da 0x18f41aa8095001e 0x44002805b0072 0xe4176800f0a86)))))) (q (q (q (q (q (w 0x10e1ca879e8023 0x6ec3908d4d0f11 0x45c2f8405b80f2 0x16e02d8f1112ae) (w 0x3c4402d808f0bf1 0x44003807b000a 0x14943d040058012 0x24770849a8023)) (q (w 0x18ec004880f001e 0x2d0c042405b800a 0x14c423a881509ea 0x18e41aa88030f96) (w 0x142cc800f0bee 0x200a02ec0091026 0x1741f680851d0e 0x204c0028599001e))) (q (q (w 0x16c00488050012 0x1202dc0050c76 0x1494007405d8c76 0x16c004866f101a) (w 0x1774732400f80ba 0x14026800e80b7 0xf5c23540058012 0x1431880388013)) (q (w 0x255a002c0050c5a 0xd4c002400f80f2 0x13616e80048073 0x1202ec2df0009) (w 0xe4400240638726 0x1fe122800480e3 0x12041c40d0009 0xdac002408582b6)))) (q (q (q (w 0x2361b38004810f 0x12047c1570009 0x56400240a582a6 0x2be0aa80048157) (w 0x12058c36f0009 0xdd400240b586e6 0x3261b880048183 0x1206bc3990009)) (q (w 0x7e400240e186ee 0x3ae1cb800481d3 0x1207fc3690009 0x11dc0024101931a) (w 0x43e54b80048213 0x12081c1030009 0x2fe400241178612 0x46e01c8c9c8233))) (q (q (w 0x1208ec33f0009 0xd84002411f8ac6 0x4be11180048243 0x1209accf50009) (w 0x321c0024139950a 0x5066c380048277 0x120a2cd9b0009 0xebc002414b9376)) (q (w 0x53e1db8004829b 0x120a9c039071d 0xf4c00241559c6e 0x56674b800482af) (w 0x120adce910009 0x1674002415f87de 0x5965c2800482c7 0x120b4c4030009))))) (q (q (q (q (w 0xd04002416b981e 0x5fe200800482ef 0x120c6c8d10009 0x1864002418f8832) (w 0x68e2168004832f 0x120d8c42f0009 0x29bc00241bb8896 0x1060208004837f)) (q (w 0x120e0c2e70009 0x121c00241c3869a 0x7262658004838f 0x1205dc0bb0009) (w 0xf1c00241cf842e 0x7ae192800483d3 0x120f8c35f0009 0x32440024127824e))) (q (q (w 0x7ee319800483f3 0x12100c3470009 0x7c002420385e2 0x81e34a8004803f) (w 0x12053c0a70009 0x14ac002421187ca 0x27604e8004842b 0x1210bc5510009)) (q (w 0x8400240918122 0x8665ed80048043 0x1210fcc9f0009 0x13c00242238922) (w 0x8962b38004809f 0x12116c2b30009 0xb94002422f9c1a 0x6560ca80048463)))) (q (q (q (w 0x1211fc97b0009 0x136c00242398472 0x91678d80048487 0x120c3c1870009) (w 0x6ac00242478aee 0x15602a80048357 0x1211dc23b0009 0x24ac00242418482)) (q (w 0x165c98004849b 0x2fa023c039008d 0xbcc00540398072 0x86405fc12f0017) (w 0x1dc4568813700da 0x94615a84fe825f 0x139212ac63d0139 0xf041a84257856e))) (q (q (w 0x1e40b742598016 0x39fc3e0416f8876 0x1c74220876684c3 0x1b942898b130326) (w 0x13dc25d82f7097a 0x111c06880cb0dfe 0x7ec09683790592 0x6c40dd85a10432)) (q (w 0x7403f8c550356 0x14d2068c0e70a3a 0xfaa0c9c0971cd6 0x12640294269842a) (w 0x2a7454d857b1d8a 0x23fc1a5807f07d6 0x1fc47f82bb00fe 0x25c05f405381a2))))))) (q (q (q (q (q (q (w 0x40c10c80e103a6 0x3441088053017f 0x34600a87c080a7 0x14c03f88ff010e) (w 0x9b619a81e88207 0xfac01087c10962 0x25c735426f8206 0x2c408c808309ce)) (q (w 0xd7422a81f884e7 0x363c06b80b100ba 0x59c0368247039e 0x17400541f9826e) (w 0x7e427681e880bb 0xa2419a88e283f3 0x85422a80b106f2 0x74081802103f2))) (q (q (w 0x520fcc05304de 0x740fc8273011a 0x40c108805304de 0x2b4c1de80ac811b) (w 0x130c00e807b091e 0x2c2056c021091e 0x35c09681df00ba 0x68202ecb050dfe)) (q (w 0x59604b812d02ca 0x7b42e4856f0aa5 0x594090806508f6 0x17602e82150a52) (w 0x58c038803b0325 0x1741398b050dfe 0x40c010808d015a 0x48a01dc0530422)))) (q (q (q (w 0x8ec01f405d8476 0x7402e8344815b 0x3d043cd88050f82 0x85c09d812a8207) (w 0xd14242412180fe 0x9446e280df0242 0x56c0968157006a 0x21d40358b050dfe)) (q (w 0x21b44388053011a 0x2b4425840358076 0x192201dc01d0f82 0xec3cc876f11a6) (w 0x6ac06b806d025a 0x14f201dc07f016a 0xfc00e818b1632 0x14c58c879880a7))) (q (q (w 0x168420d803b026e 0xfc28e801d00fe 0x14243cc403b81ce 0x9ac317803a80a7) (w 0x1474134403b806a 0xd4135803b003a 0x91c0d6800a8077 0x77c03f812d05ea)) (q (w 0xec0d78242811b 0x2b631780ac8077 0x1bfa06fc03b0205 0xd40358b05011a) (w 0x11d4135408d81be 0x4b44f783df096a 0x23437f848f0422 0x215c06f848f01fa))))) (q (q (q (q (w 0xd401d88050f36 0x2c221884c806b 0x16bc0e481bf1b22 0x200a005c07f149a) (w 0x1834145403b84da 0x37e1368814811b 0x166c2d1803b011a 0x84116800b0a3a)) (q (w 0xd402e808d80fe 0x205427d804880bb 0x2c046803b00ba 0x1fc0108035045a) (w 0xec33180de8093 0xd4116800b0092 0xf4201dc07f0042 0xec3c887a909da))) (q (q (w 0x8b4005807f0042 0x13ec0f1403b806a 0x9ac401881508ea 0x1fc530862f007e) (w 0x1ea423a81e28093 0x12411d87991342 0x9ac530862f007e 0x8b4005807f0076)) (q (w 0x25dc0f4403b806a 0xec402879b015a 0xec08986fe8077 0x217a01dc07f006a) (w 0x5f2024c85d0a1a 0x9e41e48783069e 0x17606482c911ae 0x3cbc009806f01ed)))) (q (q (q (w 0x4dc05781670316 0x1d9415580d900ba 0xde43e6887d0e82 0x59a009c0b704b6) (w 0x1b7407c8279098e 0xcd409f831b11ae 0x2f4079818a80bb 0x34c0a986c1026e)) (q (w 0xaac02e82c9059a 0x21e43b1873f01b2 0x19cc00985cd0f92 0x4e1bc814104b6) (w 0x4c07684170a5d 0x17341244013866a 0x11f4009405d8eca 0x1a4112891f0522))) (q (q (w 0xa6c17c8193084a 0xcd41b2845f06f2 0x8b404582110f82 0x4e00d804909ee) (w 0x4c010833502ed 0xd401d82a903de 0xf74031817e8027 0x1b409b805904ae)) (q (w 0x6e03088cf0316 0xa0c04b896b0901 0x2fa024c0d7009e 0x3f40c5801b026e) (w 0x200c4ba86e88037 0x13bc1d5404f8eea 0x124027801b0f4e 0x8440098061007e)))))) (q (q (q (q (q (w 0x4e01a803b045a 0x1240418257031d 0x6e00e8015040e 0x12f43728051007d) (w 0xeb4014826b0c5e 0xa400985008053 0xec11682110036 0x3540984013806a)) (q (w 0x236426a8225044e 0x26da00dc1931902 0x27bc0c3802987ea 0x6c15b828d07ba) (w 0x1074640401b9bc6 0x17400d858f045a 0x3cbc67384bd09a2 0xcd44f1833b1d72))) (q (q (w 0x3cc4793860d09f6 0x2aac108822d0876 0x4c55580350f82 0x15c26b401b8076) (w 0x6e01d80130036 0x12601d801309ad 0x10ec261806119cd 0x1443e58f3080a3)) (q (w 0x4c01d80491e4e 0x1574224401b8036 0x17ac2e1843500a3 0x176190822d1902) (w 0x3cc479384fb129a 0x1c406d802880d3 0x4f423a8f2f19ce 0x29ec2758433026e)))) (q (q (q (w 0x113420d84250fde 0x13ec1ee828d13de 0x163c03440299e62 0x13c40208f2e80d3) (w 0x188406e806d0622 0x82c026839f052e 0x64c1b1805d136e 0x3cc4108822d1a22)) (q (w 0x197408481f08083 0xa6108802880bb 0x3040be83010045 0x1fbc0c58433026e) (w 0xfc57e80fd084a 0x17479785790c5e 0xa42908379071a 0xa6c15b894b08a6))) (q (q (w 0x12f4034832d0082 0x9ac555808b0422 0x3c9c27d822d00ae 0x3cc479387cb1e62) (w 0xd400d804909de 0x2aac280803b0026 0x22c37f803b0026 0x1e40104013806a)) (q (w 0x73a00dc07f04aa 0x8540aa83c900da 0x11d442240298a3a 0x21dc4ec863d03c6) (w 0x2c143be8029038e 0x57c122815b0162 0x1fc00982550916 0x6c42b879b0a3a))))) (q (q (q (q (w 0xa600983b10026 0xd612a80790799 0xa412a816f04c1 0x130c01340298026) (w 0x34075814c804f 0x4c31880288077 0xc5457b80588027 0xa611880990422)) (q (w 0x6f2020c2230235 0x2640ce8029042e 0x6c01a40298026 0x4340ba401b8762) (w 0x211408d837f01ca 0x9541d8801b10ae 0x4e01480130462 0x4e00986310051))) (q (q (w 0x6e01f82c90911 0xa4a014c4710f81 0xe8a01ac2210436 0x6ec068404987f6) (w 0x19f4307897480af 0x2ca02cc03f013e 0x185c2a386a70102 0xfc00a80570d5e)) (q (w 0x182202bc1bb0c72 0x7c096805907be 0x4c31c80570dfe 0xe842c2401f8376) (w 0x25c227856b081e 0x8da02bc20507ee 0x7e0708013003e 0x277c0f08cff0a65)))) (q (q (q (w 0xbac10283f7012e 0x17603f8013044a 0x282034c07f0a91 0x185c4d48547066a) (w 0xf740fe80690d5e 0x18e402e803f009a 0x1fc00f80e90026 0x1bfc2be84c880d3)) (q (w 0x20609581a680df 0x1341ee81fd00dd 0x1a4074801300ba 0x1760098237003e) (w 0xfc051812b1531 0xd5c01a801d0c72 0x6ac03680130076 0x7ec06580c70432))) (q (q (w 0x1b9201dc01f00ba 0xd454c8131025e 0x45c13382c7029e 0xfc10a80a30aca) (w 0x1b400e812d0c72 0x32c06381b10356 0x7c009803b03f6 0xd94357403b80ba)) (q (w 0x8405a83790f82 0xee01d863500ba 0x1a6101821906b9 0x842b0834315a5) (w 0x1a401d848f0592 0x202037c01f00ba 0xbac15a80c70196 0x7841958357006a)))))))) (q (q (q (q (q (q (q (w 0x7c009803b00de 0x7e009823700ba 0x25c2b582ff089d 0x201201ac20507ee) (w 0x204c40a8775178a 0x1764ec83848077 0x61c01d85d916be 0xde4074844507ba)) (q (w 0x1fc21f8639007e 0x52c01a82250192 0x10fc009844507ba 0x1be074801f00fe) (w 0x1ba040c67d02a1 0xf7401a8225009a 0x3a400f8013088a 0x1bfa026c07f087e))) (q (q (w 0x13600f804d0116 0xea034c06901c1 0xd741208b0506ca 0x6ec0d8821906f2) (w 0x7c23980690122 0x38201dc04d0026 0xbec758406f809a 0x1a405a82190046)) (q (w 0x1bc009804d08e6 0x201200fc01f0076 0x201c3d7803f004e 0x4c00f82368047) (w 0x9e4d48052803f 0xfc01387710249 0x7c09b80130c72 0x2c1201dc07f004f)))) (q (q (q (w 0x4c02b8225015e 0x7c01d807f087e 0x13623a8aec8077 0x1dc44018775100a) (w 0x1343cd4053807e 0x4dc02987990ede 0x18e401f8087002a 0x10fc01a8225015e)) (q (w 0x7c009803b00fe 0x204c0118802806b 0x892011c03f0ee2 0x1bfc05780670812) (w 0x4c01d8035160a 0xd60098237003e 0x77438d80d7032d 0x114201dc0af011e))) (q (q (w 0x29c0a284e7096e 0x1360d180b10232 0x63c195829b0a41 0x1341bc820300c6) (w 0x7c00984d30076 0x99c0244053806a 0x159414c8293025a 0xec0268053093a)) (q (w 0xd400f801309a6 0x80c0054027804e 0x5a40ee82588017 0x4dc12080af011e) (w 0x17201dc01309a6 0x2c01d804d06f2 0xd4013801f0042 0x2044ec89a48017))))) (q (q (q (q (w 0x18c1b1403b803a 0x2aec0e94049823a 0x6fc05881190bc6 0x80c024825900c6) (w 0x4c2698473026e 0x2874276833a8093 0xfc31a80230f36 0x4dc01080490c72)) (q (w 0x4c01a8027003e 0x58c0ad400b8016 0x7c00984d3160a 0x4c11b800b006a) (w 0x4c31680130c76 0x7e0ca82368017 0x86005801301d2 0x8e404c82e90169))) (q (q (w 0x4c00580210462 0x76a010c013046e 0x21400980e90126 0x8400f800b0156) (w 0xe9a005c00b0026 0x2a009c00b003a 0xcbc152401f874e 0x1cc2784021859a)) (q (w 0x1e0442e886d0e7e 0x1f042e884690f3e 0xf742df884d01ae 0x14741008a4d0b5e) (w 0x2c2a1800b0026 0x8c0b885428047 0x8e009851d0016 0x34d2013c335005d)))) (q (q (q (w 0x3cc27d86c10716 0x233c010814710da 0x1834013885d02ce 0x17443e488791132) (w 0x71438540218016 0x1d8c208820d0222 0x1cfc164803f01ca 0x235c6ec828104be)) (q (w 0x1b413f827d00e6 0x374c19a820f0042 0x1f042e88b8f112e 0x147410080230016) (w 0xac00580430026 0x8e00585430016 0x1462013c3950015 0x369c39f402f95a2))) (q (q (w 0x9c6e9802f00e6 0x4c01182010016 0x150c00580430a3a 0x8e005802b0016) (w 0x8e011802700c9 0x8a013c65f0ac1 0x13ec28a4023803a 0x11a4226886d0836)) (q (w 0x1b4039873f10ba 0x22640058a23036a 0x9fc5688a22805f 0x1f043cf800b005e) (w 0x784028402f803e 0xd42ca8218806b 0xa6c2348dd70d6a 0xbc00582a10e7e)))))) (q (q (q (q (q (w 0x862017c01f0046 0xbe011802f0456 0x8c01785af0269 0x292c44b402f803e) (w 0x9f40104035805e 0x2c01a829f0f82 0x8601788970f3e 0x322c205846d066d)) (q (w 0x18c52685af02ba 0xbc44b83350042 0x8c0f0851d0016 0xac0058395003e) (w 0x7400585430016 0x106c58c851a803f 0x28b411581850b42 0x147400580650692))) (q (q (w 0x1ec0058043091e 0x155c00f8027003e 0x7d41dd40218016 0x1ec247800b00ca) (w 0x2c0138043003e 0x93a010c021003e 0x14060830f024e 0x18c0168b5105b6)) (q (w 0x8c0f2800b0042 0x4e0098005803e 0x217420d8a7b10d9 0x1cc39f8469089a) (w 0x2c44c857100da 0x2c1ca8013026e 0x2c1d3800b0086 0x5843e0401f803a)))) (q (q (q (w 0x1014067814101c6 0xc2c148839f09ee 0x1a1c219849f08d6 0x16bc49380ff0d16) (w 0x8628e800b149a 0x7c009800b074e 0x4e0058557003a 0x21ba00fc77102f1)) (q (w 0x9f43168a011cf6 0x4c00585490b9e 0x9e1e288ce8047 0x2c00880130046) (w 0x173c1d540118c6a 0x4c31688130016 0x46008880d0c6a 0x3a72011c49b0015))) (q (q (w 0xae00880b90096 0x2c01585e10f45 0xbe31680128057 0x3ba01ac6390025) (w 0xac005801d0936 0x8741254049805e 0x1240c5804b10ca 0xbc01a803f01fa)) (q (w 0x4c008800b0056 0x13d4087868a8057 0x12640289750a62 0x122026c5af1006) (w 0x200c011880f0b5e 0xac0178639003a 0x1792008c0130022 0x12a42d581f70396))))) (q (q (q (q (w 0x5c02c867d07fe 0x7c0c48639007e 0x1dc03a801d0a96 0x4c316800b004e) (w 0x1e6c70781cc802f 0x1e5c00980110f52 0x5e00b8799006a 0x20144018e0f05ad)) (q (w 0x5c31c803f102a 0x18ec008c0130022 0x5e31e80108027 0x4200fc6310021) (w 0x4c02240238846 0x2c01185d1003e 0x460088017013a 0x644279806d18d5))) (q (q (w 0x44170800a8027 0xf7c0094017803a 0x7cc24a401f896a 0x4c6ec81470286) (w 0xf7c1ff81cb066a 0x30cc00380591a56 0x1ec07e8475003a 0x35c1384013891e)) (q (w 0x152c009800a8047 0x18ec008851b0c5a 0x146c23a801e8027 0x1407e8137003a) (w 0x44009848f00f6 0x5b45024005802e 0x1c408380d51b8a 0x56402a800f048a)))) (q (q (q (w 0x1e40ad851d13ca 0xb241268560801f 0x2afc04d822904ca 0x1e40ad851b001e) (w 0xdc17686311866 0x1ac0098065000a 0x1bfc2478007160a 0x2a2002c011002e)) (q (w 0x13b43e081490046 0x7431687a70986 0x123c00b8b050016 0x18ec002879b0022) (w 0x74002800b0086 0x1e0e881fa800b 0xcc15c803110e1 0x6e2007c5cb0292))) (q (q (w 0x31144da84530216 0x7ac31c81d1007e 0x21c431d800503f6 0x23b44a68c448023) (w 0x21c400880a5031a 0x172c01982b905a6 0x46002800b0a72 0x2c008800f0a71)) (q (w 0x7ac003400f800a 0xde41d44007800a 0x244ef83b308d2 0x7400580210b5e) (w 0x4600280951abe 0x277c1fb846104b9 0x1409c80068027 0x5c31c8cda802f))))))) (q (q (q (q (q (q (w 0x92200bc5390016 0x14e42e8801d8202 0x7e002862d0016 0x341bc8b4d0751) (w 0x1f3c2d78b510d16 0x18b4005811f003e 0x12c43a400d801e 0x3c316800d100a)) (q (w 0x240c00e8b06801b 0x2c4c02d8b06803b 0x745d58e111a02 0x278c3be401d8ba2) (w 0x5cc3ae8e1113b2 0x74402887510ee 0x1a5c002862d001a 0x3601f800b0a72))) (q (q (w 0x138a00ec00909ed 0x226427d85310202 0x3442e886d003a 0x17440078005000e) (w 0x5c01f800b0a72 0x227c2618132800f 0x2754406862d1402 0x5c01f800719b6)) (q (w 0x1e00585390b9e 0x18c431d800110d9 0x1c00585390ba2 0x24da000c0051892) (w 0x1f7c31c862d03ce 0x76c3858723149a 0x7540e881d903ba 0x1405580850236)))) (q (q (q (w 0x18e404e8010800f 0x2c2e885cf000e 0xec000800f0a72 0x18b431c809d007e) (w 0x400380a5026e 0x14e400585d10b9e 0x2882006c005001e 0x129c31e80210f1e)) (q (w 0x4600280a50f02 0x13f400889a51095 0x3442e886d0f02 0x174400080a5026e) (w 0x1429c86970016 0x4c66d400d801e 0x2140038095001a 0x14e42e885cf0002))) (q (q (w 0x600780050016 0x6dc2468e110365 0x6640cd80250112 0x34b40204007847e) (w 0x1c05281b70d36 0x1d22000c0050002 0x162ee828903ae 0xec2006c00104d5)) (q (w 0x4030400f8002 0x4e00082368023 0x5e07683e10f81 0x67c070806d0c89) (w 0x1c4c3b3401d8016 0x5ac0fa8728803f 0x3c414483790502 0x2f8426f40218016))))) (q (q (q (q (w 0x1c4c4078767114a 0x2c0068b13007e 0x4400980010762 0xa6c12f88128047) (w 0x962d782cb066e 0x9e3c8804b0f4d 0x11a439d81a90e71 0x11a419b4025804a)) (q (w 0x33dc012876b0e4e 0xbbc01f85af004e 0x8c00880091626 0x2600083b10016) (w 0x1d4c40181a91009 0x45401c8ec48047 0x8c0058cdb0002 0x336c177803f0052))) (q (q (w 0x4400980090016 0x2603580010762 0xc8a011c4d90f81 0xe424b402589b2) (w 0xa63e080010016 0x5ea015c1a51029 0xec400980090052 0x5c01540298002)) (q (w 0xec400480290956 0x3b41e140178002 0x5c2e8880b0ec6 0x41d880130016) (w 0x4011800a802f 0x2400b802399c6 0x1f4452400980d6 0x4c58987131126)))) (q (q (q (w 0x4401f800b001a 0x2c00f80010762 0x41d8800d1626 0x12c0ff8746802f) (w 0x7c025876a803f 0x34004800b057e 0x201200bc0170026 0x203c15f8731018a)) (q (w 0x5c3a988130e26 0x3458980090016 0x5e00083b10026 0x1841d880c3007d) (w 0x31b400080150592 0x41d8800d1626 0x5c66d87c1002e 0x2a6a00fc0130016))) (q (q (w 0x7c3e080010762 0x4c005801719b6 0xf8403e803c802f 0x2c008803f092e) (w 0x41d88013001a 0x8401f401f802e 0x2c4c00b80090022 0x41d88013001a)) (q (w 0x841ca87628043 0x7e009800b003e 0x174451482531009 0x1d4c4058813102a) (w 0x4c006800b003e 0x5e00b80010762 0x5c00380a50d35 0xe400540098012)))))) (q (q (q (q (q (w 0x11c3b840178002 0x7e07e80010016 0x200a010c0fd002d 0x2712014c805046a) (w 0xa8c44b8dd5003e 0x4401f8b9d0016 0x2c00680130572 0x62c2748b06803f)) (q (w 0xae402801112ea 0x1d422781811e99 0xed4229801900da 0xfc4ba80f501f6) (w 0x204c08a802b0022 0x201c40288031016 0x4151801f0f5e 0x4c00582b90b0e))) (q (q (w 0x2c0068523001a 0x224c010803e8033 0x43d18061101e 0x6600780130032) (w 0xa6c15086b50e8d 0x1b423482ae803f 0x7c6b589c50e8e 0x16bc44b8dd50ba2)) (q (w 0x34008804c803f 0x4c005801f0096 0x340138019001a 0x5c10940198032) (w 0x4401f802901fa 0x8c00680190026 0x1a2a00bc00f0032 0x138200cc5af005a)))) (q (q (q (w 0x3f40d783350026 0x34619848f00f6 0x1e7a00fc00b002e 0x7c685879b0932) (w 0x3461980190306 0x1ec0008b0501ae 0x9200bc017091e 0x40058017003e)) (q (w 0x2a6c3e04017801e 0x15ec00d80148033 0x2c66d81151d86 0x640068013002e) (w 0x4c00b800b19b6 0xb2400982088033 0xeac3c8800b002a 0x400584d9002e))) (q (q (w 0x3c00680190f4e 0x6345408718801f 0x10200ac05f1a5a 0x52003c0070972) (w 0x1ec439081c30932 0x66c11f811b0e16 0x2469681010112 0x74200ac013001e)) (q (w 0x2400e80e1020a 0x276a00bc0010106 0x1bac3c487470c96 0x117472987128033) (w 0x30c440240198032 0x4401f80190037 0x2c0068015043e 0x2ce44524011801e))))) (q (q (q (q (w 0x54008880f0e86 0x5a008c00d0016 0x5e00480a50972 0x5c00d80190479) (w 0x23e4030803f0b12 0x3c000800d002a 0x36009800b0572 0x4400982b909ad)) (q (w 0x24003800b001a 0x334366400d801e 0x8fc35d83f903b6 0x1714117812908d2) (w 0x2469681010112 0x460068013001e 0x143a00ace530009 0x4005895d0966))) (q (q (w 0xde41d4800a802f 0x4400b8b111916 0x4007826b043e 0x1a2200bc013001a) (w 0x13e40018afb1896 0x114c21381c10176 0x9ac02782330172 0x2c0008061007e)) (q (w 0x5c1d4837904c6 0x4005821f04d6 0x340088013001e 0x205459c88ac8007) (w 0x540028aff071a 0x9ac1d4837902d6 0x3c000800b0006 0x3c00480070022)))) (w 0x10762 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h32 h80 h95 h96 h97 h103 h109 h112 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4039,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,(R u34 Z1810 34),(R u123 Z2941 123)⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,(R Z1150 u151 151),(R (R Z2111 u97 97) u109 109),Z3222⟩,⟨Z534,(R u82 Z1322 82),Z2341,Z3690⟩,⟨Z724,(R u32 Z1504 32),Z2696,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R u103 Z1881 103),Z3007⟩,⟨⟨Z382,Z4161,Z382,Z382⟩,(R u32 Z1190 32),(R u98 Z2161 98),(R u63 Z3246 63)⟩,⟨Z562,(R u123 Z1371 123),(R Z2458 u176 176),Z3854⟩,⟨Z779,(R Z1548 u96 96),(R (R Z2752 u119 119) u125 125),Z3976⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4101,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,(R u103 Z1985 103),Z3071⟩,⟨(R u1 Z424 1),(R Z1230 u96 96),Z2228,Z3323⟩,⟨Z630,Z1423,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨(R u32 Z796 32),(R (R u32 Z1629 32) u160 160),Z2802,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z262,(R Z4129 u109 109),Z262,Z262⟩,(R u82 Z1103 82),(R u103 Z2040 103),(R u63 Z3126 63)⟩,⟨Z498,Z1271,Z2269,Z3521⟩,⟨(R Z670 u109 109),(R Z1471 u157 157),Z2630,Z3933⟩,⟨(R u82 Z907 82),Z1754,Z2898,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,(R u98 Z1828 98),(R Z2963 u125 125)⟩,⟨⟨(R u103 Z335 103),Z4149,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1155 u151 151),(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z542,(R u82 Z1329 82),Z2375,Z3765⟩,⟨Z735,(R u32 Z1514 32),Z2716,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u34 Z1911 34),Z3015⟩,⟨⟨Z395,Z4165,Z395,Z395⟩,(R u32 Z1197 32),Z2172,(R u63 Z3267 63)⟩,⟨Z601,(R u123 Z1387 123),Z2488,Z3896⟩,⟨Z784,(R u63 (R u32 Z1562 32) 63),Z2768,Z3980⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4117,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1069,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z443 65),Z1235,Z2235,Z3328⟩,⟨Z634,Z1440,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),Z4005⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4133 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),(R u103 Z2047 103),(R u63 Z3136 63)⟩,⟨Z515,Z1282,Z2286,Z3561⟩,⟨Z702,Z1481,(R u123 Z2640 123),Z3937⟩,⟨(R u82 Z914 82),(R u103 Z1777 103),(R (R Z2907 u119 119) u128 128),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2989⟩,⟨⟨(R u103 Z342 103),Z4153,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1167,(R u34 Z2134 34),(R u63 Z3234 63)⟩,⟨Z546,Z1337,(R u63 Z2388 63),Z3810⟩,⟨(R Z750 u143 143),Z1532,(R Z2726 u181 181),Z3964⟩⟩,⟨⟨⟨Z139,(R Z4083 u109 109),Z139,Z139⟩,Z1037,(R u98 Z1932 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R Z403 u80 80),Z1211,(R (R Z2193 u59 59) u171 171),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z615,(R u32 Z1399 32),Z2525,Z3901⟩,⟨Z788,(R u63 Z1571 63),Z2782,Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u123 Z3101 123)⟩,⟨(R u65 Z452 65),Z1248,Z2242,Z3445⟩,⟨Z646,(R Z1446 u96 96),(R (R Z2615 u59 59) u179 179),Z3922⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u63 Z2824 63),Z4009⟩⟩,⟨⟨⟨Z305,(R Z4137 u112 112),Z305,Z305⟩,Z1129,Z2064,(R u63 Z3140 63)⟩,⟨Z522,Z1288,(R Z2300 u173 173),Z3633⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),Z2656,Z3942⟩,⟨Z926,Z1781,Z2912,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z1850,Z2997⟩,⟨⟨(R u103 Z346 103),Z4157,(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),(R u63 Z3239 63)⟩,⟨Z551,(R (R Z1363 u59 59) u155 155),(R u63 Z2401 63),Z3823⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1536,(R (R Z2747 u119 119) u125 125),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1048,(R u98 Z1942 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u1 Z417 1),Z1218,(R u123 Z2216 123),Z3317⟩,⟨Z620,Z1404,Z2541,(R Z3908 u109 109)⟩,⟨Z792,(R u32 Z1617 32),Z2793,Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4125 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),Z2028,Z3112⟩,⟨Z489,Z1262,Z2257,Z3495⟩,⟨Z656,Z1457,(R u123 Z2622 123),Z3929⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),Z2865,Z4013⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4141,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1135,Z2080,(R Z3199 u190 190)⟩,⟨Z529,(R u18 Z1302 18),Z2331,Z3642⟩,⟨(R Z720 u80 80),Z1500,Z2690,Z3950⟩,⟨Z948,(R Z1796 u97 97),(R (R Z2933 u59 59) u185 185),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R u34 Z1813 34),(R u123 Z2942 123)⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R Z1151 u151 151),(R (R Z2112 u97 97) u109 109),Z3223⟩,⟨Z536,(R u82 Z1323 82),Z2343,Z3691⟩,⟨Z725,Z1510,Z2697,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u103 Z1894 103),Z3010⟩,⟨⟨Z383,Z4162,Z383,Z383⟩,(R u32 Z1191 32),(R u98 Z2163 98),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z564,(R u123 Z1376 123),(R Z2459 u176 176),Z3866⟩,⟨(R u32 Z780 32),(R Z1552 u96 96),Z2753,Z3977⟩⟩,⟨⟨⟨Z194,(R Z4114 u109 109),Z194,Z194⟩,Z1063,(R u103 Z1988 103),Z3085⟩,⟨(R u65 Z434 65),(R Z1232 u96 96),Z2229,Z3324⟩,⟨Z631,Z1424,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨(R u32 Z797 32),(R (R u32 Z1630 32) u160 160),Z2804,Z4002⟩⟩,⟨⟨⟨Z275,(R Z4130 u109 109),Z275,Z275⟩,(R u82 Z1107 82),(R u103 Z2041 103),(R u63 Z3127 63)⟩,⟨(R Z510 u66 66),Z1273,(R Z2270 u112 112),Z3525⟩,⟨Z671,(R Z1473 u157 157),(R u123 Z2634 123),Z3934⟩,⟨(R u82 Z909 82),Z1766,Z2901,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u98 Z1829 98),Z2965⟩,⟨⟨(R u103 Z336 103),Z4150,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1156,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z543,(R u82 Z1331 82),(R (R Z2376 u109 109) u112 112),Z3771⟩,⟨(R Z747 u143 143),(R u32 Z1515 32),(R Z2721 u181 181),Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u34 Z1916 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z400 u80 80),Z4166,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1199 32),Z2174,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R Z612 u80 80),(R Z1388 u95 95),Z2499,Z3897⟩,⟨(R u32 Z785 32),(R u63 (R u32 Z1563 32) 63),Z2776,Z3981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,(R (R u103 Z2006 103) u111 111),(R (R Z3096 u59 59) u188 188)⟩,⟨(R u65 Z446 65),Z1236,Z2236,Z3359⟩,⟨Z638,(R Z1442 u96 96),Z2594,Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u63 Z2815 63),Z4006⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4134 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z2053,(R u63 Z3137 63)⟩,⟨Z516,Z1285,(R Z2297 u173 173),Z3602⟩,⟨Z704,Z1490,(R Z2643 u119 119),Z3938⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1778 103),(R (R Z2909 u119 119) u128 128),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2990⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨Z547,Z1341,(R u63 Z2392 63),Z3813⟩,⟨Z761,Z1533,Z2732,Z3965⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4085 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1038,(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R Z404 u80 80),Z1212,(R (R Z2195 u59 59) u171 171),(R u63 Z3272 63)⟩,⟨(R Z616 u80 80),(R u32 Z1400 32),(R Z2537 u97 97),Z3902⟩,⟨(R u32 Z789 32),(R u63 Z1572 63),Z2783,Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z2011,(R u123 Z3105 123)⟩,⟨Z455,Z1251,Z2247,Z3488⟩,⟨Z647,Z1447,(R (R Z2616 u59 59) u179 179),Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R Z2829 u39 39),Z4010⟩⟩,⟨⟨⟨Z308,(R Z4138 u112 112),Z308,Z308⟩,Z1130,Z2065,Z3177⟩,⟨Z524,(R u18 Z1290 18),(R Z2302 u173 173),Z3635⟩,⟨Z715,(R (R Z1497 u95 95) u125 125),Z2678,Z3943⟩,⟨Z934,(R u103 Z1789 103),Z2919,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4055 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z1852,Z2998⟩,⟨⟨Z347,Z4158,Z347,Z347⟩,Z1182,(R u98 Z2157 98),(R u63 Z3240 63)⟩,⟨Z555,(R (R Z1364 u59 59) u155 155),Z2446,Z3825⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1545,(R (R Z2748 u119 119) u125 125),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1051,(R u98 Z1943 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z420 1),Z1224,(R Z2218 u111 111),Z3318⟩,⟨Z621,(R u32 Z1407 32),(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨(R u32 Z793 32),(R u32 Z1623 32),Z2794,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4126 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z2029,Z3113⟩,⟨Z491,Z1264,Z2258,Z3496⟩,⟨Z658,Z1464,Z2624,(R Z3930 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),Z2866,Z4014⟩⟩,⟨⟨⟨Z328,Z4142,Z328,Z328⟩,Z1136,Z2083,(R Z3200 u190 190)⟩,⟨Z530,(R u18 Z1303 18),Z2332,Z3644⟩,⟨(R Z721 u80 80),(R u32 Z1501 32),Z2691,(R Z3951 u109 109)⟩,⟨Z949,Z1799,(R (R Z2934 u59 59) u185 185),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4041 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u98 Z1826 98),(R u123 Z2952 123)⟩,⟨⟨(R u103 Z333 103),Z4147,(R u103 Z333 103),(R u103 Z333 103)⟩,(R Z1153 u151 151),(R (R Z2115 u97 97) u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨Z539,(R u82 Z1325 82),Z2345,Z3726⟩,⟨Z726,(R u32 Z1512 32),Z2699,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),(R (R Z1903 u97 97) u109 109),Z3012⟩,⟨⟨Z389,Z4163,Z389,Z389⟩,Z1192,Z2166,(R u63 Z3265 63)⟩,⟨Z565,Z1381,(R Z2460 u176 176),Z3868⟩,⟨Z781,(R u63 (R u32 Z1557 32) 63),Z2755,Z3978⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4115 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1064,(R u103 Z1991 103),(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z437 65),(R Z1233 u96 96),Z2230,Z3325⟩,⟨Z632,Z1428,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z830,(R (R u32 Z1631 32) u160 160),Z2805,Z4003⟩⟩,⟨⟨⟨Z287,(R Z4131 u109 109),Z287,Z287⟩,(R u82 Z1109 82),(R u103 Z2043 103),(R u63 Z3128 63)⟩,⟨Z512,Z1274,Z2281,Z3559⟩,⟨(R Z694 u142 142),Z1478,(R u123 Z2635 123),Z3935⟩,⟨(R u82 Z910 82),(R Z1768 u39 39),Z2904,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u98 Z1836 98),Z2966⟩,⟨⟨Z340,Z4151,Z340,Z340⟩,Z1158,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨Z544,(R u82 Z1332 82),(R (R Z2377 u109 109) u112 112),Z3773⟩,⟨(R Z748 u143 143),(R u32 Z1516 32),(R Z2722 u181 181),Z3962⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u34 Z1917 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z401 u80 80),Z4167,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u32 Z1200 32),Z2181,(R u63 Z3269 63)⟩,⟨(R Z613 u80 80),Z1394,Z2511,Z3899⟩,⟨Z786,(R u63 Z1566 63),Z2779,Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u123 Z3099 123)⟩,⟨(R u65 Z449 65),Z1239,Z2240,Z3385⟩,⟨Z640,(R Z1443 u96 96),Z2600,Z3919⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u63 Z2817 63),Z4007⟩⟩,⟨⟨⟨Z300,(R Z4135 u112 112),Z300,Z300⟩,(R u82 Z1121 82),Z2056,(R u63 Z3138 63)⟩,⟨Z518,Z1286,(R Z2298 u173 173),Z3613⟩,⟨Z705,(R Z1494 u95 95),Z2647,Z3939⟩,⟨Z917,(R u103 Z1779 103),(R (R Z2910 u119 119) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R u98 Z1840 98),Z2991⟩,⟨⟨(R u103 Z344 103),Z4155,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3236 63)⟩,⟨Z548,Z1344,(R u63 Z2394 63),Z3816⟩,⟨(R (R Z771 u80 80) u95 95),Z1534,Z2736,Z3967⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,Z1043,(R u98 Z1937 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨(R Z405 u80 80),Z1214,(R (R Z2196 u59 59) u171 171),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z617 u80 80),(R u32 Z1401 32),(R Z2538 u97 97),Z3904⟩,⟨Z790,(R u63 Z1573 63),Z2787,Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2025,(R u123 Z3106 123)⟩,⟨Z486,Z1256,Z2252,Z3491⟩,⟨Z650,Z1452,(R (R Z2619 u59 59) u179 179),Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2859,Z4011⟩⟩,⟨⟨⟨Z314,(R Z4139 u112 112),Z314,Z314⟩,Z1132,Z2076,Z3184⟩,⟨Z525,(R u18 Z1297 18),Z2329,Z3639⟩,⟨(R Z718 u80 80),(R Z1498 u125 125),Z2679,Z3944⟩,⟨Z935,(R u103 Z1790 103),Z2922,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4056 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z1872,Z3003⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u32 Z1184 32),(R u98 Z2158 98),(R u63 Z3244 63)⟩,⟨Z556,(R (R Z1366 u59 59) u155 155),Z2448,Z3848⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1546,(R Z2749 u119 119),Z3974⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,Z1053,(R u98 Z1944 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u1 Z421 1),Z1227,Z2223,Z3319⟩,⟨Z622,(R u32 Z1412 32),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨(R u32 Z794 32),(R (R u32 Z1627 32) u160 160),Z2800,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4127 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),Z2031,(R Z3123 u128 128)⟩,⟨Z495,Z1267,Z2259,Z3505⟩,⟨(R Z666 u109 109),(R Z1469 u157 157),(R u123 Z2628 123),(R Z3931 u112 112)⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2869,Z4015⟩⟩,⟨⟨⟨Z329,Z4143,Z329,Z329⟩,Z1139,Z2094,Z3220⟩,⟨Z531,(R u82 Z1316 82),Z2333,Z3661⟩,⟨Z722,(R u32 Z1502 32),Z2692,(R Z3952 u112 112)⟩,⟨Z950,(R u34 Z1800 34),(R (R Z2935 u59 59) u185 185),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u98 Z1827 98),(R u123 Z2953 123)⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R Z1154 u151 151),Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨Z541,(R u82 Z1328 82),Z2374,Z3756⟩,⟨Z729,(R u32 Z1513 32),Z2700,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z3013⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,(R u32 Z1196 32),Z2170,(R u63 Z3266 63)⟩,⟨Z575,(R u123 Z1382 123),(R Z2461 u176 176),Z3895⟩,⟨(R u32 Z783 32),(R u63 (R u32 Z1560 32) 63),Z2767,Z3979⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4116,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,(R u103 Z1997 103),(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z440 65),(R Z1234 u96 96),Z2233,Z3327⟩,⟨Z633,Z1436,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),Z4004⟩⟩,⟨⟨⟨Z288,(R Z4132 u109 109),Z288,Z288⟩,(R u82 Z1113 82),(R u103 Z2044 103),(R u63 Z3135 63)⟩,⟨Z513,Z1280,Z2283,Z3560⟩,⟨(R Z695 u142 142),Z1479,Z2636,Z3936⟩,⟨(R u82 Z912 82),(R Z1769 u39 39),(R (R Z2906 u119 119) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4046,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R u98 Z1837 98),Z2969⟩,⟨⟨(R u103 Z341 103),Z4152,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1161,(R u34 Z2132 34),(R u63 Z3232 63)⟩,⟨Z545,(R u82 Z1334 82),(R u63 Z2385 63),Z3774⟩,⟨(R Z749 u143 143),Z1525,(R Z2724 u181 181),Z3963⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R u34 Z1918 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z402,(R u32 Z1202 32),(R (R Z2191 u59 59) u171 171),(R u63 Z3270 63)⟩,⟨(R Z614 u80 80),(R u32 Z1395 32),Z2513,Z3900⟩,⟨(R u32 Z787 32),(R u63 Z1569 63),Z2781,Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4120,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u123 Z3100 123)⟩,⟨(R u65 Z450 65),Z1247,Z2241,Z3422⟩,⟨Z645,(R Z1445 u96 96),Z2607,Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R u63 Z2821 63),Z4008⟩⟩,⟨⟨⟨Z302,(R Z4136 u112 112),Z302,Z302⟩,Z1126,(R Z2063 u112 112),(R u63 Z3139 63)⟩,⟨Z519,Z1287,(R Z2299 u173 173),Z3632⟩,⟨Z706,(R (R Z1495 u95 95) u125 125),Z2652,Z3940⟩,⟨Z922,Z1780,(R Z2911 u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u98 Z1841 98),Z2992⟩,⟨⟨(R u103 Z345 103),Z4156,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),(R u63 Z3238 63)⟩,⟨Z550,Z1349,(R u63 Z2398 63),Z3820⟩,⟨(R (R Z772 u80 80) u111 111),Z1535,Z2745,Z3970⟩⟩,⟨⟨⟨Z175,Z4091,Z175,Z175⟩,Z1046,(R u98 Z1938 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z406,Z1215,(R u123 Z2204 123),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z618,Z1403,(R Z2539 u97 97),Z3907⟩,⟨(R u32 Z791 32),(R u32 Z1607 32),Z2788,Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4124 u109 109) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2026,Z3111⟩,⟨Z488,Z1260,Z2253,Z3493⟩,⟨Z652,Z1455,(R (R Z2620 u59 59) u179 179),Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2862,Z4012⟩⟩,⟨⟨⟨Z317,(R Z4140 u112 112),Z317,Z317⟩,Z1133,Z2077,(R Z3198 u190 190)⟩,⟨Z528,(R u18 Z1299 18),Z2330,Z3641⟩,⟨(R Z719 u80 80),(R (R Z1499 u95 95) u125 125),Z2680,Z3945⟩,⟨Z940,(R u103 Z1791 103),Z2930,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R Z1875 u39 39),Z3004⟩,⟨⟨(R Z374 u136 136),Z4160,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u32 Z1187 32),(R u98 Z2160 98),(R u63 Z3245 63)⟩,⟨Z557,(R (R Z1367 u59 59) u155 155),(R Z2456 u176 176),Z3849⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1547 u96 96),(R (R Z2750 u119 119) u125 125),Z3975⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,Z1057,(R u98 Z1948 98),(R u123 Z3068 123)⟩,⟨(R u1 Z423 1),(R Z1229 u96 96),Z2224,Z3321⟩,⟨Z628,(R u32 Z1413 32),(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z795,(R (R u32 Z1628 32) u160 160),Z2801,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z244,(R Z4128 u109 109),Z244,Z244⟩,(R u18 Z1094 18),(R Z2034 u39 39),(R u63 Z3125 63)⟩,⟨Z497,Z1268,Z2265,Z3517⟩,⟨(R Z669 u109 109),(R Z1470 u157 157),(R u123 Z2629 123),Z3932⟩,⟨(R u82 Z906 82),Z1746,Z2897,Z4016⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4144,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1148,Z2100,Z3221⟩,⟨Z532,(R u82 Z1319 82),Z2339,Z3670⟩,⟨(R Z723 u80 80),(R u32 Z1503 32),Z2693,Z3954⟩,⟨Z951,(R u34 Z1801 34),(R (R Z2938 u59 59) u185 185),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
