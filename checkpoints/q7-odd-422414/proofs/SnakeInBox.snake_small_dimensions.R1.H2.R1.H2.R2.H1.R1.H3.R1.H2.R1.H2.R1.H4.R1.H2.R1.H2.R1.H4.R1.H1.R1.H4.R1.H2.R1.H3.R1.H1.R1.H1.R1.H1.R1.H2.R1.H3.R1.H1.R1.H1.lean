import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2456489 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 14564368533) (lf 3309923)) (node (lf 96217938911371) (lf 16443187381) (lf 1892455) (lf 128653061865496)) (node (lf 6715326495144419672198) (lf 139101174472885) (lf 112434676543674628493180980) (lf 12886327360)) (node (lf 53328528777233) (lf 1712333) (lf 3383707) (lf 15369617486))) (node (node (lf 9597689991) (lf 1450033) (lf 66526426882073) (lf 3195253)) (node (lf 7674638247921714299016) (lf 35737953558569) (lf 132506789159081) (lf 128653330300956)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 1892567) (lf 113261912113206)) (node (lf 1417379) (lf 53331750412361) (lf 3326245) (lf 15033213024))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 136904298930377) (lf 3383707)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 139104127639725) (lf 15369224222)) (node (lf 10537304204) (lf 56630687948871) (lf 1121530463204868280) (lf 12483076154)) (node (lf 127005875364007) (lf 123709085573265) (lf 3473729) (lf 16912449637))) (node (node (lf 112711552966797) (lf 6863008549520194945170) (lf 1843408) (lf 133050571571216)) (node (lf 47832447049751) (lf 35738222026797) (lf 132506990739632) (lf 13825761358)) (node (lf 10671538318) (lf 14027399305) (lf 16980541676) (lf 131954281152576)) (node (lf 8560118009301034123400) (lf 1990869) (lf 3211601) (lf 138555109113976)))) (node (node (node (lf 1204363) (lf 11879686285) (lf 188022394642454) (lf 3457383)) (node (lf 113811198828687) (lf 1499191) (lf 1612345848116068390) (lf 138548666662936)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 139104933028053) (lf 15033811040)) (node (lf 53330676293657) (lf 14027432077) (lf 3522841) (lf 133054732320846))) (node (node (lf 13355835527) (lf 62126769446929) (lf 103972048106303450790821912) (lf 3375481)) (node (lf 1204243) (lf 66524816023605) (lf 9150634525732254580904) (lf 138548935098396)) (node (lf 17044376608779) (lf 12953551024) (lf 2039929) (lf 15369420854)) (node (lf 1876137) (lf 62128917192781) (lf 3277107) (lf 131956428636256))) (node (node (lf 9597722763) (lf 132504104607889) (lf 9150593986187843240136) (lf 10939924496)) (node (lf 954862087250813074) (lf 33539064487963) (lf 9298226494919463764140) (lf 133051511095326)) (node (lf 103364630315148) (lf 113812943986823) (lf 942187) (lf 131953878499386)) (node (lf 3288670247) (lf 132505178579089) (lf 3178821) (lf 133056342933606))) (node (node (lf 17043571204107) (lf 4094074931) (lf 106994141370980030466244642) (lf 86871619387416)) (node (lf 118207768879251) (lf 68723839311901) (lf 7852679267) (lf 15435874339)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 3162371) (lf 13825065027)) (node (lf 129205167038635) (lf 1990803) (lf 3490135) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 15906218125) (lf 1761431) (lf 3285391)) (node (lf 79724190736521) (lf 1396146674501730326) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 119307280507029) (lf 9298023808193998979228) (lf 9150688575524852891828) (lf 15704899690)) (node (lf 811043) (lf 183623811194894) (lf 3440927) (lf 14362124374))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 123709622509769) (lf 3506553)) (node (lf 3422740499) (lf 106115288719529) (lf 15906726059) (lf 100066161770526)) (node (lf 1286173) (lf 11953940565911115726914) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 1026919682631073954) (lf 101553901283135817486237712) (lf 3424567) (lf 15435874405))) (node (node (lf 1171595) (lf 63225878470707) (lf 68725987057693) (lf 105562780467216)) (node (lf 30238650343447) (lf 103916399648939) (lf 1657386792527921200) (lf 1425571)) (node (lf 17044242358287) (lf 5436416071) (lf 2072701) (lf 12885450816)) (node (lf 12416524455) (lf 132506252353681) (lf 3342661) (lf 133056611369066))) (node (node (lf 43432789794823) (lf 4094074901) (lf 827491) (lf 102264782405656)) (node (lf 100615582834823) (lf 106115557187741) (lf 16443662515) (lf 16107462768)) (node (lf 53328528793625) (lf 1679499) (lf 3285391) (lf 15435874371)) (node (lf 129205167022219) (lf 7852466261) (lf 3318163) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 53332287348809) (lf 3482023)) (node (lf 97316510998665) (lf 12282388647) (lf 132506789404841) (lf 117658213859356)) (node (lf 119309428007061) (lf 11806208974138999439392) (lf 2039991) (lf 16912859260)) (node (lf 1859747) (lf 114363102445710) (lf 3178789) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 119311441666201) (lf 3219847)) (node (lf 12013723795) (lf 136902151184565) (lf 139104396091627) (lf 113260301500446)) (node (lf 51131384569883) (lf 1745101) (lf 16712114393) (lf 12482797626)) (node (lf 100617059377319) (lf 123709085573321) (lf 3350935) (lf 16108003440))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 47830836371475) (lf 103366643826858) (lf 132507057856689) (lf 12483584058)) (node (lf 1288046537603203086) (lf 7047159881) (lf 8389501021) (lf 12885729344)) (node (lf 11879653513) (lf 8855446076609906966672) (lf 3440975) (lf 136355548954736))) (node (node (lf 96216999387271) (lf 12148170901) (lf 1876195) (lf 117657945423896)) (node (lf 100615985488007) (lf 103916399599773) (lf 2007157) (lf 16912449571)) (node (lf 18143888220177) (lf 128656686547082) (lf 3449251) (lf 16643981379)) (node (lf 4094042157) (lf 1777877) (lf 3490145) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 1761367) (lf 3342691)) (node (lf 113811198697611) (lf 12685058197) (lf 57731273252903) (lf 131951596797976)) (node (lf 7896026202252887867526) (lf 106115557073053) (lf 139104933028083) (lf 1425475)) (node (lf 53330676293661) (lf 1941709) (lf 3522833) (lf 126457662455886))) (node (node (lf 11208302727) (lf 62126769446957) (lf 66526963769429) (lf 3309941)) (node (lf 936845489248256140) (lf 35737953558553) (lf 136904835670185) (lf 131951865233436)) (node (lf 972878684850667656) (lf 106115490054320) (lf 1892535) (lf 117659958689846)) (node (lf 1482915) (lf 62128917192783) (lf 3211559) (lf 15369764960))) (node (node (lf 1138699) (lf 106114751733905) (lf 123709622395033) (lf 83572547584016)) (node (lf 99516339626131) (lf 9150449853405433594008) (lf 139104396091597) (lf 126454441230366)) (node (lf 12617752724) (lf 98531217785703672605851654) (lf 1024115) (lf 15369453626)) (node (lf 127005338427527) (lf 132505178595473) (lf 3506497) (lf 16913309820))) (node (node (lf 918828891648401546) (lf 8929043885775664726162) (lf 15101264080) (lf 136349106503696)) (node (lf 47832446984199) (lf 35738222026781) (lf 132506990543024) (lf 14362001443)) (node (lf 10671538318) (lf 15638143177) (lf 139104597409980) (lf 133053792796736)) (node (lf 102816082665643) (lf 1745043) (lf 3359063) (lf 102816082665643)))) (node (node (node (lf 1335435) (lf 15906250925) (lf 1540279456911376406) (lf 3506535)) (node (lf 7600770206283894702214) (lf 31339772698647) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 84628054252200188107210760) (lf 139100905906333) (lf 139104933028021) (lf 1425509)) (node (lf 53330676293649) (lf 15906480269) (lf 3244315) (lf 136353267253326))) (node (node (lf 11208417415) (lf 106114751783085) (lf 123709622509781) (lf 3424633)) (node (lf 1812111379) (lf 66524816023593) (lf 1925227) (lf 10603487262)) (node (lf 32437673631771) (lf 12953518256) (lf 66528306077753) (lf 126456051843126)) (node (lf 1482925) (lf 53331750395921) (lf 3309875) (lf 133055940280416))) (node (node (lf 11476770955) (lf 8855301943827497320616) (lf 9150562459341049888920) (lf 11678122000)) (node (lf 954862087519248530) (lf 4094124083) (lf 9298240007367613317292) (lf 136350046027806)) (node (lf 1302559) (lf 118210990497927) (lf 942139) (lf 133053390143546)) (node (lf 7046832169) (lf 132506252353737) (lf 3195205) (lf 136354877866086))) (node (node (lf 17043571204103) (lf 7852171315) (lf 133606435250403) (lf 10939990040)) (node (lf 87421443301511) (lf 95509714816837451367415836) (lf 7852679219) (lf 15436374118)) (node (lf 53328528793629) (lf 1695949) (lf 3187075) (lf 14362001475)) (node (lf 102816082649227) (lf 133055269994642) (lf 3539287) (lf 102816082649227)))) (node (node (node (lf 1006706695) (lf 8707709976289488486540) (lf 1777753) (lf 3375473)) (node (lf 97316511015053) (lf 1396146124410372118) (lf 1908841) (lf 102265050841116)) (node (lf 101715094462601) (lf 1581121) (lf 2040051) (lf 16107552880)) (node (lf 1368227) (lf 1504246261309030414) (lf 3473695) (lf 15369683030))) (node (node (lf 110510650499207) (lf 97318524493969) (lf 136904298930391) (lf 3539321)) (node (lf 3422773267) (lf 106115288719513) (lf 129758144512170) (lf 102265185058846)) (node (lf 33537051025429) (lf 1679561) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 1368103) (lf 123709085573325) (lf 3506487) (lf 15436914790))) (node (node (lf 1400971) (lf 63225610002451) (lf 12839492372788570325020) (lf 9664225296)) (node (lf 47830836387863) (lf 103366643826858) (lf 1657386792527724592) (lf 12214255651)) (node (lf 1288047087694594070) (lf 7047028807) (lf 8389566573) (lf 113262583201856)) (node (lf 11342766217) (lf 8855446076609906966728) (lf 3162439) (lf 136355146301546))) (node (node (lf 87420906365067) (lf 7852236853) (lf 860261) (lf 105563317338136)) (node (lf 118207768879239) (lf 139101174472891) (lf 16443662515) (lf 16241279011)) (node (lf 35736342749201) (lf 1925327) (lf 3293443) (lf 15704342595)) (node (lf 6862972516324592599178) (lf 7852499029) (lf 3375457) (lf 6862972516324592599178)))) (node (node (node (lf 4764852231) (lf 96768768688270) (lf 66526963769431) (lf 3506545)) (node (lf 114910844559501) (lf 828762948696850582) (lf 136904835915977) (lf 123155772080156)) (node (lf 828746454143238280) (lf 1441187618913452080) (lf 1990887) (lf 102266795671606)) (node (lf 434217) (lf 1712209) (lf 3227941) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 136904298930389) (lf 3244411)) (node (lf 1237139) (lf 106115288604825) (lf 132507057873101) (lf 117658348077086)) (node (lf 85835946946058649289785356) (lf 125358554317000) (lf 16712114361) (lf 113262180548666)) (node (lf 96218610196615) (lf 132505178595529) (lf 3375425) (lf 16241279077))) (node (node (lf 112710479093899) (lf 102816619585683) (lf 1585320401054597152) (lf 15369109520)) (node (lf 47832446984211) (lf 12550815914) (lf 132507057660081) (lf 12885426211)) (node (lf 10671538318) (lf 14027399367) (lf 8389369917) (lf 15369502784)) (node (lf 15637815465) (lf 8855446076609906933904) (lf 3457359) (lf 138554572243056))) (node (node (lf 96217938927759) (lf 16443154611) (lf 1908965) (lf 123155503644696)) (node (lf 118208171532423) (lf 139100906021037) (lf 68727597867123) (lf 16912769148)) (node (lf 35736342732825) (lf 1679437) (lf 3482023) (lf 16912449603)) (node (lf 7315267629) (lf 2007253) (lf 3514795) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 48934106488855) (lf 3359079)) (node (lf 96217938911367) (lf 16443220149) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 139104664576213) (lf 13825851470)) (node (lf 35736342700049) (lf 1679501) (lf 3326229) (lf 128656685744206))) (node (node (lf 10134610055) (lf 35737416572945) (lf 66526963769417) (lf 3342709)) (node (lf 936845489248256136) (lf 66524816023607) (lf 9150666052579048063144) (lf 133051376877596)) (node (lf 972878684850651272) (lf 106115490054320) (lf 1761463) (lf 123157516910646)) (node (lf 1417385) (lf 53331750412305) (lf 3309863) (lf 126458870415456))) (node (node (lf 1812045835) (lf 132504104607913) (lf 136904298930329) (lf 85771570872336)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 139104396091565) (lf 128653464518686)) (node (lf 12617752716) (lf 98531217821732469624815622) (lf 1024107) (lf 126456320278586)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 3522881) (lf 128658296356966))) (node (node (lf 918828892453707914) (lf 1482805) (lf 15101264080) (lf 138548129792016)) (node (lf 87421443301523) (lf 35738221977629) (lf 132506722107568) (lf 14362632278)) (node (lf 18144022470681) (lf 14564270217) (lf 16980541628) (lf 136352327729216)) (node (lf 129204361732267) (lf 1990871) (lf 3424599) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 12684992653) (lf 188022327394326) (lf 3244397)) (node (lf 1187857) (lf 1396146674501828646) (lf 128108608643239) (lf 10940022812)) (node (lf 84122774184073) (lf 7084401006900703232156) (lf 139104664330421) (lf 1876142)) (node (lf 319523) (lf 1695823) (lf 3391773) (lf 138552290541646))) (node (node (lf 13355901063) (lf 97318524526737) (lf 136903762043093) (lf 3449251)) (node (lf 3422724115) (lf 66524816023577) (lf 7315742819) (lf 10940039198)) (node (lf 32437673615371) (lf 581699) (lf 66527500640313) (lf 128655075131446)) (node (lf 1876141) (lf 62128917192777) (lf 3326259) (lf 136354475212896))) (node (node (lf 1155211) (lf 8855301943827363070096) (lf 53332555767837) (lf 100065222246416)) (node (lf 1237015) (lf 4094124059) (lf 1974385) (lf 138549069316126)) (node (lf 18144022454295) (lf 963883583378350214) (lf 876603) (lf 136351925076026)) (node (lf 7046897705) (lf 123709085524113) (lf 3227973) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 4094107701) (lf 1089997568963535010) (lf 11678187544)) (node (lf 100615985504407) (lf 106115557187765) (lf 16443662563) (lf 15704342563)) (node (lf 18144022437905) (lf 15772278989) (lf 3195139) (lf 15033172035)) (node (lf 129205167055019) (lf 1744981) (lf 3211609) (lf 129205167055019)))) (node (node (node (lf 2617319431) (lf 97318524510351) (lf 53332287348821) (lf 3441009)) (node (lf 114908697059469) (lf 12416639155) (lf 66528037642343) (lf 105563585773596)) (node (lf 119309428007063) (lf 35738222010417) (lf 2040039) (lf 16241770610)) (node (lf 1400995) (lf 183623744012302) (lf 3490079) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 123709622509721) (lf 3162491)) (node (lf 10134659219) (lf 101717107875993) (lf 1941613) (lf 105563719991326)) (node (lf 51129237069845) (lf 1745097) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 10846928731713944436742) (lf 132505178595533) (lf 3522871) (lf 15704342629))) (node (node (lf 24740957888523) (lf 92487031319405306755432466) (lf 1843297) (lf 113259361976336)) (node (lf 47832447000599) (lf 12617998514) (lf 1657386792259289136) (lf 12215148598)) (node (lf 1288047087694594062) (lf 7047094345) (lf 8389566557) (lf 117660629778496)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 3342663) (lf 138554169589866))) (node (node (lf 96216999387275) (lf 12416622771) (lf 893029) (lf 10201096216)) (node (lf 100615985488019) (lf 103916399665309) (lf 16309313715) (lf 16241680498)) (node (lf 53328528793617) (lf 1695883) (lf 3326211) (lf 16107044931)) (node (lf 8633859947400709554314) (lf 6241820693) (lf 3440993) (lf 8633859947400709554314)))) (node (node (node (lf 4764917767) (lf 96768768655502) (lf 53332287348761) (lf 3539313)) (node (lf 792713258540826760) (lf 1515577) (lf 136905372803273) (lf 15369207836)) (node (lf 972861642219094152) (lf 1441187618913452064) (lf 1990871) (lf 105565330604086)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 3260709) (lf 136353804124246))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 123709622493337) (lf 3342715)) (node (lf 1466515) (lf 136902151184553) (lf 132507057873069) (lf 123155906297886)) (node (lf 103914386137229) (lf 1630279) (lf 136905641238713) (lf 117660227125306)) (node (lf 127005338443943) (lf 114912858284177) (lf 3408193) (lf 16242221170))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 15101264080) (lf 128652524994576)) (node (lf 30238650327047) (lf 1548349) (lf 132506789224625) (lf 12886237248)) (node (lf 1302678) (lf 14564335817) (lf 68726792364093) (lf 126456722931776)) (node (lf 15637881001) (lf 1761493) (lf 3490127) (lf 136355683172466))) (node (node (lf 113810124972175) (lf 12685090997) (lf 1941733) (lf 15369175064)) (node (lf 118209782210711) (lf 139100906021021) (lf 66528306159701) (lf 12215238710)) (node (lf 53328528777241) (lf 6241787981) (lf 3514795) (lf 117661569302606)) (node (lf 7315365933) (lf 1745045) (lf 3539297) (lf 7315365933))))) (node (node (node (node (lf 1335431) (lf 12685025453) (lf 188022394642502) (lf 3424615)) (node (lf 113811198697607) (lf 16443154581) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 1253401) (lf 139101174472861) (lf 139104664576181) (lf 14362722390)) (node (lf 53328528744465) (lf 15906513101) (lf 3490073) (lf 131955220676686))) (node (node (lf 11208351879) (lf 62126769446953) (lf 66526963769369) (lf 3252619)) (node (lf 936845489248239752) (lf 66524279136281) (lf 8855486620552901755048) (lf 136349911810076)) (node (lf 17044376608787) (lf 12953551032) (lf 1117025763931635894) (lf 12214640694)) (node (lf 1482921) (lf 62127843434513) (lf 3162419) (lf 128657893703776))) (node (node (lf 1812062219) (lf 132503030800529) (lf 136903761928345) (lf 86871082516496)) (node (lf 117108525703317) (lf 1531963) (lf 8855504637150434525356) (lf 131951999451166)) (node (lf 103364630315148) (lf 118211393167559) (lf 1024059) (lf 128655343566906)) (node (lf 1384489) (lf 123709085556881) (lf 3547567) (lf 131956831289446))) (node (node (lf 1171471) (lf 3825639475) (lf 1859683) (lf 85772107743256)) (node (lf 100615582834835) (lf 35738221912093) (lf 1990771) (lf 15033720928)) (node (lf 18144022470673) (lf 15638012041) (lf 16980476092) (lf 138551351017536)) (node (lf 102815948431499) (lf 1761427) (lf 3473751) (lf 102815948431499)))) (node (node (node (lf 89070240874630) (lf 15906349229) (lf 1777879) (lf 3342701)) (node (lf 82209907429036952849072140) (lf 1396146674501828630) (lf 15504007335) (lf 11678220316)) (node (lf 101715094462613) (lf 9298010295745849426076) (lf 9298276040563618513076) (lf 15436464230)) (node (lf 417827) (lf 183623811194950) (lf 3359007) (lf 123159664394326))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 119311441764505) (lf 3473785)) (node (lf 1812127763) (lf 106115288719541) (lf 15906726115) (lf 11678236702)) (node (lf 10404224881745549475850) (lf 811075) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 1876149) (lf 62128917192721) (lf 3359031) (lf 138553498501216))) (node (node (lf 11476787339) (lf 1466419) (lf 53332555702301) (lf 102264245534736)) (node (lf 17044108140563) (lf 3959840795) (lf 1657386792527921232) (lf 1425443)) (node (lf 18144022454287) (lf 1646665) (lf 1702428836518248506) (lf 138550948364346)) (node (lf 11879653543) (lf 132505178546321) (lf 3293509) (lf 131957099724906))) (node (node (lf 43432789794827) (lf 7852204085) (lf 1089999767986790562) (lf 100065759117336)) (node (lf 118208171548823) (lf 106115557187757) (lf 2007283) (lf 15704809578)) (node (lf 35736342749209) (lf 1925325) (lf 3227907) (lf 1876035)) (node (lf 129204361715851) (lf 6241853525) (lf 3244381) (lf 129204361715851)))) (node (node (node (lf 4764803079) (lf 792729753094504590) (lf 66526426882133) (lf 3457393)) (node (lf 114910844559503) (lf 100617327796375) (lf 66528037642281) (lf 113260167282716)) (node (lf 101715094446217) (lf 35737953509409) (lf 2040023) (lf 16644423800)) (node (lf 1466531) (lf 14027448463) (lf 3522847) (lf 128657222615126))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 136903762043081) (lf 3187075)) (node (lf 1220755) (lf 106115288703129) (lf 110016824868412175078228012) (lf 10603749406)) (node (lf 33537051025421) (lf 1876169) (lf 16712114409) (lf 105565599039546)) (node (lf 10847144904496058220550) (lf 114912858316945) (lf 3277117) (lf 15705350250))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 30238650327059) (lf 12617998506) (lf 132507057856721) (lf 12482723875)) (node (lf 1288047087694561294) (lf 5436416009) (lf 8389566525) (lf 123158187999296)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 3359055) (lf 133057014022256))) (node (node (lf 87420906365063) (lf 12685058227) (lf 958565) (lf 113259898847256)) (node (lf 118208171532435) (lf 139100906021045) (lf 1990835) (lf 16644333688)) (node (lf 53330676293663) (lf 1925259) (lf 3350935) (lf 16241279043)) (node (lf 8633913990596238000266) (lf 7852433429) (lf 3473761) (lf 8633913990596238000266)))) (node (node (node (lf 4765048839) (lf 96218677297294) (lf 66526426882121) (lf 3178869)) (node (lf 936828446616682632) (lf 35737953558581) (lf 136905372803241) (lf 126454307012636)) (node (lf 972878684850667668) (lf 1441187618913386528) (lf 1990839) (lf 12214362166)) (node (lf 1384611) (lf 44535523155985) (lf 3309861) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 132504104607917) (lf 136903762026649) (lf 3416479)) (node (lf 10182981059645284720658) (lf 136901614182553) (lf 139104127639757) (lf 10604027934)) (node (lf 103364630315148) (lf 47834058006599) (lf 136905641107641) (lf 123157785346106)) (node (lf 100617059360903) (lf 132506252353743) (lf 3440961) (lf 16644874360))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 1843416) (lf 131951059927056)) (node (lf 47830836371463) (lf 35738222026805) (lf 132506990739664) (lf 1335363)) (node (lf 1302670) (lf 15638077641) (lf 139104664527037) (lf 128655746220096)) (node (lf 15637749897) (lf 14430150803) (lf 3539279) (lf 138554706460786))) (node (node (lf 113811198713999) (lf 12416622741) (lf 2007269) (lf 126454038577176)) (node (lf 118209782145159) (lf 106115557138589) (lf 66528306159669) (lf 12483674170)) (node (lf 35736342732817) (lf 7315628109) (lf 3547567) (lf 123159127523406)) (node (lf 11879686315) (lf 16443449557) (lf 3228003) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3a3f1c475096d 0xcbc24247e58746 0x64424347e7865a 0xd7419d47e9831a) (w 0x1fb632086048fd7 0x16ec2c7c6410b1d 0x1eb23f8c1530fdf 0x16ea3f9c7a5092a)) (q (w 0x15fc2e247f58c82 0x170a3fbc3210b8b 0x1fe62ca83210afa 0x16fc3fdc62d0c55) (w 0x18523ffc5310ffb 0x18ca30ac62b0c5a 0x20062cb85330afe 0x17d2401c4390675))) (q (q (w 0x116c315c62b0c5a 0x116a403c533100b 0x1254297480982ee 0x20362c785f29017) (w 0x17ca407c6410c51 0xebc32348118c82 0x18b42df48138d8e 0x18262bd8608902b)) (q (w 0x1faa407c80f0b5d 0x190430947eb8702 0xedc1de833a902f 0x15fe2bf8596876f) (w 0x12dc2e686270c19 0x7b410f44b78662 0x5dc0b986588b2f 0x65c12f800e9033)))) (q (q (q (w 0x169e31b85a69037 0xa3207ec0fd02c5 0x205c302481d854a 0x207e028821a8c0b) (w 0x20860b880d102ad 0x137a411c27504c1 0xc1c0a248258972 0x11841fc87ea904f)) (q (w 0x1fbc0ab482988be 0xbc43a7482b863e 0xadc0d8482d8ece 0xc1c17e8736905f) (w 0x3bc0ae482d905a 0x20ce044815e9063 0x17e241ac6e5001d 0x20e62e188378bf6))) (q (q (w 0xcaa41dc6190bb5 0x17ec2ee483d848a 0x15e62bc85b08bbb 0x3a41fc80d08b1) (w 0x1b7400748418df6 0x210e373800e8dbb 0x118236cc6d9001d 0x110c21e833b0766)) (q (w 0xca2423c45f108b 0x212618285670416 0x200a417c2bb105d 0x211c3be4803885e) (w 0x21361d9833a9097 0x14ca427c6410b5d 0x213c2dd48518ffa 0x11f423f856090a7))))) (q (q (q (q (w 0x179631685e490ab 0x216620588578b22 0x18a442dc6410bc5 0x217e2bc859090bb) (w 0x176236ac6d5001d 0x8ac19448618bca 0x1e72432c30510c7 0x219e3aa8723054a)) (q (w 0x1c94391841b0e65 0x21ae42d85f290d3 0x178a2cac57d0b29 0xa943d645e38fea) (w 0x11623fac7250eae 0x6c22bec57d0bf2 0x1b9438382ed0462 0x21b6103873d0f26))) (q (q (w 0xbcc3e186fb105d 0x8ac0d8486f85de 0x1f0c37d871910e3 0x21d6044821a90e7) (w 0x167412a85710b51 0x21cc11887188ae3 0x1e4c37281b08b53 0x21ce2e483308dcb)) (q (w 0x21de0ca819705a5 0x21e623e847f0ac5 0x6c2417c877105e 0xca237dc7c30df6) (w 0x15dc2d04877860a 0x2040af4577833a 0x21ee072815c8b43 0x862438c23110e1)))) (q (q (q (w 0x2040b1487d83da 0x2206044816290ff 0x12ca441c2390649 0x19042eb488588d6) (w 0xe4c443c5f30c83 0x222e41d85929113 0x1c240d8887110ed 0x1b9e37387a30f5e)) (q (w 0xca2438c6090bcd 0x22361828877847e 0x1d2a447c85902ad 0x55a448c6a505c6) (w 0x1b4400747f98ff2 0x1b86370800e9127 0x12a244ac1eb0435 0x225e27184e106be))) (q (q (w 0x1d14361812b0d3d 0xbb412b82d29133 0xd741b184e49137 0x227e2bd8616913b) (w 0x2286383841b0e2d 0xb0c16281d70651 0x272161c2810a76 0x1322451c04b009e)) (q (w 0x77427284e1070e 0xf7419d48a58352 0x22a60ee8368914f 0x1f22264c47d0991) (w 0x1e6a455c5210a3a 0x22ae45587950a36 0x15a2456c1d70dc9 0x124c29848af8c6e)))))) (q (q (q (q (q (w 0x22ce27e85329163 0x10245ac4270a65 0x145c3cd404186ca 0x14743ce43658a26) (w 0x22e61b287dd116f 0x22ee391851f0f35 0x22ec292851d0e61 0x15ac2b480009177)) (q (w 0x16042d7828e8ad3 0x160611c84e48ad7 0x14d245ec0bb02c5 0x7da407c291101e) (w 0x22fe10f821d03fe 0x16ec460c2dd0639 0x65410f48c385aa 0x22fe45f88c58326))) (q (q (w 0x231e15182a50d0d 0x232637e82a50e01 0x14ca465c3bb0675 0xa9c45a48cd854e) (w 0x66423c846c916b 0x234625a84b2919f 0x1384271835f07a9 0x235625c84b291a7)) (q (w 0x17022ebc8170bad 0x13e42b0457b8af6 0x235e0f6821a902f 0x15922bdc57b0c2d) (w 0x158230bc4f905ba 0xa9435a48d98972 0x146428b872291b7 0x1454289846c91bb)))) (q (q (q (w 0x147c291846c91bf 0x238e05d815c91c3 0xc74472c853051d 0x205e25a881691cf) (w 0x1582474c4f90ac9 0x86a475c567050a 0x86a476c201040e 0xac0e248ef839e)) (q (w 0x23c610d821f039e 0x1b4600788c50da1 0xc92479c3fb07d5 0xeec1cc48f58562) (w 0x23e60de849091ef 0x87247dc4db098d 0x12d42b348fd8466 0xc72480c2dd11ff))) (q (q (w 0x14ca2d8c5b1102a 0xefc22e481589f2 0x230646082d49207 0x1592482c2f30ac9) (w 0xa9c3b249078a12 0x181e31686069213 0x12a2316c1ab0499 0x12a626f84e303b6)) (q (w 0xcea485c3ff0675 0xc32486c42b0862 0x110419d490f840e 0x244604287008883) (w 0x14c2489c4210a65 0x7bc10f491589f2 0x21361dc884c922f 0xa3a335c66b001d))))) (q (q (q (q (w 0x9f419449198af2 0x22bc2e4491b8656 0xc9a2e4c3310002 0x208e411826104ee) (w 0x16602c8303027d 0xb120cfc19f001d 0xb16194832703ae 0xcea1e5c3cb0675)) (q (w 0x1cc0af48af86be 0xce4225845e923b 0x97416d491f8666 0x11841ae845e9243) (w 0xffe1ff85609247 0xf60d4803d0675 0x186a492c3af08b5 0x107422b49278bf6))) (q (q (w 0x15c62b8819c9253 0x1022495c26b09d6 0x54a496c15310ae 0xf1c230492f81a6) (w 0x1474290846c9263 0xa3c42f815688db 0xba6174831c9267 0x24d613d84f30a21)) (q (w 0x1382428c8510639 0x21ac22d4937848a 0xcea49cc40b10d7 0x110249dc443087a) (w 0xf141e5443b8876 0x9ec14282d2878b 0x1106406845a8797 0x125421388050a69)))) (q (q (q (w 0x190c0b38666900b 0x23be477821e901b 0xe3a2fcc9270bf1 0xa3a493c45b110e) (w 0x24f60a9885f90be 0x133a49fc44102a5 0x21640a949418746 0x24824a1c0e110b3)) (q (w 0xe8422d41f183e2 0x251e121832a928b 0x1a3a4a4c307064d 0xbc4193494b85fa) (w 0x17462e88330929b 0x24e22d7c8110b5d 0x17a2408c0d50312 0x185426745e98bf6))) (q (q (w 0x16d62e385b48c2b 0x91427281dd0655 0x1f942eb84ce929f 0xe6c23049518746) (w 0x2556070815292a7 0x188a4abc38708b9 0xcc428085cf0be2 0x256e1f0833a92b3)) (q (w 0xcc24aec4950909 0x140c2b045cd8b9a 0x2586018809e92bf 0x12da2e7c5cf0661) (w 0x221c22c496383f6 0xe940ba806d0722 0x18642c9815492cb 0x222422d45db8bb6))))))) (q (q (q (q (q (q (w 0x222618f87008c33 0x259e06981711271 0xc724b4c0e1051d 0x15824b5c5350ffa) (w 0xbc416a496d8a0a 0x25c605c815c92df 0x101a4b9c3410fc9 0x1b40aa497590ba)) (q (w 0x144623f851092ef 0x98a237c19908dd 0x6540f94263832e 0x7de0ca81f683e7) (w 0x7120fac19503e9 0x11fc28741c58326 0x9860cb82608a1f 0x1292263c47d098d))) (q (q (w 0x11ec25344a588f6 0x132e23e84ca894f 0x238246fc19911bd 0x11fc49a48e18332) (w 0x11b60cc846c926b 0xd12280c4770a01 0x63c12a4345865a 0x6d60c681b484ab)) (q (w 0xd0a0dbc18d036d 0x6442344343865a 0x23ee23e88fa88d3 0x23c248bc081122d) (w 0x65c41148c5918a 0x23c623b892a9047 0x2408c41d1021 0x15d400045738ae6)))) (q (q (q (w 0x15b62b680008aeb 0x672000c56f0001 0x166c0ce456f8b32 0x166e2ce819c8b33) (w 0xcc20cec59f0339 0x18ec2a743318b96 0x167e31e854e8b3b 0x16322a7c6350a9d)) (q (w 0x17ec2c3458d8c7e 0x160e2e385828b0f 0x174a2c4c5c70b11 0x18dc2a745c78c6e) (w 0x172e31c86208a9f 0xcc22b6c6390ad9 0x189c2ff43318c72 0x631380008ba7))) (q (q (w 0x17322ccc6270b31 0x18442cd45cd8c4e 0x15ce2f885728b37 0x16122e7c5f10b9d) (w 0x16e42d645858b72 0x15d62dc85748b5b 0x3a0c9c193001d 0x66400741a38346)) (q (w 0x6560ca800e8333 0x3a0cbc197001d 0x1b7c00741a18342 0x17c6356800e8b73) (w 0x3a2fdc6eb001d 0x1bc400745ff8dea 0x1886346800e8c23 0x3a313c6f7001d))))) (q (q (q (q (w 0x192400746358dde 0x1e00381b0801f 0x6c2005c00b0361 0xcbc234400d801a) (w 0x11e423741b188e2 0x11be1c388fa88d3 0x23c2238c2f3105d 0x1c344ad4637831e)) (q (w 0x107c20b85ce8c73 0x18f64ba880a8c77 0x65a18ac3150a61 0xc7231fc00b000e) (w 0x130c254464985c6 0x1ab610081f48d1b 0xc7a36fc2db05aa 0x15ec26946eb8b8a))) (q (q (w 0x15cc2d546ef863e 0x14cc42e84088de3 0x1bde1c084608deb 0x83c263482f8c72) (w 0x502478c5610aca 0xca247dc15f0092 0x227c269492b8606 0x2d414180c892eb)) (q (w 0x25e60ae8141028a 0x124c19087fd0a69 0x25ee27184df0442 0x2c00680071125) (w 0xaec15b823f12fb 0x25fe38683270652 0x5522edc5db0721 0x159a4c0c58f00ce)))) (q (q (q (w 0x34c496498385e6 0x261e066840c930b 0x25f237ac0d50de9 0x262638682b9057a) (w 0x262e26785d7071d 0x24f24c6c3fb0ac9 0x354204498f84a2 0x264e25a84ce9323)) (q (w 0x179c38c889f0ac2 0xd0431e840709f6 0xa9c37a44fb892a 0xc7430b85328deb) (w 0x216c2e289958c52 0x1dc0b049978bd6 0x266e2a487109333 0xcec4cec3f908bd))) (q (q (w 0x88426a499f8e1a 0xa74295832b1343 0x14bc30986290a6a 0x1424478452b8c52) (w 0x269628485609347 0x13524d3c4bd09c1 0x159a2bdc3210af6 0xa1428849a9850a)) (q (w 0x57408881409357 0x15844d58566935b 0x25f6386897c9357 0x6c1a249af840e) (w 0xd1603885c88037 0xc0419582bb12f9 0x26ce1ff89aa9363 0xca24dac1890639)))))) (q (q (q (q (q (w 0x192c34783070492 0x6240c3817d0e02 0xaec15b897c936f 0x138c1af84e09373) (w 0xe4400d838e9377 0x14d413785008037 0x26c44bf426f8a5e 0x604380864b0492)) (q (w 0x25fe4db866d0306 0x25f24d8c38306f1 0xc9c19583010486 0x604380864b1092) (w 0x17bc22949b78306 0xbfc00544538b9a 0x1c044dc866c8b9b 0x17be0c1817d136e))) (q (q (w 0x133c26a837f12c5 0x20e422b4963892a 0x10c2b449b7863a 0x25f428689aa9373) (w 0xc9a286c4990482 0x1c0442482f308e2 0x143427144719012 0x192c25c88d9104a)) (q (w 0xe6c1d183a50e26 0x57401288928a1b 0x11c4357887b02be 0x58c033839088e3) (w 0x102406680e10d5e 0x26f62f9864110b6 0x1bd438084f91209 0x116c238866d0312)))) (q (q (q (w 0x1bf42868377137a 0x228438387170a46 0x152c37f85430e32 0x11c638a85490e22) (w 0x12e425483351355 0x1c341cd83a30e26 0x23641fd89aa8953 0x13e431e450d8972)) (q (w 0x143438984fb0c7b 0x1c3c1a088a10e2e 0x1c4423884a90e0e 0x1c542a187190a92) (w 0xb6c17d81f488e3 0xe0c2b0856709e6 0xbcc16b44a986f2 0x159427982d489f7))) (q (q (w 0x26f628d84708a1b 0x26ba4dfc4b50ac1 0x159c4dd85070942 0x1c4c25c88d9104a) (w 0x2924d7c39b0746 0x14cc2ab831b0442 0x17ac2e287011192 0x2924e0c85b0c52)) (q (w 0x192c01989c10492 0x1c4c033839b074a 0x25cc1ca838f0c72 0xddc449851f06de) (w 0x20ec23883e90e2e 0x1c642a287110bce 0x26f43878341080e 0xe3a019c8a10e0e))))) (q (q (q (q (w 0xd041b78639135e 0x101c2f3883b0e22 0xc72124c70f0682 0x1a3c38088c912fe) (w 0xb7417d82fd05e6 0x12a4029851f05ae 0x17141c689730e26 0x1bfc2f3883b0bd6)) (q (w 0x101c12484ab0a9a 0x1c5c019870f0682 0x1c1c4de88a108e2 0x92613b82628067) (w 0x12c4238c2db05ae 0x1c442a586ff0a4a 0xf744d587150a92 0x1c542a1871907ce))) (q (q (w 0xce019851d0066 0x2092254c83f02a5 0xc7231cc35d06c6 0xf14230464b8ffe) (w 0x1ffe491882e8d1f 0x1c2438c85430e2a 0x10ac22f482f8066 0xce44d5483f8d1e)) (q (w 0x248c230899f070e 0x20be0198709105e 0x224e1f5800906f1 0xcc38487ff105d) (w 0x49405a80ca8067 0x185c18e40b58246 0x1ffe4c3815c8c2f 0x26ec49b82211111)))) (q (q (q (w 0x80419d897d093a 0x142428582dd06de 0x12e446c85670966 0x252c0f9482f8e1a) (w 0x12cc1bb82010bde 0x20922f7c4b90ace 0xe8c3898889893a 0x130c2b048a18736)) (q (w 0x252e1fd88d89193 0xe8c45087130676 0x17943ff48a18e1a 0x1c1c1a0838f0bb2) (w 0x1c3c1b788a10a2e 0x1c6438880330a2a 0x1c5435785430a92 0x36420647ff8e12))) (q (q (w 0x25fe1a084069143 0x10b621b842d0675 0x10de223843f0675 0xe5420a806f0689) (w 0xe841a088a112fe 0x17bc4174345873a 0x17741a2838e8bdf 0x159a1a2c3410bd2)) (q (w 0xbdc2b2482f860e 0x145401948a18a16 0x17bc1a285c2930f 0xcc36787030e16) (w 0x17642f2840c868b 0x1bf407089730bdf 0x233c1a287130a32 0x1c1c4c3870f0682)))))))) (q (q (q (q (q (q (q (w 0x1c6401987090e22 0x150c2a480330a2e 0x117c1a2c7ff0e2a 0x10ec1b7899a8d9f) (w 0xcc38683450d9e 0xc2c2b343458e2a 0x1592385c4c10d9f 0x3440a9470d841e)) (q (w 0x1ffe26285628e1f 0xce01985130689 0xcea03ec07d02bd 0x111c21f834586d6) (w 0x15241b98710887f 0x111e38a80330e0a 0x26424c3c4c10ac5 0x268c19d4991883a))) (q (q (w 0x267e4d2833a9337 0xc9a4d1c5f909a5 0xdcc38249a585e6 0x741a149af8066) (w 0x26aa00ec409080e 0x115a1a1c33b097e 0xc044be462b8c56 0x89c2bb49bd860a)) (q (w 0x270e19089c18446 0x55a4e2c2f305a5 0x26bc38849c781c2 0x272e1c184de9393) (w 0xcea1dac3b51195 0xffe25c863907fe 0x24da31cc1d709c9 0x97c16d48cb8932)))) (q (q (q (w 0x1c642a289c8939b 0x273e1f083449393 0x116a4e8c5cf0c45 0x116a4e9c4cf0bf2) (w 0x130c4d549d58836 0x1a42b449d78672 0x276e19c84c693b3 0x7d416d854d0dfd)) (q (w 0x1c1438884f706ea 0x15842b2820f0066 0x13bc4e48447135e 0x17e426a4033888e) (w 0xe62223c3af124a 0x3d40ae46ff8692 0x26be17f813e8e23 0xc9a4e4c84d08c1))) (q (q (w 0x34449949bd937a 0x277e283856493bb 0xc9a4f0c0bd07d5 0xa042b149e38502) (w 0xebc4d1892493cb 0x279e0d884849347 0xcec064843907d5 0x27a61c280628873)) (q (w 0x27ae01580bb0325 0x13a627484ad0361 0xb5a4f6c07b0df9 0xab439949ef83d6) (w 0x27ce0f682da93e3 0x1c6a4fac2370439 0xab44db49f78a8e 0x9dc16d49b7884e))))) (q (q (q (q (w 0x1b524fdc2d713f3 0x27f6394800d0016 0x27f24ffc2390431 0x75410c49fd800e) (w 0x280e03c821c9403 0xb5a502c23b0435 0x71410f4a0783da 0x1592504c1ef11de)) (q (w 0x34c4474a0b84ee 0x283611d821c911f 0xb4a507c9230895 0x221c1c84a1184b2) (w 0x27464e8826e910f 0x27f2286c2fd0a19 0xf0423049fd8e52 0x285615d832a9427))) (q (q (w 0xadc1934a178486 0x24aa50dc2ff1433 0x8dc37e492b847a 0x287e12f82d4943b) (w 0x872510c2ff064d 0xbfc4fe4a2380fe 0x7540e24a258606 0x28a60de8218944f)) (q (w 0x18a515c20709c5 0x8360a08143041a 0x28b615b82bb13f9 0x13bc517c3fb0a21) (w 0x9542a385009463 0x16ae13585ab0c46 0x98a519c1810d15 0x940cb4a3584f6)))) (q (q (q (w 0x8bc44b4a378172 0xe041ea4a39834a 0x81c13b831087ab 0x87c14b82da9477) (w 0x28fe07d8842947b 0x57205cc0b9032d 0x7ac2384a4181ee 0x6540c9821e9487)) (q (w 0x291e12380a4948b 0x292633c80f70cd5 0x1ab616a804f0d59 0x40a525c20f0995) (w 0x23da526c0030012 0x19c0b148f78692 0x294624e84de949f 0x1352529c3830965))) (q (q (w 0x7b40194a55874e 0x274e1d189d294af 0xe8c443c88708b5 0x296e070840894b3) (w 0x1d5c35a81750ca1 0x1ae4095869694bb 0x4ac3514a5f8e76 0x1eba530c7490d8e)) (q (w 0x115a531c73f0a8e 0x12f42594a6588a2 0x29a61d1839094cf 0x1e1c3e383410729) (w 0x12cc52582d694d7 0x8dc3b14a4b94a6 0x1c2ff4a6d8cc2 0x1a537c7bd0016)))))) (q (q (q (q (q (w 0x29ba538c2310456 0x18fa539c2310456 0x86253ac2310456 0x64c0058007032a) (w 0x1b6253bc00b000e 0x29e63a1800b000e 0x3ac53dc08502c1 0x29e60068a7894fb)) (q (w 0x29da53fc1eb0329 0x78c16b4a77801a 0x1c00585f09503 0x2a0e360800d0d82) (w 0x1c542c00d0db9 0x2a1e3ad81e303d6 0x1d6c003800b1509 0x2a2604286dc950b))) (q (q (w 0x138427283870991 0x2a2e04288ec8993 0x2a22546c0e502c5 0x18ac2994a898102) (w 0x2a3e20d87548c57 0x2a463ae83410ea9 0x862549c27d05a5 0xb5a54ac1d703a2)) (q (w 0x1c342b04a9785f6 0x87c0f288be8e1b 0x2a662628a38917f 0x79454dc4c10965) (w 0x78c47682d6953b 0x9d613a8a92953f 0x1e1a287c5670a1d 0x87a549c3a5075e)))) (q (q (q (w 0xf142724aa1837e 0x61c1d788049547 0x2a9e25c84e0954b 0x86404281d10389) (w 0xe240a44aa98436 0x2040074aab88c2 0x872556c08500f6 0x3ec53d4aaf83a2)) (q (w 0x2ac41f381949563 0x13c16b4ab383d6 0x28dc16a4ab582be 0xd043904a3782be) (w 0x28de55a8a36956f 0x159255ac2ed064d 0xb0c1934ab98502 0x2a5453b42c38aca))) (q (q (w 0xcaa55dc2ef05da 0x2ae41934abd857a 0x61c4d14abf85da 0x6ec5014ac1884e) (w 0x6ec03c82169587 0xcea563c233158b 0x8721e3c3c7079a 0x2a0a564c0250056)) (q (w 0xf6a565c235045e 0x11621ecc3d90666 0x13c0fb43db8746 0x7440d28a95043a) (w 0x12542684acd83ae 0x9041238a82959f 0x2b4e01d811c95a3 0x101c430c861071d))))) (q (q (q (q (w 0x2b5e17e82d695ab 0x26a625c89a911b1 0x299c56cc48d0431 0x158a533c4e10402) (w 0x1b2256dc50b05ee 0x1b142898add8a92 0x18e256dcadb0972 0x15243624639893e)) (q (w 0x1abe56586ae95bf 0x1b243578aa715bd 0x117256fc49f0a26 0x2b7c5414ae1878a) (w 0x152c3644adb95b6 0x2b6c359851315bf 0x2b8e25c856295b7 0xcea26bc4d70ac1))) (q (q (w 0x8843fb4ae5879e 0x2b9e18485648fef 0x1b3237ac4210de9 0x19c2574c6b30a8e) (w 0x19ba575c74d0842 0xf5a576c7330842 0x19ea577c08900f6 0x1eb2578c41b0842)) (q (w 0x2bce5788687083a 0x2bd63c784270cf1 0x2bde11882b10655 0x2be619a833907ad) (w 0x2bce5798af50f39 0x1a0257dc051043d 0x1eaa57ec7a7083a 0x86257fc685083a)))) (q (q (q (w 0x70444b4b01809e 0x694100820f0432 0x149454787649607 0xbfc5414a8f8a32) (w 0x2c0410e4b058606 0xaf415c8a829603 0x2c2628d86c8960f 0x2c2e0ed81d50439)) (q (w 0x1c3a586c49f0991 0x20444a470f82ca 0x191c0c586bc912b 0xe8c39048199032) (w 0x90c4fe4b0f8e5e 0x24342314b11847a 0x39407586d49627 0x237e23c88de962b))) (q (q (w 0x11b2470c47911c1 0x82c237446d88f2 0x27a602689e888df 0x2972159c2b31459) (w 0x2bc457a48199032 0x29760768b14945b 0x16aa31fc00d0c7d 0xeec52845ab89d6)) (q (w 0x294607589988777 0x259a54cc1ad1531 0x6945864967883a 0x28e60d68a3895e3) (w 0x26da521c0091485 0x81426349b78312 0x29e63a18a7895eb 0x50a586c02b02c1))))))) (q (q (q (q (q (q (w 0xc9a061c2ff0186 0x146c39549e593ca 0x2c5e10281f6962b 0x2c5a58cc4b100a6) (w 0xc9258bc2191602 0x87258dca77055e 0x11f42704b1d8366 0xd043e64b1f88f6)) (q (w 0x2140cb4b218f1a 0x2c961808a829647 0xcd419c83d708b9 0x2ca6076815c964f) (w 0x2cae259805303e5 0x2cb607a80f91489 0x2cbe32c83a70efd 0x132a598c07b02c1))) (q (q (w 0x1f72265c4b314a6 0x1f4a599c7c9092a 0x291259ac7c5092a 0x343134b37801a) (w 0x2ce63df80070016 0x8624e5c3811395 0xe2c0324b3b83ca 0x28603f80a0967b)) (q (w 0x2cfe17782ed14ed 0x23d24c1c4b91305 0x13142b348f5848a 0x131428787fe9683) (w 0x185630a85309687 0x6625a2c1ed0965 0x11e4003800b001a 0x2d2612b863e968f)))) (q (q (q (w 0xb522cdc59b0b6d 0x8c419245b7817a 0xd7c2534b4b857a 0x14c25a6c54108ba) (w 0x49c2ba4b4f892a 0x1e410f4b518252 0x2d56287856296a7 0x15945aa89db0a21)) (q (w 0x2d5e028859693b7 0x2d664ed820b16a9 0x28a25adc3bf09c9 0xd0435c4b5d8462) (w 0x2d760f68b5c96bf 0xa9c21080d5101d 0x2d8617b82d4901f 0x292620180fb1491))) (q (q (w 0x19f4005800d0cd5 0x18d25b1c67d000e 0x1edc006800b000e 0x34003819496cb) (w 0x2c00386e096cf 0x862370c781001a 0x220c01947818376 0x6544ff897c9107)) (q (w 0x2da618083050326 0x26f658f82391379 0x220c1828301000e 0x2da442a800a96d7) (w 0x2dac44183050602 0x2da44de800c96d3 0x220e4418301060a 0x2af24dec3c90675))))) (q (q (q (q (w 0x220e4418b69848a 0x64c0ca89ff1311 0x1314005800d000e 0x220c15e82b908fa) (w 0x27fe58f8a769313 0xaf415c897d0472 0x14f43ff497d9106 0xc1411f888309c2)) (q (w 0x1d1a29ec98912fa 0x19e23ffc54b0a92 0x210a441c0e101a2 0x25f6005800d000e) (w 0x26263108181001d 0x2dae0c0817d0c85 0xc01381f70435 0x1acc069873c96db))) (q (q (w 0x34c3914b6f8ce2 0x19625b8c8830cde 0x3a5b9c16d02e2 0x1e8c4be4b758016) (w 0x3400385fa8f47 0xc9a3d9c7b30016 0x34537497d8602 0x1cf4070871a94df)) (q (w 0x1c3a5bbc51d0a3e 0x38414848019002 0x2a6e0f48a9a96f3 0xc725bdc02502b9) (w 0x18925bec2a302de 0x8dc19445ad8b5a 0x2dfe03d8a048c4b 0xe4a5c0c23d0651)))) (q (q (q (w 0x2dc44c74b838682 0x6ec10e498f8e46 0x26d615689b4970b 0xc6e29a87fd0635) (w 0x11623feca3702b9 0x8dc3834a3792c6 0x2e2610782d6970f 0xc724a2c4251289)) (q (w 0x1ec0af4b8b90ce 0x2e3e1b9877c971b 0xdfc25b4b918746 0x7be0f7821a896f) (w 0x20d25c9c0830435 0x8bc3724b95810a 0x24ec22f4b97846a 0x195c5cdc9311733))) (q (q (w 0x1e4c0bb81730f1e 0x23425cec16f0cf2 0x8a452a446788ce 0x61443d8678973f) (w 0x2140408657106a 0x151c39e4ba180f6 0x2e960d982929747 0x1b925d0cba102bd)) (q (w 0xcac1818ba78576 0x8725d4ca1b0652 0x8ac3724bab80ce 0x2ea65d48a1b0462) (w 0x85e03381b3042d 0x5c434c8ba90cf1 0xae45104bad82d6 0x2ebe28988669443)))))) (q (q (q (q (q (w 0x2dc415188e516f9 0x15a2472c7230cf2 0xc2c3724bb181ba 0x2ebc18e4bb38612) (w 0x12645534bb58eaa 0x10941bf8452976f 0x116449284d307de 0x227c41b83af0f3a)) (q (w 0x17042e187990a26 0xb745d9831f046a 0x4c43cf87910ed6 0x277c37243ef8442) (w 0x134a4efc22f046a 0x13e445848ff91fe 0x1584270879d10ce 0x15343cb4bb992be))) (q (q (w 0x159c5dec4b91777 0x2f0624a88aa977f 0x212c3c74bc38a62 0x212e3c983af074e) (w 0x13e442589bf09a5 0x17043fd889f1786 0x1e744338bb50b7e 0x8cc3cc85130cae)) (q (w 0x139c16e8bb3046a 0x277c3cf49bf8442 0x212c26949df9746 0x8cc2e08657113e) (w 0x82c43386e50642 0x159c2818507096a 0x212e3aa82210aca 0x1e7c4df89df0f32)))) (q (q (q (w 0x2b2404549bf9746 0xcec22483c90246 0x141458083b5078a 0x7740ea8b0b03be) (w 0x13844dd856112be 0x1cf45de879309c6 0x1e7c5d98ba30f3e 0x1fec5e141d59746)) (q (w 0x1e74433831d0b7e 0x1e7c2b0895f09f2 0x77e3aa84e71746 0x1e5c5c88bc1099d) (w 0xc742e0854d113e 0x1d54273879d10ce 0x1e5c25f8b9893bf 0x277c3c78bb58a9a))) (q (q (w 0x1e4c0ef84b50a26 0x2e8c3cf82dd0e7a 0x7564df81d50f32 0x48c09280c10209) (w 0x2b3444e803f16da 0x12e419d86e5162e 0x159c28285070986 0x2e8c3cf8b410aca)) (q (w 0x8440a241df8f26 0x2ef627388aa913b 0x18bc44f8b91099d 0x12d45de84950a62) (w 0xe2c0a24bc18f1e 0x1e7444e8bc1098e 0x1e642b384f90a06 0xe2e5d1879f0aca))))) (q (q (q (q (w 0x119424a839b0c29 0x1e4c25f893b177a 0x1e741c58bbb096a 0x1e642b384f90a06) (w 0x2e8c3cf85650e7a 0x1e7c2b2850310ce 0x26fc0ea81df1746 0x77e46c8bba83ab)) (q (w 0x14142af83c509c5 0x12d428989de8717 0xb8c5d1879f0ac2 0x1e643aa873d0d32) (w 0x2e4451b8794897f 0x1e5c44f8837110a 0x109421185c10b86 0x214418e82010a9a))) (q (q (w 0x157c3ce8867061a 0x1dac27c85030a0e 0xb8c5d1879f0f22 0x1e3c3aa873d0d32) (w 0x2f043cb44bf897e 0x140c3ce88670a9a 0x1e642b2856709f2 0x9c5134615977e)) (q (w 0x1e5c4d4830c910b 0x554033854d11da 0x2ebc18e85bb0b1e 0x4ac1718ba30f3e) (w 0x22763aa873d0d32 0x1e3c44e84bf0f31 0x22763c98bb4897f 0x1cf45d1879f0ac2)))) (q (q (q (w 0x23b44c085ba937f 0x141c433830d063a 0xb8c5d1879f0a06 0x1cf434c812b0eaa) (w 0x1aec0ea84bf137e 0x185444e856683ab 0x2e8c3cf873d03aa 0x8cc1f7865683ab)) (q (w 0xfbe3c7879f1766 0x13e428188b50f39 0x13421f7c3ef0aca 0x12fe24a8531102e) (w 0x23942c782cf02a5 0x1aec5b8831d0b76 0x134639186790546 0x54c2c882cb1231))) (q (q (w 0xa8c26882cd0c2b 0x19e435d8b710e46 0x75639e875503aa 0x1e62268c3871275) (w 0x152c3cd4817977e 0x2272472c73d113b 0x1aec5ce873d03aa 0x14441a41d58eaa)) (q (w 0x246643d815f14fa 0xfbc3c7498183aa 0x136c3cc43ef8f3e 0x112c18d896d092a) (w 0x104c3ca85130f3a 0x117c49184610a36 0x1fec3cf822107de 0x19e4151831d0b7e))))))))) (q (q (q (q (q (q (q (q (w 0x236424a87988637 0x22e457984ef0a6a 0x15343cb85131156 0xfe422543ef8f36) (w 0xfbc22f89230a26 0xa8c18e85bf0ff6 0x9443cd89810cf2 0x2e8c3cf87230e7a)) (q (w 0x2e8c18d42518eaa 0x22743aa87231302 0x2e5410e431b8e7a 0x15343cb891707d2) (w 0x1c8c39e828d0366 0x16ec427831b113a 0x260433c82a3063a 0x1d54391873d04a2))) (q (q (w 0x1d540ea8ba103aa 0xc6e507845e84a3 0x1e5c25c8b910f31 0x1e3c57988070a9a) (w 0x140c282879d0636 0x1cf42b2856709f2 0x236218dcba30f3e 0xc6c44e43ef89f2)) (q (w 0x1c8c4c086790546 0x1cf43aa825105ba 0x9460ea87551742 0x69c14281df0499) (w 0x2e8c3cf8207061a 0x134a0efc73d04a2 0x8ec0ef431b875e 0x12d43ce8acf0f32)))) (q (q (q (w 0x146c2b085130f2a 0x170444f8ba30f3e 0x1a64171831f03bf 0xa1411087550e7a) (w 0x1e6c1038251061a 0x1e62225c73d0a96 0x212c3728981846a 0x15942b385070416)) (q (w 0x1e7c2a5879b0896 0x1d545d0873d1746 0x77c18c444b83aa 0x19e40bd87230546) (w 0x1cf434c82e30896 0xc3414287550442 0x1cf444e820704a2 0x1b94567898083bf))) (q (q (w 0x141c25a820b0f3a 0x15942b387950a06 0x77c44e82210a36 0x170444f8ba30f3e) (w 0x5ec39182a30632 0x1a64171844b0cf2 0x1d54110873d04a2 0xc340d381c483bf)) (q (w 0x12e41078b1716da 0x9445d1879f1772 0x17145c541df83be 0xb8c0ef86330a26) (w 0x1d5439e82510d32 0x8a425f41df8a36 0x57c03d88b90cae 0x227c28d879509ce))))) (q (q (q (q (w 0xc742df85c10ff6 0x77c3cc851310ce 0xb8c0ea8ba30f3e 0x1d5439e82510d32) (w 0x205a0efc73d113a 0x16fc3fd8531092a 0x140c3ce8867063a 0x146c2b2879509f2)) (q (w 0x1a641718ba30f3e 0x77c3aa873d04a2 0x15920efc73d113a 0x2e840ef42518a06) (w 0xd920eac1d50eaa 0x141c44e41df8a96 0x8c437283010aca 0x2e8c3cf873d0456))) (q (q (w 0x2a9c56642e383aa 0xc1c194431983ba 0x112e0ea8ba30f3e 0x12fe1808ab90649) (w 0x1b9440bc3190655 0x276432b484b860a 0x11342128a1710e6 0x35c5b880dd089e)) (q (w 0x54c0aa845908b6 0x187430d857f106e 0x1c8c37187910ed6 0x28c42b049818f1e) (w 0x12544c084cf096a 0x152c3cb88ab1722 0x12fc18286e50a9a 0x1e743c78bad0256)))) (q (q (q (w 0x1a6425f884b0f32 0x1e7c0ea82e30896 0x2eea4c0c73d1746 0x20024dfc6e50982) (w 0x26fc15d867915e6 0x1c8c2b2856709f2 0x1a6409584bf0f3a 0x1cf45d1879f0896)) (q (w 0x26040ea8325053a 0x12fc425444b85c6 0x20065d1879f03aa 0x19e4552854b1155) (w 0xa7415d807b0cae 0x1e3c3ce832b02be 0x212e3cc83050dca 0x212a4c0c3a31009))) (q (q (w 0x1aec25f873d1002 0x2e8c3cf82e30896 0xb8c0ea832903aa 0xe2c46c81f68897) (w 0x264a1c5c2191602 0x13e422e85610736 0x14d429884bf8826 0x6cc1c58799092a)) (q (w 0x15e444f87950522 0x16442c9851b0ff6 0x1e4c4c7870f0f36 0x5945b8873d0256) (w 0x19e415383070d32 0xc0418286e5142a 0x112c1718ba30f3e 0x1aec391879d03aa)))))) (q (q (q (q (q (w 0xe2e0ea82e30652 0xc6448f8aef0439 0xc143728a1503a2 0xcac194892308c2) (w 0x1e7c225838b1236 0x77c17181d51746 0x1fec45841d58e7a 0xb8e06b8bb083bf)) (q (w 0xed20eac1d50e0d 0x14142b2438b8a12 0x200625c84e28897 0x1aea425c3d108c1) (w 0xb8c2b748b196e2 0x117c26889b2931f 0x150c3cd44d188c2 0xcc42f684289327))) (q (q (w 0x17b61e48ae48853 0xc624d9c5450f2d 0xdbc4cf4319846a 0x27665dd873c937f) (w 0x14c429a83f10a01 0xf3e1e784e487e3 0x22724efc93b08b9 0x283e0ea873d0a3e)) (q (w 0xc5624a8315159d 0x1c1a513c43b08bd 0x1a6251bc6bb1742 0x15143f04ab982fe) (w 0xa9418e4acd8fa6 0x2bbe152869095cb 0x1cb2378c6f104a9 0x214258bc7350a8a)))) (q (q (q (w 0x78c26445558aaa 0xb6c100831096db 0x162c097431185aa 0x150c3ee40018002) (w 0x162e2a287a6825f 0x10325c5c54304a9 0x8740194b91865a 0x63c05986f0972b)) (q (w 0x2e8624f84e48de3 0xc825d1c2190065 0x25525d6c2a1044a 0xbaa5d8c0e110be) (w 0x20c47742eb8b36 0x166e56380328107 0x2ece2a285430fa1 0xb5a5dacac90065))) (q (q (w 0x1c40004bb994ae 0x7b45a94bbb80de 0x2b0a5dfc033177b 0x295c16d4bc18466) (w 0x10641d089389787 0x21c10f433f867e 0x8641278ba48743 0x21c4774ba585b6)) (q (w 0x19541d1865e978b 0x150c2ff4a939526 0x64a5e4c841178f 0x16bc147419383d6) (w 0x1f7c2a487d48b5f 0x4be09787e09797 0x2f3615180d511cd 0x27c646389f10cdd))))) (q (q (q (q (w 0x231e46389090ce5 0x100c5b880d50cd1 0x8cc0dc821c9213 0x2d9e0058b66979f) (w 0x2f4601c82bf0241 0x1e225e9c26b0de1 0x29ba5eac7850a92 0x2f5e2a48a6f8f7a)) (q (w 0x19325a0c2fb1681 0x164a5ecc663054a 0x1284272497592ea 0x26c625889b097b7) (w 0x15243eb4bdd80a6 0x2f862a487b697bf 0x17e61ed85f91281 0x2f8e227844d0ba1))) (q (q (w 0x14ba5f2c7ef05d1 0x155223bc47708e6 0x1740a2452f8ab6 0x156e01c809c8aab) (w 0x2d260058b4916c1 0x2dd6003800d16e9 0x1d225f3c4510d49 0x5025f4c7db0a8e)) (q (w 0x152c3c44beb80be 0x1556185855497db 0x50a5f7c0c70281 0xb525f8c0c50612) (w 0x12f41094bf384b6 0x17c20f4c05d03d2 0x216c4bf421381ce 0x1f6c2a287ce97eb)))) (q (q (q (w 0xa9420d853497ef 0x2fee1a0848a97f3 0x1a9a5fec2f50dc9 0xa943c54aef95de) (w 0x31c0924bff8e42 0x1c00686209803 0xc2453c4c038016 0x343084c058616)) (q (w 0x1a5a603c00b000e 0x5ac34a46978306 0x302e2a587369813 0x1a4a606c1ff16cd) (w 0x15345b24c0f82d6 0x15343e84c1194f2 0x1e5a3e8c7ff0e96 0x2d0a609c79b0a92))) (q (q (w 0x15343c24c15860a 0x2d3c3a64c178e76 0x2d1a60cc7450e92 0x304260dc3050602) (w 0x1f4a60ec3050602 0x1aca60fc74d0a9a 0x1912610c6c50a9a 0x1592611c16b02ea)) (q (w 0x151c3a34c258602 0x15342a2874e984f 0x1c6c2a6872c9853 0x30b61768a189857) (w 0x30be36285450d99 0x191a618c3011431 0x1bea519cc231466 0x1f7a619ca790a8e))))))) (q (q (q (q (q (q (w 0x1d2a61ac54b0a8e 0x30d661a874f0a86 0x67a61bc1670d35 0xbbc5c04c3986ee) (w 0x5dc0b886729877 0x5dc0c48668987b 0x190c11e8b62987f 0x199a5b1c17502e2)) (q (w 0x1a2a620c17102d6 0x3106620866902fa 0x301a465c4b91195 0xd043e34c078f72) (w 0x2b7656e86c49887 0x2dd2622c4270e99 0x61c3224c478cb6 0x2e025b5cb6b0cce))) (q (q (w 0x12543ae4b81860a 0x311662286709893 0x312e344841d0f3d 0x19a2626c2431579) (w 0x190a627c175030e 0x313e627864702e2 0x29ba41ec2b11079 0x2a943c14c518a86)) (q (w 0x19dc3c586550f0e 0x314e11e8322954b 0x309a62ac2ff14dd 0x6ac60a4c279852) (w 0x2cae25c8b2a982b 0x1f525e5cbb31795 0x1f12614cc29184e 0x278262bc7450a9a)))) (q (q (q (w 0x314a4f0c2d5131a 0x314437d4c538606 0x173618185cc98a3 0x31663c483a50cc1) (w 0x1d3462dc5470fc1 0x1f6c2a187d698bb 0x318616e814298bf 0x13042878305130d)) (q (w 0x152c53c450f860a 0x1e0a631ca6f130f 0x286c5ba4c65892a 0x2dd60ba8c230cb6) (w 0x300a611c3771795 0x150c3cf4c038d3a 0x31a6178832298cf 0x21da57ecafd0f2d))) (q (q (w 0x84459e48778606 0x309e2a88c26967b 0x2422077c0ef1491 0xbf460249098512) (w 0x30161798c1c9493 0x143a60ac53d1829 0x9040f4450f8356 0x2d8e5b18c3c83d3)) (q (w 0x2d0a44bcb1f112d 0xfe459341ab8356 0x11d623a84b6963f 0x274225bc2fd13c1) (w 0xbe40f449d188ee 0x278628288f083d3 0x18fa593c3a50721 0x226c25982d308fa))))) (q (q (q (q (w 0x3e407a81949137 0xfac19c837881eb 0x30760cb82da9687 0x25f2635c20516cd) (w 0x2d7c361497d855e 0x1d141a0873a96bf 0x28be517856498db 0x1984637c54b0c9d)) (q (w 0x31ce2a5867098e3 0x15343384c758d0a 0x20ec5c14c778d02 0x2ad61578ab498f3) (w 0x118214ac29505a5 0x1cf21ebc91f07ae 0x5b43224c7b95d6 0x2036406866898fb))) (q (q (w 0x31fe36681650d51 0x320617782ed1671 0x320e17782ed14dd 0x31f2642c2ff0645) (w 0x1a3a63ec80d02ca 0x2e0a643c45f087a 0x2e443b54c89874e 0x1e5c21086809917)) (q (w 0x323e1188032991b 0x65a648c1b910f9 0x7b444d4c9384b6 0x1cf420d873e9137) (w 0xbbc0f684ca8e7b 0xc9c1578c50992b 0x2f2a157c22b0462 0xabe46782af192a)))) (q (q (q (w 0xcac17782b118a1 0xcc157891b0652 0x30dc35e42af8a46 0x30d2158ca330cb2) (w 0x246c4ff42af855e 0x20f641e80330472 0x8fc1948b030065 0x8fe157883d035a)) (q (w 0xabe3d7841b0f3d 0x218a11fc51f047d 0x59434d483d8606 0x226c1188c9090c7) (w 0x2d6244dc2f30a1e 0x226c1798329156a 0x226e11f8033119e 0x23d411c8a991635))) (q (q (w 0x23d428f889a91eb 0x8fc17988790066 0x1a2c0bc86469137 0x1cea406cc7d101a) (w 0x152c3d548f597da 0x2b7c35949ff8e7e 0x2b7e2a58744956b 0x152c3a44b038f92)) (q (w 0x1ea25acc7d71637 0x2fb63ec87990836 0x1f7461bc54b0e99 0x106c44e873c98a3) (w 0x24e244ec9ff18a2 0x1cec63ec3410746 0x31f43d34c918e7e 0x31f6648854d0f0a)))))) (q (q (q (q (q (w 0x3232648c73d0e99 0x325663d8c1f0a9a 0x318a64bc2310655 0xcc4328af71136) (w 0x8fe28f823f12fa 0x1cfc44dc54d0f4d 0x8fe291823e92fb 0xc8a57bc1751249)) (q (w 0x6e45804c998486 0x7be03a81ee9937 0x1ad264ec1950995 0x2f1a64fcc3d187e) (w 0x61c3284bc79846 0x2a240c58aac9943 0x1c4464f815f1513 0x308c5e44ca3993e))) (q (q (w 0xb6c0f68bca9793 0x30d40198bc904b6 0x582652c51f1793 0x329e43d80ed1512) (w 0x32a616b82fb1691 0x32ae16d8b61150d 0xbf44f78bf30db9 0x32b66538ca297e7)) (q (w 0x79e65481e71691 0x6521a2c3470689 0x2d2616b82d504b6 0x84a5f0cbe10f79) (w 0x15243e7421381da 0x247465086729953 0x84c0ae4ca19652 0x2ad2109c66b0be2)))) (q (q (q (w 0x1ad2657c71107d2 0x14945074c099812 0x28f2659c41b1963 0x31f462b4a3d83d6) (w 0x28f4507837706ea 0x3f406680ed15e6 0xcc22a808102c6 0xf6c4e08be2947b)) (q (w 0x6e423e81e6996b 0x2d5e0f58b570966 0x2f840f381b915f5 0xb6c12e88cf16ae) (w 0x147c3b14cb783d6 0x31f265cc7370a96 0x31f622a837706ea 0x2b3a65dc51f1569))) (q (q (w 0x6d4111848709d2 0xaa42b785a30c06 0x15a42b685750556 0x1fa423b880b0a6a) (w 0x1fb444f87fb0fce 0x12542f985f70bea 0xddc1ba8c16836b 0x6d2274c45b0746)) (q (w 0x10c63e80df01b2 0x10e1448cb109d2 0x152c06cc51f0f91 0x32ec02181b58e8a) (w 0x28f465b8cb31972 0x10e0198ca5047e 0xb6a274c51f0fa1 0x1f9e0f6860384b6))))) (q (q (q (q (w 0x1fa60cb819505b5 0x1b642a5851f0bfd 0x15243b14a3d8fd2 0x15243424c178ebe) (w 0xa744b54c7d8d02 0x106c12d80bb0536 0x2f845b381b9182e 0xb7417d851f1826)) (q (w 0x1f9c5a482db16c2 0xd044934cb184b6 0x1cea65bc3a31967 0x32dc47a4cbd8a96) (w 0x106c274851f06e6 0x13a624a8cb1141e 0x1f9c3e2854901b1 0x28f429284e9036a))) (q (q (w 0x10c0198ca5047e 0x60c0bb868a8087 0x84a0dacc0901b3 0xbf45f989ef02ee) (w 0x328c6538107036a 0x1d740bb86c289d3 0x84e0c4821297e7 0x46a604c2fd1691)) (q (w 0x17c2020c11f0082 0x32ea651c6dd02ee 0x242748cb902ee 0x32bc0bb8cb889d3) (w 0x6d42748a3d1812 0x329411f8043195a 0x2d5c65440438066 0xb6c12e88cf0fae)))) (q (q (q (w 0x147c3eb44e983d6 0x13a451ec7490a96 0x1f3c28f8bde89d3 0x28f430887e716af) (w 0x10c0198ca509d2 0x3f604080fc8087 0x1f742a483770fa5 0x147c3ee44e98a3e)) (q (w 0x1c5c3f387d30a92 0x1c5e02184e90c4e 0x189c38b83e918a1 0x2812021c04309d2) (w 0x7b460e44e980ea 0x39c14d47178fce 0x1a36346833a81cf 0x6aa51ec2351935))) (q (q (w 0x2f7e59588d50402 0x326e11a81b90431 0x2caa51cc4bd1471 0x2d22652c8d50402) (w 0x14c16b49ef93de 0x8d45ed4b499692 0x282a5edc33b076a 0x26a45184a0b84f6)) (q (w 0x2a443a94ca791b2 0x264e4c9879e9523 0x1f12656c3770e2d 0x79a657c7c90a92) (w 0x8d42724cb9947a 0xf8c00683b50926 0x32e43f483791962 0x2f844f782f713ae)))))))) (q (q (q (q (q (q (q (w 0x149454c823f0fa2 0x329c02180331792 0xda23f4c0431792 0x1fa25e4c4a1007a) (w 0x151c63647e98a3e 0x152431a4c6d9642 0x153436c4cb18bfe 0x151c3c64cb98c6a)) (q (w 0x62c0c486429977 0x3284076891d197f 0x328410986dc9943 0x84e0a5871102ba) (w 0x6d438b8c091795 0x1b040bb875a8e23 0x28c01d89bc9813 0x15c03a88a317de))) (q (q (w 0x1c42274c23b09d2 0x6d460484e90a3e 0x84c64f84551032 0x10c3f48033047e) (w 0x1d8c11f8c0a8e23 0x5dc55a48a3847e 0x1fa410987111146 0x13a465183e9047e)) (q (w 0x206464f80330086 0x84c60481b508aa 0x1172109c23f0fd2 0x9f414d44e98772) (w 0x1fa60f582da8e23 0x11ee23d847d09bd 0x12ca451c4b50ddd 0x88410c49bd94ae)))) (q (q (q (w 0x22c648488b097df 0x24261d989e11099 0x26624f0c17f0c85 0xf941a1499981f6) (w 0xb6a604c42b10aa 0x6143224ca19566 0x27843334cc182f6 0x6640d08c9c93c3)) (q (w 0x32760e8832a8333 0x1c843268b9f0e5d 0x33161dc899a9987 0x32a064c0b70191) (w 0x32e08e812304fe 0x1c724f0ccc113c1 0x5a43224cc1918e 0x1b4332464582e6))) (q (q (w 0x19ec5b986bc998f 0x2dd43d14b73989e 0x313e11c803296eb 0x33263d381770ebd) (w 0x1b12665c18b0cb9 0x8ec3284ccd9992 0x19cc0b286b4999f 0x5bc3334cd18d2a)) (q (w 0x1d7c0c4868099a7 0x2df406887f099ab 0x332e66587a699af 0x32fc33d81850cb1) (w 0x334e0b48cd2997f 0x325a55ec2311579 0xf342314c978576 0x1ae40b98654879b))))) (q (q (q (q (w 0x33543d34cd98ea6 0x1a6c0b486bc99ab 0x26ea0dac1b50eae 0x8ec0194cdb8972) (w 0x337e11a803299bb 0x1d4a670c62516e5 0x5ec34546978d2e 0x33466688cd30cd2)) (q (w 0xb5412c81e30c7d 0x70c5014cd385ae 0x9041238a789407 0x338e11a8b848483) (w 0x31a2672c2f10ff9 0xb7416b4c698576 0x18940194ce7863a 0x33ae087813e99d3))) (q (q (w 0x33b603682290ff1 0x191a256c4ad159d 0x1dfa677c68b02fe 0x5dc36546978d2e) (w 0x5dc3584cf18f5a 0x2a943bf4cf38e4a 0x33d625c8566954b 0x33ba67bc2f3140d)) (q (w 0x88410b46458c8a 0x16d419081570522 0x87a10bc5c50afe 0x96c14b8197004a) (w 0x21dc5108a6e99df 0x86c019487796d2 0x2dc445886b096d3 0x215e42b840c9163)))) (q (q (q (w 0x86014802106d1 0x33e610d80270389 0xae615e82b914ed 0x221610c88850435) (w 0xca67dc06d02ad 0x8a44154cfd9662 0x1c52680c06d19ff 0x20e422d4d0394da)) (q (w 0x16ec32083929a0b 0x222e4458a688727 0xfd61fa80ab0b91 0x1f7a2e4c4c51455) (w 0xb7425a855d0ace 0x42405581528abb 0x57436440ab819e 0x1f42515c177019f))) (q (q (w 0x24742ff4d0786ee 0x28ac684c0e501d6 0x62c36486850cc2 0x1c52515c1770312) (w 0x17fa685c15f0102 0x1c52686c0eb01ca 0x1ec38a4d0f846e 0x61c3308d1182be)) (q (w 0x342e6858d0d0d0a 0x274629824314dd 0x436086810f018a 0xaec689c2b714dd) (w 0x17468bc32b1a2b 0x156a687c6a51a1e 0xc0c17f8a6f0486 0x1a94687810d027e)))))) (q (q (q (q (q (w 0x29bc06289ae821b 0x156e68b80930486 0x1741818ceb18a5 0x1984352810d0ab6) (w 0x5c40ba816b0d0a 0x28ac3b18d0b0d92 0x3144a38a6e821b 0x31522adc92b1a2a)) (q (w 0x156c08d813f0072 0x29ba2adc92b1a2a 0x3454062813d1932 0x2646428a6e928f) (w 0x156c4a3811b0072 0x1984352892b1a2a 0x574364817502d6 0x156e0868a2b0ec6))) (q (q (w 0x156c3428171019d 0x26c0a440cf821a 0x156e23087aa821b 0xfe41e34947819e) (w 0x33c3d5845f135f 0x1eac2308a2b8f7a 0x8c438a4c55819e 0x288455e8a6e990b)) (q (w 0x20cc1eb4a21907a 0xe244bc43d786ba 0xf5c486842b157b 0x1b2406787ab1442) (w 0x1a1462a866102da 0x1c543de8947099a 0x100447d820c87af 0x1ef441f868f123e)))) (q (q (q (w 0x1eac1eb87d710ee 0x19840b686c9019e 0x1eac22f868518aa 0x28ac33043d7819e) (w 0x1a141eb86a502f2 0xc1461a43d7928e 0x1c52347c1a51906 0x1a3e34783290456)) (q (w 0x20fe1eb8c231a19 0x20fc1808a730e29 0x1a3c68a83270656 0x20fe0ae83d701ca) (w 0x340a43bcc850655 0x29bc17f86a502ce 0xcac193820710ee 0x20fe41f86c90626))) (q (q (w 0xf5c41f868f1a29 0x1eac3de8b9a87af 0xe244d6468f819e 0x5fc35281730d92) (w 0x1ef449d868f0cc2 0x1d8c06787ab08be 0x33c3d5846107ae 0x20fe02b81408d1f)) (q (w 0x21de22f89af08c1 0x1a3c34281850cc2 0x33c3d583d70ec6 0x7b438a40cf8f7a) (w 0x23ba347c2d707af 0x19c01988fb83da 0x116c2f986410722 0x25e248fc78918b2))))) (q (q (q (q (w 0x27a448f87ab1276 0x29bc1b9836f1a22 0x33c3de868f05ea 0x2acc1f5491f8826) (w 0x2b5c16a81f5017a 0xfe448f8bcb05fa 0x8142b38bca923f 0x247c17c82d70d1e)) (q (w 0x2dc20783ea923f 0x2dc21c49478286 0xe8c68244398f7a 0x1a143d587dd136a) (w 0x1ef4401890d085a 0x293c52c442d8826 0xfac05d84610f56 0xb741838763085a))) (q (q (w 0x1e241ff87d7128e 0x1f441b9836f0fd6 0x33c3de891f186a 0x1cc2216c3f90826) (w 0x216c3e4852314b6 0x116c49385f30682 0x1e241ff87d70746 0x1ef43e8837306de)) (q (w 0xfaa48fc413019e 0x247c2dbc2fd0b6e 0x1e6c21686c907f2 0xf5c16d442d8f56) (w 0x30d45e583eb017a 0x55a1ebc3f9085a 0x185c489442d8afe 0x16442c787fb0b76)))) (q (q (q (w 0x11841eb4617855a 0xf5e1fc87bd0fd6 0xf5a48fc5bb1329 0x9e421c43d7881e) (w 0x134029814705b2 0x1f4417e837107f2 0x9e61eb83771796 0xe6c1d1845d0f55)) (q (w 0xf5e1d1861885b3 0x95628085ad04a9 0x9be2e8835504dd 0x19ca21cc85b0811) (w 0xa641d045ad82da 0xe4230cc25b032e 0x146c3ae45d78bae 0x12cc25e8a4a928f))) (q (q (w 0x1c06667870092f3 0x1b924cac27d0ac9 0xca4d6ca0f1142 0x2b240b149af8112) (w 0x2c0038b3693d3 0x28ae44280329443 0xca525ccf90431 0x18e42a04a739102)) (q (w 0x8447b4639893e 0x2b2610f80329567 0x11824f8c9f11981 0x165c0194b37878e) (w 0x3216285899498ab 0x215a557caaf14ed 0x26fa64cc9c701c2 0x131436749bf8972))))))) (q (q (q (q (q (q (w 0x142c4ca85408d9f 0x135e26b85409983 0x142c22e856504fa 0x2f5e5eb8b64999f) (w 0x267a675c3e30675 0x136451543bb8776 0x228413e81f70a82 0x159425c847b000e)) (q (w 0x7de26285090c72 0x7dc5eb83e30345 0xcec1ba85090c72 0x131428c84b90a26) (w 0x68e23d836b0776 0xdd46588cdf0019 0x131425c851308f6 0x12745598cc109ca))) (q (q (w 0x14541b583bb0346 0x15243d341a388f6 0x11fc1c541f78f56 0x31f415f8bd68717) (w 0x170c41b8809083a 0xa7460b8c13063a 0x2b6c289851703ee 0xefc40c839b0e1a)) (q (w 0x9f416e88d90786 0x68c1c5856509ae 0xeee1c5856483ef 0x158426284db155d) (w 0xe2c26b827d0a76 0x21541dd80330112 0x1c120d1c1a303ee 0x1e242a5873b03da)))) (q (q (q (w 0x68c46f851311aa 0x7dc2898bd483ef 0x5bc66b41a38346 0xeee11980328717) (w 0xc7a1e1c1ed19cd 0x76c252447b8452 0x12965ff875288ff 0x136e21080d30811)) (q (w 0xb6a31cc22909a5 0x304a382ca0f017a 0x2aec1954a2b86e6 0x2abe0f6823905ae) (w 0xca559c51f175d 0x137456c4abb8786 0x12344d386e489bb 0x7b45cb82191452))) (q (q (w 0xbd455c8754934f 0x286433c4ab985da 0x28660bf81790eaa 0x8fa56cca15167d) (w 0x23760ea828911ba 0x1c1a56dcb871235 0x59435d8b3f971a 0x19e419482f10d32)) (q (w 0x1b94121832b0576 0x237646e8c3b15b6 0x1d5459f8b9d0d75 0x1e438348dd91ba) (w 0x2cfe5d4803295b7 0x1d525c3c0eb02b9 0x2e1c35d8173167e 0x1c1a59fc8dd0cae))))) (q (q (q (q (w 0x1a640b386bb14fa 0x2cfe46e8657167e 0x1aec5cecb7b02bd 0x195c59f867902da) (w 0x146411f4b3f91ba 0x1e4c60682d69753 0xc9c0eb8ba903aa 0x30c0814bd78652)) (q (w 0x1a640b686bb02ba 0x2f5c15b8a190cf2 0x2cfc46e8657064e 0x21b450a40c39752) (w 0x1a6437281790cf2 0x30c1788ab905de 0x195c5d481d5058e 0x5cc51b40c391ba))) (q (q (w 0x237432b80c30eaa 0x237648c87068187 0x253248cc2330e0d 0xbe45fe494d8576) (w 0x28de3c98b9a9433 0x2e2a04ac0950281 0x7e4175856f0b4e 0x2a42dd831d04d2)) (q (w 0x24cc3fc81050b1e 0xa74066802502ae 0x1b8c3c88125023a 0x4c416387230186) (w 0x7544a68755038e 0x1c1a2d3c0670d76 0x1fe6060819f00ea 0x169e56d80390b4e)))) (q (q (q (w 0x112255cc49909c9 0x7741b1811b018e 0x17c1e480a686c7 0x25406385ec8793) (w 0x33421686328893 0x139424983630a6a 0x10dc3ce88670892 0x28dc06187930792)) (q (w 0x19c0ea894d0072 0xd8e35d85a70826 0x146c51481ed1825 0x14d424a87950e0e) (w 0x1126630831c8793 0x219c1e486330b8a 0x67c21b80c10f3a 0x30c3c9804900be))) (q (q (w 0x104c0ea894d0eaa 0xd8c3cc85a715b6 0x29c3fc80948093 0x246456d80390092) (w 0xbc08781e08093 0x67c1af835b0376 0xd7e06380c10676 0x6413984eb0de1)) (q (w 0x201c1478291008e 0xc743ce893f02ae 0x47414e82bf019a 0x1dac019835f024a) (w 0xb1c39180c30f26 0x17f42da857f0b8a 0x25343aa839b1012 0x31c224427383aa)))))) (q (q (q (q (q (w 0xd7421b833b10ce 0x20242fe85c504e6 0x2741cd805700be 0x30c3c98919014a) (w 0x1d5401c8a370f1e 0x12435d81d5129a 0x11c059800084e7 0x54c14782910032)) (q (w 0x16ec2c7884f02ae 0x47414e80cd0892 0x30c3b586e3024a 0xe409882c70e46) (w 0x1aec0ea894d0eaa 0xba1afc2730826 0x17c0cf833b06b6 0x75c0e8809d00ae))) (q (q (w 0x3040638039021e 0x78402f88ae86c7 0x4140158919013a 0xe43c983630246) (w 0x31c13984130092 0xda21b1c35f0182 0x48c0cf833b005a 0x75c0ed805700be)) (q (w 0x3041b180a5013e 0x9cc209835f018e 0x237401c87930092 0x1e4c6698c12805b) (w 0x286450381d51432 0xb638381d5005a 0x1260f182ef05ad 0x1b92014c0290699)))) (q (q (q (w 0x1e7a139c2ed05de 0x6f410e434d8a8a 0x83e1078a0686bf 0x98a1b1cb851489) (w 0x110c1e64369817a 0xf3615b8ba68793 0x171418e82690ae1 0x88c31b85310c66)) (q (w 0x12b42434223844e 0x16ec2e087ed113e 0x1e7424a82230642 0x1b8c3c880b10a26) (w 0x1592224c79b0186 0x1e5a256c495122a 0x2b3a224c7950892 0x227c111848708ce))) (q (q (w 0x16ec2e084950fda 0x11240f68ce71172 0x1e5414682910162 0x1e4437180c3058e) (w 0xb7425688b88163 0x1e5c2a2879f063a 0x213c2dd86290786 0x2c63ca80c30162)) (q (w 0x1e3c111c3a308b5 0x11260618413088a 0x1e6c28d8ab30161 0x1d540ea87070e46) (w 0x119e46f84b28163 0x165c10d81cf1359 0x1172256c1d503da 0xe443c785718736))))) (q (q (q (q (w 0x1304256806714d2 0x7b41b7843708ce 0x139c38387931826 0x1c8c151867910ce) (w 0x2e3c0ea86410eaa 0x139c4c984e71826 0x169e63380b0895b 0x10dc224836b0ef9)) (q (w 0x139c51544498f26 0x183c2a487e28ff3 0x250426a81fb1382 0xe8c22d842906b2) (w 0x113422787f90efa 0x30c3b586e30f22 0x1544309829f054a 0x2c425685f30b4e))) (q (q (w 0xd663aa87230546 0xd641ed87f90ef9 0x12b42f980c30f1e 0x23fa1acc6990162) (w 0x2132214c229074e 0x1df422e85650a12 0x8a418f82dd0852 0x30c1ac8b9b0cae)) (q (w 0x112430985bb0f26 0x2c425685f30b4e 0x1d5439182a30cf2 0xc6c3c7435990ce) (w 0xc7c17581fd08be 0x4c401686570452 0x169c2a8844906b2 0x12b42dd85f30c26)))) (q (q (q (w 0xa8c150829f0cf2 0x30c371879110ce 0x1d540ea82c70e46 0xf0c609402d8162) (w 0x139c01680c30b76 0x75438387550162 0xa3412789f285d7 0x1c8c175884f1826)) (q (w 0x2c427381d50e0e 0x2afc456402d805a 0x2c6193832910ca 0x1e5c175c2f30699) (w 0xd3218dc02d03aa 0x1c1c3cb831b0162 0x27ca058c02d03aa 0x133467b84cb09ea))) (q (q (w 0x1c1c058804903da 0x233a18dc1d5005a 0xbcc13984cb16ba 0xc6c16b804903da) (w 0x133401680b103da 0x281a016c1d50e0e 0xb1c0f6821910da 0xb40d981d50e0e)) (q (w 0xc6e3fe81d48163 0xf3433c8bab13b9 0x334c1188325053a 0x6cc3c987230186) (w 0x78c16a824f005a 0x1aec0ea870705ae 0x2d2c5b3431b8636 0x78c2b2827b13b6)))))))))) (q (q (q (q (q (w 0x2c418d8c1284f7 0x754058879705d6 0x13e425a83148163 0xe6c230878e85d7) (w 0x159c25a84cf1282 0x8a432b8a230efa 0xb40d983210442 0x30c18e82dd0e0e)) (q (w 0x2c42a2879f0eaa 0x13e4298862f113e 0x30c18e82dd0aca 0x12542a2879f0eaa) (w 0x12ac609851b0f2a 0x25043c743158162 0x158447884b512ae 0xdac478431b899a))) (q (q (w 0x104c18d877d06b3 0x227c298853509f2 0xc542df85c10ff6 0x12542a2879f099a) (w 0x12ac609851b0f2a 0x257c1c188f0862b 0xc5445c431b8a06 0x12ac6098baf0a92)) (q (w 0x9244f943158162 0x7b428982d70e0a 0x1c1c18a879703aa 0x7b43828248879b) (w 0x1c1c18a879703aa 0x1e5c50381d48853 0x1aea224c707062a 0x10a44f944ad810a)))) (q (q (q (w 0xc543cb84298892 0x1e7a224c1d50e0e 0x14c425a85530ac2 0x1e542768495159e) (w 0x86411084490a36 0x1e7401681b303da 0x170444f85bf0ff6 0x1e5c1e688670786)) (q (w 0x1c1c0588755062a 0x10a2224c1d50186 0x12d456787950a36 0x170444f84490966) (w 0xf343ce88670786 0x1e5c0f682190442 0x6cc0588755062a 0x30c0ea8707005a))) (q (q (w 0xbdc1e58562805b 0xc560f688d48163 0x874248835b0051 0xa624c81bd1572) (w 0x1e640ea83151825 0x2e24264435b805a 0xd6c4c943cd89c2 0x264c25c80b086b7)) (q (w 0x11a446789a703da 0xb43cc81d506b6 0x11602280008163 0x1c1a0efc1df0b7d) (w 0xbf44c640b18162 0x20d441084ac86b7 0x116c2fe8a1f0afe 0x19e4061878f15e6))))) (q (q (q (w 0x112c551442980ce 0x2c04272839b0852 0xaec29e8793043a 0x91419281d103ba) (w 0x1c8c372870705e6 0xb43cc81d50162 0x112654087068853 0x2412225c1d505e6)) (q (w 0x2c422584290a0e 0xed41bc442983aa 0x130c19d84a109ca 0x7b40f585050f26) (w 0x159c2838b9705ae 0x2c42b285070dca 0x112e016879903aa 0x5540ab80dd16a1))) (q (q (w 0xde2248c06d02ab 0x2f8c24886bb112a 0x17b422c877d0cae 0x13943c7839b076a) (w 0xcec1a784a11546 0x1e4446c88c907c2 0x1e4c391876b0dc6 0xbdc5cb82fd0d32)) (w 0x170c41b85bb0b1e 0x2c42898867063a 0xb740ea802d0f32 0x124621487550186)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,100957333674372041076760648),(14,103375185313602399407554632),(16,8560262142083443318919),(20,596756922740528242234702028969),(22,117659958911062),(25,174),(30,954875282531164297),(32,55616786497414924738887814),(33,9150666050926625734753),(34,163425615864559321056148561926),(36,106115422871725),(44,869289846375612555),(62,13892837521),(65,932341341543014539),(74,941338643716513935),(80,62871780364736984255660168),(85,708186330525489717430808944659),(88,133055269748822),(90,65289816507438526236926088),(92,98416425255046),(97,14362001441),(100,116560313385109),(101,65289816381322892860866696),(103,16241279009),(108,711654509541597217),(115,6789226075724599992467),(119,968361341193633816),(122,824252750724522122),(126,968374536943952011),(134,7711585796857854591121),(151,138555110080632),(170,8296213649545309759541139105619982),(201,6899870507521614692486),(202,94018043199622),(203,98416089710726),(204,9298240006262598221958),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,9335174030109896605774),(213,9335169527061702738093),(216,194621209395299),(218,1008911880251736097),(219,1324114368224616454),(226,1035927981128999046),(234,117660227911766),(239,1445783581611687992),(243,9335079424828693086347),(244,8892389092256384262289),(247,1058442681200550027),(248,1094503914618151051),(249,837765199746654346),(250,1053937981860438154),(251,76473745654670719966511182),(262,918820645579653258),(263,1067482316853862573),(265,9150620989088540336225),(267,8782716688776668839248514517295126),(273,12987016787981637378080),(287,16644579511),(288,8892168412026620747834),(292,1089975025887764626),(296,139104933011644),(298,307044495029234019142147137554),(304,837769598330101906),(305,1089971177462849682),(311,4549863866991713334727723922855662039916445762),(313,7896075762192170156118),(314,102816753819818),(316,133055470870642),(317,344405969339219948460769910626377151144107),(330,846779546699489450),(343,9298167937122211668057),(344,1008893188419747873),(345,869296444452053046),(348,75264044855604722401665196),(353,1139516821214773400),(354,9150454358654328406168),(364,8929196971874681757775),(369,117570471175457090184601610),(372,11806479192865420607517),(373,7627097208897392872371151748735037),(392,9298023807094487400604),(394,9335137998015013806255),(396,9335137971074227364009),(397,1139547611231813866),(408,14499591248083033849922),(415,3579060206902842753046),(417,76473708765686172980248776),(418,1026938926769234119),(422,138552827273302),(428,1139544862251368655),(429,139102516633757),(431,1040428282691264654),(433,6494042136799083610250),(434,16711041110),(436,133053122248883),(453,2398346975798534291481),(457,1445699466153213966),(464,932341341542989959),(474,1085492868750647503),(475,1026937277300465809),(477,11879653521),(481,96722736381154319414001696),(482,1085492869623087313),(483,1026944424327389329),(484,123708548259985),(485,134702725243050),(486,76171219020335034714685610),(487,1085495067035435153),(490,1008921229322158224),(491,34155733468823776454246414),(492,1080987069898670224),(493,12987016787981905813536),(503,139104396075125),(504,931043344219167655751412285492),(506,16617236399593237087901235419493253126),(511,9335137998015148269772),(532,1139528366422409302),(534,1950076232918024206),(539,1121521666105114777),(540,227055057428502),(541,1121521666642092236),(543,1121521666105139353),(544,1292586425275514912),(547,34155991763778151360233489),(548,963873686901071958),(549,76472454143865640237498454),(553,307039356319737415769300418588),(563,136905037275306),(564,16242262243),(566,1859799),(567,130307833077937),(568,1089973926376063122),(570,307042076882487431396084695084),(571,206716307021912),(573,11806425149670160597009),(575,1117024664621465777),(584,626471412249456655423178612822),(594,9150512907648506642489),(595,1080992019110232232),(596,29319845686869884500394006),(603,1139543760994525341),(607,111230510470421426278826073),(611,1080994218401956012),(613,9298240006267967209642),(616,9335169527060830625945),(619,76473745668184817383645368),(621,1540297598852915225),(622,72846377854976078946623658),(628,123709555335369),(637,139101174456490),(640,13724936101522781667380),(646,139104529899677),(647,9335169527061300125869),(648,1117027414004367540),(661,124526480408516941180502096),(663,37783396393906147640672288),(670,139104932995265),(679,1751968432419323962),(682,139099832033425),(685,133054866538592),(686,1089933789302071357),(692,14351864145614343323654),(693,1860017436120989718),(694,14499438098204019736582),(695,14315123789751604543522),(696,15101263953),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,3449143),(701,34155991687204313848217632),(702,1932097572630560800),(703,3547423),(704,1085495067505336495),(705,3547409),(706,3350805),(707,3514649),(708,3547417),(709,128657893859424),(710,3416349),(711,3383583),(714,3514655),(715,1058448728514674830),(716,14647165183078376472610),(717,93469830946951),(718,1783493629810917434),(719,1837536825339363386),(720,11745353867),(724,1135013221050491004),(725,1819518576525467666),(726,7084234306634415071249),(727,1589801458478759958),(728,1400655222267117600),(730,3547447),(731,9335142490068829560989),(732,80273610948675),(738,3547457),(739,3187015),(740,1139543210836074669),(741,3219829),(742,8412584596254762442891),(743,14942313105852063088706),(744,15052993570294320398402),(745,3252579),(747,202865264680974),(749,2951834853758357159950),(750,3514703),(753,2810177),(754,3449175),(756,3514711),(758,1085492868750647441),(759,184174036697110),(760,711649014735487006),(764,34156139369260889183739936),(765,1035908187906162790),(767,1089951383434608754),(769,102816619511955),(770,3023207),(771,3449191),(772,3481959),(776,1080944184179867760),(778,151046518514938761147261861910),(779,86749762154834328348262425),(780,62568811071597777008279690),(784,702641815480746012),(786,106115489980561),(787,1116972981198831736),(789,36574286124867380446691360),(790,8855301946026721869968),(794,1053922586415644778),(795,4316799350066922192914),(796,13577312604387119996945),(797,122408203798455938494070850),(798,74051171072425263310233670),(799,1026919683100868776),(800,3383631),(802,711654512695713825),(804,11806208973589243494429),(805,36574286156377732552261664),(821,684627416971264024),(838,626472622171585122908642083016),(839,1090000315057922162),(843,8265069192108703334433),(854,8633918497494601654415),(855,1085466478122352670),(871,139104395567261),(872,80273879416966),(874,819735405792378934),(876,837749804301860922),(878,864771402066083904),(879,1053945129088696458),(880,927840490828922958),(882,963869287847886934),(883,8265010638717283434592),(885,1950094376806252576),(887,34156139261156903793066016),(888,282270278373146871828672757766),(890,544999332425162777),(891,1843405),(893,1135006073687965820),(895,936862535436583047),(896,1085473075191349264),(901,139103992914077),(902,16980541613),(903,10551785325185745502233),(904,6973693518111768363158),(907,8670811988390866665606),(926,8265105217604838694970),(960,792729753094529159),(977,1008905284121591904),(985,1035926881885814886),(1000,16242262202),(1009,13429788191944845393964),(1010,1504264404458922054),(1011,1058448729051619475),(1012,102816284008587),(1013,125358889926865),(1014,3383655),(1015,2629919),(1016,1445673074652561430),(1017,9150621011627119288416),(1018,9150593972441799458873),(1019,1950155949793017888),(1021,3449209),(1023,15704998003),(1024,1139543212648169648),(1025,1026940026482163865),(1026,299615645461932312132019552281),(1027,36574286124865180886564896),(1028,12986944725439260139551),(1029,13872496542763753201752),(1030,711654513233231905),(1031,4464580488031405129753),(1032,29319661219450040407744537),(1033,8855148803293056737310),(1034,1693488158186602552),(1035,76473450290565817780527273),(1036,1008911880251637793),(1037,1094477525801844870),(1038,11437526296992653131814),(1039,96768768688267),(1040,10551974489564368805902),(1041,869296994879168658),(1042,1139543212648366288),(1043,139101174210700),(1044,1868001),(1045,19647258394216945615552526),(1046,851266649557827642),(1047,139104060186781),(1048,14429708441),(1049,13892968607),(1051,3514721),(1052,2892097),(1053,3481935),(1054,106114617548957),(1055,86321596080267),(1056,1134987379708313724),(1057,1008886590141939808),(1058,1026944424662917273),(1059,125359426756761),(1060,16980123821),(1061,16175079569),(1063,3383607),(1064,36574286084320138514333728),(1065,2629943),(1066,2072805),(1067,157785757630486),(1068,26599578080260235488083990),(1069,3383639),(1070,3088727),(1071,1292563883072307222),(1072,188571613519942),(1073,8264843959342521901081),(1074,139101174358189),(1075,9150548936445525671993),(1076,9150593984536427307062),(1077,1544788004408262688),(1078,7896075762191498395706),(1079,7121294495598213537916),(1080,2941271),(1081,14315123807345938333762),(1082,932341891634380959),(1083,15302664337),(1084,16980418748),(1085,10671562899),(1086,1058448728581857446),(1087,96217938968715),(1088,113811198828694),(1089,963853886832238615),(1090,8597218666330316988586),(1091,3579064711052628590606),(1092,9335174030111171805385),(1093,1292595221972508686),(1094,139104395731117),(1095,26599578080260235488075790),(1096,8929061886975671803965),(1097,8929278091650200617164),(1099,9150670557827942449320),(1100,8486340030308973068315),(1101,128657893621819),(1102,9150675054829426393177),(1103,3481969),(1104,139104932552885),(1105,71633024136651145304473632),(1106,76171219020309195453202601),(1107,125358755643592),(1108,65289669010057027776749704),(1109,7651246166),(1112,963870386419859479),(1113,13872496542212319518776),(1114,13872496542762679066649),(1115,136355750281302),(1116,8053997654),(1117,7651115062),(1118,10671513742),(1119,6862977020473640075402),(1120,11806758478165328724000),(1121,15200959387727886221344),(1122,8486322025257252348046),(1123,1116998270905163831),(1124,139104597450957),(1125,9335137998015349399721),(1126,13872496542762075086873),(1127,16242229475),(1128,129207784259693),(1129,72846488503903778604712080),(1130,1139543212648317098),(1131,1058448728581857422),(1132,139104597450987),(1133,7084261359569871495198),(1135,2040035),(1136,1859767),(1137,1302675),(1138,133055269781590),(1139,19647258430258388293386262),(1140,16980082805),(1141,16980476085),(1142,103915594293390),(1143,96218677321870),(1144,1139544862251368652),(1145,134706416500882),(1146,133054732910670),(1147,1085481323139809415),(1148,8560329705973257461929),(1149,1058448728514699406),(1150,788222854663643278),(1152,16979435581),(1153,132506252411087),(1154,139104597057723),(1155,139104932765884),(1156,626471110977435130874136502479),(1157,1103507267595632840),(1158,1026944424662982860),(1159,7084401006900703273116),(1160,864778549227216960),(1161,13872496542762007986201),(1163,1058442130840871051),(1165,12953493680),(1166,10671497355),(1167,124528694017792039813840928),(1168,133603213631658),(1169,1843401),(1170,12987016787981636993041),(1171,3579064711052628901920),(1172,12986944727638752886809),(1173,106114483200145),(1174,3247018787734728949782),(1175,10551929440923711389721),(1176,15101173905),(1177,16926990841650492131688462),(1178,136355885252787),(1179,1085497268139204777),(1180,29319698144468883111936022),(1181,1026944424662892697),(1182,16926990841650492131721238),(1183,29319698112917294823981078),(1184,13577312604388730871887),(1185,26599578080272879938953242),(1186,12987052816778052313120),(1187,133603548512320),(1188,139101174431901),(1189,139104396075221),(1191,132505111371945),(1192,4169450606599229530182),(1193,1843281),(1194,10551929453568162258970),(1195,130307229155533),(1196,2515308503280075497729613917339700),(1197,133605965267144),(1198,13208413754460270772294),(1200,7674534665130284777607),(1201,4103505916690493054526937070523963172245274690),(1202,436899746691670033),(1203,3579060207452397232153),(1204,11437373169657520209951),(1205,36573843362462369485094944),(1206,139104530301141),(1207,106115422896285),(1208,12013789331),(1209,12322934004627232448591),(1210,1292595222710714416),(1211,10551893412126692425745),(1212,9298217483319410794666),(1213,596758433233301074223644999712),(1214,128657894359136),(1215,1540287703315832911),(1216,299615645461932311582263738393),(1217,1139543212648046779),(1218,3247018787734728949785),(1219,837768498281513075),(1220,47153494062834282639663137),(1221,4169450606598088679494),(1222,16980287676),(1223,16616688722534411402086030355577626634),(1224,1540284404713578521),(1226,139104596992181),(1227,103674723629439686550159392),(1228,118208171483271),(1229,76473745650166571388731592),(1230,1843413),(1231,9335174027361922941128),(1232,1657421977235554384),(1233,34156139337730741036646417),(1234,139101174456504),(1236,139104396075189),(1237,1139547061408858324),(1239,13892837519),(1240,130305953718410),(1241,128657222770774),(1242,11806461196059701379097),(1243,4464548965583463874585),(1244,14352192925980401221638),(1245,132506990485680),(1246,129758144512187),(1247,9335174030111171969224),(1248,123616834470152191827386402),(1249,8296297843674519892463142905856032),(1250,1139516821147631786),(1251,10551929453568162258958),(1252,125359426797775),(1253,16175136973),(1254,133603213525139),(1255,133605965291720),(1256,62476231120297846563851675032787419202),(1257,34156139369260888915304480),(1258,12987052816778589241376),(1259,1139547061408899277),(1260,128657223270486),(1261,626472622208523650349258932396),(1263,1026944424058912921),(1264,702645114417717281),(1265,134703127953589),(1266,1139540461050364085),(1267,108211921663782136115421254),(1268,792729752356110471),(1269,11208417418),(1270,819742553087795254),(1271,846779546565206150),(1272,1116998272919207993),(1273,129205167079599),(1274,869290946491195534),(1275,102266796220470),(1276,103916399665322),(1277,12550840490),(1278,819754099772031030),(1279,133055940870240),(1280,1049435481946013865),(1281,1040428282691068039),(1282,1085463728873414798),(1283,129205234262191),(1284,71032878224384719387189382),(1285,16980025523),(1286,1085463728604979342),(1287,14362820694),(1288,1094478076094881962),(1289,15101190289),(1290,106114684625049),(1291,106114214731921),(1292,7896057746692873887830),(1293,106115020071065),(1294,869294795520090166),(1296,8412526041763293757582),(1298,7121294492848293650486),(1299,136904500322508),(1300,1040428282691272873),(1302,1008923974476701785),(1303,1139547061408465076),(1304,16645005492),(1305,711654512695975969),(1306,1103514961828012178),(1308,9150670557278186627245),(1309,9298023808193931911324),(1310,1085468127255666827),(1311,67707778714526292569571424),(1312,14429708435),(1313,1089973926376104075),(1315,8892267485168961437832),(1316,1139514620849135674),(1317,8486322025807343861928),(1318,963870386017198219),(1319,10671538191),(1320,87421443252359),(1321,129207784546474),(1322,13577312602188029493265),(1323,15772115115),(1324,4169401058206027087886),(1325,1540279456911253535),(1326,716156463526002742),(1327,7600896314770914394139),(1328,8855274911783164182555),(1329,138553499009120),(1330,12987070831177165439005),(1331,596758434229920705695758803117),(1332,1504264404458921998),(1333,100954161410918088182521870),(1334,8929021365024385925136),(1335,1089970077414260850),(1336,8412584591307564245127),(1337,13892837526),(1338,68915892971992665942253714),(1339,8412526042313250930856),(1340,837768498281513018),(1341,96217938968711),(1342,96217938993287),(1343,842269349062525062),(1344,103366643802285),(1345,810742502202261534),(1346,864790096045736000),(1347,58035339234529919429312576),(1348,58034896418080613427060769),(1349,851276548451590279),(1350,87421443268750),(1351,864791740279365696),(1352,8486466157489234174016),(1353,1080977169931051089),(1354,101716571013289),(1355,139100771688618),(1356,9335169526511208620205),(1357,1139539913509134509),(1358,1139539913509036205),(1359,102816082665614),(1360,824254950485901447),(1362,5030631862445970944682165109637176),(1363,1139543212648366256),(1364,69520060742900351029821599),(1365,1013422628717961364),(1366,788217355763310608),(1367,8892389114797715054767),(1368,118209245339783),(1370,133053390503966),(1371,7600878270131204579382),(1372,1085494517749383337),(1373,11806974655895244832800),(1374,7822360852285583761560),(1376,36574175493945280184918033),(1377,792729753027223687),(1378,6494042137350382952583),(1379,788223404620783751),(1380,11409866894),(1381,8892141388779454971934),(1382,138555110015096),(1383,13577348635934797389872),(1384,8892141388778314014750),(1385,7969898747490334834833),(1386,396364601333768262),(1387,139100771664029),(1388,68915893012529460567990425),(1390,133056611729438),(1391,126456320385126),(1392,1085492869623120084),(1393,1139544862318485692),(1394,11806461178467179749408),(1395,139104596959389),(1396,138550948642846),(1397,9150422813659485626426),(1398,9150404799260976144438),(1399,9150404801458388541468),(1400,9298280541963685331113),(1401,1117015867252736089),(1402,1080994218401956011),(1403,12987016787981636984849),(1404,1080981022584717456),(1405,96218677297291),(1406,8634085150470546735193),(1407,8929233021562488823895),(1408,96768768655499),(1409,133056343523430),(1410,7121294485151041167390),(1411,9187347845151808798750),(1412,127004197142558),(1413,128104850071694),(1414,91819892392071),(1415,8855364996965891448886),(1416,7121262966551994310710),(1417,1026944424528707788),(1418,133602877423670),(1419,138554170064950),(1420,15906324651),(1421,131953878524016),(1422,96768768458791),(1423,1080987619922919568),(1424,9298194954321929101383),(1425,6604722595743782789258),(1426,76471679385112646035685406),(1427,1504255607157432334),(1428,12282224793),(1429,76473450479738993033724076),(1430,6752296548333794738314),(1431,8265069165717538734161),(1432,96217938968721),(1433,9150675058121249792105),(1434,9150639029324163661929),(1435,125359426797713),(1436,1116991675178483832),(1437,1058442681200779430),(1438,130302598029450),(1440,139104395681965),(1441,8929278091649797472394),(1442,1062978719843836079),(1443,124806650757288),(1444,103366643867782),(1446,616567892894588976283856076968),(1447,13872496542763753201720),(1448,123615100178952994481725446),(1449,788223404419457159),(1450,9335169527061367193780),(1451,131957100306544),(1452,133057014612080),(1453,1085495068646301872),(1454,8671010152272834715817),(1455,8486430102296889712670),(1456,139100771754162),(1457,54408192786748712834834463),(1458,1053941280395296874),(1459,1026919682631098536),(1460,11812552846),(1461,702645114417979425),(1462,623994626214584604382704558251),(1463,7896044219949998620695),(1464,963870386016215063),(1465,1008893188151312417),(1466,4543737650481146651058823999266847),(1467,1094476967924981783),(1468,11437373169657520111647),(1469,10671480967),(1470,11806208974138932191257),(1471,1085463728873529489),(1472,139101174341777),(1473,12322888959833724805134),(1474,792729753027199111),(1475,10671562887),(1478,11745353873),(1480,188022327369750),(1481,932341891634380939),(1482,11812520078),(1483,8892294512816187367510),(1484,125359426732185),(1485,125359426314385),(1486,1302663),(1487,13577312602188029632529),(1488,1121528812326486185),(1489,11812552870),(1490,93698650895147081505628182),(1492,1581239),(1494,11806208971389213605905),(1496,26296202859679909463449626),(1497,16242262141),(1498,11812397191),(1499,9335137998015349260457),(1500,15772123323),(1501,1602473784304346536324238242103311),(1502,8670811983992216232071),(1503,1058448727910523015),(1504,96218610016391),(1505,15772115122),(1506,932341341543014535),(1507,1135040156803317885),(1508,4888595568657767060404891605606545),(1509,16913416426),(1510,26296534923593984359268377),(1511,824254950418817166),(1512,75263602025642968384438417),(1513,289712426013869455805281026054),(1514,133056612122702),(1516,9150404794861318774800),(1517,72846193301955953479245993),(1518,15906488491),(1519,626472622208528154501192302766),(1520,16242262245),(1521,123314123386407213708361757),(1522,10588994084000590200861),(1523,8928926761944420720733),(1524,138554572750960),(1525,112710479151249),(1526,9150666047630171045977),(1527,96218677297201),(1528,139100368904345),(1529,8486367051903113371681),(1530,1860043276859138127),(1531,138554573144176),(1532,113643491624268673533354039),(1533,13208332681419566997542),(1535,9150512902143969075257),(1536,7969952807728763314312),(1537,810742502202245148),(1538,1139539361538744488),(1539,1080962878159519856),(1540,76473708734155477292343496),(1541,105565599457344),(1542,1026919682966642856),(1543,6862891410292029530143),(1544,1053944579467083944),(1545,133056612188246),(1546,1139543762806513837),(1547,133056612008000),(1548,931005871798895159290219675704),(1549,1139535513248047272),(1550,842266598605668486),(1551,136355146842232),(1552,128655343992862),(1553,16913416331),(1554,139104597057717),(1555,15704998013),(1556,16913350842),(1557,128655344189494),(1558,106115422920857),(1559,138554169868318),(1560,139101174407321),(1561,1135009372759752872),(1562,16913416378),(1563,136351925076083),(1564,129203958857862),(1566,864774697848676383),(1567,711652310518341665),(1568,711654513232846881),(1569,8855473044873370263623),(1570,9150422813660022513722),(1571,810742502202146832),(1572,8486367031562886520896),(1573,9298122867041077305433),(1574,136902151053457),(1575,16174817457),(1576,136355683713144),(1577,869295894763380881),(1578,129205166981262),(1579,128658297012326),(1580,8929151952371149709393),(1581,138555109081147),(1582,138555109621880),(1583,138554707411056),(1585,1089973376486047912),(1586,8486430081957669707854),(1588,7121285482350571135129),(1589,1067478468093370536),(1590,9298194954326089850951),(1591,102264246001680),(1592,133053390389264),(1593,102264782872600),(1594,133053390454808),(1595,128655343943704),(1596,15680196381248863199246),(1597,9150548933144977547322),(1598,133056611680280),(1599,9297870667660967288857),(1600,9150454359204419666040),(1601,8929093430319905046642),(1602,139104932536501),(1603,132506453811353),(1604,100949475365900790123339790),(1605,188030850195478),(1606,8634040080387332194393),(1607,12953460905),(1608,9150593984536695742522),(1609,842273747645841542),(1610,9150639020532969963609),(1611,106114617516185),(1612,3210048751038095417358),(1613,1085468127255675049),(1614,106114684625063),(1615,864778000075071521),(1616,968376736168665247),(1617,58034269170230913495998497),(1618,76473450479738993235148974),(1619,139104865886443),(1620,131957099749488),(1621,76471642482620598366568512),(1622,1058448729051619462),(1623,133056612319334),(1625,31133418919791602235465760),(1626,32154296149512646441001482581962825534671677554717),(1627,34155954870290006558760992),(1628,1053944577185104006),(1629,138552290164795),(1630,113262180851790),(1631,1008889889078911009),(1633,911196412064095052748571549750),(1634,5132066196407620016684225017798860),(1635,9297807599670978142223),(1636,8634085138372831223839),(1637,8634085111984552419361),(1638,8634085138376321482785),(1639,9335174030110500782261),(1640,864778000343957537),(1642,8634085138375918829601),(1644,7600923336367873310753),(1645,1139543212648112304),(1646,16174686353),(1647,16174686377),(1648,67706967188404633487999009),(1649,1085463728806281351),(1650,106115422740637),(1652,12953550993),(1653,125358017413267),(1654,279798327561762279809043578897),(1655,56524034381555443589898378),(1656,9150593953745940783137),(1657,8264961087019841667105),(1658,139104396075196),(1659,1139539911294541999),(1661,10551893412126692392977),(1662,10671538321),(1663,279794096136818100928419864590),(1664,279798327561780294207553060881),(1667,16241868939),(1668,8928940288138949042290),(1672,133051578458226),(1673,73147133363158017295720562),(1674,8929093428119875035250),(1675,8929093423172072710258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456489,get4 s2456489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c27081df0639 0x13e4281855f0f3a 0xbdc3728b970922 0x30c0ea844b05ba) (w 0x1d54058802d0f32 0x11220efc7070852 0x77e0ea81df05f6 0x126444281ed1365)) (q (w 0x1e7c163886d04e6 0xcc016879903be 0x77c1a6427383aa 0x292c51d89f28853) (w 0x1e5c0f6827303be 0x75450c80330852 0x2802139c0b10a36 0x1e5c0f68273046a))) (q (q (w 0x1e640ea80330852 0x281c3834273805a 0x77c3cf85450f2e 0x1e5a139c27303aa) (w 0x9640ef834d13e6 0x1e6405881d5172e 0xf321a6c707005a 0x14440d43cd96da)) (q (w 0x86410d802713e6 0x77c13983cd03da 0xd3401687990162 0x1c72016c1d50e0e) (w 0x146c34640b19986 0x105420c85d083ab 0xf9c1f2826283bf 0xd362a5873084e7)))) (q (q (q (w 0xca419381d71819 0xb542788904879b 0x146c46243e585e6 0x2c5220ac1eb1486) (w 0x112639884298682 0x1b52225c7291051 0x57c042808111c6 0x12662a5871a8923)) (q (w 0x2cc2250c4b91355 0x3340ae44ad819a 0x132630089e68987 0x27ba278c4311811) (w 0xbec6034503837e 0x140e0dc850305ee 0x140e281851f18bd 0x2bea14cc29905b5))) (q (q (w 0x301a282c1eb0a06 0x9f410c8a95040e 0xa5614a829a8aa7 0x158e3eb887d1951) (w 0x281c2d3cca90fad 0x16ec3208a6a8c03 0x2143638173063e 0xb441d0821f00ce)) (q (w 0x8cc32f860105ba 0x169a1d0c5630442 0x78c10c820b0966 0x14943cc83a1180e) (w 0x140c28f8523119e 0x141412d861104ae 0xa521d0cba90ec2 0x140c1d0829b0aa6))))) (q (q (q (q (w 0xe860f68b56852b 0x1fc418e4295852a 0x1b1c0b9882a8a07 0x29d4040865f0ec2) (w 0x33bc03380750442 0x95c14b821f0432 0x3343dc82dd05b6 0xe8416b82950c06)) (q (w 0x1d34152873680eb 0x6840cf824a852b 0x1d940b486a68497 0x1b2406789c6852f) (w 0x30f43ab43a18e62 0x12de28684b68a0b 0x65e1bc8bc5032d 0x65e0cb805111dd))) (q (q (w 0x14360d284c5112d 0x7da2a9c2351451 0xdcc3e841f787fe 0x169e290879a8ac7) (w 0xa84037898f02a5 0xe4416682e105be 0x15fc320831f0642 0x134c30e86130b8a)) (q (w 0x175e2eb84d285c3 0x1f421a2c3450731 0x1ef419d836f0b6e 0x1e241ad85628b6f) (w 0x16dc1f68453067e 0x4c43dd87770aa2 0xfb61be879b019e 0x1f5c38a81ed1409)))) (q (q (q (w 0xdcc3c48c590746 0x19c1f68bcb186a 0x15fc2f981571252 0x34c20485eb10b6) (w 0xfb63cd841d019e 0xbd40128a4714dd 0x1a140188143023a 0x1f5c36481e907da)) (q (w 0xe6c62c83a31a22 0xff41b9878904f2 0xdbc19d83e3178e 0x1f7c3de8c351796) (w 0x27ac5de871483d3 0x2f2c1068031023a 0x21ac20443ed986a 0x1a1457f80d30c03))) (q (q (w 0xfb622a83ed0c07 0xfb43648d110419 0x308c3cd80cf03d2 0xf8c5e383fd04f2) (w 0x1ef45e5836f0676 0x20a43d541e98fbe 0x16dc0f4c7bd03d2 0x8a403685d687db)) (q (w 0x318c38a8ac70cc2 0x12c418383090ec6 0x15941ad870b096a 0x1e2446c87d70ac2) (w 0x1f5c3c483a306e6 0x16de1fd88d906e6 0x17fc2db835b0fa1 0x9e422f87ab07c6)))))) (q (q (q (q (q (w 0xbf41fe814686b7 0xd6c1bb804d0fa2 0x50a026c1e907da 0x6ec10f414785fa) (w 0x15842588715010a 0x50c184830b18c6 0xff42ff81470fa2 0x134364833919d6)) (q (w 0x1363de83ed07f6 0x1340298ad71a0d 0x8841708a6c809b 0x1b2403687150436) (w 0x19041c8806702c6 0xb6459984cf0c26 0x128425a84b10fae 0x104428b88bb1356))) (q (q (w 0x1eec3bb86f30a42 0x1e2413c874b019e 0xf7420187d106e6 0xcd447183ea80a7) (w 0x2b4c3014147809a 0x834067845f0f56 0x2ec3cd836f04f2 0x13419a83eb016e)) (q (w 0x1f4402981470d92 0x1f5c44484a0828f 0xcd40a3839b05b2 0xdcc3c48279009a) (w 0xf4a026c0530fa2 0x76c412405388be 0x166c36c41479002 0xff41f184b1041a)))) (q (q (q (w 0x1342a587d11492 0x7a41fd856083d3 0x1d0c3e8836f0676 0xcec4c6804d0a96) (w 0x152c3a187d106de 0x47463a41e9809a 0xb861c5871a84f3 0x14185c51707d5)) (q (w 0xe2c13c435b866a 0x2f3c052871b06ba 0x1d241d185db00ce 0x83401e823319b6) (w 0xd6c0cf80bb016e 0xcd419989ab0066 0xdcc39d8a4905ba 0x248c4ff81770fa2))) (q (q (w 0x152c2a8882d03d2 0x2f3c170403d809a 0xb8628c871a84f3 0xfac05d80b70241) (w 0xfc21b82bf0a2e 0x55a1adc3350666 0x239c2c782531776 0x2df406882a30b76)) (q (w 0xb841c8c16f0a96 0x1d0c4d5835b18ea 0xcd42a586d70e72 0x26d441c880887a7) (w 0xfb66288c75188a 0x7a409883d30079 0x29242a8882d05ba 0x152c3e883730e76))))) (q (q (q (q (w 0xcd4185403d809a 0x2ad419a89ab11c6 0xf62b381e9007a 0xa1c01e855f0285) (w 0xa1e0f483350a22 0x50a185c92313fd 0x157c0f483350192 0xd6c143850b007a)) (q (w 0x1d0c143850b18c6 0x152c3e881e90e16 0xa1e2b280c9809a 0x125419e88f90e89) (w 0xe8c4e989270926 0x11fc1ec8020867b 0x148410c802f158e 0x1b640dd80f30696))) (q (q (w 0xcf4209889d07ce 0x12bc628873b0066 0x5dc1ad83730962 0x292401f892313fe) (w 0x1d0c2a88287105a 0x12e43a484b503d2 0x1342a587d1007a 0x22cc1be84528043)) (q (w 0x1d0462289b707da 0x16fc3fd854b0e72 0x5bc62882ad063a 0x4c428b830b18ea) (w 0xe4438d402f869e 0xcc2c78bcf125e 0x20ac18f80670b76 0x1cec0b786d70e72)))) (q (q (q (w 0x2eec13c433d8a96 0x9e636b873900ce 0x16ec6288b7d05c1 0x9e40ab858f0c2e) (w 0xcc562819f0152 0x3404638833d0442 0x2dbc1b984b10e76 0x29240b7802f11ca)) (q (w 0x154409882dd105a 0xf425c874903d2 0x52c026854b0fa2 0x3242b2802118ea) (w 0x31c411485d68043 0xcc477807b00ce 0x292449189ff0746 0x12c439d8287105a))) (q (q (w 0x1d240108ab506e6 0x7a401e84b50972 0x15443e8804d0a96 0xbe59984d48043) (w 0xd0a01ec4950af5 0x1bd2026c43d0886 0xa8c14840a989d6 0x5cc68040c981a2)) (q (w 0x9e6117863e83d3 0xa1e12b8c9b0432 0x19ec35e816f0a09 0x150c34242e1993e) (w 0x24c4513433d8d12 0xf4e03a87128723 0xfb65498b2f0f51 0xff63a285470f99))))))) (q (q (q (q (q (q (w 0xcaa208c1e50065 0x3542054443846e 0x1182250c41d08ff 0x32ec39d43bf877e) (w 0x14165408032895f 0x1a022cdc1eb0065 0x5a40bd86c51652 0x10ec27488928b6f)) (q (w 0xfec47844e98676 0xb52301cbcb06d6 0xfec2888935050a 0x272c44942858fa2) (w 0x14dc28481a3071a 0xa1428b853d0a72 0x2c044d842859796 0xfe426b81d1152a))) (q (q (w 0x23242b085171126 0xfee24f823509ca 0xe341da83f90345 0x8d424f84e507f6) (w 0x14f4450870d14de 0xa143e88bcb17c2 0x6f41cb821c87f3 0xa611a8ab90052)) (q (w 0x141cbc0871685 0x28f40dc8213043a 0x8d423480290a4e 0xde40438ce289af) (w 0x149a29bca430bfe 0x11a429b83e70052 0xde41df87aa8a6f 0x14dc2928a3d09ae)))) (q (q (q (w 0x29bc1fc89d70fba 0x2f2c142856505f6 0xa142b243bf8fa2 0x1f445e583bf05ee) (w 0xefe5058262850b 0x2f845ea843f0345 0x2b821fccbcb0a7a 0x275c453443f921a)) (q (w 0xa16142803289af 0x28d457a855f05a5 0xcd419988f11356 0x2bd454b84c68a6f) (w 0x141b285368c1f 0xa245e587d1050a 0x14dc20183ea8a6f 0xba29bc335000a))) (q (q (w 0xe6429182210736 0xbe0df8087043a 0x3c414d893511e1 0xccc14e82ad0d0a) (w 0x18721ccc7dd066a 0xbc1cc821d0fee 0xd2401981bf010e 0x146411f8c171126)) (q (w 0x33c14287d71796 0x14dc39883350666 0xbe29b87310a4a 0x2f2c00288f30ac1) (w 0x1f445e582850c1e 0x8fc19c83ea847f 0x145c288423f800a 0x1419c8a3516c2))))) (q (q (q (q (w 0x8fc5e583830ac2 0xbc11f88a70fa2 0x180c19d423f97c2 0xbc1b58be1050a) (w 0x2d0c292823e805f 0xbe01780050006 0x65a11fc2fb14dd 0x7ac0f382db06e2)) (q (w 0x2f845e580091486 0x19820cbc7d10066 0x177c5e885c508f6 0xd0456a838f15fe) (w 0x14e465782d908ba 0x2f541bc83810a2a 0x2ec06782850fae 0xb741f38c13016e))) (q (q (w 0x144416a82fb14de 0x17fc05e8b6107c6 0x1f440178bcb032e 0x26442f18b7c83cf) (w 0x2b741ad87ab18fa 0xdac440833b09d2 0x144428c873103ce 0x304c05d83e317c2)) (q (w 0x2d8453782dd07ce 0x17fc05e82d505f6 0x2f2c0178033032e 0xe0c2b0402f8fa2) (w 0xa145e5802f11e2 0x65e1a08cae805f 0xb52017c02f182d 0xbc17984fb04f6)))) (q (q (q (w 0x1f445f08bcb0066 0x106c22b402f850a 0x9ee11d84e483cf 0x2bc06f81370089) (w 0x25dc0368cfb011e 0x2be28a8cae808b 0x271c2c9883b1706 0xbcc2db8c1681bf)) (q (w 0x15245e582fd0d42 0x39a142c7d1005e 0x18645a140e784b6 0x67c078829b05a2) (w 0x39e0dc82b501ce 0x6e407381eb15f5 0x152417d8b650066 0x1f445e582f7005e))) (q (q (w 0x65c5ea40e78a4a 0x33456e88810a46 0x216c203840909b6 0x3234156831d0b76) (w 0x149460980e718fa 0xbcc60b82dd050a 0x14643e987d11796 0x39e019802f0a92)) (q (w 0x1e140d1836b1989 0xd0405740f188ba 0x1f4c2098afd01e2 0x3540548409081a) (w 0x41c5f08c13179a 0xa8c18e85bb10b6 0x1a840bd80e70e5a 0xb74017854905fa)))))) (q (q (q (q (q (w 0x1f445e582f3182e 0x1f3a078c517015f 0x104c24a87a715c2 0x214429888b5036e) (w 0xf742b684eb0b46 0x4a409388e70032 0x3241c580d102ae 0xf9c1318ca115ba)) (q (w 0x2f8405780f10fa6 0x2d940e387730dda 0x213c2c782f705f6 0xc742df87fb0b76) (w 0x5ec073872d0546 0xbc2a482fd0d42 0x2f2c1798c1705ba 0x239a057c0330fa2))) (q (q (w 0xb7442884eb0986 0x1524073872d054a 0x2f2c1798c17005e 0x13443d340c98fa2) (w 0xf7421f40f18306 0x10d42b08957098e 0x15409d419785f6 0x15dc5a88575017e)) (q (w 0x115c1aa8be30b0a 0xb40cb87a71012 0x37406b80e10a6a 0x239c2c687fb106e) (w 0x16f42df85c315ba 0x13e427584ff09fa 0x3c4428831d0192 0x1ed45f087d3054a)))) (q (q (q (w 0x305c16e87730dda 0x71c17e86a105e6 0x2f2c17b82fb16ca 0x1a04073872d0fa2) (w 0x1560178549015e 0x28205fc97f17a9 0x131c032899f077a 0x290c01c80bf06d6)) (q (w 0xc7c11082290cba 0x17f42f985c510b6 0xbcc60b82fd05ba 0x39c17b82fb16ca) (w 0x1a0402a85171826 0x2f2c5f087d1015e 0x2fe01785490f9e 0xe41ba80650141))) (q (q (w 0x19743c2836b0466 0x116c49282230736 0xbec5b287cf017e 0xbf4350818305ee) (w 0x2bc34082f3182e 0x2f2c3e8802f0a92 0x19602a8515195e 0x13841c6855f07f5)) (q (w 0x19424f823507f2 0x1f4417b82fb16ca 0xbc2a480af0d02 0x1960198bcb00aa) (w 0x1943d3844508bd 0x1524057868100aa 0xd0464c4055805e 0xcd426b8af880cb))))) (q (q (q (q (w 0xb40cb85170a22 0xbdc5f0838d00ca 0x1a04073872d0fa2 0x11740178549015e) (w 0x2865e580550826 0x8a43e982a50079 0xee43e784c7133e 0x2843c289030766)) (q (w 0xbec5f0845d0736 0x1f445e582f3182e 0x15420980e70e5a 0xf601785490cba) (w 0x2f8c2e883ab08b1 0x170c2c7883702aa 0x1094211831d0b76 0xe9406f40a1854a))) (q (q (w 0x20ac11487cf07f2 0x1f4c28b8c1301c2 0x197401e87a70142 0xb743b986ed0f6a) (w 0xbf435082f3182e 0x39c3968bcb0fa2 0xbc2a480af0d02 0xea40ef403d80aa)) (q (w 0xe6c5d087cf1382 0x2863b986ed0f6a 0x2f8c0d189c10f9d 0xa7c050845901be) (w 0x163c2dd85f3063a 0x106407089c71056 0x1bb43da85171826 0xbcc60b82dd0ee6)))) (q (q (q (w 0x1a8417b82fb16ca 0x1cb45e587d105fa 0x1e9c02a841301ce 0x2f22050c02f0a92) (w 0xe6c3c287cf068e 0xdec1ce83a90676 0x2f8c2e883dd08b2 0x170c2c7883702aa)) (q (w 0x108c18e802d0b76 0x1f4c152841b084a 0x1ed45f087a70142 0x305c16e87730dda) (w 0x1cb417e86a105e6 0x8cc02a841301ce 0xbc2a482fb16ca 0x2e6c3e88bcb05ee))) (q (q (w 0x1524057868117c2 0x38467f40a1805e 0x14840148c130f9e 0xbcc60b82dd08d2) (w 0x2f2c17b82fb16ca 0x19743e880e70e5a 0xf4657802f0a92 0x106c60940298142)) (q (w 0x152428a85210fa6 0x23c201ec055005e 0xf741a28511076a 0x267a050c36b0a4e) (w 0x2840d184c706b6 0x2f843c2836b007a 0xbdc17d8b6505e6 0x2bc34080e71796)))))))) (q (q (q (q (q (q (q (w 0x154209802f0a92 0x2dc5e8403d8fa2 0x142452183eb13d6 0xe411981e10a82) (w 0x2d9428b8b0b057e 0x39c5e582f705f6 0x15420980af0d02 0xf4036865d0fa2)) (q (w 0xbc2a4802900ce 0xe8c4b183da8143 0x1f3c1e784d6816f 0x227c41b8b0b016e) (w 0xc7401685c10b86 0xa9420d84250846 0x2ecc65780a10fa6 0xb743b987b517c2))) (q (q (w 0x39c39682f3182e 0x1b432e823300aa 0x2d940148067007a 0xbdc017854905f6) (w 0x8cc1af87d11796 0x2d9401e806d0cba 0xbdc017854905f6 0xa403387d11796)) (q (w 0x23c44cd8a30807b 0x1e1448183b30772 0x11745cd865d00da 0x2f84014803d0f4e) (w 0x2bc3408bcb05ee 0x154209802f0a92 0x3ac0cf40298fa2 0x18d201ec163151a)))) (q (q (q (w 0x290c01e808510f6 0xbec5b2802915ba 0x1a040738bcb05ee 0x1f440178549015e) (w 0x1e9c5cd865c8053 0xf6350818302fe 0x1a0401e80290065 0xbcc17e8c17015e)) (q (w 0x15243e88be11796 0x3e40b14029805e 0xa416a402f810a 0xe5c671403d8fa2) (w 0x8140fa89db0a4a 0x96c5f082d718d6 0x1f4412b8b550006 0xf428c8bcb0052))) (q (q (w 0xf601487d11692 0x25da02ac8291991 0xca050c22912ea 0x21c01940af80f2) (w 0xb5405e83be816f 0xf401487d11796 0x1e5c64684088053 0x2fe21c85ba807b)) (q (w 0x32639b854d0ebd 0x283c20d889b1921 0x1ce400040d78a52 0x11c00981330dae) (w 0x2ac0858109059a 0x15fc2c4831d02ae 0x24b420485eb0b8a 0x1cfa069c0d302de))))) (q (q (q (q (w 0x32466481770a9a 0x193c2a6865c81bf 0x3c628f802881cf 0x3e62f3883b0729) (w 0x35c3004133880e 0x315a06bc9d912fa 0x2154414413b8a36 0xa20d1cc29032f)) (q (w 0xf8401441b98a26 0x31dc50a8c04838f 0x39c0c581870192 0x21542b288f10bda) (w 0x77e23783871852 0x25f40ef84ef0051 0x78615d80b483bf 0x5c4602830718ee))) (q (q (w 0x8164be8c2901be 0xc1c0f086f518ed 0xd841ae8c29180a 0x33467e41e18676) (w 0x39c314885b0812 0x324152818b0a66 0x106c1028c2103c2 0xd741b0851d005a)) (q (w 0x25f461580290676 0x13e42b388eb10aa 0x77c1c08c290ac2 0x247465c41df983e) (w 0x71c0ef41e194a2 0x77e0d180f10372 0x816349854d0d41 0x31dc0f0c87b03c1)))) (q (q (q (w 0x30840c080e702fa 0xc1c312425782d6 0x90c15d8322850b 0x29c08b81488537) (w 0x304411e821118a6 0x159c2b285070536 0x8466148029060e 0x17c02b807d06f1)) (q (w 0x1dc039824a80fb 0x29c04f8233048e 0x2fc4608803900fa 0x84406f8c210aaa) (w 0x81401483e908aa 0x57203ecc2904ae 0xc1c4a48143021e 0x62c0ba80c91842))) (q (q (w 0x95c102807d01ce 0xa04162407d9852 0xc1c4a4856504a2 0x1f463b81890192) (w 0x30a40148257040a 0x1f4230897c80fb 0xb5203ec0f103be 0x238c0ca40df85fa)) (q (w 0x5740af804f004a 0x77e17981b505b6 0x1a5435a81670ca1 0x65c0ef42058c8a) (w 0x65e03e82d501be 0x16a4118854516c9 0x30bc5c6865c83bf 0xaec340816502f2)))))) (q (q (q (q (q (w 0xbbc17686a116ca 0x2e34332421185e2 0x21bc344817918fe 0xcac10885450d52) (w 0xbc417782ed03be 0x8f648e86de8423 0x1a240bc8c7f0cca 0x91e17886a910de)) (q (w 0x5e4617823d0cb9 0x2d9415d868102ca 0x65c12385450d42 0x1f417882ef05da) (w 0xb6c356815e848f 0x59c12bcc2f0497 0x1a845b282430cba 0x1b3214dc07d032e))) (q (q (w 0x90c33281670496 0xa6c2a286a90df6 0xbc410882470656 0x1f40cb82ed05de) (w 0x8f2108c07d05aa 0x5fc3668665171a 0x238c0cf423d82d2 0x57c0ae804f004a)) (q (w 0x1a245cd8664809f 0x5dc0b781730f5e 0xb6c37d804f185e 0x8f435482f505f2) (w 0x65c03e87c30ece 0x154617423d8422 0xbe416d8b65009e 0x1edc0cb807d05ea)))) (q (q (q (w 0x13e108823d0a8a 0x294402ac91d0c69 0x30bc340865d10f6 0x1a840b4817b02fe) (w 0x8f42a2875f009e 0x2102027c211032e 0x2f1a0cbc6350a8a 0x83c5a242118aa2)) (q (w 0x7de29e81f6841f 0x14a026c4450099 0xe9c0504053866a 0x84e29482128143) (w 0x13c211ec17319d9 0xce402942478866 0x2860b980a080a7 0xb52125c1ed12f1))) (q (q (w 0xb2027c07d009e 0x144c3e9407d8a3a 0x16ec18e829b854a 0x117c15742b58b1e) (w 0xb4620182bf8826 0xb6615d82b7000d 0xafe20182bf14b5 0x1e3467d89610cc9)) (q (w 0x65c1c0838506d6 0x38422f893b06e2 0x271c03383e90f86 0x1f8415f85eb0afe) (w 0x13c0788b170052 0x9ac00986f085df 0xa9c37a810b12d2 0x2f4a1a2c04701c2))))) (q (q (q (q (w 0x2de44b485330032 0x7ac38c4019808e 0xd1e6148011032e 0x15cc2ba862304dd) (w 0x1aa4093844d068e 0xa943b3896f05b6 0x115c22d837d0032 0xd1434482ef0f5e)) (q (w 0x25544e3804705a2 0x16242da85f30c52 0xafc2f5885b0afe 0xa427387e107d2) (w 0x2c5c61482c7009e 0x1f0437c877b01e2 0x402389c684df 0x16ec059858f057f))) (q (q (w 0xb46070831d11ce 0x9ba177c51b0051 0x55a137c0290a26 0x255215ac029056a) (w 0x239c2dd86f10b1e 0x1f4c35082a505d2 0x139c132851305ea 0x1dcc07082c70052)) (q (w 0xb42174c2dd0a8a 0x1bb416380290536 0xb7415a806b0ee6 0x2c5c16a804f01c2) (w 0x9bc2a28c2901e2 0x1f4c5788bf68537 0xc7c15282210452 0x25542c785bb063a)))) (q (q (q (w 0xc445b381310536 0x1ac03487b705d2 0xb6c100875f056a 0x38461482d505ba) (w 0x151402780f1162e 0x2f040cb406984de 0xb6c0f5802907d2 0xa945f2406b9852)) (q (w 0x1a8409487d312aa 0x2d9417a82e90a26 0xfa40cb801100d6 0xa43af80690cba) (w 0x8041378545009e 0x2c5c16d81eb05aa 0x1a60198c2901e2 0x3262035c1df1585))) (q (q (w 0x2e12098c34100da 0x1ac32e429b810e 0x65c14d87850262 0x13c01487c507d2) (w 0x15143db8b6703d6 0x80417681df04de 0x3c458b82db05aa 0x146c03480331852)) (q (w 0x147401440698052 0x3c4034802d00d7 0xa8c05f831c80d3 0x9be34480d50ece) (w 0x30a40f58a7d032d 0xad62c587ae8537 0x1a2413784210fc1 0xc742f1803c84df))))))) (q (q (q (q (q (q (w 0x1a043af87d301aa 0xf6463826f0a8a 0x95e614806904ad 0x21417681df13d1) (w 0x7ac14d8197007a 0xb40dc83e904ae 0xb6c16e820100d6 0x2c5c0348c2f05aa)) (q (w 0x13c07880291852 0x1d8424a8946807b 0x2a1c3b282350a6a 0x216c2e28629063a) (w 0x1172034c4090bd6 0x104c579856108de 0x13c014821d00d2 0xb7416d8b610806))) (q (q (w 0xb5417980f113e2 0x33401484ef007a 0xa428981630056 0x58c07884030206) (w 0x652034c1630176 0x1a404280bb87d2 0x1a616d81eb0052 0x9ac1fb80ad04a9)) (q (w 0xa9c4668109051e 0x16d42c4842101aa 0x40e42d86290bd6 0x2ea034c0690065) (w 0xb6c01981eb14fa 0x16aa034c0690052 0x265c20440bb8b9e 0x35401e804f032f)))) (q (q (q (w 0x3c46158c770546 0x1a40dc8c95183e 0x173a0efc403170e 0xfcc1aa819d0e72) (w 0x724165826906fa 0x11dc2998535031a 0x18a4148828f08ae 0x17ac42d85b50be6)) (q (w 0x115420180d70812 0x15ba06bc1f90836 0x1b5c36c819d9372 0x1bb40ce863483d7) (w 0x39a0cec1eb0a9a 0x56a0f5c22519fa 0x89616f86d900a2 0x9563da854d0e81))) (q (q (w 0x171418e80d70641 0x106c15284090bd6 0x1dcc2a6873881af 0xdf41f9895884af) (w 0x14cc22b845b06a2 0x216c3fd8837080e 0x106c2dd85bf0b86 0x7e40f5819c84df)) (q (w 0x139c137831d0642 0x67612b82550052 0x101c29a84830275 0x213c42d87fb051a) (w 0x21442dd85bf04d6 0x38c0ce8225063a 0xfa406b80cd01b6 0x106c15285510052))))) (q (q (q (q (w 0x307c0ef803d009e 0x38e07880691856 0x38c09dc1a312f9 0x38e014851300d2) (w 0xfcc1aa80ad0175 0x1bd429a8109051e 0xdf40dc8c1f054e 0x17cc314845708b6)) (q (w 0x17ac42d85890b6a 0x95c12a804f1322 0x3c40348c2b01aa 0xadc60840ad883a) (w 0x325c01940bb8576 0x77e1938c05033b 0x77c05dc8490175 0x32401e80ad18ee))) (q (q (w 0x1a409d806901c6 0xb3c2da896880d3 0x296c4c285eb0206 0x1544027802909ce) (w 0x30840788c2b007a 0x2ec63b40ad80d2 0x2b614e803d015a 0xa415e8c0504a1)) (q (w 0x307c20d80ac8177 0x68c4be803d0176 0xcac6478c04815b 0x2b601e80ad064e) (w 0xf3405dc5071849 0x2b417989c510f2 0x18aa056c03d0052 0x108406940e38836)))) (q (q (q (w 0x13c06b813a81a7 0x30ac0348c2101c2 0x35e05680c901e2 0xa406b8513183d) (w 0x198c03388fc81af 0x4ee1a081311932 0x68e1ac88c917b5 0x6ec0e781930435)) (q (w 0x1e2c032813b00ce 0xf841f487bf0346 0xbdc59c87cb0052 0x146c019856505f6) (w 0x1b2c06b803d009e 0x6e4078873300d2 0x4ee01484ef0052 0x296c2f585c51181))) (q (q (w 0x68e44581568327 0x1ac20efcac71671 0x20e40f341eb91b6 0x9462148406844b) (w 0xe0422e425590b6 0x104c20d875704af 0x271a146c75b0676 0x15fc2da86290032)) (q (w 0x102449685eb10b6 0xa42738751051a 0x6da146c0e1058e 0x2de420685a50682) (w 0x213c42d85730336 0x16ec0c780b30de2 0xb5416e831d11ce 0x271c4aa804700e2)))))) (q (q (q (q (q (w 0xfc2059c0e1058e 0x168c2e5833108e6 0x21e419d837b036e 0xd040e482dd04d2) (w 0x1034190831d003e 0x17942dd8b7912d2 0x16442c787fb0af2 0x105c07085510166)) (q (w 0x194a00fc193083e 0x1db464c806d1736 0x7c196876f0cea 0xa340c984210836) (w 0x2b401e804f09ce 0xa41f0813b01ae 0x104c12b8868803f 0x265c203418f8806))) (q (q (w 0xcec2148529031e 0x3c400f87290e3a 0x4ec056803d009e 0x94200fc02907c2) (w 0xf40278029132e 0x2b4078871d0276 0xc842028392831f 0x1cbc114823d00da)) (q (w 0x1174570864d0736 0x104c4348aed1736 0x13c078871d031e 0x4ec29480ad0806) (w 0x7c19b802907c2 0xa427788f0831f 0x66e00f8333007a 0x6de1a0851b0f49)))) (q (q (q (w 0x10342f5857f0165 0x2b843ab81b70eda 0x2b402784e70336 0xcdc01483e101ae) (w 0x104c0c780e1003e 0x1d4200fc13b0836 0x18a44e380190326 0x17ac42d857f0b6a)) (q (w 0x38400f8a5b125a 0x13c01484e7031e 0x4ec06b82c7015a 0x101c28d8b5e8033) (w 0x1ad41c6891f10b6 0x125428d86c2803f 0x191c1cd82290af6 0x2b845cd845d0d8e))) (q (q (w 0x108420d86690d7a 0x1b0435a801f0826 0x1a401e804f0032 0xa41f0813b015a) (w 0x160c022831e8033 0x187411485c50afe 0x1174058872f0736 0x104c434852d15c2)) (q (w 0x1ca438f838d0806 0x14a45ec82a50da6 0x1b42148132803f 0x14a41638bd9003e) (w 0x2cf4051401f854a 0xcc3f4823b09c6 0x1cac1a0813300ce 0x1ca41f085ed0a36))))) (q (q (q (q (w 0x88c12a85f2808b 0x1c9406f80450e5e 0x1a40f5801f1736 0xa402780d707c2) (w 0x2b429489f10e52 0x4ec00c82a5007a 0x7c5cd886901e2 0x100c02782a50e52)) (q (w 0x27c401483e101ae 0x4ec00c81eb0a52 0x7e0788069015a 0x1fa4655823b06c5) (w 0x88c03380330ec2 0x216c2bf85f3138e 0x1d5c20d8a5b0bd6 0x251a022c75b1736))) (q (q (w 0x1c7402286510262 0x644f881eb003e 0x13c078802907d2 0x35c0568069007a) (w 0x117200cc13b0a52 0x19ca00fc9031212 0x154452d8103108a 0x139c00f84130eb6)) (q (w 0xb1c01e804f0052 0x3c438e813b01ae 0x2b400c87530eb6 0x1b7447b89ce808b) (w 0x2bdc1ba80670ec2 0x216c2bf85f3138e 0xa41f48a5b0bd6 0x3c438e875b009e)))) (q (q (q (w 0x106c32880190ea6 0x4ec05680450eae 0x19c37f86dc808b 0x256c4e38375077a) (w 0x296c2f5857f06d6 0x3c438e875b009e 0x643a983e9008a 0x1d5a022c029015a)) (q (w 0x114209841b003e 0xf4014875b0ea6 0x11600c813b015a 0x8a42bd851b0fe5) (w 0x1bfc1cd83b70cb2 0x271c03388f717da 0x2b43fa804f0052 0x14a407888690836))) (q (q (w 0x230a051c4030276 0xdd442180a30b1e 0x13c1b5895b07c2 0x1fd406b83e9008a) (w 0xa401e8413003e 0x14a4078841b015a 0x146c63240a38276 0x19543c382290af6)) (q (w 0x2e6c1f0839b078a 0x1dfc33b8bff08ba 0x108420d88550146 0x13c07880290826) (w 0x6409d8529007a 0x3840cb40a3808a 0x13c078872117fe 0x6409d8529007a))))))))) (q (q (q (q (q (q (q (q (w 0x64a058c0a3008a 0x28c02280d7009e 0x2f8c2e289c28167 0x38c31982e5075a) (w 0x38e2998851100e 0x15dc31982e70dd5 0xeb42e889d11382 0x79c22d837d089a)) (q (w 0x202c27c83588207 0x125408185f50ff6 0x13c01484e70e56 0x2bbc15582a90aa2) (w 0x14a401e80d701be 0x1cbc39386d30e3e 0x146c09d82a501e2 0x11401480b10146))) (q (q (w 0x4ce1b580b08207 0xdd436a80b711ed 0x23c427c80e2831f 0x1a440c7872f0206) (w 0x3c438f86d30e4e 0x28c022813b009e 0x35c06f802907d2 0x21540e381330676)) (q (w 0x65a071c0b1007a 0x13c07180e1054a 0x28c022813b007a 0x4ec15280b281c7) (w 0x21145b840b3808a 0x40e20189970812 0x7c081884513e1 0x38c42a80b30e4a)))) (q (q (q (w 0x3c401480a30162 0x14a4056803d009e 0x207200fc0450276 0x9ac241831d10a6) (w 0x101c280801d05ca 0x173c22985c70c46 0xdf41f9835510e6 0x79c22d85350a66)) (q (w 0x139c2f585fd0c66 0xf42a8804f0052 0x1adc35a86b10032 0x2b400f81eb0d7e) (w 0x4ec20d80f100d2 0x17845d683b0808b 0x2f8c19889c10aee 0x1b1a051c44d06fa))) (q (q (w 0x28c1a783ad03aa 0x14a40f3845b0736 0x1afc35b86ab0d82 0x18dc40e40a38836) (w 0x102400e80db0906 0x15dc2ea840706a6 0x1fec29a85330396 0x28c2f985f510b6)) (q (w 0xb1c01e802905ca 0x1aac35881c701ae 0x16d420d80190d7e 0x171418e832103f2) (w 0x7c0f586b5008a 0x3c403480ad0276 0x272435e401d809e 0x1ae406f868b003a))))) (q (q (q (q (w 0x640e3801f0d82 0x6606b8069007a 0x7601480f100fa 0x7e623806d1505) (w 0xf611588ed0651 0x1b32022c22b0065 0x1684019404f998e 0x3104431867a80d3)) (q (w 0x19c4156874c80fb 0x2b60f28a4a8147 0x2c600280090115 0x1d92059c2670de1) (w 0x7ac36540d799e2 0x37e14a871a81b7 0x1cbc3b082a50fb1 0x40e156880481c7))) (q (q (w 0x2602099c0490065 0x8dc019413b854e 0x64e2838ae6831f 0x239a0cdc23504f1) (w 0x286c15841b7854a 0x151c3b341c796e6 0x72e62187868393 0x75639580e10d85)) (q (w 0x10dc20580d518e9 0xaf418641e58826 0x1c6a0f3c27d18c6 0x1f945ac41eb869a) (w 0x10ec2f389ff1076 0xdbc61a81e507fe 0xdcc47a834103d6 0x146428b802d0052)))) (q (q (q (w 0x318a0f2c5151606 0x7e60d781a9035a 0xddc01041e583ca 0xa2128cc350052) (w 0x30c439b425586de 0x1a4c0be818318ea 0x94461a80cf0a96 0x30d4285856484af)) (q (w 0xa41b988f484cf 0x9e624e89be84d7 0xc7a146c64112e5 0xa562dd85f3196a) (w 0x1eec3b186a5051a 0x1032146c7770de6 0x484066829510b6 0x1a4c39b881118ea))) (q (q (w 0x152c36b87390e82 0xe8c1a78367051a 0xd0413c8b59094e 0xa0c13e854104d6) (w 0x95c13382dd0602 0x69c12881f90052 0x14640f5850b04ca 0x145458181e5186a)) (q (w 0x2d32090c51711ca 0x4844ff8c85199e 0x30d40d3850b0a2a 0x76c195412183ca) (w 0x13040f38c63061a 0xa419d899f120e 0x94412a81f9186a 0x2a7401941db8242)))))) (q (q (q (q (q (w 0x126c25188cf18c6 0x48461a802903b6 0x4842088c6283b7 0x15c44ff42578052) (w 0x23d41a08973071e 0x119a133c02906e6 0xa463184c104ae 0x159212bc121186a)) (q (w 0x9440d281e70a76 0x2d20f3c257186a 0x95419d8251007e 0x1424090825703f2) (w 0x7940ed81e70a82 0x6ec019403f986a 0x31d4250830a816b 0x17641a085e5007e))) (q (q (w 0xcec1b9826711ea 0x145c2848b0311ca 0x7ac0f385410a2a 0xa45ac81db0a32) (w 0x9540f281f9186a 0x7fc11a8b2a807f 0x26ec46f8467181a 0x48401f84b9133e)) (q (w 0xa461a81f904aa 0x4864fb8734807f 0x102439580d50cfd 0x151c33841db92fe) (w 0x151c3a041e58d12 0xe8c3a941e78f82 0xe8c3a441eb8ec2 0x7fe64b881883f3)))) (q (q (q (w 0x95632785470cc9 0x95e34985470d51 0xc7201fc513007d 0x2adc0ea426784de) (w 0x2d7c204840714b6 0x18144ae41d5880e 0x1474507426b959e 0x7fc5b9426f8836)) (q (w 0x70e0e1821e83ff 0x14e1e383d100a5 0x87e22f89231215 0x2c4c48683c100a5) (w 0x9fc08e40539262 0x5a419042798246 0x7e00f86e084fb 0xa365d483070589))) (q (q (w 0xa5638e81730c99 0x18e214dc235176d 0xa044ca42ab874e 0x198c5cd87ac857b) (w 0x9641e642d18d0e 0x7216ac2d505ae 0x164a16fc02904b2 0x33ec1d2806d18f2)) (q (w 0xc2e1ab83f485d3 0x1cda188c07b0065 0x147c38e41c98392 0x2dc5488c990663) (w 0x1d5448886b500ce 0x102a05bc51b0a3a 0x38419840f981f2 0x2a4422f841301f2))))) (q (q (q (q (w 0x1d5435a83730ea6 0x2bc40c40f98a36 0x244428e80b701f2 0x206c4f940b780ce) (w 0xfa41bb86dc81f3 0x57c40c40b7816e 0xcce1768a108663 0x16b214ac2950d61)) (q (w 0xcde3ad8651190e 0x5cc321865b190d 0xca19bc33702de 0x20cc0194345941a) (w 0x1860308144868f 0xa21a4c37301e1 0x8bc10c434d86e6 0x1a721a8c1bf03c6))) (q (q (w 0xd4e3ad86c102d2 0x18b21aac91d0c41 0x8a42bd4357834e 0x74c10981c486b3) (w 0x83c26540238046 0xc0c00641d383da 0x2c8c2cb420f85fe 0xd6e4f987e7122e)) (q (w 0x1ec10e8c9d0389 0x8760028ba9046e 0x1c521aecad90651 0x260c014435f955e) (w 0xcac18c889686c3 0xddc1b081f30472 0xa428784b911aa 0x7cc1af8c3483e7)))) (q (q (q (w 0x11b429085170f7a 0x184c4b141f38052 0x259432084250846 0xdcc3c48a6914b2) (w 0x12ac3dd8777075e 0x29ba1afc0cf0052 0x285c08f83270506 0x55c34280cd1a2a)) (q (w 0x7ec23a411f9042 0x135422c84250846 0x164c44f852b099e 0x1e220fdc58f0be6) (w 0xa41d1828386e6 0x47c401868486c3 0x1ef43bb81fb1042 0xdbc45d80cf0956))) (q (q (w 0x2ccc1af866106c2 0x100c45588b90a42 0x143c0f987d70aa2 0x1c5208fc0290a2e) (w 0xb9c37784b5168a 0xa7c150856f1382 0x7ce01487bb0de6 0xa740f989a50ec5)) (q (w 0x146439888df019e 0x1544163854f0b3e 0x12dc35280290956 0x7ce3ee8517007e) (w 0x233c5ae8c83140d 0x106c53241fb83a6 0x1c3c153885e853f 0x26443cd42a181a2))))))) (q (q (q (q (q (q (w 0x1f242f9852110b6 0x109c067813b0446 0x248c4ce834286bf 0xd860148c35007e) (w 0x102a1b1c2230505 0x22421b3c3410836 0x167c163836b84a2 0x134a1b8c1fd0aee)) (q (w 0x1e6a1bcc6130aba 0xa9420d87310a4a 0x18742e2832103e6 0x7ce067890109a6) (w 0x183413681cd0b31 0xdfc2e287e30642 0x268c22385fd03fa 0x1eec37981f3124a))) (q (q (w 0x8a41d785510956 0x7341b841f3819e 0xc8426984d504da 0x17f42fb85c5113e) (w 0x1eec37981f308b2 0xebc06785510956 0x219468941cd8452 0x7ce38a8c97064e)) (q (w 0x7343d5804d08c5 0xb740f987630f7a 0x1ef4026845e839b 0x13441983d8809b) (w 0x1f5c38a8661039a 0x1346848b30809b 0x84448404d8e2a 0x1d8c5d482c28043)))) (q (q (q (w 0x13416e868f0042 0x1f72010c7150b42 0x1bc2026c03f06be 0x11c13880130592) (w 0x2554084810b051e 0x15fc2c485b50742 0x1cc407080cf0eee 0x281c3a541cd8d92)) (q (w 0x106c1d1893f059a 0x1eaa0fec2dd0e2a 0xdcc3c481fd09a2 0x1f7406787bd01c2) (w 0x148c39841fd8a2a 0x8436487d703fa 0x23a448941fd8b4e 0xa9c21081cd0c66))) (q (q (w 0xb745d487311156 0xfc424b856e839b 0x187c17282e70ff6 0xf0c2a786a50b7e) (w 0xdac16381ed15ae 0x1a140e68763055a 0x120428a87dd03fa 0x12ac38a87bb0de6)) (q (w 0x8406787d70aa2 0xb74503836a839b 0x1b414141fd8e2a 0x1eac192811f14da) (w 0xa8434284d11a2a 0xb2c35287dd0a4e 0x1d2c128803f059a 0x1d8c5d48731140e))))) (q (q (q (q (w 0x1b2416e87bd03fa 0x7344678a9d0042 0xc7c3b140218e2a 0x73611d87d6823f) (w 0x7f601580250b2d 0x47a136c7bd06c1 0x11fa08fc2210472 0xbdc11f42718842)) (q (w 0x47e08f8714847f 0x26a460a881714dd 0x94418642ad8e2a 0x80426e42c3834a) (w 0xb0c44b8a6f153a 0x200467a89a9055a 0xa425c8715154e 0x26a453742c3807e))) (q (q (w 0xa4161822f046a 0x151c3ef82c70e2a 0x8445188ea8593 0x1f7c3b182c90fae) (w 0xe8c2ad40218a8e 0x1f5c2b187890042 0x82192c2c70592 0x29bc01483250736)) (q (w 0x82c2b340218442 0x151c3ef8021040e 0x28bc128890e8043 0x151c3ef82c7007e) (w 0x1a12010c021034e 0x1f5c1108ac103e6 0x12d41898a6d0592 0x159428587dd11d6)))) (q (q (q (w 0x8c41158a6f0602 0x151c3ef87150042 0xb1c13640218f56 0x7b401440218042) (w 0xc7c1bc845883e7 0x29ba105c5bb0be6 0x9b638a822d0466 0x84a164c2390655)) (q (w 0x7ea0e0c1bf0382 0x1a120fdc71519ee 0xfc287804d1a2e 0xa43eb81fb186a) (w 0xd343c48ba90e62 0xa41568c34809b 0xbb41b482da83f7 0xa40fd8a0703da))) (q (q (w 0x1360268ba90e2a 0x258c43985c70035 0x11644a28423089e 0x190444f883708b6) (w 0xe8c2dd85c10b86 0x192415288ba8037 0xa0a0fdc403019e 0x1a943ee81fb0036)) (q (w 0x1d2c128803f0a8e 0x12ac06787bb0eee 0x100c02687630052 0xab61a4836883f7) (w 0x27cc13b852506d1 0x1c5401481fb140e 0x207415285b083f7 0x6cc0e0824f0e62)))))) (q (q (q (q (q (w 0x7b416e821913e6 0x1c5401480cf140e 0x9dc1618c3484ef 0x7ec3eb83650fba) (w 0x7ee02687630806 0x19c1b98a590f11 0x1c5401480cf11da 0x1e2465b87c884ef)) (q (w 0xa9439883490a46 0x33c3dd877704ce 0x9dc186826504cf 0xdac3cd82c30fae) (w 0x151c61a804d0ec6 0x22743ee82510e96 0x99622a81fb007e 0xdac3a5854704cd))) (q (q (w 0xd8a133c03f0fba 0xaa418e85c3106e 0x99467a87d704ce 0x30d401f87dd113a) (w 0xa422a80cf06d6 0x7ec3cd804d0ec6 0x9c05e85fe809b 0x7b4028821905b6)) (q (w 0x1c54014804d11ae 0x31641d181cc809b 0x15f20e6c38d0e2a 0x1bbc3ef85c30ab2) (w 0x29b43eb82f7063e 0x1c54046823b04da 0xb740268221019e 0x69c176824c83f7)))) (q (q (q (w 0x1904534424d840e 0x23ec3b180670416 0x13341268a6f0462 0x88401480cf0e2a) (w 0x1340e681fb040e 0x1f7c5f3845883f7 0x29bc11f883705ea 0x1f5c08f82350b86)) (q (w 0x33c38a81cd03f6 0xa0c026820705ba 0xa438a8a070052 0x1340678020823f) (w 0x20a2010c11f0e96 0x8601087ab0f7a 0x1364eb83ff08bd 0x33e270848d0965))) (q (q (w 0x2212026c5150099 0xafc0a9411f89b2 0x19f41a1833c839b 0x10cc21584310a3a) (w 0xb7c12e827283f7 0xa40fd801d18ee 0x147401041fb83f6 0x8fe28e833c8417)) (q (w 0x19b20fdc1fb08bd 0xc5c26a424d8b42 0x7f4019425d8a62 0x99628d802083fb) (w 0x168403d80ef02c1 0x2e3433642678cda 0x9ce289802084db 0x19ec65f826d187d))))) (q (q (q (q (w 0xa041218b6284db 0xc1c4a483290aca 0x19ec1338669047e 0x19aa11fc26d0ce6) (w 0x2dcc5ce8a41049a 0x99c5b5423f847e 0x8fe33d823f1882 0x90e331806d0f15)) (q (w 0xbcc1f281f305ad 0x24e2126c03303e7 0x982133c341074a 0x9de00e8a0b017a) (w 0xa0e44180d103f5 0x3222154c4ed0041 0x59c16842bf80da 0x1a9c3df816502d6))) (q (q (w 0x2240ab86ca8587 0x27e459c42d180ce 0x8845d242df91da 0x1b2c2c8882b0af2) (w 0xb7c033808905a2 0x32043b282dd0e66 0xb6a044c2d70692 0x189c4e681a7055a)) (q (w 0x20e4778083010e 0x148404480e10f39 0xbe43658a4b0586 0x2ce43998881040e) (w 0xb6c4fd825b0172 0x20c002800905ae 0x2e4c04381a08113 0xb5c59c820711da)))) (q (q (q (w 0x20e044808313f6 0xc0e281cf103d 0x3202044cafb1242 0x2b320d0ca710f02) (w 0x9c59c88d705f6 0xb5c4fd82190376 0x90c4e388b6804f 0x2ce42dd8ac70b1e)) (q (w 0x9c1108207063e 0x1ccc36582dd0106 0x9e49089fb05ae 0x5cc17c81df0cc5) (w 0x27ec3b28027052e 0x1efc0d086cb05ae 0x2ce2013c2d713f6 0x9c0428a8b11de))) (q (q (w 0x27ec16b80891036 0x2344014402785b6 0x198c0b983a70dde 0xbc3658aa100f2) (w 0x1d941438bef0fb2 0xb741248ba9037e 0x233c041878b0f7e 0x22616b8005004e)) (q (w 0x22604480bd0c4d 0x9c04483770051 0xbec59c402785b6 0x4ba044c9fb05ae) (w 0x4be0f6802708d6 0x27ec47d8a9f1671 0x4bc12541a183da 0x7b44fd80891672)))))))) (q (q (q (q (q (w 0x2c429182488113 0x4bc1ad8368825f 0x68416b89fb05b6 0x28a411981bd0a36) (w 0x7b40418089004e 0x7440d8028804f 0x2e6a041c009000a 0x6d4668820506a6)) (q (w 0x2d4419f8be28113 0x190a097c07102a2 0x19a20d0c64702de 0x6860d0818502e6) (w 0x2cea0d3cb350f9d 0x147c01041bb845e 0x71612c8020837b 0x820e7c5070041))) (q (q (w 0x13d401041df9036 0x9262738262840b 0xfaa125c3e10041 0xfa4010425989ce) (w 0x98e27b802084b7 0x149a14bc4f30041 0x13bc01042c389ce 0x97e12f802085a3)) (q (w 0x233a16fc4e711e5 0x7c401042ed89ce 0xbce4b6802083e3 0x8217ac4e71355) (w 0x139c52142f792b6 0x6ae27381aa85f3 0x28ba18bcb770041 0x139c287432589ce)))) (q (q (q (w 0xcfe2738c34867b 0x27fa108c4e70421 0x139c5ef434389ce 0xd4e27389d6869b) (w 0x22721adc4e71569 0xc6c010435f89ce 0xd8e27384708637 0x82014c4e70051)) (q (w 0x64c01040bb8176 0xb5616a80208327 0x82128c4e704a1 0xccc010426f84de) (w 0x2de05b80208667 0xd82010c0f90041 0x139c15640f989ce 0x136273804c855b))) (q (q (w 0x22921b0cbd90ca1 0xd8c0104365834a 0x149436a436983da 0x20c3f3849086d7) (w 0x1aa1b5cab106d6 0xdac14483e706d2 0x20420a43699562 0x3f61b480fd10fe)) (q (w 0xda600180811411 0x1b121b5c3a3124d 0x5721b8c6a102d6 0xa21bcc91d14ba) (w 0x247436a437b86e6 0x19321bfca5110f6 0x2af419d43819736 0x293404a820c8707))))) (q (q (q (q (w 0xe0c19c842b0802 0x248c230815f02ba 0x8365128328812b 0xce60c4871d189a) (w 0xe1618386250df9 0xcac19383011621 0x1c921c3cb810566 0x60c0bf83818702)) (q (w 0x15c52e438b8e52 0x1c720adc15b013e 0x1ca45cd8cf3070a 0xe1c38e437986f2) (w 0xde61bc86910716 0x1a440be88770e49 0xe1e1bc866f0e52 0x624392809508bd))) (q (q (w 0x19bc39483850e3a 0x159204ac38706f2 0x24c410fc307043e 0x5c40b787250e3a) (w 0x19bc1c380950d62 0xa3204ac72906f2 0x2aac29f82810232 0xa06183845f0aca)) (q (w 0xde633788490565 0xde40c382810e49 0xa064a480950c9a 0x87c392818706f1) (w 0x193439489490502 0x10f43f5421f812a 0x19bc140c46108be 0x1c740c581850e4a)))) (q (q (q (w 0x2543268729043e 0x87e64b86fc830b 0x1c74618884913fa 0x1a440bc817f0cde) (w 0x25604a864d030a 0x1ec48d803d1441 0xf60198a17046e 0x5ac337864d0d62)) (q (w 0x1bdc392817d0302 0xf20c2c6910e52 0x1ca443b403d8e52 0xf4337817d0e4a) (w 0x2e64392403d8d22 0x19340bc81810cde 0x6143488729007a 0x59c1c0866e807b))) (q (w 0xf4358816502d6 0x19ba01ec6910e52 0x5fc326817b1736 0xf438e81830e4a) (w 0x1ec7290d22 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,15704932439),(13,3579438404525023410699940886040023315605880861),(14,1917106),(15,62266321312731443424788495),(16,8670811983990337093746),(17,1035919732711039073),(19,1117021912754937976),(20,1917043),(22,14362787926),(23,100617059295367),(25,174),(30,100066027552801),(31,2039994),(32,55616786497414924738887814),(33,9150666050926625734753),(34,12953460909),(36,106115422871725),(38,76473450479741744631783539),(39,9297870661063897899023),(41,125359426822289),(42,8633792379110902775914),(44,869289846375612555),(48,112712559730845),(50,31133049944360135990435854),(52,1302667),(53,1917143),(58,1080966727188471920),(62,8264852999535111446559),(65,15705006227),(68,105563720744993),(74,139100435169313),(80,34156139256653302219358225),(81,9150422813657874776121),(84,4464630027627306311705),(85,708186330525489717430808944659),(86,71032878224385271357874344),(87,9731956871),(88,927828394523099279),(89,282270278373169389826809610246),(90,11342766215),(91,1058451475145834560),(92,98416425255046),(93,139101174407282),(95,176477522550806),(97,14362001441),(100,128655746875456),(101,65289816381322892860866696),(103,72846488553457116522037415),(105,56219515115994999802814489),(107,9150593972440189042721),(108,711654509541597217),(109,9150449851754554531870),(111,9150449853955188408377),(113,9150666030035837517881),(115,128655343878160),(119,968361341193633816),(120,1917111),(122,824252750724522122),(124,125359426584691),(126,118210050777247),(129,299615645461932312132623532057),(134,7711585796857854591121),(143,72846525437937515333279914),(144,138550948839478),(151,1115169304938936697450249158450196148132208655),(152,31133049944360135990435857),(153,12953542829),(157,299615645461932311582196629529),(163,1139543212648169641),(170,8296213649545309759541139105619982),(173,515031116937014645479640727606),(199,12953460881),(201,139100368904306),(202,94018043199622),(203,626434233131464567509840298006),(204,9298240006262598221958),(205,8892357563211104788655),(206,12953395353),(207,92918531571846),(208,711652313672458273),(209,34155733428265538667331598),(211,9150666053128802877545),(213,9335169526508390031475),(216,194621209395299),(218,1008911880251736097),(219,36572404390318332344270870),(220,2040042),(221,1085496714558021798),(222,1499250),(224,824254950284402785),(225,1040427732599685255),(226,102816485367922),(227,8265010639266368323617),(228,138551351525440),(229,8855473096552094556231),(230,3189124992620875076991142087282901425968005126),(231,139104664068210),(233,9298240006267967332527),(234,103371644007166290231492695),(237,103371643899063401802555471),(239,842271545871089778),(240,1053944578057642129),(242,138550948593688),(243,16912957541),(244,34155069282443883503075345),(245,8855365002463449587776),(247,1058442681200550027),(248,1058448729051324530),(249,139101174456495),(250,1053937981860438154),(251,76473745654670720771915854),(252,8855274878243026100282),(253,123709487775768),(254,129205166858375),(255,8264929567876005888033),(258,15235178610),(261,1761394),(262,7121262964352367173686),(263,8412584596254762442899),(264,80273342439539),(265,1035928528602734689),(267,8782716688776668839248514517295126),(270,8486371564852415193233),(271,869294794983284790),(273,12987016787981637378080),(274,11843354684208932642848),(286,34155069282441684479819793),(287,1008924524231794712),(288,8892168412026620747834),(289,9150512881256066441231),(291,1139539913442271447),(292,819754100241612915),(293,1745010),(294,16980123835),(296,12483534963),(298,138550948528144),(299,138550948626460),(300,117661972447347),(301,1204338),(302,7627097171416228316218063256559649),(303,102816350888050),(304,837769598330101906),(305,1466482),(306,1892466),(307,255044967790932804960025493521),(309,36574175493948582075613232),(310,1008889883777048600),(311,837736058795597913),(312,12618117929805699014681),(313,2039922),(314,102816753819818),(315,139103925911734),(316,972877035583225992),(317,1085495067505189009),(318,11806208971939439173661),(320,15302664345),(321,1013393482733314071),(322,1139516820342153361),(323,596756014607177867081553363110),(326,9335169500119573962904),(330,7084369466307731963937),(331,16443138162),(332,102816619511975),(333,9335137998015349252265),(335,106390084357094681826557981),(336,36572035410387666330664985),(340,16443531378),(341,13577312604387052888081),(342,113811534536819),(343,9298167937122211668057),(344,1008893188419747873),(345,869296444452053046),(346,138554170409056),(348,75264044855604722401665196),(350,16980058293),(351,100949475365900790123454481),(353,1117019165787865203),(354,9150454358654328406168),(356,132504104665263),(360,2007154),(362,1026926830530551922),(364,8412584594056007590023),(367,134704536895603),(368,1008911880251703329),(369,117570471175457090184601610),(372,255044967754003262176997064721),(373,7627097208897392872371151748735037),(374,15436898419),(375,1917159),(377,139104060350578),(378,1139547061006008435),(379,125358017413234),(380,842273197621600371),(389,136128400686889749762659555718424179056646),(392,10671497359),(394,9335137998015013806255),(395,837732206746263575),(396,9335137971074227364009),(397,1139547611030438002),(402,1139547057784520819),(408,1008911879312097313),(409,869297544567799922),(411,8892344059006942453791),(412,5050770654682094807741033244532761),(414,9335169523210190692467),(415,16912957555),(417,123157785501792),(418,132502292406414),(419,1695903),(420,1695927),(422,626472622171607639805522198643),(424,8892172917275381571719),(425,1139547061341495411),(426,5866767257255587921948),(427,1080969475833340048),(428,34155991687204313848086545),(429,102265185525790),(430,8412584595155787833497),(431,9150593984536695955545),(432,9150449851753615007760),(433,842273197286113395),(434,9298244509315087335593),(435,103367622153040725921095702),(436,8671005642625087955083),(437,4169401058206027399200),(440,8633787881006215995425),(445,1695859),(447,819742553624682550),(449,68916594078883399762944152),(456,136904500322449),(474,1085492868750647503),(477,11879653521),(481,96722736381154319414001696),(482,1085492869623087313),(483,1026944424327389329),(484,123708548259985),(485,134702725243050),(489,131953946189936),(490,1008921229322158224),(491,34155733468823776454246414),(493,12987016787981905813536),(502,1080987069696835665),(503,139104396075125),(510,138553901662310),(511,9335137998015148269772),(534,1950076232918024206),(539,1121521666105114777),(540,227055057428502),(541,1121521666642092236),(544,1292586425275514912),(545,106115221545105),(547,34155991763778151360233489),(548,6715128301021855014966),(549,15100985398),(563,136905037275306),(566,1859799),(584,100067303481398),(588,102266796138550),(592,12618009843414642122777),(594,9150512907648506642489),(596,29319845686869884500394006),(598,96217938927639),(599,138552291049550),(607,111230510470421426278826073),(612,122114716163302961300955206),(621,1540297598852915225),(637,139101174456490),(641,19647258430245742634549270),(642,12617998509),(646,9335169526511208628397),(663,37783396393906147640672288),(670,139104932995265),(681,1085494515534741673),(692,14351864145614343323654),(693,1860017436120989718),(695,14315123789751604543522),(698,15089733908562725388294),(703,3547423),(704,1085495067505336495),(705,3547409),(707,3514649),(708,3547417),(711,3383583),(714,3514655),(715,1058448728514674830),(717,12550758539),(718,1783493629810917434),(719,1837536825339363386),(720,11745353867),(727,1589801458478759958),(730,3547447),(732,80273610948675),(738,3547457),(740,1139543210836074669),(742,8412584596254762442891),(745,3252579),(747,4169450593403881783310),(749,2951834853758357159950),(750,3514703),(754,3449175),(756,3514711),(758,1085492868750647441),(759,184174036697110),(760,711649014735487006),(764,34156139369260889183739936),(765,1035908187906162790),(771,3449191),(772,3481959),(776,1080944184179867760),(778,151046518514938761147261861910),(779,86749762154834328348262425),(784,702641815480746012),(786,106115489980561),(787,1116972981198831736),(789,36574286124867380446691360),(794,1053922586415644778),(797,122408203798455938494070850),(798,74051171072425263310233670),(799,1026919683100868776),(800,3383631),(805,36574286156377732552261664),(843,8265069192108703334433),(855,1085466478122352670),(871,139104395567261),(872,80273879416966),(874,819735405792378934),(876,837749804301860922),(878,864771402066083904),(880,927840490828922958),(883,8265010638717283434592),(893,1135006073687965820),(896,1085473075191349264),(901,139103992914077),(904,6973693518111768363158),(907,8670811988390866665606),(926,8265105217604838694970),(977,1008905284121591904),(985,1035926881885814886),(1010,1504264404458922054),(1013,125358889926865),(1014,3383655),(1015,2629919),(1017,9150621011627119288416),(1018,9150593972441799458873),(1021,3449209),(1023,15704998003),(1024,1139543212648169648),(1025,1026940026482163865),(1028,12986944725439260139551),(1030,711654513233231905),(1031,4464580488031405129753),(1033,8855148803293056737310),(1034,1693488158186602552),(1036,1008911880251637793),(1038,11437526296992653131814),(1041,869296994879168658),(1042,1139543212648366288),(1043,139101174210700),(1044,1868001),(1045,19647258394216945615552526),(1047,139104060186781),(1048,14429708441),(1051,3514721),(1053,3481935),(1054,106114617548957),(1055,86321596080267),(1056,1134987379708313724),(1057,1008886590141939808),(1059,125359426756761),(1060,16980123821),(1061,16175079569),(1063,3383607),(1066,2072805),(1067,157785757630486),(1068,26599578080260235488083990),(1069,3383639),(1070,3088727),(1072,188571613519942),(1074,139101174358189),(1076,9150593984536427307062),(1080,2941271),(1082,932341891634380959),(1085,10671562899),(1086,1058448728581857446),(1088,113811198828694),(1090,8597218666330316988586),(1091,3579064711052628590606),(1094,139104395731117),(1095,26599578080260235488075790),(1099,9150670557827942449320),(1100,8486340030308973068315),(1103,3481969),(1104,139104932552885),(1107,125358755643592),(1108,65289669010057027776749704),(1112,963870386419859479),(1118,10671513742),(1119,6862977020473640075402),(1125,9335137998015349399721),(1129,72846488503903778604712080),(1130,1139543212648317098),(1131,1058448728581857422),(1132,139104597450987),(1135,2040035),(1136,1859767),(1137,1302675),(1139,19647258430258388293386262),(1141,16980476085),(1149,1058448728514699406),(1158,1026944424662982860),(1159,7084401006900703273116),(1165,12953493680),(1166,10671497355),(1167,124528694017792039813840928),(1169,1843401),(1173,106114483200145),(1174,3247018787734728949782),(1177,16926990841650492131688462),(1179,1085497268139204777),(1180,29319698144468883111936022),(1181,1026944424662892697),(1182,16926990841650492131721238),(1183,29319698112917294823981078),(1184,13577312604388730871887),(1185,26599578080272879938953242),(1188,139101174431901),(1189,139104396075221),(1191,132505111371945),(1192,4169450606599229530182),(1193,1843281),(1194,10551929453568162258970),(1198,13208413754460270772294),(1203,3579060207452397232153),(1204,11437373169657520209951),(1205,36573843362462369485094944),(1207,106115422896285),(1208,12013789331),(1209,12322934004627232448591),(1213,596758433233301074223644999712),(1214,128657894359136),(1215,1540287703315832911),(1216,299615645461932311582263738393),(1219,837768498281513075),(1220,47153494062834282639663137),(1221,4169450606598088679494),(1228,118208171483271),(1232,1657421977235554384),(1233,34156139337730741036646417),(1236,139104396075189),(1239,13892837519),(1245,132506990485680),(1246,129758144512187),(1248,123616834470152191827386402),(1251,10551929453568162258958),(1257,34156139369260888915304480),(1258,12987052816778589241376),(1263,1026944424058912921),(1264,702645114417717281),(1265,134703127953589),(1266,1139540461050364085),(1270,819742553087795254),(1273,129205167079599),(1274,869290946491195534),(1277,12550840490),(1278,819754099772031030),(1281,1040428282691068039),(1283,129205234262191),(1285,16980025523),(1286,1085463728604979342),(1287,14362820694),(1289,15101190289),(1290,106114684625049),(1291,106114214731921),(1293,106115020071065),(1294,869294795520090166),(1296,8412526041763293757582),(1298,7121294492848293650486),(1300,1040428282691272873),(1302,1008923974476701785),(1304,16645005492),(1305,711654512695975969),(1308,9150670557278186627245),(1311,67707778714526292569571424),(1312,14429708435),(1317,8486322025807343861928),(1319,10671538191),(1320,87421443252359),(1321,129207784546474),(1322,13577312602188029493265),(1323,15772115115),(1326,716156463526002742),(1327,7600896314770914394139),(1328,8855274911783164182555),(1329,138553499009120),(1331,596758434229920705695758803117),(1337,13892837526),(1339,8412526042313250930856),(1340,837768498281513018),(1341,96217938968711),(1342,96217938993287),(1343,842269349062525062),(1345,810742502202261534),(1346,864790096045736000),(1348,58034896418080613427060769),(1351,864791740279365696),(1352,8486466157489234174016),(1356,9335169526511208620205),(1357,1139539913509134509),(1358,1139539913509036205),(1359,102816082665614),(1362,5030631862445970944682165109637176),(1363,1139543212648366256),(1364,69520060742900351029821599),(1366,788217355763310608),(1373,11806974655895244832800),(1377,792729753027223687),(1380,11409866894),(1381,8892141388779454971934),(1383,13577348635934797389872),(1384,8892141388778314014750),(1385,7969898747490334834833),(1387,139100771664029),(1391,126456320385126),(1392,1085492869623120084),(1393,1139544862318485692),(1394,11806461178467179749408),(1396,138550948642846),(1397,9150422813659485626426),(1399,9150404801458388541468),(1401,1117015867252736089),(1404,1080981022584717456),(1406,8634085150470546735193),(1410,7121294485151041167390),(1411,9187347845151808798750),(1412,127004197142558),(1413,128104850071694),(1414,91819892392071),(1415,8855364996965891448886),(1416,7121262966551994310710),(1420,15906324651),(1421,131953878524016),(1422,96768768458791),(1423,1080987619922919568),(1424,9298194954321929101383),(1426,76471679385112646035685406),(1427,1504255607157432334),(1429,76473450479738993033724076),(1430,6752296548333794738314),(1435,125359426797713),(1436,1116991675178483832),(1440,139104395681965),(1442,1062978719843836079),(1443,124806650757288),(1447,13872496542763753201720),(1448,123615100178952994481725446),(1449,788223404419457159),(1453,1085495068646301872),(1458,1053941280395296874),(1459,1026919682631098536),(1460,11812552846),(1461,702645114417979425),(1465,1008893188151312417),(1466,4543737650481146651058823999266847),(1468,11437373169657520111647),(1469,10671480967),(1471,1085463728873529489),(1473,12322888959833724805134),(1475,10671562887),(1478,11745353873),(1480,188022327369750),(1482,11812520078),(1484,125359426732185),(1485,125359426314385),(1486,1302663),(1487,13577312602188029632529),(1489,11812552870),(1492,1581239),(1496,26296202859679909463449626),(1498,11812397191),(1499,9335137998015349260457),(1500,15772123323),(1502,8670811983992216232071),(1503,1058448727910523015),(1505,15772115122),(1510,26296534923593984359268377),(1518,15906488491),(1521,123314123386407213708361757),(1524,138554572750960),(1525,112710479151249),(1529,8486367051903113371681),(1530,1860043276859138127),(1532,113643491624268673533354039),(1533,13208332681419566997542),(1536,7969952807728763314312),(1537,810742502202245148),(1541,105565599457344),(1543,6862891410292029530143),(1548,931005871798895159290219675704),(1549,1139535513248047272),(1550,842266598605668486),(1551,136355146842232),(1552,128655343992862),(1555,15704998013),(1556,16913350842),(1557,128655344189494),(1558,106115422920857),(1560,139101174407321),(1561,1135009372759752872),(1563,136351925076083),(1564,129203958857862),(1568,711654513232846881),(1570,9150422813660022513722),(1571,810742502202146832),(1572,8486367031562886520896),(1573,9298122867041077305433),(1575,16174817457),(1578,129205166981262),(1581,138555109081147),(1582,138555109621880),(1588,7121285482350571135129),(1590,9298194954326089850951),(1591,102264246001680),(1593,102264782872600),(1597,9150548933144977547322),(1605,188030850195478),(1607,12953460905),(1608,9150593984536695742522),(1609,842273747645841542),(1611,106114617516185),(1612,3210048751038095417358),(1613,1085468127255675049),(1617,58034269170230913495998497),(1618,76473450479738993235148974),(1619,139104865886443),(1622,1058448729051619462),(1625,31133418919791602235465760),(1627,34155954870290006558760992),(1630,113262180851790),(1631,1008889889078911009),(1637,8634085111984552419361),(1638,8634085138376321482785),(1642,8634085138375918829601),(1644,7600923336367873310753),(1645,1139543212648112304),(1646,16174686353),(1647,16174686377),(1648,67706967188404633487999009),(1649,1085463728806281351),(1650,106115422740637),(1652,12953550993),(1657,8264961087019841667105),(1658,139104396075196),(1661,10551893412126692392977),(1662,10671538321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29746798a1d0e39 0x33cc38e41658236 0x5940628b1102b6 0x29402f805713be) (w 0x56e01e8729013e 0x1b5438e8a5119e5 0x15c09e80c10646 0xcac38e413d807a)) (q (w 0x4f408d8a5d19e6 0x26e04d803d00ae 0x26c49d8c01078d 0x26e01e87290712) (w 0x297209ec2ff1621 0x4f438e8cf3107e 0x43601e811b021a 0x59638e815f19e5))) (q (q (w 0x2e6c08680c51622 0x1ca40ad809b013a 0x1dc36a409d807a 0x285c512407380e6) (w 0x1cc679871d0646 0x2e6c04e80970182 0x26c0a08729007a 0x2fac49d4077807a)) (q (w 0x29c09e813e812f 0x285c107409b807a 0x1c7404d80930646 0x297436a809719e6) (w 0x49403b803d0e52 0x14404e811b004a 0x2e6c6794093813a 0x29c588871d012f)))) (q (q (q (w 0x31403b872900ae 0xf404980c100e6 0x1e437e4077813a 0x24c06080770daa) (w 0x52203bc03d013a 0x46401e82bb144a 0x25c08a815c8127 0x26e38e80770e52)) (q (w 0x26c159805d0125 0x1b52049c077007a 0x297408e80c114a2 0x25c01e80570126) (w 0x1ca402e82b30e3a 0xf204bc077007a 0x1dc08780970282 0xf1c0b08cf28137))) (q (q (w 0x31c04b8729013e 0xf4049809b023a 0xb040eb80a6813b 0x1cc6798391078e) (w 0x1dc3948313013a 0x3040638279012e 0xf4049809b023a 0xaec588820c812f)) (q (w 0x26c13c80970e3a 0x1de01e80770126 0x4fc06380610675 0x502030c03d0e52) (w 0x33cc03980938182 0xf40308a250e3a 0x1c744f68cf280c3 0x27f4062813f05fe))))) (q (q (q (q (w 0xe401d803d00c2 0x1ca45cd80770122 0x1863948b9a8077 0xe401e8a2502c9) (w 0xe6030803b00ee 0x31408b8b110645 0xacc191403b807a 0xec0a4805d0132)) (q (w 0xe41bf8cf30e3a 0xe601e807700c2 0xee193821f1449 0x8241944061807a) (w 0x18415983030292 0xa043924061807a 0x1ca4030871d0316 0x1bf2030c0390c9a))) (q (q (w 0x29f437e40738b42 0xf403080c10daa 0x117c392407380e6 0x193403986b102ea) (w 0x46401d40778072 0xe4039829500ee 0x48201cc03d00c2 0x2c4419c82c505e2)) (q (w 0x62438e81870c9a 0xe4337844b0e4a 0xca201dc095007a 0xf40c4871d05fe) (w 0xee01d80390cde 0x1c740c38a1d0c99 0xec01c866f0312 0x1bf201cc44b0e4a)))) (q (q (q (w 0xbc416a403b8922 0x18654c8032807b 0xed42f683c507a9 0x159c10389bb0b92) (w 0x1ce26282f3035a 0x18403bcb41007d 0x25601480728123 0x25404884c514cd)) (q (w 0x1cc03b81ab040e 0x2dfc01940778066 0x1a4c0c1873e8123 0x78c52540958e6e) (w 0xa943254097834a 0x26e0e388188133 0x27615b82bb0015 0x3e4218175001d))) (q (q (w 0x2a0a086cce10065 0x3dc51f4115992e 0x45e62086bc81ef 0x196433d81790d35) (w 0x60432e411996d6 0xc043d1413d8d42 0x5063128865192e 0x18944328c971649)) (q (w 0xfc43441498066 0x1f9432085f30446 0x56e22a820b0072 0x2004326823b0df9) (w 0x21a4659839b074a 0x994395812104e6 0xe422a815b0e5e 0x1c920adc20b005a)))))) (q (q (q (q (q (w 0x11240ad81658896 0x210a0adc20b005a 0x20604080851512 0x70a01ac0350235) (w 0x2f44f9411b810a 0xbe40f6811b183a 0x46e01980290a46 0x30cc2a289bd0f6d)) (q (w 0x6a437d847d08f2 0xca0b3c1af035a 0x21540b3418181fa 0x155c1128ae482cf) (w 0x6165c680328307 0x210a0d4c1671735 0x217429a41ab9946 0xb820d7c409035b))) (q (q (w 0x184c26a41c388c6 0x78e15787e0838f 0x19c2007c00f0be1 0x982104c6b302e2) (w 0x83600e8c291416 0xbfc181819d0015 0x59c401805b027e 0xc08081050222)) (q (w 0x764195405b9752 0x2ea400181010226 0x4460b385cc820b 0x4040898105064e) (w 0x272082cba90006 0x404082812500b2 0x59c02d8ba90006 0x116022832280b3)))) (q (q (q (w 0xc8c0228c8f0015 0x40402c80c5021e 0x1160b38ba90006 0x2ea4001819d0201) (w 0x14a022c0450222 0x20f453b405382ce 0x12ec49b405982ce 0x16e0ee824506ca)) (q (w 0x1faa04ec1670675 0x59c40140c582ce 0x4160b388288203 0x229a087c1671219) (w 0x59c1e2411182ce 0x4960b3843a8227 0x2a006c1670019 0x59c003400b82ce))) (q (q (w 0x4fe0b383fe800f 0x18fa0ecc167086d 0x59c17b41dd82ce 0x87e0b383c6841f) (w 0x29da112c16715c1 0x59c5b3428182ce 0xace0b385ec852b 0xae215bc1671441)) (q (w 0x59c59b42b982ce 0xb560b38846858b 0xa1a0fbc16703ed 0x59c16c428782ce) (w 0xbde0b38b9885b3 0xd720cdc1670335 0x59c07c430182ce 0x1360b3804c81f3))))) (q (q (q (q (w 0xf219cc1670705 0x7cc15a403d82ce 0xc2c085416792fa 0x200215ac37d0212) (w 0xe6c40989a91596 0x106c14f845b0d9a 0xf2c13a85408617 0x1dac0708c8a84eb)) (q (w 0xd7625582ee8677 0x8e464b8a1b00b1 0x2b9416e8cf486cb 0xb741f7809886f3) (w 0x12e42708cf50926 0xdf62a582648133 0x13620d804d0ed9 0x216c46c86291029))) (q (q (w 0x1d44152804d080e 0x14543bc832d049a 0x1ce413285210ed6 0x1361ae877306fa) (w 0x1341aec5430ef5 0x9ec329404d84ca 0x1214036839b0926 0x20ec3048395071e)) (q (w 0xcb40708c8b0bce 0x1343b8876b065e 0x1ce42a3877a84f7 0xe6c2498597104a) (w 0xdf624281b300ce 0x18241488395071e 0x17ac2f385b51076 0x1dc4197832d1916)))) (q (q (q (w 0xdf4245437f809a 0x20ec3048395071e 0xdf6197832d0bce 0x584042825b0b71) (w 0x1adc1b4837f019a 0xa241b9876904f6 0x152c13dc20b009a 0xd7618a835c86ff)) (q (w 0x9ec176837f0e72 0xbb41ae427b809a 0x9ee13d870286bb 0x32641ae820b0ed5) (w 0x1fc5ad86b703fe 0x2214525887500ce 0x134144832d11ae 0x34108407f83da))) (q (q (w 0x76413a8273000e 0x1dec0f6836d03b3 0x7b408f84668423 0x9d40fb821084eb) (w 0xa9415187790cea 0x8bc11c82350ea2 0xe34381836d00fe 0x1fe13d804d0512)) (q (w 0xa8c3bc81d90ce9 0x8d425d8751054a 0x137c3bd822f0472 0x7b413d882509ca) (w 0xa9446f877883b3 0x47c11c8b450ea2 0x7b40268289110a 0x322c1ae820a823f))))))) (q (q (q (q (q (q (w 0x1764303848b0516 0x47c0ec839b071e 0x9ec197832d06fa 0x1da4381804d0ee2) (w 0x1d42026c03f00fe 0x1343bc82a50592 0x136381827b053a 0x13400e802904c5)) (q (w 0x1fe4ae8778809b 0xcb413282730ee2 0x6a433a411f865e 0x5bc0ecc6530eda) (w 0x1db20b7c17302ee 0x101c209841b08be 0x1fa0fbc76b065a 0x2e442f3860904e6))) (q (q (w 0xcbc1968881019a 0x1dac02687750ee2 0x7da03fc7030416 0x7de3bc895d10e2) (w 0x1dd4197832d007e 0x182408f4211809a 0x1fc35b833b0bce 0xdec02687750416)) (q (w 0x322c25686b680ff 0x84208fc7030676 0x1dc439c854b0416 0xe6c24a898a8423) (w 0x43c28b845d0ef2 0xa45a2836f096a 0x1dd4196820b05da 0x1c0c3b48771009a)))) (q (q (q (w 0x257428b8778821f 0x1db43f285d90c0e 0x1dc4197832d021e 0x1fc3b4804d0eea) (w 0xc6c0fb410f8422 0xcb43b985450ef6 0x7de0268775065e 0xe3c1d3811f0ca5)) (q (w 0x1dd419685dd0bd2 0x43c03f8769009a 0xda40428020823f 0x17642f2833b0d6e) (w 0xa242cb8067072a 0x84403f87690e06 0x182c24581b3021e 0x1dc4196832f023e))) (q (q (w 0x15142a187730043 0x1dc401081f6810b 0x342dc4021821e 0xaac3298bbd0466) (w 0x2a6c25a82191142 0xa45a2837703da 0x7cc3a8802105da 0x1de40d980850ef6)) (q (w 0x182c30d895d0916 0x1fc3b48211023e 0x1dd4197832d0ee2 0x762010c703009a) (w 0x20ec151806d0fca 0x17ac2f382171932 0x1adc19d80e102de 0x1dac0f9811b0ea2))))) (q (q (q (q (w 0x840268775065a 0x1dec01085210e06 0x1ce401481ed0a86 0x1da2026c7030a96) (w 0x994014804d06e6 0x6f438f40218042 0xa6443e404d8042 0x12d43ba826b0442)) (q (w 0x23843b88b45062a 0x7b428c85230ef2 0x150c01487390ef6 0x1c7c02687030a96) (w 0x86196832f0042 0xd6a026c1bf1959 0x6a45c6867109b6 0x1fe01f8c370a96))) (q (q (w 0x31bc03f835f080d 0x1fb42f48613173e 0x12541a084890c16 0x1cdc2928c37141e) (w 0x6cc026803f197a 0xd0a03fcba90a96 0xfc24084cd0086 0x2c645a94085820a)) (q (w 0xb7c12c8561163e 0x57a087c0050a4a 0x5dc0c5835b155a 0x1cdc1a1835f196e) (w 0x43c507803f0a96 0x32f403f84cd000a 0x21419f85251752 0x19c4a985d6810b)))) (q (q (q (w 0xb74192410f8442 0xbc66c8357063e 0x43c3a98cad177a 0x9c567861d0b8a) (w 0x13340e98ba90a32 0xbb45a284b50b2e 0x7b410c82210902 0x9a087c07f010a)) (q (w 0x195428c89a30836 0x1dfc3be8cad177a 0x2b5c2928ba90d2e 0x2d1425a84cd03a6) (w 0x47e0f682190442 0x175c1f680790e2d 0x19c110810f023e 0x2d142cb8219096a))) (q (q (w 0xddc03f808503da 0x1fe24082ed099a 0x1d22042c2b309c5 0x1c44169407580ea) (w 0xa403f8074821f 0x1d656f83490a96 0xca08fc2f90065 0x7b41b1416f83a6)) (q (w 0x149419f83e70052 0x13ac2d7418b8066 0x3440b8862b08ae 0x2c2c44b41d3854e) (w 0x1b4327823b154e 0x12e42908373197a 0xfc033818b0a96 0xf9c36c41d98052)))))) (q (q (q (q (q (w 0x152c1198ac303e7 0x7dc47582b683ef 0xdcc65e806d0c9e 0x62c2368a9d00ce) (w 0x152c52786b30052 0x84658c821a83ef 0x37c30e85c504f9 0x88411b8acf1816)) (q (w 0xfc61b86b30422 0x2b7c2a582510d26 0x32f4036864f096a 0x149429081f706e6) (w 0x76458d802900ce 0xcc2a58a4f0d66 0xbd45ee836283b3 0xa41b9818b066a))) (q (q (w 0x14941b7811107ce 0x44601481d90a2e 0x44401480b91785 0x74e21381d28173) (w 0x2e605c854b03e5 0x11720ecca0b0491 0x7f405c41f3843e 0xa820fbc0290222)) (q (w 0x845a8857504a6 0x845f181d283fb 0x1cfc12381f28423 0x193c1a781fd0422) (w 0xdbc036806f013a 0x31cc65e869307ba 0x1d0412884990d66 0x7dc01f8c370dae)))) (q (q (q (w 0x3fc07d80f306e6 0xa408880b90022 0xa41bb818b0a96 0x2a7c4fd82b68023) (w 0xa5205cc1ed11f6 0x69405640ff8402 0x2de402380b2815b 0x16d44aa89c70526)) (q (w 0x1ad2059c0210afe 0x684339865102da 0x6860c5820a8223 0x6340c88bfb0dd1) (w 0x6462918498831b 0x2e20d2c41d08b5 0x2f0a0f9c9c700ce 0x2f0c04141df83be))) (q (q (w 0x96c58d8083817a 0x2e605c803283ef 0x18ea056c22b0159 0x842b441fd8042) (w 0x84601082e28403 0x210cc02117c5 0x840aa40018042 0x6e010801a82ab)) (q (w 0x4ba0e6c0210399 0x8415a412f8042 0x86e53f80328043 0x1f210fcba9151d) (w 0x24022407d8296 0x11603e81168013 0x16203ecba91045 0xcdc40c4059992e))))) (q (q (q (q (w 0x38442b8954822f 0x861538020848f 0x9263cf8c4b04cd 0x94e3cf868901aa) (w 0x21ec53e85a11081 0xba2129c2530066 0x1e7c12986cd01c2 0x9ae28c81e284a7)) (q (w 0x2e0c32085f31012 0x23422a86cd009e 0x2ea43b3879f074a 0x116a027c2530e6a) (w 0x115432085f304d6 0x2345278b82811b 0x94c39a879f074a 0x9ae066808d809e))) (q (q (w 0x9ac12480ed0119 0x13e1298735009e 0x962046c0791419 0x148c03a40ed963e) (w 0x329c19f4249837a 0x9260de85190492 0x326c143810f000d 0x3b2087c1bf06a2)) (q (w 0x7b40de810f0a4a 0x9403c80870492 0x165c19f4025800a 0x1d203cc1bf004a) (w 0x1d2043c5670972 0x2ea4043830d1352 0xc45f82510a46 0x6fc012859700f2)))) (q (q (q (w 0x732001c033037a 0x42c055840b002e 0x16cc2c385950bd2 0x200bc0d112d2) (w 0x11c08580ab0026 0x1e2c15386768003 0x961228a148027 0x286c41e8c97188d)) (q (w 0x1b340bb8766808f 0x21e20d844080f3 0x9c2055c613099d 0x24f2076c6830396) (w 0x2062087c2a701a2 0x7fa0dfc22d0456 0xc413c41cb8466 0x303c35941cd81e6))) (q (q (w 0x43622a810c83db 0x8b6178830715d1 0x4360b88c41021a 0x8ce4cc8a4106a9) (w 0x9264a482bd0519 0x2daa129c20b0316 0x5f408682530466 0x2dcc4958b06821b)) (q (w 0x8cc22180328467 0x942119cb731882 0x2ab40194253858e 0x61c520815f04b3) (w 0x11540b8810d0466 0x19ea086c455047e 0x1a407b423383f6 0x117c07bc10d02ba)))))))) (q (q (q (q (q (q (q (w 0x31423080f6847f 0x3de07b823f0856 0x8fe178830704a9 0x311c135c27f0285) (w 0x8fc19483270462 0x434119883d02da 0x5b607b8053101a 0xc9c118826b1505)) (q (w 0x5b4116883d0652 0x5b607b8053101a 0x82a116c2f1140d 0x59c116873f04a6) (w 0x3dc086816d008a 0x10d422f40f78066 0x3da0b3c0f7021b 0x164019416d942e))) (q (q (w 0x63c07b832905fe 0x8ce1408032845b 0x300c541816b0f45 0x2cac46582ec847f) (w 0x8b40b6823e84a7 0xdc43d3416d82ce 0x5b4182818a845b 0x63c48d820b19d2)) (q (w 0xac450d80f682db 0x1a0c7c16702da 0xd607982d9006a 0x3a020c1ff0081) (w 0xac407b80e90012 0x2c12004c16702da 0xac418182bb16ea 0x5b402080f683ff)))) (q (q (q (w 0x50a004c00902ce 0xac407b800903fe 0x260c7816702da 0x3dc004883d0069) (w 0x63c0b3816d0562 0x6fc01940098066 0x1c005800e806b 0xc0c01a83228017)) (q (w 0x24060818f0016 0x59c0b680f70562 0x3c0ce80f6801f 0x2c41e8032801f) (w 0x24060800f0576 0x5b40c782b101ee 0x325c4c3400982ce 0x82c01980fd10ca))) (q (q (w 0x68407b80091862 0x3ec5bd81608013 0x17c057809e801f 0x1c1a588a8806b) (w 0x1e02f805d013a 0x145c0eb85250581 0xc40e68123014e 0x2062020c0f30012)) (q (w 0x3c004804108c6 0x10600780090386 0x17600780090385 0x48c08e80c7000d) (w 0x119440c8031039a 0x24020805d01e6 0x118c0da4007801e 0x1e0078009000e))))) (q (q (q (q (w 0xd2020cbf30f49 0x4040da88190062 0x1c0078009086a 0xd60298110800f) (w 0x3c004800705c2 0x4440868818800f 0xb8202ec00f0012 0x2402e803100a6)) (q (w 0x2401a4053801e 0xca01ac10d001e 0x145c16081d71586 0x3cc09181cd0a4a) (w 0xd440c82e100a6 0x312029c009001e 0xd41708053085e 0x1e004800f000e))) (q (q (w 0x572007c0790f5d 0x1c310817b01de 0x24744f040359482 0x194201ac0351062) (w 0x20c40fd8179123a 0x2401a86950dba 0x118201aca41000e 0xd441889230672)) (q (w 0x204019403587ba 0x1a4c0b486b280a7 0x9442a5809480bb 0xd601a80090416) (w 0x9442a5805d1815 0x2401a820b00bb 0x62a03cc2d7006b 0x6d4105807905fa)))) (q (q (q (w 0xd42cd80350012 0x1e404981aa80f3 0x240da82e1000e 0x2b4c1ef809c80f3) (w 0x6ac08080e90182 0x206403c805700be 0x1c00482e1036a 0x1e01a8181020a)) (q (w 0x26672891d0279 0x18d40ae80eb0d01 0x3394350800902fa 0x26014801d04be) (w 0x2401ac97100f9 0x285c5b24009803a 0x1974340892b1436 0x1b14116817502e2))) (q (q (w 0x152004c4550012 0x332c0f0825f173a 0x243af8ccd19aa 0x2622a801d0052) (w 0xb1c00e887b00f9 0xc041188b6480ab 0x1d1c0198c2d0092 0x8c4634404980aa)) (q (w 0x80c0258b6503ea 0xbc40e282d7028a 0x11443508c2912de 0x2d92025c0290aa2) (w 0x2ec0198865192e 0x12e02587d50052 0x15620d82730fa5 0x2422b84390be5)))))) (q (q (q (q (q (w 0x2ea439680e10096 0x1ac3cb80490d8a 0x1ac3cb802900aa 0x115428b8afc8093) (w 0x12434084270fa6 0x124c2c081a68097 0x18a40d285350736 0xa3c2d9884f106e)) (q (w 0x24105879701aa 0x6e43e982a70096 0x2ea439680490d02 0x99400e824f0052) (w 0x24ca004c0330052 0xa9c00b810f025e 0x1b5c3a080a903a6 0xd0c65e849906b6))) (q (q (w 0xe6c4bd40178a96 0x12e18a80328093 0xa4422b80150041 0x16242da85f30216) (w 0x259c2f5885b025a 0xca00ac4a11286 0x15ac48f402183e6 0xf0c3f781f280ab)) (q (w 0x4d422b40578066 0x16242f981090002 0x542f5885b0afe 0xa9c2508943111e) (w 0xa7c01e86668003 0x794010858f0be6 0x1a245d4866f0d0e 0x1fc01940158cd2)))) (q (q (q (w 0xf65d480ac8043 0x8bc04b405f8066 0x2e006800a80d7 0x325c04d82b1107a) (w 0x73c1848ae280f3 0x24e11d80848103 0x25e070815b0e41 0xc7c18e822906c1)) (q (w 0xe940438cfa813f 0x193c2c78cfa810f 0x82c50740a78b76 0x1c82057c0e1015b) (w 0x3063a9878b06f2 0x272062c2a51761 0x31e1a98cdb1296 0xa6c03b89a914f1))) (q (q (w 0x152c19f80e98066 0x9045db8a7881d7 0x2ce2077c0771352 0x20dc4ea40f38536) (w 0x6e1d185c30036 0x8042fe80710859 0x4a409383db0422 0x109410c40f78272)) (q (w 0x176a07dc4a9127e 0x3dc07d821100de 0xb9411389c10ade 0x1be572832105ce) (w 0x37c12886930036 0x12ac2a885230e36 0xe8c3a686d70e82 0x3ac3a4873b0e7e))))) (q (q (q (q (w 0xdcc132854b067e 0x3ca075c2651816 0xcc62d80771352 0x3bc05340f38e9a) (w 0x1c6c070833f06f2 0x14840798a0f0e76 0x65a053c54b0a46 0xcfc07081a915d6)) (q (w 0x37c070823d0c9e 0x152c39d87490e36 0x29c61b8521141e 0xdcc13280eb0a46) (w 0x172053c2651816 0x29e13280a70296 0x3ae0a5884b022d 0x3be13280a70051))) (q (q (w 0x44206ec0dd02ad 0x30a2079c2d51426 0xe9444340f784ee 0x14943278c9100da) (w 0x1c6c10981c1011a 0x152c39d874d0e7e 0xa407782ed069a 0x193c0368b26811b)) (q (w 0x16ec32080c70476 0x1cec3a6873f06f2 0x3bc176834d011a 0xa41b980290a96) (w 0x1d603a8032811b 0x1d438d80df00dd 0xe8c12886930036 0x30dc25585510e76)))) (q (q (q (w 0x2343a486d70e82 0xd0c2a5837301de 0xc32037c33f0052 0x26a467a890f0a1a) (w 0xa0c5ee8216811b 0x18cc019807f0932 0xdcc2a580a31832 0x159c56f8b1b0052)) (q (w 0x1fe19f856509f2 0x187409b8583011d 0x8a452a80a100da 0x1fc0d4864f074e) (w 0x1a4c16e8567096a 0xcfc1b9873b04a2 0x2c6c24a854b0052 0x12fc29a406d95be))) (q (q (w 0x17043fd889f169e 0x1fe24a831d0b7e 0x1b403f807501bd 0x2b7c19f808d1636) (w 0x30dc014854b04a2 0x2a12036c06f01de 0x1b4605406f846a 0x159c175856480db)) (q (w 0x1b40de407f85ba 0xf5c0a88938811b 0x1592047c41b0746 0x2b9400e82dd052e) (w 0x38420d80bf06f2 0xdbc09f82248143 0x28439f82770496 0x28638d8a0f0e9a))))))) (q (q (q (q (q (q (w 0x28e070841b035d 0x19c41e481310c9d 0xdcc069820f0e76 0x28c39f827706de) (w 0x37c0508749092a 0x82c507808d0e36 0x3bc3a6874f0e8a 0x336c10740a180da)) (q (w 0xaa465240a386de 0x2fe25c88d90ace 0x297c3518341011d 0x239a047c14b1132) (w 0x2bbc34880c7815e 0x8ec00f882a81a7 0x2fc04b8221046a 0x283c10683730146))) (q (q (w 0x64c10586cf04b6 0xa94063401f8296 0x25ca063c7e10242 0x6a42f387ad1076) (w 0x7a41a08663081a 0x2f34070878b0d0e 0x307c3ec873306e6 0x2c3c4ea40fb8f96)) (q (w 0x216c2e285f315ca 0x3f620d81d50bd6 0x1cb40d382a512d5 0x3f620d80fd06e6) (w 0xdcc04b81b702c9 0x283c07d80fd041a 0x31c00f820b04b6 0xb3c166808d01a6)))) (q (q (q (w 0x52c050854d0256 0xd6200fc06d01de 0x8ec04c40a1875e 0x34e30a8502818f) (w 0x2004042811307a9 0x3ee25c82f319b6 0x1b41058065141d 0x23439980ef0f96)) (q (w 0x3f6049803280cb 0x12e417980650486 0x1961c6806d183e 0x25c395836702c9) (w 0x16442f2838d06f2 0x163c2dd820b141e 0x40613b80ef00da 0xe3403680970159))) (q (q (w 0x42e0578c2a8213 0x19408081530212 0x196046801f00da 0x40660f83730f15) (w 0x312060c3730181 0x30400e8c2b049e 0x1b4080820b141e 0x3161b980968183)) (q (w 0x42c080c20b141e 0x3042dd858f02a6 0x23400f806d00ca 0x1ccc1a0824680cb) (w 0x7c04680ef0f96 0xd9c11187c68183 0x1fd406941098836 0x27a085c73f0e4a))))) (q (q (q (q (w 0x1cbc337807f0352 0x9a44e0407f8e56 0xc843a087490b3e 0xa9457280d31762) (w 0x424085861700fe 0x16ec2f9818d0182 0x1fec2f28607113e 0x54c2c885930b1e)) (q (w 0xe341058a0f012e 0x1b4046801f01de 0x34a032c4ab00ca 0x1c8439d84a5012e) (w 0x82c507837300da 0x1b4046801f00ca 0xa945d88a0e80cb 0x74615820b049e))) (q (q (w 0x2bc069407f983e 0x1d3c3f08735054a 0x7c046807f00ca 0x1b4105401f80da) (w 0x14bc0c1862a80cb 0x1d3439f8c9100ff 0x248c04e409f941e 0x27c613836f0496)) (q (w 0x1c6c036801f00ca 0x7c2a3808d01be 0x2fc367806e803f 0x4ac34a80810146) (w 0xd9c056406f8e6e 0x4040a985910bca 0x151c3b3806f011a 0x3bc3ae87650e6e)))) (q (q (q (w 0x7c3a9875700da 0x1be20d8cb280db 0x7ac0378065141d 0x1d743b2875300da) (w 0xdcc00f875701de 0x1b60de809680cb 0x7c064810500c9 0x51c17982b2803f)) (q (w 0x17bc1ca40658972 0x30c1a0814d029e 0xd04206408d800e 0x1c061814b0082) (w 0xcc0e580a4812f 0x17ac2bf815900ce 0x20641708031012e 0x1b406140318296))) (q (q (w 0x13e412e406d800e 0x12d43fd86130ac2 0xe3c4c585d90c82 0x23403680310736) (w 0x1c061877f0682 0xddc0d580d70082 0x1943d487f304b6 0x2240c9870b0f46)) (q (w 0x174531897d1032 0x3bc00f81770296 0x7c0bb897d06e6 0x2be41b7809c8063) (w 0x10607384611246 0x3ac020824b0589 0x5cc0a5803100ba 0x52c01880f3003e)))))) (q (q (q (q (q (w 0x1945424031803e 0x184a020c6cf0326 0x1582032c41b17ea 0x12d400380c30c7a) (w 0x7ac24a8065099e 0x151c00780410ec2 0x1d4c548805d0192 0x3bc3ae80890e6e)) (q (w 0x1d5c20d814b1032 0x1c06180310eca 0xdcc064400f803e 0x2aa007c031001e) (w 0x2741798bf5096a 0x117c1cd841306de 0x151c3b384611246 0x1d8424a805d0192))) (q (q (w 0x1c061875301d6 0x3bc3ae87650e6e 0x3c0a5801f0062 0x52c00f800f01e6) (w 0x1cea00fc03f001f 0x1c406e403183f2 0x12e41b788d28083 0x8dc618828080bb)) (q (w 0xd0a036cc9710ca 0x14845074071820a 0x1b4637408981c2 0x3244043801718e6) (w 0x52c5d48521141e 0x152c019833f0e9a 0x32f408280710112 0x244be401784ca)))) (q (q (q (w 0x11e02386428013 0x2ea424c803f002d 0x5e132837b04ca 0x1b645883650d21) (w 0x52c39f825103d9 0x8ac04d800a80e3 0x21e1958231046e 0x5e00b854b00e1)) (q (w 0x325c00582370501 0x5a005c83d1436 0x2c019401781f2 0x22038c1ed0412) (w 0x5c13240098a9a 0x2265d480f6802f 0x1b82046cc970f65 0x28c42b24097992e))) (q (q (w 0x1a9c34383071436 0x2c841b5878c8137 0x283c01f81e306e6 0x1e2c20e8cb6813f) (w 0x26e1b987cb0136 0x2ae18382d10ac9 0x27c04d8373011e 0x23e507803f002e)) (q (w 0x23c53080ab0fb5 0x152c004814b0416 0x1a6a047c12b0a8e 0x4ac0478a630156) (w 0xdcc257408f8a96 0xfc1fe8c5d06ce 0x27e1a0838e8137 0x1f2c1b989730f15))))) (q (q (q (q (w 0x24b2055ca0f002e 0x283c01f80ab0836 0xdcc1b387868157 0x20ec05587c70fb2) (w 0x25542c885930bca 0x5c1058a0f01c2 0x50451640ab807e 0xafc1a0865910b2)) (q (w 0x2b41b9877e815b 0x3844aa85931076 0x1eb4531820b141e 0x5c05587a50f52) (w 0x2c3c03740ab807e 0x1ccc50783730e42 0x2ac39587250416 0x2ea42a5803f011e))) (q (q (w 0x23e0198009002e 0x1a9a023c0470561 0x2ae01f8c5d050a 0xc1c14082bb0089) (w 0x8dc31280871236 0x102c1d18860810f 0xdcc20d8c6d095e 0x11c055808717d2)) (q (w 0x52c0ba816b02e2 0xe400380c301c2 0xe600b803d1752 0x298c043807916e5) (w 0x5c0a5803d0072 0xe6004808f0066 0x1e65d4853d0585 0x52c5d480e100d9)))) (q (q (q (w 0xd94000801480db 0x31b412b86f9055e 0x52c05181e718ba 0x242a3803f002e) (w 0x283c095806d0472 0x601c854b0416 0xdcc00080a30241 0xe411c80091752)) (q (w 0x2ea406240018a96 0x26a00ac20b141e 0x283c00b82390146 0x16442f2806d8416) (w 0x152c000801502a6 0x601980390012 0xbcc11c809300b9 0xdcc01980158972))) (q (q (w 0xe4004854b14c6 0xc3c02c8688811f 0x11c194891b010e 0x5c0a582391472) (w 0xe40048547007e 0x23c000817102ea 0x2c0f640018066 0x32a005c73f0412)) (q (w 0xf7404e86d9006e 0xddc1b7840f07ce 0x1cec09d867104a2 0xfc3a6874906e6) (w 0x33439f80170e8a 0x438d80e1141e 0xde00083171752 0x2ea416180110345))))))))) (q (q (q (q (q (q (q (w 0x5c1b9873b0e7e 0x24e201cc001007e 0x82c5078c910682 0x1cec01880370072) (w 0x1d143a4873f06e6 0xde000803f002e 0x7405d825b04c1 0x2ea401b8c290052)) (q (w 0x40a5800a806f 0x225a005c0370066 0xd3411c805d142e 0xfc176833f0972) (w 0x3443388317006f 0x2c5d4871b002e 0x221a01cc00106e6 0x8e400888010736))) (q (q (w 0xdc1a68079188a 0xfc39f82ed067e 0x2c7405940378e76 0x283c0ab804100ce) (w 0x1b42f5820b0afe 0x1cfc5d4871b0472 0xdcc01b80390e76 0xcc00b80010016)) (q (w 0x439f814b00e2 0x60828ba901ee 0xa9c005c1ad04e1 0x41b98c20802f) (w 0xdcc01a801c806f 0xc641404035806e 0xd3411c832b1236 0x41ad40378a7a)))) (q (q (q (w 0x184453e86828073 0x6744c3404183ee 0xcf409d8c731862 0x32f456f8b1b186e) (w 0xcfc1a18035007e 0xde03b8036808f 0xcac5548b9d0329 0x1665d483770472)) (q (w 0xf411c82b90655 0x1b452082c280db 0x11c01c803300b2 0x1ec4fa40479752) (w 0x1b61b4803280b3 0x1022038ca7d0c4d 0x17cc42d815d019a 0x32f458d835f0446))) (q (q (w 0x148450785150072 0xe61a18035008e 0x306c5a389e315c5 0xcfc03b88cb006e) (w 0xde01480470072 0x2ea411c8aa90655 0xca2023c0330073 0x8e401c891b01fe)) (q (w 0xf408a40398066 0x19a45748c310066 0x2c2436186b90276 0x1b2a03cc0010d8e) (w 0xd435e8079007e 0x2b8a03cc001006e 0x3ec15482451836 0x5603980151656))))) (q (q (q (q (w 0xd4000807915d2 0x325c3734073806e 0x1ee618809680f3 0x203c55281b300b1) (w 0xf403d86770026 0x1e1c3c58783092a 0x82c50780138066 0x106c5fa407b895e)) (q (w 0x236618808c810f 0x17cc42d808703b6 0x21e20d8ba90446 0xac13380590cbd) (w 0x10430880d514f6 0xf404381f70f8e 0xcc20d8ba906d2 0x1cc03d820b141e))) (q (q (w 0x1c2015c035006e 0x21ec01ec03306d2 0x82c5078cb315e6 0xac3e587d90746) (w 0xdc039807b1752 0x1bc507402b806a 0x2fa41fe83a30416 0xd403d802b18ba)) (q (w 0x1c22015c073006e 0x5a038cc3100f2 0xd04038867b145a 0x1fcc2a3820b141e) (w 0x298c3d2877f0f5a 0xd4015873f0f52 0x99401b8273006e 0x35449c4017806e)))) (q (q (q (w 0x944a781e50736 0x3174636841b0072 0x283c139826500e6 0xdc00b80150416) (w 0x5c00a8a63006a 0x5e0448035006e 0x1262012cba90921 0x21a2015c0171752)) (q (w 0x82c5078cb304e6 0x9945d4872b0e4a 0x1c843928b0f0056 0xae5d48017006a) (w 0x94c60d89e513f9 0x12e400a8025069a 0x4358853d111a 0xd401581211752))) (q (q (w 0x5c6158ba9002e 0xd6c58440179752 0x21ec53e81988057 0x125407640358b42) (w 0xd601a8032806f 0xca039c2150065 0x2cb401940799452 0x21e0f7803280f7)) (q (w 0xca044ca030065 0x338c019408f856e 0x25e2a980328127 0xca017c02f0065) (w 0x66c019409b850e 0x28e10e8032813b 0xca013c0270065 0x70401940ab8376)))))) (q (q (q (q (q (w 0x1ae0358032815b 0xca057c30b0065 0x94019404d809a 0x2ce0638032804b) (w 0xca02cc0590065 0x23401940418082 0x23600380c28067 0x20bc02281491465)) (q (w 0x1944a084b5008b 0x125404683730d72 0x1af436186cb0d8e 0x457480170002) (w 0x5c25c80448177 0x2ec57480010d7a 0x1acc004803f0002 0x1161a380098002))) (q (q (w 0x125411980651341 0x67461880710082 0x1544083887b007a 0x6141f68ba900da) (w 0x92408c403d80be 0x10401e80328083 0x4c02f808d030a 0x1140048017011a)) (q (w 0xc4458681988027 0x2448e80a300b2 0x61c12a40338026 0xcc01a8a6303ca) (w 0x4e0098009002e 0x2ea416183470029 0x4c0048017000e 0x16425888d2802b)))) (q (q (q (w 0xe419581d100b6 0x4c0048c4f008e 0x4e01f8045002a 0x234471807d0031) (w 0x2600b80090026 0x21ec5b58b871311 0xdbc031882716d6 0xd0c03481851092)) (q (w 0x4132833f06b6 0x241778009002e 0x401286b08013 0x608280091752) (w 0x232004c4bd019d 0x216c41b822312fe 0x125429a86290c62 0x106c10586ba8027))) (q (q (w 0xd6c1b986b90026 0x1b0c36586bd0d8e 0xa24000800f01b6 0x4007835a8027) (w 0x2043578098802b 0x2045688084802f 0x1ad435e80d91032 0x2bc01640198972)) (q (w 0x20dc35e80b30416 0x5c34583790b86 0x5425c82f30032 0x1b2c35a82890026) (w 0x3c5748001001e 0x2ed40b040138002 0x5e2dd83210442 0x660d982211729))))) (q (q (q (q (w 0x31ba012c0011815 0x94404a80a1030a 0x1cfc3a28749092a 0x152c01282a50002) (w 0x2c9a019cc370026 0x16ec32786410022 0x1d3439d83790166 0xa2416180070e7e)) (q (w 0x152c0198373004a 0x32cc1058754804b 0x1d5c0f5875304de 0x1b42019c0010eba) (w 0xc4467e8a5101ca 0x40c05086710c9e 0xc63a28031092a 0x16d440e80190641))) (q (q (w 0x25ac31982cb0b8a 0x82c016841b17f2 0x96200cc2a50512 0x1254050801904b6) (w 0x57c0094039854a 0x2dec12d85fa807b 0xa940188039007a 0xa2403680250066)) (q (w 0x1b42018c01306e6 0xd6432c403984b6 0x2bcc005403d87da 0xe2005c78f0cf6) (w 0xf4005831114a2 0x1fcc105878f0682 0xa9401887a50efe 0xdcc144806d0066)))) (q (q (q (w 0x5a018c013004a 0xfb4528803710b6 0x9bc105802d1966 0x1e1c3088b7b0032) (w 0x1d243d481f70f8e 0x9401982a50062 0x4c144806d06e6 0x405b815e802f)) (q (w 0x21ec02986d08033 0xc60c4826d170e 0x21ec42140338002 0x1fcc1a0800b170e) (w 0xcc3d287a90efe 0x1c0468019054a 0x1b41b98025002e 0x189a003c0130512))) (q (q (w 0x94036800b84b6 0x2e7400382890026 0x1c0440040078026 0x106c659839b074a) (w 0x43ae87570ea6 0x106c02489d4802f 0x82c04f802c8033 0x7f424984c8806f)) (q (w 0xe6c1cf882512f6 0x1dfc32c8341006e 0x20dc00c87a10f4a 0x16ec2e186410fda) (w 0x5c15283790166 0xb425c84ab06e6 0xa2401280070416 0xbcc07e8330802f))))))) (q (q (q (q (q (q (w 0x12e400b8025016e 0x14a00cc001000e 0x3f465f833110f6 0x400b801905e6) (w 0x9400980070972 0x24c4d4808e802f 0x1b400b800b16f6 0x1dc01280130512)) (q (w 0x40e44007800e 0x5e1a380128017 0x79200cc0070015 0x12bc1fe8981006a) (w 0x641528a6317d2 0x5e0038013002e 0x2c531806d0065 0x1c0098289002e))) (q (q (w 0x1fa005c00718ba 0x82a00bc02d0e7a 0xa2400b4025867e 0x643a78025054a) (w 0x8c0524017800e 0xe6c66e8311068a 0x78c0278cb304aa 0xff42578025005a)) (q (w 0xa241b980170a8e 0x298c00580070026 0x1b4018400b800e 0x4c00082890032) (w 0x2e0038a630016 0x414005800718b9 0x22f43684007807e 0x31bc18880870112)))) (q (q (q (w 0x6c19082210452 0x1acc12885430d26 0x1cdc06f87490e76 0x12ac3a0873f0e9a) (w 0xdcc2a58001014e 0xd6a005c289000e 0x4e0038001014e 0x15200bc521000d)) (q (w 0x31cc63d80a901aa 0x37c19f836f05ee 0x2c000874d0e6e 0x152c1448017005a) (w 0x5fc0c2864e8017 0x439b82510d26 0x2e2a5800b0026 0xcfc00580e9000d))) (q (q (w 0x994003400b8a96 0x1454003400b8016 0xa2407b40078016 0xd2401d4007800e) (w 0x1ac2005c015000e 0x40078007037a 0xea00bc00b0027 0x2c0038017037a)) (q (w 0x5e00384988017 0x29ca005c03f0015 0x664d7837500f6 0x400fc01f0d61) (w 0x7e28c801e8047 0x4c0038001002a 0x4e0038001003e 0x560de80070045))))) (q (q (q (q (w 0x4c00fc0070075 0x9603a80168047 0x6f400f4015802a 0xaa00ac015004a) (w 0x600a8001001e 0x400f85230029 0x3d40b14001807e 0xc4400b8091010e)) (q (w 0x1ffc0008cdd0026 0x337c475808e801f 0x12e446a805d00e6 0xcfc000800b00c2) (w 0x63ff800f05da 0x41400080070321 0x601181bd007e 0x13ec0004007858e))) (q (q (w 0x15fc00881548017 0x109430e8a910432 0x274c4a089510bf2 0x31243a987590db6) (w 0x1d5c38e81b50d2a 0x2c3b086b50eca 0x5bc25a8ad706e6 0x452b82ed137a)) (q (w 0x3e12680008017 0x2e8c05a837703bd 0x4cc1998b47191e 0x46000816f14ae) (w 0xdcc3f681eb038d 0x6c40d98221090e 0x174c24a8ac916d2 0x1d943ab875d016e)))) (q (q (q (w 0x1544007859d0ec2 0x1c0008a570956 0x4405b80b8800f 0x1e000800b000e) (w 0x1944110821f088d 0x2b45df8ba31032 0x1d5c3ae84950086 0x1c5d483d30eca)) (q (w 0xd8a003c00114ae 0x452b800b8106 0xa9400d8aba801f 0x82c3be40118d3e) (w 0x129439086b900ae 0x4e00083730626 0x1b1c07180570f31 0x4189872f0416))) (q (q (w 0x82c037802c802b 0x15c01640178746 0x1c9435e87f50416 0x9a00dc0010626) (w 0x5e0008015002e 0x1cac3e587b10021 0x4c00a801b002e 0x12ac2a88ad7036a)) (q (w 0x3c003831314ae 0x81416d40078002 0x295c007800702de 0x841e940078002) (w 0xe8c2eb40118002 0x88400887a50f06 0x31545d1837300ce 0xbb44de804d096a)))))) (q (q (q (q (q (w 0x400383d314ae 0x762003c007037a 0xbb40b782db017a 0x1c139800114ae) (w 0x2003c0070a32 0x714000400b8016 0x4e52b80008023 0x200ac2db0001)) (q (w 0x7c4000401785f6 0x7e08f80008037 0x2011c5050001 0x2f0c00040259772) (w 0xae1e98000804f 0x2016c04b0001 0xd8c00040318136 0xd60ef80008067))) (q (q (w 0x201bc16f0001 0x86c000403993f6 0xf603580008077 0x201fc1810001) (w 0x13400040418236 0x11e6498000808b 0xa2000c0b90001 0x98c00e4049800e)) (q (w 0x1e02480070097 0xa2024c0130039 0x124131804d8026 0xb40c582c28093) (w 0x2f4019402d85da 0xb60168006809f 0x7745d180b51871 0x54008825b013a)))) (q (q (q (w 0x124003803d005a 0x67a016c029002b 0x2e8c5b480b500a2 0x4412d809d03ba) (w 0x12400a802d003a 0x9a008c007007a 0x3c1394015809e 0x4413980290022)) (q (w 0x9c0228030801f 0x1c008c0f10026 0x5c0114007801e 0xfc161400f801a) (w 0x2dec0004017800e 0x12c011c06d006a 0xd200bc007002e 0x1e9407880210036))) (q (q (w 0x64008802b0086 0x4600b8007005e 0x1c00980150045 0x1c0dc8010800f) (w 0xea003c0110a32 0x2e161800b07ce 0x2c002804d0065 0x7413180268017)) (q (w 0x2e00582630016 0x4c529812508bd 0xbb400580070052 0x72005c00b04e6) (w 0x1440234011804e 0x1c0018001004e 0xe00580f10016 0x1e41dd82ad0161))))) (q (q (w 0xe40008003001e 0x1e00880490066 0x2e8a005c0390559 0x940068207091e) (w 0x1c01b80330072 0x1e2003c0030092 0x2c04580070776 0x400f8033000a)) (q (w 0xa402480110006 0x2aa000c00304ca 0xe40ee809d0012 0xc0008097004e) (w 0xc1328029009a 0x992000c0030a46 0x80030082 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h59 h61 h77 h80 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u105 := (R (R (R (R u109 (R Z2325 u77 77) 109) u110 110) u111 111) u125 125)
  have u101 := (R (R (R (R u109 (R Z2326 u77 77) 109) u110 110) u111 111) u125 125)
  have u37 := (R u101 Z1852 101)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R u98 Z2158 98),Z3773⟩,⟨Z340,(R u82 Z1329 82),Z2594,Z3935⟩,⟨Z559,Z1539,Z2990,(R Z4019 u23 23)⟩,⟨Z792,(R u101 (R u98 Z1932 98) 101),Z3341,Z4107⟩⟩,⟨⟨(R u65 Z115 65),Z1182,Z2233,Z3843⟩,⟨Z402,Z1399,Z2692,Z3956⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),(R u127 (R u123 Z3061 123) 127),Z4038⟩,⟨(R u82 Z902 82),Z2016,Z3496,Z4133⟩⟩,⟨⟨(R Z190 u66 66),Z1224,Z2266,Z3881⟩,⟨Z486,Z1442,Z2788,Z3974⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z1763,(R Z3123 u128 128),Z4057⟩,⟨Z961,Z2046,Z3617,Z4151⟩⟩,⟨⟨Z293,Z1282,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z3915⟩,⟨Z531,Z1502,(R (R Z2907 u119 119) u128 128),Z3994⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1838 98),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4075⟩,⟨Z1021,(R u109 (R u105 Z2096 105) 109),Z3690,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1114 82),(R (R (R Z2193 u41 41) u47 47) u59 59),Z3789⟩,⟨Z346,Z1341,(R (R Z2619 u55 55) u59 59),Z3939⟩,⟨Z588,Z1545,Z3003,(R Z4025 u23 23)⟩,⟨Z796,(R u98 Z1944 98),Z3439,Z4111⟩⟩,⟨⟨(R u65 Z127 65),Z1202,Z2247,Z3858⟩,⟨Z406,Z1407,Z2697,Z3960⟩,⟨Z620,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3071,Z4043⟩,⟨(R u82 Z909 82),Z2025,Z3559,Z4137⟩⟩,⟨⟨(R u65 Z221 65),Z1228,Z2270,Z3899⟩,⟨(R Z509 u66 66),Z1453,Z2804,Z3978⟩,⟨(R (R Z723 u80 80) u110 110),Z1779,(R u63 (R u61 Z3135 61) 63),Z4061⟩,⟨(R u18 Z971 18),Z2053,Z3632,Z4155⟩⟩,⟨⟨Z302,(R u18 Z1293 18),Z2513,Z3919⟩,⟨Z542,Z1516,(R u61 Z2917 61),Z4005⟩,⟨Z780,Z1850,Z3317,Z4079⟩,⟨Z1058,(R u109 (R u105 Z2109 105) 109),Z3722,Z1058⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1121 82),(R u123 (R u105 Z2212 105) 123),Z3823⟩,⟨Z380,(R (R Z1366 u31 31) u59 59),(R Z2643 u119 119),Z3944⟩,⟨Z595,Z1552,Z3015,(R Z4029 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1982 u37 37) u47 47) u55 55),Z3463,Z4116⟩⟩,⟨⟨Z172,Z1213,Z2254,Z3863⟩,⟨(R u1 Z420 1),Z1425,(R u101 Z2736 101),Z3964⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R u82 (R Z916 u66 66) 82),Z2034,Z3575,Z4141⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z1248,Z2345,Z3903⟩,⟨Z518,Z1478,(R (R Z2881 u55 55) u64 64),(R Z3982 u23 23)⟩,⟨Z735,(R u34 Z1800 34),Z3177,Z4065⟩,⟨(R u82 Z998 82),Z2057,Z3641,Z4159⟩⟩,⟨⟨Z318,(R u18 Z1305 18),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z546,Z1529,(R u123 Z2942 123),Z4010⟩,⟨Z784,(R u109 (R u101 Z1887 101) 109),Z3324,Z4091⟩,⟨Z1069,(R u34 Z2131 34),Z3756,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1177 u95 95) u119 119),Z2228,Z3830⟩,⟨Z391,(R u123 Z1382 123),Z2680,Z3950⟩,⟨Z607,(R Z1627 u31 31),(R u127 (R u123 Z3051 123) 127),(R Z4033 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),Z3488,Z4120⟩⟩,⟨⟨Z184,Z1217,Z2258,Z3868⟩,⟨(R u65 Z446 65),Z1433,Z2781,Z3969⟩,⟨Z681,(R u98 Z1739 98),(R u123 Z3100 123),Z4051⟩,⟨Z948,Z2042,Z3613,Z4146⟩⟩,⟨⟨Z281,Z1268,(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨Z525,(R (R Z1498 u77 77) u125 125),Z2898,Z3986⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R u61 Z3185 61),Z4071⟩,⟨(R u82 Z1008 82),Z2061,Z3683,Z4163⟩⟩,⟨⟨Z332,(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z555,Z1534,Z2965,Z4015⟩,⟨Z788,(R u101 (R Z1901 u97 97) 101),Z3333,Z4099⟩,⟨(R u18 Z1087 18),(R u105 (R u98 Z2145 98) 105),Z3762,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2170,Z3774⟩,⟨Z342,(R u82 Z1331 82),Z2604,Z3936⟩,⟨Z562,Z1540,Z2992,(R Z4020 u23 23)⟩,⟨Z793,(R u101 (R u98 Z1937 98) 101),Z3399,Z4108⟩⟩,⟨⟨(R u65 Z117 65),Z1197,Z2235,Z3848⟩,⟨(R Z403 u80 80),Z1400,Z2693,Z3957⟩,⟨(R Z616 u80 80),(R (R Z1653 u80 80) u95 95),(R u127 (R u123 Z3062 123) 127),Z4039⟩,⟨(R u82 Z903 82),Z2019,Z3500,Z4134⟩⟩,⟨⟨Z194,Z1225,Z2267,Z3895⟩,⟨Z491,Z1443,Z2793,Z3975⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z1769,(R u63 (R u61 Z3125 61) 63),Z4058⟩,⟨Z962,Z2047,Z3618,Z4152⟩⟩,⟨⟨(R Z296 u66 66),Z1285,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3916⟩,⟨Z532,Z1503,(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4076⟩,⟨Z1051,(R u109 (R u105 Z2097 105) 109),Z3716,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3791⟩,⟨Z348,Z1349,(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨Z590,Z1546,Z3004,(R Z4026 u23 23)⟩,⟨Z797,(R u98 Z1950 98),Z3445,Z4112⟩⟩,⟨⟨(R u65 Z128 65),Z1210,Z2250,Z3860⟩,⟨(R u1 Z411 1),Z1412,Z2700,Z3961⟩,⟨Z621,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3086,Z4044⟩,⟨(R u82 Z910 82),Z2026,Z3560,Z4138⟩⟩,⟨⟨(R u65 Z226 65),Z1230,Z2273,(R Z3900 u23 23)⟩,⟨(R Z510 u66 66),(R u61 Z1454 61),Z2805,Z3979⟩,⟨Z724,Z1781,(R u63 (R u61 Z3137 61) 63),Z4062⟩,⟨(R u18 Z983 18),Z2054,Z3633,Z4156⟩⟩,⟨⟨Z305,(R u18 Z1297 18),Z2525,Z3921⟩,⟨Z543,Z1525,(R u61 Z2919 61),Z4006⟩,⟨Z781,(R u109 (R u101 Z1880 101) 109),Z3318,Z4081⟩,⟨Z1063,(R u105 (R Z2114 u97 97) 105),Z3724,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1126,Z2223,Z3826⟩,⟨Z382,(R (R Z1367 u31 31) u59 59),Z2647,Z3945⟩,⟨Z599,Z1606,(R u127 (R u123 Z3045 123) 127),(R Z4030 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1983 u47 47) u55 55),Z3464,Z4117⟩⟩,⟨⟨Z174,Z1214,Z2255,Z3864⟩,⟨(R u1 Z423 1),Z1426,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨Z677,(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z917,Z2039,Z3578,Z4142⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z1251,(R Z2354 u45 45),Z3904⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),(R u61 Z3182 61),Z4067⟩,⟨(R u82 Z999 82),Z2058,Z3642,Z4160⟩⟩,⟨⟨Z328,(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨Z547,Z1530,(R u105 Z2948 105),Z4011⟩,⟨Z785,(R u109 (R u101 Z1892 101) 109),Z3325,Z4093⟩,⟨Z1070,(R u34 Z2134 34),Z3758,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1179 u95 95) u119 119),Z2229,Z3831⟩,⟨Z395,(R Z1388 u95 95),Z2681,Z3952⟩,⟨(R Z612 u80 80),(R (R Z1628 u31 31) u64 64),(R u127 (R u123 Z3055 123) 127),Z4034⟩,⟨(R u18 Z891 18),Z2011,Z3491,Z4121⟩⟩,⟨⟨Z185,Z1218,Z2261,Z3869⟩,⟨(R u105 (R u65 Z447 65) 105),Z1437,Z2782,Z3970⟩,⟨Z692,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3101 123),Z4053⟩,⟨Z949,Z2043,Z3614,Z4147⟩⟩,⟨⟨Z282,Z1273,(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨Z528,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2901,Z3987⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u98 Z1826 98),(R u61 Z3187 61),Z4072⟩,⟨(R u82 Z1009 82),Z2062,Z3684,Z4164⟩⟩,⟨⟨Z334,(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z556,Z1535,Z2966,Z4016⟩,⟨Z789,Z1905,Z3335,Z4101⟩,⟨(R u18 Z1089 18),(R u105 (R u98 Z2151 98) 105),Z3763,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),Z2179,Z3784⟩,⟨Z343,(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨Z564,Z1541,Z2997,(R Z4022 u23 23)⟩,⟨Z794,(R u101 (R u98 Z1938 98) 101),Z3420,Z4109⟩⟩,⟨⟨(R u65 Z125 65),Z1199,Z2240,Z3849⟩,⟨(R Z404 u80 80),Z1401,Z2695,Z3958⟩,⟨(R Z617 u80 80),(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3063 123) 127),Z4041⟩,⟨(R u82 Z906 82),Z2020,Z3505,Z4135⟩⟩,⟨⟨(R u1 Z199 1),Z1226,Z2268,Z3896⟩,⟨Z497,Z1444,Z2794,Z3976⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z1770,(R u63 (R u61 Z3126 61) 63),Z4059⟩,⟨Z967,Z2051,Z3619,Z4153⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3917⟩,⟨Z539,Z1512,(R (R Z2910 u119 119) u128 128),Z3996⟩,⟨Z778,(R u98 Z1840 98),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4077⟩,⟨Z1053,(R u109 (R u105 Z2102 105) 109),Z3719,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1119 82),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3813⟩,⟨Z353,(R (R Z1363 u31 31) u59 59),Z2624,Z3942⟩,⟨Z593,Z1547,Z3010,(R Z4027 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3452,Z4113⟩⟩,⟨⟨(R u65 Z129 65),Z1211,Z2252,Z3861⟩,⟨(R u1 Z414 1),Z1413,(R u61 Z2705 61),Z3962⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),Z3091,Z4045⟩,⟨(R u82 Z912 82),Z2028,Z3561,Z4139⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z1234,Z2342,Z3901⟩,⟨Z512,(R u61 Z1457 61),Z2859,Z3980⟩,⟨Z725,(R Z1794 u97 97),(R u63 (R u61 Z3139 61) 63),Z4063⟩,⟨(R u18 Z985 18),Z2055,Z3635,Z4157⟩⟩,⟨⟨Z309,(R u18 Z1299 18),(R Z2538 u97 97),(R Z3922 u23 23)⟩,⟨Z544,Z1527,(R u123 Z2940 123),Z4007⟩,⟨Z782,(R u101 Z1881 101),Z3319,Z4085⟩,⟨Z1064,Z2117,Z3726,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1158,Z2224,Z3828⟩,⟨Z383,(R u123 Z1371 123),Z2652,Z3946⟩,⟨Z601,Z1617,(R u127 (R u123 Z3049 123) 127),(R Z4031 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1984 u37 37) u47 47) u55 55),Z3465,Z4118⟩⟩,⟨⟨Z175,Z1215,Z2256,Z3865⟩,⟨(R u65 Z434 65),Z1428,Z2753,Z3966⟩,⟨Z678,(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨(R Z938 u23 23),Z2040,Z3579,Z4143⟩⟩,⟨⟨Z255,Z1260,Z2435,Z3906⟩,⟨Z522,(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1811 34),(R u61 Z3183 61),Z4068⟩,⟨(R u82 Z1000 82),Z2059,Z3651,Z4161⟩⟩,⟨⟨Z329,(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z550,Z1532,(R u123 Z2953 123),Z4012⟩,⟨Z786,(R u109 (R u101 Z1893 101) 109),Z3327,Z4095⟩,⟨Z1072,(R u34 Z2135 34),Z3760,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1180 u95 95) u119 119),Z2230,Z3832⟩,⟨(R Z400 u80 80),Z1394,Z2690,Z3954⟩,⟨(R Z613 u80 80),(R (R Z1629 u31 31) u64 64),(R u127 (R u123 Z3056 123) 127),Z4035⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,Z3493,Z4122⟩⟩,⟨⟨Z186,Z1222,Z2262,Z3872⟩,⟨(R u105 (R u65 Z452 65) 105),Z1438,Z2783,Z3972⟩,⟨Z714,Z1746,Z3112,Z4054⟩,⟨Z950,Z2044,Z3615,Z4148⟩⟩,⟨⟨Z287,Z1274,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3913⟩,⟨Z529,Z1500,Z2904,Z3988⟩,⟨(R (R (R (R Z773 u77 77) u80 80) u95 95) u111 111),(R u98 Z1836 98),Z3197,Z4073⟩,⟨(R u82 Z1011 82),(R u109 (R u105 Z2091 105) 109),Z3686,Z4165⟩⟩,⟨⟨Z335,(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z557,Z1536,Z2968,(R Z4017 u23 23)⟩,⟨Z790,(R u34 Z1916 34),Z3337,Z4103⟩,⟨(R u18 Z1094 18),(R u105 (R u98 Z2152 98) 105),Z3764,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1113 82),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3787⟩,⟨Z345,(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z565,Z1542,Z2998,(R Z4023 u23 23)⟩,⟨Z795,(R u98 Z1943 98),Z3437,Z4110⟩⟩,⟨⟨(R u65 Z126 65),Z1200,Z2242,Z3854⟩,⟨(R Z405 u80 80),Z1404,Z2696,Z3959⟩,⟨Z619,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u123 Z3068 123),Z4042⟩,⟨(R u82 Z907 82),Z2021,Z3553,Z4136⟩⟩,⟨⟨(R u1 Z205 1),Z1227,Z2269,Z3897⟩,⟨Z498,Z1447,Z2802,Z3977⟩,⟨(R (R Z722 u77 77) u110 110),Z1777,(R u63 (R u61 Z3128 61) 63),Z4060⟩,⟨Z970,Z2052,Z3620,Z4154⟩⟩,⟨⟨Z300,(R u18 Z1290 18),Z2488,Z3918⟩,⟨Z541,Z1514,Z2912,Z4000⟩,⟨Z779,(R u98 Z1841 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4078⟩,⟨Z1057,(R u109 (R u105 Z2103 105) 109),Z3721,Z1057⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1120 82),(R u123 (R u105 Z2199 105) 123),Z3817⟩,⟨Z377,(R (R Z1364 u31 31) u59 59),(R u123 Z2635 123),(R Z3943 u23 23)⟩,⟨Z594,Z1551,Z3013,(R Z4028 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1979 u37 37) u47 47) u55 55),Z3460,Z4115⟩⟩,⟨⟨Z139,Z1212,Z2253,Z3862⟩,⟨(R u1 Z417 1),Z1421,(R u101 Z2732 101),(R Z3963 u23 23)⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R u82 Z914 82),Z2031,Z3572,Z4140⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2344,Z3902⟩,⟨Z513,(R u61 Z1466 61),(R (R Z2880 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨Z726,Z1799,(R u61 (R Z3149 u45 45) 61),Z4064⟩,⟨(R u82 Z997 82),Z2056,Z3639,Z4158⟩⟩,⟨⟨Z315,(R u18 Z1303 18),(R Z2539 u97 97),Z3923⟩,⟨Z545,Z1528,(R u123 (R u105 Z2941 105) 123),Z4008⟩,⟨Z783,(R u109 (R u101 Z1886 101) 109),Z3321,Z4088⟩,⟨Z1065,(R u34 Z2128 34),Z3745,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1176 u95 95),Z2226,Z3829⟩,⟨Z389,Z1381,Z2665,Z3949⟩,⟨Z605,Z1623,(R u127 (R u123 Z3050 123) 127),(R Z4032 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u101 Z1988 101),Z3467,Z4119⟩⟩,⟨⟨Z176,Z1216,Z2257,Z3866⟩,⟨(R u105 (R u65 Z441 65) 105),Z1432,Z2778,Z3967⟩,⟨Z679,(R u98 Z1737 98),(R u123 Z3099 123),Z4050⟩,⟨(R Z940 u23 23),Z2041,Z3602,Z4144⟩⟩,⟨⟨Z275,Z1262,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z524,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2897,Z3985⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1812 34),(R u61 Z3184 61),Z4070⟩,⟨(R u82 Z1007 82),Z2060,Z3680,Z4162⟩⟩,⟨⟨Z331,(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z551,Z1533,(R u123 (R u105 Z2954 105) 123),Z4014⟩,⟨Z787,(R u109 (R u101 Z1898 101) 109),Z3328,Z4097⟩,⟨Z1074,(R u34 Z2137 34),Z3761,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1181 u95 95) u119 119),Z2231,Z3842⟩,⟨(R Z401 u80 80),Z1395,Z2691,Z3955⟩,⟨(R Z614 u80 80),(R (R Z1630 u31 31) u64 64),(R u127 (R u123 Z3057 123) 127),Z4036⟩,⟨(R u82 Z901 82),Z2015,Z3495,Z4123⟩⟩,⟨⟨Z187,Z1223,Z2265,Z3875⟩,⟨(R Z483 u2 2),Z1440,Z2787,Z3973⟩,⟨(R (R Z718 u77 77) u80 80),Z1751,Z3113,Z4056⟩,⟨Z960,Z2045,Z3616,Z4150⟩⟩,⟨⟨Z288,Z1280,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z3914⟩,⟨Z530,Z1501,(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨(R (R (R (R Z774 u77 77) u80 80) u95 95) u111 111),(R u98 Z1837 98),Z3221,Z4074⟩,⟨(R u82 Z1012 82),(R u105 Z2094 105),Z3688,Z4166⟩⟩,⟨⟨Z336,(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z558,Z1538,Z2969,(R Z4018 u23 23)⟩,⟨Z791,(R u34 Z1922 34),Z3339,Z4105⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3769,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
