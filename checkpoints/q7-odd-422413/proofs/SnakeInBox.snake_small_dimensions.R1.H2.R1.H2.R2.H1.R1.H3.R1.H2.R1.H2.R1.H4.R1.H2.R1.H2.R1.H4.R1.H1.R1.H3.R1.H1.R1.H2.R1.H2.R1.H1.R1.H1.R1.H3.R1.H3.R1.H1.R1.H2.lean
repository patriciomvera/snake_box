import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2400177 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16912449637) (lf 90119) (lf 90119)) (lf 1482805) (lf 6510338127) (lf 3408225)) (node (lf 99516339626131) (lf 1581121) (lf 130307900334251) (lf 13087473688)) (node (lf 6936696433977169445004) (lf 1053954476615417994) (lf 2039929) (lf 1876131)) (node (lf 15637749927) (lf 48934106587207) (lf 3178789) (lf 786499))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 12282290327) (lf 8929260084949279064226) (lf 3391851)) (node (lf 47832446984199) (lf 1663171) (lf 132507057873069) (lf 100066027552796)) (node (lf 87971601760398) (lf 13893189830) (lf 68727329366077) (lf 13087653934)) (node (lf 1417261) (lf 53332287348821) (lf 3522871) (lf 117661569302606))) (node (node (lf 11476885643) (lf 16711688345) (lf 128108608643239) (lf 3539315)) (node (lf 118209782210711) (lf 56630151012359) (lf 1990771) (lf 10603487262)) (node (lf 434217) (lf 63228026200147) (lf 8658067569) (lf 113261912113206)) (node (lf 166029410254886) (lf 977398781112287384) (lf 3195205) (lf 128657222615126))) (node (node (lf 1204243) (lf 4362575917) (lf 136904835915977) (lf 3539325)) (node (lf 6107144219) (lf 8486466154191170060422) (lf 66528306159669) (lf 133051511095326)) (node (lf 30239724199943) (lf 6241820755) (lf 3416479) (lf 12885639232)) (node (lf 864788446912544936) (lf 68725718605909) (lf 3342675) (lf 15435874400)))) (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 1482931) (lf 6376087583) (lf 3539297)) (node (lf 954862087519273109) (lf 175930450911292) (lf 15772442795) (lf 10201333784)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 1693423836756607064) (lf 15704809578)) (node (lf 1400875) (lf 12617996333166656897046) (lf 3359023) (lf 15435874371))) (node (node (lf 13355901063) (lf 16711606453) (lf 893029) (lf 3539307)) (node (lf 118207768879251) (lf 1646787) (lf 9298240007368016167084) (lf 113260167282716)) (node (lf 106113677910169) (lf 113813011087502) (lf 14020102025498824900668) (lf 11677728814)) (node (lf 11879686315) (lf 53332287348761) (lf 3473723) (lf 15369617486))) (node (node (lf 112711552966797) (lf 1116992775226982552) (lf 127558852821158) (lf 3342709)) (node (lf 7896026202252887867526) (lf 12027736550504384708614) (lf 1666395641519685682) (lf 105563719991326)) (node (lf 1417379) (lf 102157552558725185994768402) (lf 8658034785) (lf 12214640694)) (node (lf 96218744414351) (lf 51133398278171) (lf 3342661) (lf 138552827412566))) (node (node (lf 5570256915) (lf 8389107765) (lf 8855486620552901755048) (lf 3441023)) (node (lf 6107160603) (lf 1663051) (lf 112434528969722038816768052) (lf 11678277678)) (node (lf 127005338443943) (lf 14564368595) (lf 3547567) (lf 126456722931776)) (node (lf 3691421747) (lf 68725987057741) (lf 3473751) (lf 16643981408)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 16443154581) (lf 6510321753) (lf 3342691)) (node (lf 30238650343447) (lf 12953559201) (lf 68727060930667) (lf 128653061865496)) (node (lf 157236471259162) (lf 14832738507) (lf 16712114393) (lf 16241680498)) (node (lf 7181033515) (lf 119311441748119) (lf 3506479) (lf 16107044931))) (node (node (lf 5033517067) (lf 12282306713) (lf 1941733) (lf 3342701)) (node (lf 100615582834823) (lf 1745097) (lf 1657395039200706664) (lf 10469810204)) (node (lf 319523) (lf 925775) (lf 16980549853) (lf 128654538260526)) (node (lf 11879686285) (lf 66526963769369) (lf 3375425) (lf 133054732320846))) (node (node (lf 113811198697611) (lf 4093992987) (lf 1908841) (lf 3449251)) (node (lf 10805780631) (lf 127008023060679) (lf 16309313747) (lf 117658348077086)) (node (lf 1876137) (lf 133604958691475) (lf 8657838145) (lf 131953610063926)) (node (lf 96218677297294) (lf 12765570287955625000986) (lf 3162443) (lf 15435874394))) (node (node (lf 14161191059) (lf 106115557138589) (lf 59930565173323) (lf 85772107743256)) (node (lf 87421711769739) (lf 50033081278475) (lf 136905641320661) (lf 1597603)) (node (lf 127005338427527) (lf 14832836821) (lf 3490077) (lf 136352327729216)) (node (lf 7717937171) (lf 139103053717661) (lf 3391835) (lf 15704342629)))) (node (node (node (node (lf 873787397950750854) (lf 136355548954736) (lf 873787397950750854) (lf 873787397950750854)) (lf 170427993604118) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 47830836371475) (lf 614467) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 88521357615247) (lf 14832738445) (lf 2072811) (lf 16912769148)) (node (lf 129204361732267) (lf 118761685926038) (lf 3408183) (lf 16643981379))) (node (node (lf 13624254603) (lf 16711688373) (lf 1612345848116297798) (lf 3482023)) (node (lf 118208171532435) (lf 1876181) (lf 132506990739632) (lf 131951865233436)) (node (lf 1368227) (lf 925793) (lf 1139544861982818492) (lf 138550143057966)) (node (lf 1433647) (lf 119311441666201) (lf 3506497) (lf 14362083414))) (node (node (lf 113811198828687) (lf 172627352436762) (lf 13282160193960349040680) (lf 3219847)) (node (lf 2080612379) (lf 127007486173319) (lf 1099011914909499570) (lf 15369224222)) (node (lf 1026919682631073954) (lf 1089987672217763986) (lf 3227907) (lf 12885450816)) (node (lf 132503030849705) (lf 53332555817045) (lf 3457359) (lf 16643981402))) (node (node (lf 12013756563) (lf 139101174472861) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 86871821664394) (lf 99740291233316286277107722) (lf 9298276040563618513076) (lf 1335386)) (node (lf 8486322021408760414342) (lf 14832803989) (lf 3440927) (lf 14362001475)) (node (lf 133602945163411) (lf 138553297895580) (lf 3539291) (lf 16241279077))))) (node (node (node (node (node (lf 155659) (lf 16913309820) (lf 155659) (lf 155659)) (lf 4094074931) (lf 6510338079) (lf 3440993)) (node (lf 117108525670547) (lf 21475369020) (lf 15906726059) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 1679437) (lf 66528306077785) (lf 15435874339)) (node (lf 1450153) (lf 48934106587159) (lf 3309861) (lf 1597536))) (node (node (lf 11208351879) (lf 100617260679318) (lf 8929278099347788546210) (lf 3441003)) (node (lf 84023517438318590189256710) (lf 1728707) (lf 139104396091597) (lf 105563585773596)) (node (lf 87421510402190) (lf 113813011087502) (lf 68727329235005) (lf 113261375242286)) (node (lf 4094009387) (lf 66526426882133) (lf 3359035) (lf 13825163342))) (node (node (lf 13624369291) (lf 16711491737) (lf 128108608413863) (lf 3228021)) (node (lf 118209782145159) (lf 56630687883271) (lf 64329148424243) (lf 10940039198)) (node (lf 434221) (lf 63228026216531) (lf 8658067553) (lf 117659958689846)) (node (lf 97318524510375) (lf 1117012018828214424) (lf 3227973) (lf 131955757547606))) (node (node (lf 1812127763) (lf 4362575901) (lf 136904835915945) (lf 3359103)) (node (lf 2080595987) (lf 14564270279) (lf 68727329415221) (lf 136350046027806)) (node (lf 56628540203047) (lf 7852433491) (lf 3449251) (lf 12885688384)) (node (lf 1080961229026328744) (lf 68725718605901) (lf 3359063) (lf 15704342624)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 1548469) (lf 6376054863) (lf 3162467)) (node (lf 1237015) (lf 21475885121) (lf 15772246187) (lf 10201374744)) (node (lf 1302559) (lf 761933) (lf 1693423836756508760) (lf 16107044899)) (node (lf 3154485291) (lf 12617996333166656798742) (lf 3408175) (lf 15436636262))) (node (node (lf 13356032135) (lf 12953510057) (lf 958565) (lf 3178861)) (node (lf 87421443301511) (lf 1679555) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 106113677893785) (lf 6510207053) (lf 14020102025498824769596) (lf 11677769774)) (node (lf 12684992683) (lf 66526426882073) (lf 3506491) (lf 126457662455886))) (node (node (lf 112161729912970) (lf 1116998272785121432) (lf 1044962122311188646) (lf 3252619)) (node (lf 7896026205551422750854) (lf 118211393167559) (lf 1666395090623021106) (lf 10603749406)) (node (lf 1482915) (lf 102158438002440724053245970) (lf 8658034753) (lf 15369420854)) (node (lf 96768768688294) (lf 51133398212635) (lf 3162439) (lf 786522))) (node (node (lf 5570453523) (lf 4094009373) (lf 9150634525732254580904) (lf 3473791)) (node (lf 6107127827) (lf 50033081294923) (lf 112434676543674628493180980) (lf 12215148598)) (node (lf 127005875314855) (lf 14832804051) (lf 3383707) (lf 128655746220096)) (node (lf 7717953587) (lf 68725987057693) (lf 3490135) (lf 16912449632)))) (node (node (node (node (lf 1597579) (lf 136355146301546) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 12987084341976450695256) (lf 3408231)) (node (lf 47830836387863) (lf 12953460897) (lf 68726792478765) (lf 131951596797976)) (node (lf 157236471259158) (lf 15906480331) (lf 16712016089) (lf 16643981347)) (node (lf 7181000715) (lf 119311441649815) (lf 3522863) (lf 16107724912))) (node (node (lf 9597722763) (lf 16711606441) (lf 2007269) (lf 3285391)) (node (lf 118207768879239) (lf 1876169) (lf 132507057856689) (lf 15369207836)) (node (lf 352291) (lf 7584096333) (lf 16980484317) (lf 131953073193006)) (node (lf 15906250925) (lf 136903762043093) (lf 3408193) (lf 136353267253326))) (node (node (lf 96217938911367) (lf 3422904347) (lf 66528037642343) (lf 3473785)) (node (lf 14563877013) (lf 118210990497927) (lf 16309313715) (lf 10603937822)) (node (lf 1482925) (lf 133605092909203) (lf 3162371) (lf 133053121708086)) (node (lf 106114751783085) (lf 12765570287955624935450) (lf 3244363) (lf 15704342618))) (node (node (lf 10403111059) (lf 139101174472885) (lf 59930565173291) (lf 86871619387416)) (node (lf 86871888846994) (lf 58829174300683) (lf 136905641320629) (lf 13825761358)) (node (lf 127005875298439) (lf 16443449557) (lf 3522845) (lf 138551351017536)) (node (lf 92487031301390908245950482) (lf 139103053652125) (lf 3440987) (lf 15705350250)))) (node (node (node (node (lf 319495) (lf 138554572243056) (lf 319495) (lf 319495)) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 30238650327047) (lf 680003) (lf 110016824881924623227781164) (lf 86871887822876)) (node (lf 88521357582479) (lf 1695823) (lf 1990891) (lf 100067235512366)) (node (lf 129204361715851) (lf 118761685827734) (lf 3424567) (lf 16644595832))) (node (node (lf 10403045515) (lf 16711590041) (lf 1612345848116297766) (lf 3391859)) (node (lf 118209782145171) (lf 1026937276964864194) (lf 16175169712) (lf 133051376877596)) (node (lf 1400995) (lf 1728595) (lf 1056863) (lf 105565330604086)) (node (lf 166029410254886) (lf 136903762043033) (lf 3522881) (lf 14362124374))) (node (node (lf 783713206178758790) (lf 172626681348122) (lf 136905372803303) (lf 3375485)) (node (lf 50029859676187) (lf 127008023044231) (lf 2007157) (lf 126454441230366)) (node (lf 1368103) (lf 1089988771729391762) (lf 3293443) (lf 13087801408)) (node (lf 132504104607919) (lf 53332555817037) (lf 3490127) (lf 16912449626))) (node (node (lf 14161240211) (lf 139100905971869) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 1286173) (lf 129206509478091) (lf 9150688575524852891828) (lf 786467)) (node (lf 7046766631) (lf 16443416725) (lf 3473695) (lf 14362894422)) (node (lf 819754100241744018) (lf 138553297830044) (lf 3244381) (lf 16242221170))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7852171315) (lf 6376087639) (lf 3490145)) (node (lf 117108525703317) (lf 175930450911292) (lf 130307900137643) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 630859) (lf 13872528070710125199448) (lf 15436374118)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 3326245) (lf 1597541))) (node (node (lf 13355835527) (lf 12953510069) (lf 827491) (lf 3457387)) (node (lf 87421443301523) (lf 1859779) (lf 139104396091565) (lf 10469531676)) (node (lf 88521357631641) (lf 13893189774) (lf 68726792364093) (lf 117659421818926)) (node (lf 7315234859) (lf 48934106603545) (lf 3391803) (lf 13825212494))) (node (node (lf 13624500363) (lf 864791196094234776) (lf 127008828350631) (lf 3277173)) (node (lf 6715326495144419672198) (lf 12027664488512300269574) (lf 1666395641519816786) (lf 95668115193886)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 8658067521) (lf 12214550582)) (node (lf 97318524510351) (lf 52233044189211) (lf 3260741) (lf 133055269191766))) (node (node (lf 3422740499) (lf 8389140541) (lf 136905372803273) (lf 3383707)) (node (lf 2080595979) (lf 15638012103) (lf 68727597867093) (lf 138549069316126)) (node (lf 56628003266567) (lf 7852466261) (lf 3482023) (lf 12885729344)) (node (lf 1080969475564863656) (lf 68725718605853) (lf 3408215) (lf 16107044960)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 1482901) (lf 6376054815) (lf 3260771)) (node (lf 17044108140563) (lf 175930450911292) (lf 1062978719843958954) (lf 15369175064)) (node (lf 157232243359766) (lf 893005) (lf 136905641238745) (lf 16107462768)) (node (lf 7181017131) (lf 12617996332616565440534) (lf 3440943) (lf 15704342595))) (node (node (lf 1138699) (lf 12953510041) (lf 1876195) (lf 3244397)) (node (lf 100615985504407) (lf 1745091) (lf 9298226494919463764140) (lf 10469720092)) (node (lf 105563922088088) (lf 7584096335) (lf 14020102025498287898684) (lf 15369355310)) (node (lf 15906218155) (lf 66526963769429) (lf 3522875) (lf 128656685744206))) (node (node (lf 96217938911371) (lf 4094058539) (lf 127558852591782) (lf 3375481)) (node (lf 1253401) (lf 127007486189767) (lf 16443662547) (lf 13087522846)) (node (lf 1417385) (lf 133605092925651) (lf 8657969249) (lf 126456051843126)) (node (lf 96768768688270) (lf 50033349713947) (lf 3211591) (lf 827482))) (node (node (lf 10134659219) (lf 8389107757) (lf 9150666052578913616040) (lf 3506559)) (node (lf 6107127819) (lf 58829979623499) (lf 112434676557187076642734132) (lf 12885426211)) (node (lf 100617059360903) (lf 16443416787) (lf 3162391) (lf 131954281152576)) (node (lf 3691405331) (lf 105181121517887267174711324) (lf 3539287) (lf 15435874405)))) (node (node (node (node (lf 1335443) (lf 138554169589866) (lf 1335443) (lf 1335443)) (lf 170427993702438) (lf 1859683) (lf 3424615)) (node (lf 47832447000599) (lf 106115489988768) (lf 68727060930637) (lf 133051108442136)) (node (lf 1288081172555055126) (lf 13758980237) (lf 136905574121688) (lf 16644333688)) (node (lf 90068884478223274941366282) (lf 118211661586583) (lf 3277107) (lf 16241279043))) (node (node (lf 10403029131) (lf 16711606425) (lf 1892455) (lf 3375473)) (node (lf 118209782161559) (lf 1745101) (lf 16175169768) (lf 126454307012636)) (node (lf 417827) (lf 794701) (lf 16980484285) (lf 133052584837166)) (node (lf 15906349229) (lf 119311441764505) (lf 3440961) (lf 138552290541646))) (node (node (lf 113810124955783) (lf 172627352502314) (lf 66527500754985) (lf 3539321)) (node (lf 14563942553) (lf 127008023109831) (lf 16309182643) (lf 10603986974)) (node (lf 1876141) (lf 1089988771796639938) (lf 3187075) (lf 136351656640566)) (node (lf 132503030849709) (lf 12765570287405265141786) (lf 3342667) (lf 16107044954))) (node (node (lf 12013723795) (lf 106115557073053) (lf 59930564976683) (lf 10200834072)) (node (lf 86871888846986) (lf 58829979607051) (lf 139104933028053) (lf 14362001443)) (node (lf 6715398561535624495238) (lf 14564368533) (lf 3359007) (lf 13825065027)) (node (lf 100617462112403) (lf 138553297895628) (lf 3473755) (lf 16107044965)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 12282388647) (lf 133606435250403) (lf 3211625)) (node (lf 47830836371463) (lf 811075) (lf 139104396091627) (lf 10940022812)) (node (lf 87971601793174) (lf 1504253957890457670) (lf 16913416426) (lf 105564793733166)) (node (lf 1053937981860438178) (lf 118211594469526) (lf 3473719) (lf 16912449603))) (node (node (lf 11476787339) (lf 12953395353) (lf 1612345848116068390) (lf 3424627)) (node (lf 100615985488007) (lf 1630279) (lf 16175136944) (lf 136349911810076)) (node (lf 1466531) (lf 50033618231379) (lf 25636634718) (lf 12214362166)) (node (lf 20267261994) (lf 136903762026649) (lf 3547567) (lf 15369683030))) (node (node (lf 927828394254614662) (lf 1548349) (lf 132506789404873) (lf 3391869)) (node (lf 1946378259) (lf 7896134315035445444742) (lf 68727597867123) (lf 128653464518686)) (node (lf 30239724216359) (lf 1744981) (lf 3326211) (lf 113262583201856)) (node (lf 132504104607917) (lf 68725987057755) (lf 3162451) (lf 827488))) (node (node (lf 14161436819) (lf 139100905906333) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 51131384569883) (lf 113813212455051) (lf 9298262528114529304756) (lf 1335392)) (node (lf 11879653543) (lf 9003002018649834406036) (lf 3490079) (lf 737347)) (node (lf 1089971177462849698) (lf 6510338139) (lf 3318163) (lf 16643981413))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 7852236853) (lf 6376087631) (lf 3514795)) (node (lf 954862087250813074) (lf 175930450911292) (lf 15772442827) (lf 10201284632)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 1693423836756607080) (lf 15704342563)) (node (lf 1908905) (lf 103366625961301253300994070) (lf 3326251) (lf 1876163))) (node (node (lf 11208417415) (lf 12282405017) (lf 860261) (lf 3506539)) (node (lf 100615582834835) (lf 1459221260487196738) (lf 132507057627309) (lf 13087506460)) (node (lf 106113677910173) (lf 13893157006) (lf 14020102025498824900700) (lf 11677679662)) (node (lf 7315365933) (lf 66526963769431) (lf 3440955) (lf 13825253454))) (node (node (lf 95118293049483) (lf 1116998272919437480) (lf 127558852821190) (lf 3309941)) (node (lf 7895918115861830975622) (lf 12027736546106338197510) (lf 1666395641519816754) (lf 100066161770526)) (node (lf 1384611) (lf 63228026183699) (lf 8658034801) (lf 12214599734)) (node (lf 97318524477583) (lf 51133398278219) (lf 3293509) (lf 136353804124246))) (node (node (lf 5570224147) (lf 4094074909) (lf 136905372803241) (lf 3408255)) (node (lf 50029859659787) (lf 15638143177) (lf 68727597867061) (lf 11677319203)) (node (lf 100617059377319) (lf 7852499029) (lf 3514795) (lf 15369502784)) (node (lf 1466419) (lf 68725987057749) (lf 3424599) (lf 16241279072)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 2007221) (lf 6375989279) (lf 3309923)) (node (lf 17044108140551) (lf 12953559217) (lf 1941613) (lf 126454038577176)) (node (lf 1288081172555055126) (lf 7315628109) (lf 16712114409) (lf 16241279011)) (node (lf 3154468875) (lf 119311441748167) (lf 3457327) (lf 15705071722))) (node (node (lf 5033385995) (lf 16711688375) (lf 1908965) (lf 3309933)) (node (lf 118208171548823) (lf 1679561) (lf 1974385) (lf 10469769244)) (node (lf 105563922071704) (lf 794703) (lf 16980549869) (lf 126455514972206)) (node (lf 12685025453) (lf 53332287332377) (lf 3350935) (lf 131955220676686))) (node (node (lf 113810124955787) (lf 4094058523) (lf 127008761233574) (lf 3424633)) (node (lf 10268893333) (lf 113812943986823) (lf 134706483716307) (lf 113260301500446)) (node (lf 1482921) (lf 118211795902611) (lf 8657969217) (lf 128655075131446)) (node (lf 96768768655502) (lf 12765570287955625001034) (lf 3342663) (lf 1876058))) (node (node (lf 12013707411) (lf 8389107741) (lf 1925227) (lf 3539327)) (node (lf 87421711769747) (lf 58829979639883) (lf 139104933028083) (lf 12886237248)) (node (lf 127005875364007) (lf 14295916693) (lf 3391773) (lf 133053792796736)) (node (lf 7717969971) (lf 105181121531399715324264476) (lf 3359067) (lf 15436914790)))) (node (node (node (node (lf 1597587) (lf 133057014022256) (lf 1597587) (lf 1597587)) (lf 170427993702422) (lf 63229100089443) (lf 3457383)) (node (lf 30238650327059) (lf 581699) (lf 68727060930605) (lf 136349643374616)) (node (lf 88521357615255) (lf 15906611405) (lf 2072819) (lf 16912449571)) (node (lf 96218878664843) (lf 118761685926086) (lf 3359031) (lf 16241942642))) (node (node (lf 11476770955) (lf 12953493657) (lf 57731273482279) (lf 3457393)) (node (lf 100615985488019) (lf 1876173) (lf 132506990739632) (lf 128653330300956)) (node (lf 811043) (lf 925773) (lf 139104127525053) (lf 136351119769646)) (node (lf 15906218125) (lf 136903762043081) (lf 3473729) (lf 14362034262))) (node (node (lf 113811198697607) (lf 172627352502298) (lf 66528037642281) (lf 3187075)) (node (lf 1269787) (lf 118211393151111) (lf 133605898215603) (lf 10604027934)) (node (lf 1876149) (lf 963886882651390098) (lf 3195139) (lf 138550679928886)) (node (lf 106114751783081) (lf 1810525) (lf 3440975) (lf 16241279066))) (node (node (lf 14161207443) (lf 139101174472877) (lf 1630362445917470794) (lf 10939990040)) (node (lf 85772310036618) (lf 99740291179273090748661770) (lf 139104933028021) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 3408159) (lf 13826023502)) (node (lf 133602945179827) (lf 121510263619740) (lf 3490139) (lf 16108003440)))) (node (node (node (node (lf 4765048839) (lf 138554706460786) (lf 4765048839) (lf 4765048839)) (lf 12282388631) (lf 8634112179769926238370) (lf 3359083)) (node (lf 47832447049751) (lf 1630403) (lf 132507057873101) (lf 95667980976156)) (node (lf 87971601793166) (lf 113813078204559) (lf 2072701) (lf 11677491246)) (node (lf 1053936882281627786) (lf 1777753) (lf 3506487) (lf 16913031292))) (node (node (lf 13624270987) (lf 16711688361) (lf 1612345298024710182) (lf 3506547)) (node (lf 118208171532423) (lf 56630687948871) (lf 132506990739632) (lf 138548935098396)) (node (lf 1859747) (lf 63227757764691) (lf 8658067577) (lf 13087719478)) (node (lf 20267261990) (lf 136903761928345) (lf 3178821) (lf 126458199326806))) (node (node (lf 927837190347636870) (lf 4362575925) (lf 132506789404841) (lf 3416479)) (node (lf 1946378251) (lf 8486430125394151096454) (lf 66528306159701) (lf 131951999451166)) (node (lf 56628003282983) (lf 5973385299) (lf 3350935) (lf 117660629778496)) (node (lf 132504104607913) (lf 53332555816989) (lf 3293523) (lf 1876064))) (node (node (lf 7748434236364146507923) (lf 1135011022027194524) (lf 15906726115) (lf 10201096216)) (node (lf 1279072875734867994) (lf 129206509461643) (lf 9298276040562678857908) (lf 1335397)) (node (lf 1384615) (lf 1761367) (lf 3522847) (lf 1597530)) (node (lf 1089970077883973778) (lf 6510338135) (lf 3375457) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208e14b829d0871 0x209609881370875 0x209e21c82bd072d 0x16c42bac6650ae9) (w 0x20ae328858c9053 0xf4192482d8c2a 0x1f8422987e8905f 0x1a3e1d8868e9063)) (q (w 0x1a4a419c6650b61 0x20d640c87e50762 0x1f822ddc5690b75 0x193a347c80b0d1e) (w 0x16d62da864f8ca2 0xaea41bc021064d 0x19942c443b98772 0x20ee22985049073))) (q (q (w 0x44c41ec5750bfd 0x15ac331853c907f 0x210e332864c9083 0x17fc422c6650cc5) (w 0x19942d148478a7a 0x212619c88068b47 0x185a425c3390dbd 0x213e21f884d8aca)) (q (w 0x14f4422c8450c99 0x1622429c83b10a3 0x210c2cb45899066 0x215616a83209087) (w 0xc9a42bc18108d9 0xce44074859807e 0x217617e82ba90b7 0x15fa42fc03b0649)))) (q (q (q (w 0x58c0dd48618ad2 0x219619c87e890c7 0xce43ea48679032 0x1f541ef86b890d3) (w 0x14f2436c33910d7 0x15a4337486f8cda 0x15ea2bfc57f0a7a 0xc9a438c58f0c72)) (q (w 0x58c0df4873857a 0x21de19c876c90eb 0x21e61fe83ff0f6d 0x21e43dc84050f95) (w 0x21ee074811090f3 0x21f61fe84030da5 0x21f43e584090da9 0x21fe0c881bc90fb))) (q (q (w 0x11aa440c0c10245 0xa12441c2e50886 0x83c27f428584ca 0x139c1348528910b) (w 0x24408948878a7e 0x7ee10481fa9113 0x1d8a445c5a30b61 0x127425a488d8256)) (q (w 0x22460b78448911f 0x1c7439d876908b6 0x1802449c7710eda 0x48244ac65d0cbe) (w 0x16408f4897815e 0x1dec37b80189133 0x181630386049137 0x18e42ec489d8b72))))) (q (q (q (q (w 0x1b542a886c8913f 0x19f42a886889143 0x176e30385da9147 0x16ca452c5630b35) (w 0xa24453c65d0cbe 0x22ae20286d29153 0x17fc456c6650bdd 0x22c62b385aa915f)) (q (w 0x15dc459c65f0b49 0x22c645885f6916b 0x1d8245bc5450fd5 0x6245cc7cb0aa2) (w 0x196a37cc77f0df2 0x1e7c00c48bb915a 0x1bbc00c48bd8e32 0x1e0c00c46ef8eb6))) (q (q (w 0x157c2e448bf8dfa 0x14f2460c585054e 0xed41dc46698cd2 0x1be402787a28773) (w 0x23162b2858e9187 0x16de2db88c7837e 0x232645f804f0f49 0x232e3d280590e51)) (q (w 0x3ce07a800f01e5 0x3d615d87010031 0x1c063ef83fd0f9d 0x23363f583fd0fb5) (w 0x862467c6650b2d 0x16d428448d19086 0x86446785b091a7 0x235e2b3859e91ab)))) (q (q (q (w 0x15e42f3c6510bcd 0x178a46dc38b11b3 0x237632685e38cca 0x6fa46fc8a50af1) (w 0x1bac00c48e18b1a 0x18e433546eb8e7e 0x6fc2c7c53d0b1e 0x164e2b485928e7f)) (q (w 0x9dc471c1d30529 0x239e0b7822291cb 0x1d1c3a183a70ea9 0x23ae32f865c91d3) (w 0x47a2b3c5670af9 0x74c0ac48ed809e 0x23c602c81cc91df 0x1bde3de86f702b1))) (q (q (w 0x5623dec5bf054d 0xa5238cc8030e32 0x157c2c248f384ee 0x13408f455f828a) (w 0x23d6052811c8b0b 0x1be2477c1d711dd 0xa2247bc8bf07fa 0x13c377489d913a)) (q (w 0x4e409e822291f3 0x23f6026812291f7 0xe7247cc8f90eb9 0xa3247fc29f0546) (w 0x164091428d91aa 0x95c45985989203 0x197c2f849038436 0xf44483c5e5120b)))))) (q (q (q (q (q (w 0x43646f810c9213 0x1452485c2d5064d 0x153c3b8490d89de 0x227c2bd490f8a8e) (w 0x150c29f87e89223 0x1b542a486e29227 0x151c2a687e8922b 0x246625184ba922f)) (q (w 0x246e3b185490ee1 0x246c2a8854b0fd1 0x1d1c2a487549237 0x56447788f2923b) (w 0x1bf43ef87eb0e52 0x23ce02883268dfb 0x6fc415c82b0b35 0x77414a491f8432))) (q (q (w 0x16a491c2771243 0x24961938321007e 0x44a493c29f05c1 0x19442eb48db91b6) (w 0x1c8c20786c48baf 0x22ae45586d09253 0x22ac20684090f6d 0x24ae17e83249157)) (q (w 0x742496c16f0899 0xb84022892f82de 0x24c60288327064a 0x24ce40483430fa1) (w 0x24d613282630d7d 0x14f414488330cc5 0x1d841a1876e926f 0xa7c152844e9273)))) (q (q (q (w 0x24e628d89389277 0x6249ec4530879 0x62374c6e90e42 0x6247dc8ff11f6) (w 0x1b72379c7770de6 0x2506370893f882e 0x1f2a4a1c4170fc5 0x202a4a2c6af01b6)) (q (w 0x44a4a3c7e10a92 0x41a4a4c1bf10e2 0xe624a5c3f304fa 0xed61da894d869e) (w 0x19b20bbc13902ed 0x253e2be866d8c0e 0x20624a8c57f0225 0x245e48b87e50a92))) (q (q (w 0x18da4a9c2e70979 0xe9c39b46378aca 0xf943e549558e4a 0x187a4abc6af0fd6) (w 0x256e32689598cca 0x12f24aec2d9064d 0x2586285895f88a2 0x258e137819104b1)) (q (w 0xa2a4b2c2930979 0x18f22dbc53b0b6e 0x123c25d49678ca2 0x25ae4af850692d3) (w 0x12f24b6c48f096d 0xb5c193496f830e 0x187e419861e92e3 0xc824b9c18303c1))))) (q (q (q (q (w 0x14aa4bac29f0542 0x58c3e849779152 0x197c2cc49798e8a 0x82c13f497b8c76) (w 0x25f6326850a84ff 0x12b24bfc3390f85 0xa419349818862 0x26162d882869307)) (q (w 0x7044c3c82b0429 0x20ae41581c09313 0x262e0f781911311 0x26363d284070f95) (w 0x16044c7c6570aa5 0x14224c8c145000a 0xec4284499389be 0x265e26e86e2932b))) (q (q (w 0x7024ccc65f0c75 0x123c25a499b8322 0x131c4bd821a933b 0x267e2c581c092f7) (w 0xa224cbc9970dc9 0x9942c4c1bd0b12 0x154c00249a18a76 0x22cc30945538aaa)) (q (w 0x268e0ed897e8aab 0x267e2d28561133d 0xc9a4d2c1db0979 0x137426449a78056) (w 0x26ae46281ba9353 0x67a421c8430a15 0x197c2c549ad8352 0x9624d8c5a5135f)))) (q (q (q (w 0x64439b488b9116 0xff420087a29367 0x7bc12d4401931a 0x15a62b485ac931b) (w 0x14ec1f5826f0a55 0x26d604581228b5b 0x10824dbc0590649 0x196a210c13f085a)) (q (w 0x15409049b98b46 0x26f62b2859c9377 0x1eba4dfc3310fc9 0x114c28547af8672) (w 0x270e0f784ca9383 0xc824e2c7af0f49 0xdcc27d49c78596 0x43608682169393))) (q (q (w 0x272e19c81db0dbd 0x18ea4c5c1631315 0x18e4312463b935e 0x6ac0d781cc939b) (w 0x27460be81cc939f 0x26324dec9bd0c2d 0x95a2aac43f0aaa 0x64423d49d383de)) (q (w 0x275e32f862093ab 0x194431149d98b32 0x18f626284770c7a 0x18824edc56904a9) (w 0xff44614621935e 0x100418d80551192 0x26be19c88169187 0x27763f083fd0fa1))))))) (q (q (q (q (q (q (w 0x277e3f183fd0fa5 0x17762df86570bb9 0x6f24f0c4510871 0x17422b0c5610b16) (w 0x16437445d18cae 0x14ec4e049e380aa 0x27960ad82189383 0x1db24f3c4910a59)) (q (w 0x194430a49e98662 0x27ae416843e8ca3 0x27b63b083fd0ec5 0xca24f7c17f02ed) (w 0x9bc35149f185aa 0x2346468850693e7 0x27d6013802b0739 0x23e24fbc3710575))) (q (q (w 0x132a47cc75d00aa 0xb8c1cc463b8c76 0x27ee0a981e493f3 0x6ec21d84730961) (w 0x12ec0c2846a88e7 0xb5c1ce49fd896a 0x2806415821893ff 0x88a2b0c5610b49)) (q (w 0x53412545a583ce 0x281647c83229407 0x13f2503c36b0575 0x142227ec515041e) (w 0x136c28a4a098756 0x12c429384511417 0x283629d86350cb6 0x18d42c6861708e5)))) (q (q (q (w 0x16742b585630aca 0x114c10c85970b36 0xc8a239c1630a76 0x61c234432385fa) (w 0x66c0e844698a2a 0x15964e6847a8ac7 0x6f22b5c29f0641 0x1641944597918a)) (q (w 0x185e4f782228b37 0x2dc08e8a0f80f2 0x1a0433b80189423 0x1a0610582948cef) (w 0xa9c002898f0b7d 0x7a40f689908b7f 0x51e0a38018931f 0x284e14a81830491))) (q (q (w 0x1f62460c8c10289 0x1f443ea87d308e6 0x3843554a158e4e 0x20ac10d4a178f6e) (w 0xf94296482b82c6 0x107a50cc53b0922 0x15443b9441f885a 0x22742094a1b8a86)) (q (w 0xfe415a83fa913b 0xfee0c3851487f3 0x104a4fcc9f90739 0x8944774a1d907a) (w 0x287e32f857691df 0x211629e88450a11 0x211c2094a2189ba 0x289648286669447))))) (q (q (q (q (w 0xf74513c53d079e 0x16fa514c3fd0a86 0x44a175c2eb05e2 0xa1a178c21711be) (w 0x12b2469c54b11a6 0x94c26544ad862e 0xe4c1be4a2b88fa 0x77c25b4a2d872a)) (q (w 0x28c62488476945f 0x43a519c45b0979 0x287c2f84a3581d2 0x3a41e98a350be3) (w 0xd1419e85be943f 0xbbc06d83d2867b 0x12d40d984ac8b7f 0x18d42584a37897a))) (q (q (w 0x18e42fa46658cca 0x11f41e785f58c4a 0x364087462585de 0x28ee16a839c9473) (w 0x74251ec3dd07a5 0x8c49249d193a2 0x10c42f4a3f864e 0x290e45784129483)) (q (w 0x253c0884a4587a2 0x235c2f5494f8a7a 0xcbc39448d7842e 0x43c46f8216948f) (w 0xe2446c81129493 0x29361ef8a229497 0x15f6303857d0229 0x293e0b5845f0891)))) (q (q (q (w 0x104a2e4c5c9054d 0x19b42f54a518762 0x1804209466d8a7a 0x14f2529c65d0cbe) (w 0xfac5114a558cce 0x29661ee8a2294af 0x14f432e865f0ccd 0x199e02781228cbb)) (q (w 0x17aa453c8a70a59 0x15a43374a5b8c0e 0x297e29e825b14bb 0xc72530c9b90a59) (w 0x176633586390bb2 0x19bc2d0c5bd0b41 0xe6231cc53d042e 0xc82531c3970052))) (q (q (w 0x198a532c325004a 0x95a331c53d0cca 0x176429e466584de 0x298c16f83968bb3) (w 0xc8453282e094cf 0x20f641e811085c3 0x1ca2534c6510871 0x43a535c7330672)) (q (w 0x17f43234a6d813e 0x29be15384eb0b8e 0x1122538c4530871 0x1122539c46302fe) (w 0x29de2318a7582d6 0xf3a2e1c5c3054d 0xac16e4a439486 0x113a53cc4470892)))))) (q (q (q (q (q (w 0x215c22742d985b2 0x116c28a4857888e 0x29f6074825a94f7 0xf0a53fc0e907a5) (w 0x2a061cb839d016a 0xa9a2e3c5c7054d 0x181c2fb45dd8bba 0x297652e853c8bef)) (q (w 0x27822f7c8330bdd 0x17ac30384b50c32 0x20ce04f82168bd7 0x95a4f0c04b020d) (w 0x175c30a4a8394ba 0x14f451283d08baf 0x289616a83968c2b 0x12d2542c9b90a55))) (q (q (w 0xec0904a8788b6 0xa942104a89823a 0x107e09f841e8843 0x5d20ffc13d03fd) (w 0xa8c1ab41758272 0x13ee21984fa86af 0xb72211c13f0845 0xa8c1ac42dd853e)) (q (w 0x67609d819c86b3 0xd520cfc13b033d 0xa8c1ad43558546 0x5e609c817886b7) (w 0xb7a441c42f1105 0x10cc27c42df853e 0x7f609e81fc89f3 0x13fa442c4331109)))) (q (q (q (w 0xa8418044ff8866 0x12ae21884aa8603 0x12a2236c42f08d9 0x10bc23544a98862) (w 0x7ee09e81fa88d7 0x278a461c8c310f9 0x10cc4e449e3809e 0x26b609d89ac9393)) (q (w 0x20ea0cac1330329 0x109c22c483b8a8e 0x13ae21584ea88b3 0xbe2164c2970591) (w 0xa6417b42f98532 0x13b621584ec85ef 0x7ca274c42b09d1 0x10a424d41f3826a))) (q (q (w 0x126621484988937 0xd2a1a4c29b0691 0xa5c163434b8536 0xb1614b82c4858f) (w 0x106220dc1370835 0x100c4444419826e 0xed605483b49113 0x2652024c0491295)) (q (w 0x102451a494b8a92 0x158e0268562932b 0x21ea51ac3fd1479 0x544774a3d8806) (w 0x24c6009893091df 0x2272175c29905d5 0xff452c4a8b8aa2 0xcf614d833c951b))))) (q (q (q (q (w 0x12522c3fd1489 0x1574002455b8ab6 0x155e2ab80048abb 0x512002c5590009) (w 0x160c0a245598b02 0x16062e082a6828b 0x14f2153c5c5054d 0x19ac29e45838cde)) (q (w 0x15be32f856e8a7b 0x15ca2b8c6070ae1 0x195c30545738b7a 0x170632b85ca8b7b) (w 0x155a2b6c6570ad9 0x19642c045578cb2 0x171632586428b03 0x170a002c64b0009))) (q (q (w 0x18cc30645c38c96 0xa9e31982a68b97 0x156a2efc5fd0bbd 0x17f42e3455b8bfa) (w 0x161e2d785868b8f 0x622aec5af0ab9 0x52c00c41398272 0x4fe09f80188297)) (q (w 0x6209dc13b0031 0x52400c413d827a 0x16be37f80188293 0x622fec6c30031) (w 0x1c4400c46078e0a 0x183638680188c17 0x62319c69d0031 0x1c2400c46438e2a)))) (q (q (q (w 0x2e00581588033 0x562008c01102b1 0x1bc40ac4015802a 0x106e14e841a82b3) (w 0x106a20cc29d0831 0x109420c441b884a 0x192e152841e8833 0x220a211c42d0845)) (q (w 0xa9409f46578302 0x16be3c285ae827f 0x17f20acc78702b1 0x1e2c30345fd8d9a) (w 0x182e3cb860a8c0f 0x18ca306c7930c19 0x1e6c32146338d4e 0x663c780188c87))) (q (q (w 0x29b232cc5450509 0x102450f465f881a 0x19be00389308cd7 0x2a0a34ec5431519) (w 0x11ac25e46a784de 0x1b0e4c081b3029a 0x38433246f193fa 0x1bfe10f81fa8ccb)) (q (w 0xb7a331c4530cc5 0x2c09e4705804a 0x10244a847098022 0x1c4613182868e1b) (w 0x295238ac87b0d89 0xbbc5134785920a 0xa4c18b84ba8f0f 0xbc604882f08f27)))))))) (q (q (q (q (q (q (q (w 0x14ac330857301fd 0x1154460457381c2 0x2403b86168cc3 0x24c642085b09107) (w 0x44a50fc25108f5 0x128c4fe4a278126 0xc74488811094db 0x2a3e08886c4951b)) (q (w 0xc84548c03f0601 0x6cc4c04a93864e 0x14f254ac4b5097a 0x1e141e94a97939a) (w 0xa4090478581c2 0x2a6e1f285be9533 0x2542454c8a90a59 0x24c41454a9d8126))) (q (q (w 0xbbc42a87229263 0x15f44374a9f85d2 0xa2c2da850a8afb 0x2a8625a84510b6b) (w 0x4400a800b0dd1 0x2a9600480f69547 0x22a2553c45b146d 0x22a622d84b5091e)) (q (w 0x782554c9d708ed 0xb6c1ce4aab835e 0x2abe12e8294955b 0x186245dc8bb07a1) (w 0xafc21c83cf0bee 0x8fc5514ab185de 0x14aa559c72d0472 0x22ee13780e11176)))) (q (q (q (w 0xc9a55ac8ad07a1 0x2ade01f8007124e 0x2aee1708ab98602 0x14ac33284c307a1) (w 0x196c4598905157b 0x384137884114aa 0x2b0625084ba957f 0x2922561c4c30a55)) (q (w 0x43c3624a4983de 0x2b1e04a8388958b 0x253a564c0230271 0x171c3174acb81b6) (w 0x187422c4acd8932 0x11dc4e685e888b3 0xbbc15f8417070a 0xfc37445e98686))) (q (q (w 0x22ee1f288ba8c3b 0x125624b84951181 0x47224bc22b02ed 0xb1a567c0d70116) (w 0xe622e7c55d0b9e 0x38455e4ad18676 0xf941e84abd87ca 0x1f44414ad381b6)) (q (w 0x17ca56ac3591107 0xd0c45d4ad792ce 0x2b6e012839c95b3 0x2a8a164c5cd0591) (w 0x17741a54aa38e5a 0x11440ad84488697 0x2b7605783988bbb 0xfc61f883f30575))))) (q (q (q (q (w 0x1c161cd87050241 0xf5256fc6050825 0x1dc1ac4ae19456 0x1262571c39b072e) (w 0x69e293852b034e 0x1266168845d088d 0x12d24cec4511339 0x17ec1f64ae585ca)) (q (w 0x183c20c43ed8b86 0x2ab60618aac95cf 0x2b1604580af1589 0x11da574c2bd0735) (w 0x69a187c30f060e 0x11220d3c5c70c5e 0x44a575c44f05ca 0xb6c1cd4aed813e))) (q (q (w 0x2bc6173888e95df 0xf4a579c265126d 0x2741754a1f943e 0x2bd615f838485d7) (w 0x2bde15882d115c5 0xe6a57cc08b15a1 0x12745434afb817e 0x111c015817495fb)) (q (w 0x8240ff4aff8892 0x2f40b98b018446 0xe6405c86e89607 0x119415d4b0594c6) (w 0xedc1d982ba960f 0x118623084469613 0x29e622382e314f1 0xef61df83bd0575)))) (q (q (q (w 0xefe158846509f9 0x131227ec08b12a1 0x12f2585c66912ce 0x60c25b4b0d8306) (w 0x2c4624e8b0f88ce 0x2c4e13d827d1545 0x2b840c983470ab9 0x1cac1ed83d90b92)) (q (w 0x2c5623e86e70e3e 0x2bd2545c2651515 0x19b63368af58686 0x2bfa58bc9670cd1) (w 0x9944544b1994e6 0x2c6e2538aa29153 0x2af258ec2fb0641 0xe7c5114abd84de))) (q (q (w 0x2c865118728963f 0xb542234b23873e 0xc8417182e0964b 0x2a3e4f18a8e964f) (w 0x7401780630b9d 0xe241c283cf07a2 0x2ca617f83208b9f 0x3a419d8b050d89)) (q (w 0x2cae51a83cf160b 0x1cbc596c4170871 0xc8442a8b2f857a 0x289459783969663) (w 0xba45148b2f8676 0xa1438e4b339662 0x2e4077811d024e 0xc9443d86c513c6)))))) (q (q (q (q (q (w 0x28d24f1ca470e46 0xba417f8a29160a 0x2afe55f869f13c6 0x21042d88a470e46) (w 0x1cc443785f70ace 0x291c3918b33160b 0x1cd4334865108a2 0xb5c41b839a9667)) (q (w 0x2cce5998738906f 0x12d439984911609 0x210432d8527091e 0x2ccc28a84db0e6a) (w 0x13d42344b058e72 0xba459783ce9667 0x6842af4b2f9662 0x1c6c11985c91546))) (q (q (w 0x1c7c39581eb03de 0xd0418184f70dce 0x131426382bb02f6 0x105c15e82cb087e) (w 0x136c27a872f15c6 0x2cbc2288515164a 0x1c8428c87310846 0x2c1452387230e5a)) (q (w 0x259c328886f0bee 0x2cca0bdc7350cd2 0x5ec3944b058562 0x174417b417b9646) (w 0x11bc18285d18f7a 0x2cc6017871f0e56 0x154c05082350e35 0xc8415e838d00c6)))) (q (q (q (w 0x291c39186e70e3e 0x132c10284ec8e37 0x1c6c3de4b33898a 0x1cac598873105da) (w 0x296c1d08a470e3e 0xba451183a90cf2 0x17dc1e783d1005e 0x1c9439a834310de)) (q (w 0x2b1a0bdc72902f6 0x5ec393471b8752 0x20dc30e832682f7 0xb1a30ec2d510aa) (w 0x2b1e1c48385003a 0xb5430e80770735 0xd0c2e7461d944a 0x146455f87388b9f))) (q (q (w 0x17dc2b38a470e46 0x1cd42c185bb10de 0x25564aa8a22957f 0x5ec3948b1f157e) (w 0xc340d34abf8e4e 0xb2c57141a78a4e 0x20dc3744b1f8562 0x2cd6327850a9663)) (q (w 0x2a0419d83cf0be6 0x8c1808175056a 0x2a7c1cf82e7007e 0x1cdc30e8855064e) (w 0x604228873102f6 0x108c59282d5089e 0x291c3918721157e 0x137429545f38e4e))))) (q (q (q (q (w 0x1ca42f98954953f 0x114c59745f382f6 0x17dc52387230e66 0x1cbc334865110de) (w 0x2cde1cf87270e6a 0xcec1e68ac50731 0x140c24784c508ee 0x19e459b8b2f13fa)) (q (w 0x288c1cf83b1163e 0x291c391872d0e4e 0x21bc2fb8567082e 0x275c33489670ca2) (w 0x1cd439b872f14aa 0x17321e6c73112aa 0x17cc1e646798b02 0x5ee0bd8729157e))) (q (q (w 0x5d21e6c2b107ed 0x191c27443f78046 0xc444fb44e98b8e 0x81c1b284e88be7) (w 0x2b1617f8324957f 0xd4c597c0bb0731 0x14b455f8526966f 0x2ce618984b4957f)) (q (w 0x1c5259dc45b10aa 0x1c5617e8325009e 0x29ec51284cf1649 0x87c26c44cf88b6) (w 0x2cf61a684f10732 0x2a52598c7151661 0x21ea59fc2bb08ca 0xd4c1cc4a1d943a)))) (q (q (q (w 0x13cc0c18b1a9683 0x29ec25a84bd152a 0xac455d4b1b88b6 0x11d412d4b43967e) (w 0xd7c1a58abf00d6 0x241447583d107a6 0x3a443d85771166 0xc94393804f0d8a)) (q (w 0x1ba459f82fd0606 0x1cac3968b37167a 0x107c1bf84c10e3e 0x146c39884cf0e42) (w 0xe7c41b87390e6e 0x209a362ca470e46 0x2cc4595835308e2 0x12d422887270e2a))) (q (q (w 0x1c7c3958abf091e 0x159c420865b0982 0x19a4328886f0bee 0x146c39884cf0e5e) (w 0x291c3918737073e 0x1d40fd44718606 0xd34278839909b2 0x1cb43628471167e)) (q (w 0x1c8428d841f0e72 0x1c8c39b839f099e 0x6c2ae41fb948e 0x10f4373871f01da) (w 0x12d41a2838108a2 0xba418983cf07a6 0xc0c17085c90e4e 0x1c7c3958721055e))))))) (q (q (q (q (q (q (w 0x2d0c39787250742 0x21bc33485f70ca2 0x1cb4390851b1636 0x1c8c39b839f03f6) (w 0x5ec3948b21148e 0x6e0bd851714d6 0xb5442a8a91064d 0xca4021811e83f7)) (q (w 0xe064b6852c868b 0x287c34f82e913c5 0x27f4247852d04de 0x275c48285010e5a) (w 0x11c62c1886114aa 0x133e15782cb1525 0x21042d8865b08e2 0x187428d87270e62))) (q (q (w 0x1b0a238ca470e46 0x11c439c46c38626 0x1b160ee84ba88e3 0x2a5238ac50112a9) (w 0x1b0c4fe48279672 0x255609382948d87 0x1c524f1c2e90651 0xb9454a447188e2)) (q (w 0x1c56157851b1526 0x5ec3948b2308e1 0x5ec28b801b14d6 0x5ee1888a068037) (w 0x173a238c2bd0715 0x104c2ff85e3115a 0x281e22d8b248b9f 0x1c9a50fca3f089d)))) (q (q (q (w 0x1ca400d873907ba 0x2afe1748a649523 0x28ec58dc36906b1 0xc9c01f86e90042) (w 0x187616a88550c3a 0xb541cd80771449 0x5d40388a808dd3 0xc5401182b5020e)) (q (w 0x215419381fb0c3a 0x108c223844f0302 0x60458982d50e42 0x113c2238a070932) (w 0x1c8453585190846 0xf7c34f8a9107ae 0xb54394801b0e4e 0x1c63928a470e46))) (q (q (w 0x281e03d80731475 0x1c8c39280710c3a 0x7c2ae4071948e 0x10ec21c8631068e) (w 0x114424d8ae10326 0x11dc23e84b5034a 0xc8454982e90946 0xf6c28f86e70e3e)) (q (w 0x1cc420b84af0e4e 0x28b4077807e8c3b 0x20c26d81e700b6 0x1314265800f069e) (w 0xf2c1e38325151e 0x128c23b82bb05d2 0x10e422884b5091e 0x187415e82cb05ae))))) (q (q (q (q (w 0x17dc4eb89990ca2 0x21bc52a86690ace 0x29ac28c8731082e 0x1cb439080710e5e) (w 0xf7c34f87250e6a 0xf5c54887290e4e 0x1c652387230036 0x20e22382e710ad)) (q (w 0xf1e3de85c1158d 0xf1a30ec5191521 0x1c7c395886f14b6 0xf6c1ec8435148e) (w 0x1cd439383430036 0x15721e3c72900e2 0x1942e48b1505ea 0xe241c284cb003a))) (q (q (w 0x296c2fb89d71332 0x1cbc20b886f14aa 0x1cac30e8731078e 0xf641ed86e70e3e) (w 0x1c41a187290036 0x1ca420887270e6a 0xb34230401b8036 0xb360be817480e3)) (q (w 0x6e54885170035 0xe22167c2cf064d 0xd0c1c243c78686 0x187626e88d288c3) (w 0x1a7e04983431495 0x962373c0b70239 0x98c49b471f9162 0xb8c5788a928e43)))) (q (q (q (w 0x3841e84723855e 0x1cb628984b48e57 0x19aa397c4a51565 0x77455947318122) (w 0x292e2b48258948f 0x1cbe3978a470975 0x1ce24dec9bd0871 0x1c7439b87330e5e)) (q (w 0x15442a4854d0a86 0x2aac29c401b8036 0x1cce25a81850a1a 0x1ca250fc2d5143d) (w 0x116c223401b8036 0x2a3e28684b494d7 0x12a548c0ad0241 0x1dc09c4315862a))) (q (q (w 0xcbc3a04aab804e 0x2b8616b839a9567 0x1d42578c3390e8d 0xf745454b138672) (w 0x2c5607786ea9517 0x19ea578caf10ea1 0xec434e4b21815e 0x23a41d88b209647)) (q (w 0x9bc2964b218eaa 0x2c560788b149657 0x2272598c0510649 0x3942ae489d8762) (w 0x222c1424b3981c6 0xc3424d488b84ca 0x2cfe12f8286967b 0x1d2c00a80110dd5)))))) (q (q (q (q (q (w 0x8c0e382cc9687 0x2d161ef8a44859b 0x2a7a5a1c00b1685 0x7540e64b4784ca) (w 0x2d2e02883289693 0x27464e8817903a1 0x242623083431211 0x26b60e789ad03a1)) (q (w 0x236a5a6c19f0395 0x5a422448db8126 0x1876132861c969f 0xe125a8c059064d) (w 0x2d0a483c3d5120e 0x1544437474b8e96 0x16d622985b49687 0x72a5a9c18102f1))) (q (q (w 0x164c0de4b5582d2 0x2d66070896296af 0x2d6e11b823d0e95 0x2d7606d84090221) (w 0x1b525afc1db0975 0x279a5b0c6df0672 0x26e613789631372 0x16b62d1865b0b59)) (q (w 0xe6a5b1c1ef098d 0x85a5b2c3971556 0x75425d4b6783de 0x2dae2c981c096d3) (w 0x232e0dc83311195 0x2db643e80590801 0xe6a46ac8d50515 0xb5c4ff8b6f9636)))) (q (q (q (w 0x2dce05f88be96e3 0x4f25bac90b13a1 0x2fc43c4b7780ea 0x5340cf4b7990fa) (w 0x2dee4d689d102f2 0x48a5bec9d10082 0x100443e8b7f9482 0x8bc0974b8196da)) (q (w 0xc0415a8b838786 0x1ec1cc80d5064a 0xb2c09c8b7d01de 0x1e0c19382d705aa) (w 0x48409188790802 0x10045208b6d10fa 0x2df65b6887d0246 0x2e160e880411359))) (q (q (w 0x2db443e812316fa 0x2e1e06a812e96fb 0x1ec1cc8b898526 0x21e43c1813901de) (w 0x7345c081210246 0xc925c0cb6d10fa 0x25c45be8b810916 0x2e065b6840110f2)) (q (w 0x233444582930ec5 0x73c0e881890a32 0x48406b8b7d1702 0x2db443e853b0246) (w 0x74402289b696fb 0x2de443c80b9117e 0x2db443e840116fa 0x124e24985289703))))) (q (q (q (q (w 0x47c09388d513d9 0x1d1c045853b01e2 0x21f405c88bf0182 0x2db45be8b7910f2) (w 0xa3246acb8102b6 0x2332146c53b04c6 0x1f943f185171432 0x6240e681db0a36)) (q (w 0x2db445988eb04b2 0x7bc3f3828d0ec6 0x2e040ad808b1206 0x1f2c46a86af01c2) (w 0x21f45be80c10e8e 0x166410c4a1990f2 0x1d1c5c0815b1432 0x2df404588790182))) (q (q (w 0x6245ba4a1990fa 0x86c2cc88b3131a 0x1fac28b87e703de 0x2de40458a1904de) (w 0x3043a38b6d0802 0x56c43c887d16fa 0x235435780e11702 0xb8c16f48d58f96)) (q (w 0x28661ce8399131b 0x1f945b6c3310f49 0x2de622d89a496eb 0x2df609d813903a1) (w 0x166e14f82a10b35 0x2e0a5c0c05912e1 0x2dec18082b501aa 0x2e1a5bdc2cb0916)))) (q (q (q (w 0x2dec4e881cd11de 0x3bc03d839d0732 0x48402186f9140e 0x1edc5c080590246) (w 0x23541fe87cf07fe 0x10044db887d0802 0x1144e848ef90fa 0x2dee193832505aa)) (q (w 0x23bc06080b90df2 0x1641ff87b71702 0x23541fe887d0802 0xd16027834491ab) (w 0x23be05f80b90df1 0x48408e8a071185 0xb5443e834511de 0x5d25c0c8790802))) (q (q (w 0x5d6223844f0302 0x4744618055141d 0x235443e80c10242 0x283e5c088790802) (w 0xdcc107851109fd 0x10543eb851709b2 0x194410a843f03de 0xe6415e88e1114a)) (q (w 0x47403c807b073a 0x21f402788c311de 0x1c9c0b188790802 0x1d145c089dd11aa) (w 0x22c48f44ff941e 0x13fc39381630242 0x2e044ee8a0f0e8a 0x1ca227fc8d510fa))))))))) (q (q (q (q (q (q (q (q (w 0x1f8a470c8d5118e 0x167410c491f8322 0xff4394816311c2 0x1f8a507c8d509fe) (w 0x2e0e3f38b818a36 0x95c12c81ef0322 0x1f9a5c3c8d50e52 0x1fac28b821503de)) (q (w 0x16742d48b8704de 0x35c07786af11c2 0x22c090811d1186 0xff43948163141e) (w 0x238643e88d509fe 0x283e05c8a070239 0x230c45f80bf0241 0x21f416a8345141e))) (q (q (w 0x13fc1fe88790802 0x1e424b8222941f 0x48408e88c300aa 0x21e420088d50182) (w 0x1d1a24bc87d141e 0x283c4ee849711c2 0x1aba24bc4ff07fa 0x1d1c0788163051a)) (q (w 0x22c05f80c1117e 0x21f44618121023e 0x13fc1fe872910f2 0x277424b89ed11aa) (w 0x88c3a3428d941e 0x20e40df815b02c6 0x1abc13182890b62 0x2e408e80ef00f2)))) (q (q (q (w 0x14ec50789dd051a 0xff4394887910fa 0x125c4f688d509fe 0x108c58e82ba851b) (w 0x27fc1b4839a892f 0x24ac15d44ff85ae 0x24ae20a847c91c3 0x26aa4aec05512b9)) (q (w 0x26c412a49ab8322 0x188423d49b1837a 0x2e408e4621837a 0x283e16a844e93ff) (w 0x15525c3c2d502e9 0x132a2aac191082e 0x58c2aa4b8b8676 0x2e364f78b008aab))) (q (q (w 0x29825c7ca4111ed 0x14ec5ac83e504de 0x2d641378a8494c3 0x1364466895709b6) (w 0x155420f87e70a2e 0x1ca44ee853b08de 0x2a1635787cb11aa 0x19942d388a50429)) (q (w 0x1f2c28d87e703de 0x2e4646a872902c6 0x1f8c5c885190fd5 0x35c3578747150a) (w 0x235430b89dd11fe 0x21f408b839d057a 0x14643e94a85851a 0x16ac2b880fe9723))))) (q (q (q (q (w 0x1f5c0f782570ae3 0x23341f5826f0a36 0xff406b87d31722 0x23342d689629723) (w 0x1f5c26c84db0a2e 0x2e442378555083e 0xff439386ad0e8a 0x185c1ce82bd150a)) (q (w 0x3bc03c807b13ba 0x35c46a8b8f140e 0xa3443e811711fe 0x7bc264411792e2) (w 0x1f8c2488a60883f 0x155646a87290a36 0x1fa441884dd11a1 0x11cc5c145ad8a76))) (q (q (w 0x58c21a87e90b5a 0x2c222d6c8d50e52 0x278a191c3930646 0x105c5068a310726) (w 0x2b143f148d18922 0x27342aa87e711a2 0x16b4357859d119e 0x22c43e80c10e8e)) (q (w 0x3040f787468b5b 0xe4c19348d190fa 0x23442aa87e68727 0x1d1c0b185ad0436) (w 0x2e406080bf11ee 0x2354394887d0116 0x255c09187cb0d5e 0x15563f5811710fa)))) (q (q (q (w 0x16b608b812310f9 0xa2c3b181270aa9 0x14ec10c88cf0b62 0x22043a38163051a) (w 0x22c46a8729022e 0x21f408b812310fa 0x19e416245558672 0xff43a242c5852e)) (q (w 0x45c44086798e8e 0x266426448cf90fa 0x11ce23987e891a3 0x235423983fd1429) (w 0x11ce2378435095e 0x2382191c0130645 0xc8c5828517163e 0x4c21a84af08e6))) (q (q (w 0x233c04585550e02 0xc8c28c89de8647 0xff439343238aaa 0x235419184738e52) (w 0x21f405c80bf11ee 0x15560f782148647 0x45c43e83230245 0x10bc59287ee8647)) (q (w 0x23542394727885a 0xc8c48589dc88e7 0xe3e1c783268647 0x1ca63f283fd0fa9) (w 0x233e3f383fd0fad 0x4c19382cb11c1 0xbfc4cd89de91c3 0x186c2c98473064a)))))) (q (q (q (q (q (w 0xb544ee8163087a 0x45c4408679057a 0x2fc05c88f708e6 0xc9c228887d0b5a) (w 0x1f641fe87e893c7 0x233c28b8a94941b 0x27b250ac9df082e 0x2b1450a4a61824e)) (q (w 0x1674426843f150b 0x277415e81630432 0x11cc1b68a25072e 0x23dc47082b50116) (w 0x1c0419187290172 0x19e42d680bf13c6 0x2c1608b887d1102 0x146446784dd1199))) (q (q (w 0xba423e4b838a36 0x10fc15e81910652 0x233c59289dd082e 0x23dc00984730846) (w 0x21f42d680bf0172 0xb542264b8f93be 0x11cc0ad816313ba 0xbfc1a684229723)) (q (w 0x4c4f88a25170e 0xe5c1a68b8e9727 0xad450a843f057a 0x8642ce89cd109a) (w 0x19e44f1808b1722 0x1c044708b9313ba 0x16b405f80b911ee 0x45c44083230e52)))) (q (q (q (w 0x25ea426c8d510fa 0x2e0c46781ef150a 0x2e4c4ee884d0a36 0x2c1428a8a0d1722) (w 0x220433c88d513c6 0x238415a808b022e 0x16b405f80b911ee 0x1c04191872910fa)) (q (w 0xe6a08bc5ad0726 0x184a191c2e705ca 0x45c200439393ae 0x16b60c889b0822f) (w 0xe741cc80251319 0x2e340118b00909b 0x23de1cf8ae891c3 0x16d629d85b513d9))) (q (q (w 0x25ee0118025089d 0xd3c1cc839f0b69 0x230c43e828d0236 0xce430645b5822e) (w 0x230c08b498d917e 0x268453083f89187 0x11cc146887d0a3e 0x278e1e183989363)) (q (w 0x235430b807d045e 0x45c20080550236 0xa3443e81291186 0x58c4f58862942b) (w 0x4bc06a839893d7 0x185c50a807d14c3 0xc8415e89eb0cf2 0x23fc46a82bb0622))))) (q (q (q (q (w 0x100402a828d0236 0x1c04461887d022e 0xe62542c9dd08e6 0x2a12574c34f06e2) (w 0x2ba438088ff07e2 0x21f408b811b1186 0x133c4d888cd051a 0x277c23981910802)) (q (w 0x19e40fc86169363 0xd4c1ce82bd13d6 0x154146811b11aa 0x11cc43e81170802) (w 0x256c4e04a8593ba 0x12f4247872908f2 0x8ac148846b0a72 0xe7c4ee8b89025e))) (q (q (w 0x256e506828d01aa 0x92c394818312dd 0x27244ad81270b6a 0x23fc58482bb141a) (w 0x2a1426789df0e02 0x1f41cc80d503ea 0x235420080550c2e 0xaf44f586791186)) (q (w 0x45c08d847313ba 0x522dac28d10fa 0xf0c09782330092 0x3542da82b5142a) (w 0x7d4037807d0732 0xaf44f586790c2e 0x230c02a811911aa 0x133c4ee84730e02)))) (q (q (q (w 0x21f408b811b0802 0x7bc31d45b5851a 0x1f430b867910c6 0x14742da839d0676) (w 0x23544d88a85119e 0x100402a828d0236 0x2774461887d022e 0x16d64ef84730322)) (q (w 0x1fc1b982110111 0x261c431408989b2 0x19e2108c47302c6 0x2240f3821103f2) (w 0x26844f681270252 0xd4c28b8399119a 0x6442da8417119e 0x230c146811b0232))) (q (q (w 0x21f408b84730c96 0x2c22044c9df13ba 0x13245c18a0d163a 0x7bc0df858b1332) (w 0x1f430b867902c6 0x23541ce839b0676 0x154146811b11fe 0x100423987011186)) (q (w 0x233c4ee887d022e 0x155433c42118a36 0x146c46785b5942a 0x22410884010596) (w 0x28345c185088c77 0x14ec1cf863b0766 0x18ee04488a50c9e 0x18ec1cc834f0b69))))))) (q (q (q (q (q (q (w 0xa3443e81170236 0xb2c28d88cf1186 0x22410888a50802 0x142c22987288b6b) (w 0x283423584bd073e 0x8ac14984f906fa 0x2854037807d045e 0x19e427cc61703ea)) (q (w 0x49c2da83f902c6 0x193c2d8828513da 0x235429d858d1072 0x230c02a828d0236) (w 0x277443e84730a36 0x8441658519119a 0x16d620081170112 0x46c46a853b09f1))) (q (q (w 0x277428d88c300aa 0x100408b82110596 0x21f4146812707f2 0x11ca27cc0890a32) (w 0x624246463b90ea 0x114c25881bd091e 0x11ac31b84bd0e52 0x8ac1498653141a)) (q (w 0x18ec33c84f9045e 0x2774239828d0a76 0xc7c165851b0842 0x45c20080890422) (w 0x1df42ad44f98b6a 0x138c12b8145078a 0x14a429681e70856 0x23ac33c848f0c2e)))) (q (q (q (w 0x5940af848d0b46 0x62c2d885b302c6 0x6fc0998189031e 0x27b44d08265050a) (w 0x84418f85b509f2 0x27744668421119e 0x22428c851b08e6 0x235429d88c300c2)) (q (w 0x100402a828d0236 0x125a044c87d022e 0xe6c1b484d10646 0x28ec227844d0e4e) (w 0x23fc044843505aa 0x45c200828d0236 0x10544e1408990fa 0xb5446a821302ea))) (q (q (w 0x28ec1a988cf0676 0x100402a804f0272 0xa3443e811b11fe 0x56c0df858b1332) (w 0x57e08b84730112 0xf0c2848b83099d 0x16dc4f6822f141a 0x193c0af867901aa)) (q (w 0xda41cf81bf0b1a 0x56c29d8a3b0dd2 0x15402780890272 0x11cc146811b11fe) (w 0x27bc43e81170802 0x21f402a808911aa 0x226a044c1170802 0x32208bc0bd016e))))) (q (q (q (q (w 0x1f820afc007001e 0xb94193416582c6 0x116c2244211952a 0x2260448878851b) (w 0x7a60f4826904a9 0xc0218fc15b0b49 0xb9449343c58622 0x11ce17189268803)) (q (w 0x12d224bc0f1023d 0xcb43ae44f988ca 0x24a400d453b8ec6 0x5960b287468b4b) (w 0x1ae22dac8d70e35 0x1b522dbc6df01b2 0x18de36f86cf065a 0x18ee3b683390ec5))) (q (q (w 0x1e82329c8490fc1 0x276c2c14679865a 0x44005860a8e03 0x6ac0cf47298ff6) (w 0x72a43cc1cb1073 0x564008800b0276 0x564008800b0272 0x2ac029812090fb)) (q (w 0x72c01d8ac89187 0xd0c52248cd839a 0x21f600a887c919f 0x1b6400580110bf9) (w 0x1bba46ac6d9002a 0x1d9c0058011002a 0x256e0ea88cc9253 0x1d824c3c0530ddd)))) (q (q (q (w 0x14c0a549a185de 0x6b425d49b1809a 0x261e02689869383 0x1d8c4edc32f0eb9) (w 0x2b7406a812093bb 0x8c02c817693bf 0xb7657582dc93d7 0x27b611180790dcd)) (q (w 0x27be0c1817f0395 0xd5a506c2bd089d 0x6644d64a1586d6 0xce43fb4a8583a2) (w 0x2ba619787b49593 0x2da2582c32f0f61 0xcbc3d74b69894a 0xf741ef86be8f5f))) (q (q (w 0x2e2619786f29707 0xf0a4efc0ad13bd 0xec43384b8f86d2 0xec43434b918d7a) (w 0xc8c2354b938fb2 0x2e5e24e84b6972b 0x72c029817f02f1 0x3bc4ff4b99839a)) (q (w 0x2e6e19787e293ff 0x1faa5cec32f0f95 0x30447d4b9f95d2 0x2e8e0b682229743) (w 0x2e9611c823f0015 0x26fe4e287af137d 0x48a4e2c107025d 0x17c0914ba7804a)))))) (q (q (q (q (q (w 0x2e9a5d5cb771753 0xcbc3d14ba7817e 0xec41968682975b 0x2ec619787b2975f) (w 0xfac3ed4baf975e 0x2ebe5d788349767 0x2e0e5c18bb30d59 0x12a5d9c32f0d05)) (q (w 0xc6608081030632 0x1e82013c0270241 0x2e0c4ab4bb5865e 0x2ede19787ac92af) (w 0x2ee64bd8171039d 0x2eee0ec81d511a9 0x1086246851b0841 0x27bc0e7803d033d))) (q (q (w 0x12360c1817f029a 0x288a5dec45b096d 0x2c325dfc0890aa2 0xcbc3674bc188ce) (w 0x2f1623384bc9787 0x12f258bcb17098d 0x250458b4bc783b2 0x112436386db03de)) (q (w 0x2c44211817f0466 0x1b8426d84670d9a 0x8fc364417f89de 0xfec044817f0aa2) (w 0x13dc28a417f8daa 0x7bc5c5837c962f 0x1b844a082bb12ce 0x14e428b84a30cd2)))) (q (q (q (w 0x250636c86cd0a32 0xa1c2d9856f01fd 0x1b4c34d826301c2 0x15444a083d707e2) (w 0x1b2436380890daa 0x82c10682390452 0x29ec36d86d90d9a 0x235458b846509ee)) (q (w 0x2506289817f82fe 0x250458bc5330969 0x250458688d49717 0x13dc10585389283) (w 0x2540f785b4961b 0x1b8436986c70686 0x1b5404485170452 0x2c241de86d10ce6))) (q (q (w 0x2e2c4a08b0d0946 0x5fe36c86cd02fe 0x10e22dac2ef07a5 0x2416f45d78bae) (w 0x2a2a4a0c35915c6 0xb9c2364a8b8112 0x1622173c513030e 0x64423c45898322)) (q (w 0x2f261ee86d29717 0x3e2231c4630891 0xc445494bcb8086 0x2082188c2e1124e) (w 0x244e48987eb0a92 0x22de50d88b70ec5 0x2f361f8827d0a71 0x14f25e7c5511261))))) (q (q (q (q (w 0x2d92427c417109e 0x6d425d4bd18056 0xe9c1d5868897a7 0x1a5c1d487e897ab) (w 0xec43424bd797aa 0xec43394bd98f72 0x27b605b89ec97b7 0x2f5e5eb8bd90f8d)) (q (w 0x2f7634183a90f41 0x299a5efc8fb1135 0x1a425f0c39705ca 0x1f9a5f1c7e30752) (w 0x72a5f2c6950752 0xba45984be7807a 0x2fa605a86d09663 0x73a5bdc05116f5))) (q (q (w 0x77446a4be797ce 0x8e446a4beb83be 0x6040e74bed847e 0xabc1084bef830a) (w 0x2fc618083248423 0x5400c4bf3855e 0x8e43f98ba50022 0x161c2ea4ba5847e)) (q (w 0x42401a804a8b0f 0xad41e040358206 0xa942114103855e 0x108e1518aaa8783) (w 0x12b218ac0390629 0x30408b44ad8862 0x17561168b5a822f 0x17ca555cbd517b1)))) (q (q (q (w 0xa8c0bd45f38542 0x29fe2048a7e82f7 0x2a7a384c0150e11 0x15044f34a9f8a7e) (w 0xf1e20283c693cf 0x16fa5adc0c31745 0x102456945bf880e 0x2e8e207811095a7)) (q (w 0x21ea54dc4071535 0x101c57a4bd58812 0xace15983be95eb 0x2d0a1dfc40d15d9) (w 0x15441434aed8806 0xd2e14d834a9687 0x13a2581c0091605 0xa642e844e98856))) (q (q (w 0x19b6203866c8ba3 0x26e25bdc00716f5 0x5545e649b98a82 0x214e2a38852979b) (w 0x1892510c53f1441 0x15144bb4625880e 0x1256214849492ef 0x241a44ec5491139)) (q (w 0x102434f4907880a 0x198621386608d3f 0x2ac2206c40d11b5 0x103c2ec48db8816) (w 0x2a862a58aa08bb3 0x173a558c54b0515 0x56438445cf87fa 0x1c6e1ff871a8e13)))))))) (q (q (q (q (q (q (q (w 0x2c7a230c40508c1 0x15144454b1f876e 0x2f662a7828a9117 0x24223c3c4070f0d) (w 0x76c5234405880a 0x291e2a28af29213 0x22a2205c40b0bd1 0x8456d45e98aa2)) (q (w 0x2b6e0b68b009153 0x9c404080ef0631 0x3844674271801e 0x105c21d431987be) (w 0x2fd60038aa4919f 0x110c5a94bf78246 0xcbc3544bf98056 0x2ff60d6819e97f7))) (q (q (w 0x26dc0e68485008a 0x2f9c5fe448580b2 0xabc4c04bfd8396 0x4c00b86ee97ff) (w 0x300e15f843c9803 0x301611582251545 0x301e2178431096d 0x30263da82bf1019)) (q (w 0x12ea605c2df0735 0x2ffc2354c0d97fa 0x303e07786e697ff 0x304605b81f90445) (w 0x65c0a44c13930e 0x30040fb81f91252 0x30565f989269803 0x1044664c1796a2)))) (q (q (q (w 0x306624483c0919b 0x306e2248aeb08d9 0x220260ec0ad0239 0xcf260fc0c111c2) (w 0x2f45be42c38586 0x1442fe433d816e 0x114c40e4c2180ae 0x545be4c239012)) (q (w 0x4400a8642984b 0x30a63ff8c278016 0x23fa16ec2dd089d 0x30ae006889b022e) (w 0x1f22616c2ef07a9 0x11f2617c7c509ba 0xad43784c3185de 0xf743b94c338562))) (q (q (w 0x30de25284ba986b 0x72a1b6c36d0731 0x195c1934c398332 0x2fa43394c3b839e) (w 0x30f624e84ba97d3 0x13122fac5f508f9 0x13744014c3f8686 0x1ca2401c7ff0ff6)) (q (w 0x5432188bd09ba 0x200e401800b0022 0x2c0088015027d 0x5bc60d442d885a) (w 0x310e00a81389883 0x311640d84dd102d 0xc922b5c56b164d 0xb8c4fb4b27838a))))) (q (q (q (q (w 0x27de1cc839d11fe 0x12f2623c3ab078d 0x2ffc25e41c38386 0x14fc32e8a9e97ff) (w 0x104c44a8a9e8cbb 0x8fc11c842c912b 0x8a4119842c9893 0x30ee02c8c3a9897)) (q (w 0x1a3400880150ced 0x62346c68d0016 0x1fcc00a80110016 0x54005813a8fe7) (w 0x4400586f2989b 0x1d023d4c7a9002a 0xb12627c7ab02c6 0xe4c5c54c5186c6))) (q (q (w 0x22fa1c9c1630876 0x5c15083211712 0x2e26006829f0026 0x21fa629c59310fd) (w 0x3643564c55918a 0x31660888bd518af 0x2bfa62dc1910c41 0x10c425a4c5d88b6)) (q (w 0x105c3e84c5f885e 0x1e9417787ca98c3 0x315e0748c5698c7 0x123c43e83930e5d) (w 0x12cc228822f0e96 0x182c22d8607082e 0x145c00880150016 0x127425287f30862)))) (q (q (q (w 0x8521c9c23f0472 0x1cbe0b18b8b13b2 0x4e455189090395 0x564008800b0276) (w 0x8e421884a5002a 0x105c3974909847e 0x2bfc303872f83de 0x182c1c989090372)) (q (w 0x5400587f30a2e 0x12943a5842d0022 0x8e4218848f093a 0x2e921c9c23f045e) (w 0x145c394898b0a32 0x8bc3a586071213 0x1d2a4ecc239047e 0x8e411f822f1212))) (q (q (w 0x8e44ec800b0fde 0x24243f749d9847e 0x8bc3a589d90022 0x1fca484c239047e) (w 0x145c3fd85191316 0x1d2c48480150fde 0x3174117823f0472 0x8fc216822f0372)) (q (w 0x301c43e49098472 0x242455181db13b3 0x72a484c23f0472 0x1a12551c15b0312) (w 0x1d3a342c09f0122 0x22c1cc4c658322 0xe4c362890898cf 0x1d544c5880a8727)))))) (q (q (q (q (q (w 0x204c613822515fe 0x2a5a362c3c1103a 0x2243978b8b123a 0xec45114909882e) (w 0x251c5114c278a92 0x31a604487e10d1e 0x2243f38c270d29 0x1f8c613869098d7)) (q (w 0x2246348c6b1212 0x1ca4484860698d3 0x4400a800b0fe6 0xf0457f8c69046e) (w 0x31a6044801b0d8a 0x540058c27117d 0x8b4112868d0022 0x22400d86c518d2))) (q (q (w 0x22fc1ef86f8984f 0x4400a800b0c66 0x1adc48486b498d3 0x1d12484c3df0d76) (w 0x1f4c3eb87d10e5e 0x1d1c39787e098d7 0x31ac48487e30fce 0xf04634822515fe)) (q (w 0x22fa397c0890036 0x242600880150016 0x2a5a397c72f184d 0x105c45f8b8b0a92) (w 0x1ca409c84490c0e 0x5400587f302b2 0x1cbc01a820d0022 0x76c044801b0d8a)))) (q (q (q (w 0x10c41e081830526 0x345e846c5891e 0x67c0e6472f800e 0x1a6a54bc0070046) (w 0x5e25e8c0e101d2 0x24c3a14c27952e 0x12f2342c6850cf6 0x12d425284a30d8a)) (q (w 0x1b1628b85190726 0x31a61478535096d 0x31ae0de887117a9 0x181a484c7df1211) (w 0x1fbc00880150016 0x1f8c4c587e08fdf 0x1b12636c7e70e8e 0x1ca2362cc69162e))) (q (q (w 0x314c2c14729802a 0x31a65b58582962f 0x58c4054c6f82c6 0x6446354c718eaa) (w 0x2a362078a8c98d7 0x862639c5410a79 0xdcc4424c75813e 0x22dc27b891a98ef)) (q (w 0x165e2cb857a98f3 0x155220fc343083d 0x19342d08507086e 0x145221bc8410b06) (w 0x201263dc433085e 0x6fc43f874f02c6 0x205432c876a98fb 0x19642a288a698ff))))) (q (q (q (q (w 0x153c2a58818914f 0x280e0a98a029903 0x292238fc71f07a5 0x2f52524c7430d0a) (w 0xce43dc4c8390c2 0x21464288506990b 0x1982643c3e70b8d 0xf9c2e44c8987d2)) (q (w 0xfa464343e787d2 0xb660b882d887d3 0x149a643cc850f85 0x3bc47a452787d2) (w 0x2d5e5ab858291eb 0x2d8a645c3dd0f6d 0x1eda5b1c7c5185e 0x273423c4c8d81d2))) (q (q (w 0x324602881cc991f 0x73a649c97b05b9 0x154a64ac05702da 0x5a42314c9781ca) (w 0x292e525858288c7 0x291a49bc403126d 0x123c5434c998112 0x327604488409937)) (q (w 0x32861438c9f8b62 0x11d6296847507a5 0x160a651cc990ebd 0x9d437b4ca59906) (w 0x9d411e86f6994f 0x32a60958237052a 0x32ae0748543129d 0xa54340823f194d)))) (q (q (q (w 0x1edc65587b8994f 0x1ee2455c6d11156 0x74c37b49a39346 0x32a6654823703ae) (w 0x328a655c51b0f81 0x2f5c5114ca39346 0x1e8424284ba995b 0x1ee4642832f0f86)) (q (w 0x154a242cca31156 0x6c408048ab8136 0x32be5a984bc9947 0x2d4a2dfc5f10b7d) (w 0xebc1a54cb18046 0x32d61ef872a9967 0x1f0265bc36309d9 0x15443dc4cb98a32))) (q (q (w 0x7bc28b87c49977 0x2242c14cbd8e86 0x327e64f828a997f 0x2f5c4224cbb9976) (w 0x16c45584cc18112 0x32ee65d875e9987 0x95a662c0ed14bd 0x145c3e281ef142e)) (q (w 0x2a5e54b8cae998f 0x32ea135c26b0ab1 0x323452449a39346 0x1232524c5170f8a) (w 0x29225cbc187172e 0x22424287c91952 0x15244a74a499976 0x292435580d90f8e))))))) (q (q (q (q (q (q (w 0x15524a7c0890f72 0x1f140ad84511086 0x145c28c8bfd0d8a 0x32145eb85390f86) (w 0x9cc3408129041e 0x210e3e387b90a92 0x1edc2d583df15bd 0x1aac11e8bd7198e)) (q (w 0x97413b82790dee 0x1f1c3dc85490112 0x268c4a786d11086 0x1d0c24287c91976) (w 0x9245cb897e9493 0x210c52482950252 0x1d0c3dc894f0da2 0x268c65d84850f92))) (q (q (w 0x73c02c86789087 0x1f0c22987bf02d2 0x193c2858451145e 0x8f45eb84130c06) (w 0x9cc13b85370dee 0x1ee42a4808907ae 0x1b1464345378f8e 0x180c327850b08a2)) (q (w 0xa540948bd70826 0x15244a786d10a6e 0x12143e480890f72 0xf5c4d187c71976) (w 0x15fc5d145379086 0x1efe4308ba28cf3 0x32ec29b8393190d 0x1f22242c4850f92)))) (q (q (q (w 0x14de3af8089148e 0x12ec4a983170575 0x106427184c69087 0x15742ad8611028a) (w 0x2d9c0b0815d00c6 0x8524a7c1ef0aaa 0x21fc3e049a382ba 0x164c24287250a36)) (q (w 0x1f243dc85430b06 0x38c64b4a2f8112 0x2b7e12881109493 0x5840ae8a490ab1) (w 0x9540f481c104da 0x160c2b4859314be 0x1cfc0b1894e9493 0x160c2b485a113a6))) (q (q (w 0x62c0c7866912ce 0x150c0f78a490322 0x1de43dd86f50da2 0x21bc2b38a4915be) (w 0x150c51787c503de 0x1eec3bc80890f72 0x121439287430dea 0x22aa4a7c6d10f92)) (q (w 0x5744c74097812e 0x22ae0c5818f02c2 0x96a4c7c1dd1581 0x58405145618ac2) (w 0x15642b681bb0c72 0x22cc0f4825504da 0x28e2c1859314aa 0x28c1288c8b0cb9))))) (q (q (q (q (w 0x42c37a87bb00d2 0x2242c185a11346 0x28e0f787b90a86 0x15642de84370831) (w 0x274c0c8818b04d2 0x268c4a580a314be 0x16843268b630992 0x160c42088b31332)) (q (w 0x1f1461781ef14aa 0x1bd43dd87c7145e 0x253c24287250e86 0x1f243dc85430112) (w 0x77411c86f68147 0x1c020ddcca703be 0x49c50b44378322 0x5840ae89908adb))) (q (q (w 0x23ac29584e3037e 0x1f0c6398a55118a 0x297412a818b0376 0x285c1ee80ed01d6) (w 0x1bd43dd87790f6e 0x1f142b681ef0a86 0x22454180890f72 0x1f140f787b90a86)) (q (w 0x49c0dd8c8689c7 0x28bc271826f0d56 0x121439287430146 0x28e29b894f0f92) (w 0x6ee2ac85bd0831 0x1cfa271c58f10e9 0x58c3dc85510112 0x1ee42a88ca08a6f)))) (q (q (q (w 0x128c15d456d8ebe 0x1c0628b80a28b1f 0x253e2638cb70995 0x157c2de86490832) (w 0x9340e049918ab2 0x164c2d08215049b 0x285e2a881630b06 0xd242ad818f1989)) (q (w 0x131c26584df00ce 0x177e2ef8a551332 0xbc5ec8b3d08f5 0x64452f80630ab6) (w 0x16f431885df0832 0x5840a285590abe 0x16ec2d085551346 0x29542c1863913ae))) (q (q (w 0x285c38087c503de 0x1d0c37a87bb0ef2 0x28c28f84850e4a 0x9843dc85510112) (w 0x1f1c3af856d04be 0x285e07687b68c63 0x285c2ad80eb0f6d 0x253c20c819114be)) (q (w 0x15642af85bd0c92 0x15540b0815d028a 0x29542c189990b42 0x14dc28b87c503de) (w 0x147c37a87bb0ef2 0x9843dc85510112 0x15b4318850104be 0x121439287430ebe)))))) (q (q (q (q (q (w 0x138426345378146 0x156630781450832 0x15642ad80630c71 0x63c0c581bf02c2) (w 0x274c21b82551346 0x168428b87c503de 0x160c45989990b26 0x1eec3bc84e314aa)) (q (w 0x121439287430dea 0x1f1c2a480890146 0x10dc65c40638f72 0x1d0c38087c503de) (w 0x153424287250112 0x28c03183930f86 0x1552031c7b90a6e 0x15242c184378b42))) (q (q (w 0x1534271456d8f8e 0x1f142b683930f86 0x1c943a181630e02 0x1ee404480a3090a) (w 0x164c126456d8a6e 0x18c3e385490b06 0x121439280890f72 0x160c2d08743042a)) (q (w 0x2243dc87c70a92 0x16f62a48b56849b 0x132430884e10abd 0x15642ef80670832) (w 0x156c31c8a551332 0x6440c7818b0ab2 0x145c3e281ef0b7a 0x2664126816102ba)))) (q (q (q (w 0x1de43e3854914aa 0x1c943a186f50f76 0x1ee404480a3090a 0x153439f424d8ada) (w 0x15740338b668b7b 0x131c26484190c22 0x63c0c58991040e 0x5840ae8b570322)) (q (w 0x32f438087c50b7a 0x29542c189990b42 0x1d0c37a87bb0ef2 0x140403180890a3e) (w 0x153424287250ada 0x28c12683930f86 0x218a031c7b90a6e 0x1a1436840678322))) (q (q (w 0x81e1b888428147 0x24da126c55b0ab1 0x9942c444858aa2 0x129c58344c98aa2) (w 0x952253c4bb097a 0x81456685378322 0xc341b284e90286 0x168c475852d0a56)) (q (w 0xa2454585b10b66 0x50e1ee82650aa2 0x14e2186cbe71699 0x226a2b6c3d704ba) (w 0x61c53a4589814e 0x142c1b284ea8b47 0xdec27d43658a0e 0x275c23e41098212))))) (q (q (q (q (w 0x3fa275c41714aa 0xbbc4ea40ff87ca 0x150c1ee8a1c8b7b 0x1dcc34e87608bbf) (w 0x1bd61d38bb08c63 0x1c0641083dd0fb1 0x182a392c3bf0d91 0xbc2e8473f878e)) (q (w 0x1d0e19787a8805f 0x104a421c3391035 0x21c40e046f58dea 0x213c40948718226) (w 0xa6c1c64937857e 0xdc0834991852e 0x27561ee852a806f 0x285e0da81af1779))) (q (q (w 0x2d7250ec9510d91 0xfac5744a2f90c2 0x297637a8a4997f6 0x2b4a53ac1df1789) (w 0x15043f24ad38686 0x104c1ee8bac95bf 0x1a1404a8672960f 0x446264b3d86fe)) (q (w 0xe0c1e84b4d82b2 0x173416343838bee 0x173615e8460858f 0x288c43783830af9) (w 0x2d5e46c83be8707 0x2fea394c7fb0e51 0x202a37ac6f507be 0x1f5249bc81d126e)))) (q (q (q (w 0x1b925b1c81b07ba 0xf5c0834b979792 0x2f662a9862a9793 0x1d7a2dfc5bf16b9) (w 0xe0a5aec7b90aa2 0x3a42be438381d2 0x10ac2138504985f 0xa9414f84468a0b)) (q (w 0x31361e08448854b 0x2954482830507a5 0x2407c4c8587b6 0x26cc4094c87800e) (w 0xbe182802e9367 0x2a32645c45f0979 0x24c2646c2970532 0x7bc5414c978a96))) (q (q (w 0x1aa417786b6994f 0x32de004805e9953 0x300a65cc0a70bf9 0x543194c0382c6) (w 0x183265ec0110016 0x1836008800b002a 0x33160f783430995 0x2302390c5510e41)) (q (w 0x1fd638587f50f22 0x331e1ed83d90b91 0x332640a83dd0fa5 0x862665c1af186d) (w 0x333e0ad8ccd8116 0x156e07580ed0ab5 0x2832634c19118d1 0x2f543644a0d82b6)))))))))) (q (q (q (q (q (w 0x334e62a857a99a3 0x1a8a53ec19114f9 0x17d453f4cd587be 0x6d425b45f58322) (w 0x336617a83d499af 0x6a45a64cdb81ce 0x24de49b87b299bb 0x1b4a467c163119d)) (q (w 0x2bd44024cdf98b2 0x56c2aa4ce18f5a 0x28be51785f899c7 0x205440783931025) (w 0x339e43d86dc99cb 0x10b2674c87b0d9d 0x9cc6144ceb83ba 0x2d643ec4ced84ee))) (q (q (w 0x33be40988210d7a 0x33c62a685431035 0x1b92679c191101d 0x28bc54d4cf597aa) (w 0x2a6e67387d2945f 0x339e35a84171715 0x1b5467bcc6b0f95 0x2c37c4cf98fc6)) (q (w 0x183267dc0150022 0x77461b460d8fee 0x1eca67ecc290fef 0xcbc67fc6830762) (w 0x340e5ea87d49a03 0x2e4a3e7c7cf19f5 0x34042094cfb97aa 0x1a641d888209a03)))) (q (q (q (w 0x341e1f586bc9a0b 0x2ba620983dd15d1 0x342640d83eb0d71 0x34125b1c33916c5) (w 0x1f22685cd0107ba 0x2082686c6990752 0x342c5744d079a0e 0x343e08886d29a17)) (q (w 0x2a525d7cbaf0825 0x28843944a95856a 0x4141bc80869a23 0x114c59a41058202) (w 0x23644ca43798cd2 0x24142da8caa91b3 0x3a41ee8bd50aee 0x2cd63db87c90f42))) (q (q (w 0x342c3ed8b93160d 0x17fc5288cee9957 0x255c2bb85751166 0x337c0748a4494a3) (w 0x3344ab8a5119f6 0x3a41d88a4499bf 0x1f3c38c8c2907ba 0x33d667a87da948b)) (q (w 0x328e13a82931945 0x316241fc83f1955 0xe542274d0b94a2 0x110c25e4d138442) (w 0x12640ee83c30736 0x291468982230f5e 0x33419d834d09a2 0x8bc1128a9d166a))))) (q (q (w 0x1266066883e8887 0xf0c1b9c37309b1 0xe741cc82d1088a 0x2cd406684430446) (w 0x8bc24c808b153a 0x35c41e8caa8887 0x342c13a8047020e 0x23ec1ba83710e12)) (q (w 0x2ab41cc83c3085e 0x135410e8aeb0892 0x22c22181f909a6 0x334112822f0932) (w 0x87628d8a9d166a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,11677712430),(19,752189109372567687),(23,3911160149773885464603),(26,66498447197157976790245524),(27,66497856824778177679360139),(36,9334975834338937225364),(49,14362787926),(51,1360145918250639407),(56,1121523315976560841),(65,74962256293719262833090758),(68,95),(75,117570471175457090184601610),(81,7896026205551489368087),(121,10604478619),(122,64080595611984007657504902),(127,10478313633852252463130),(129,119311374590104),(130,465519862336850895076083253388),(132,5030644245472993602326812893094028),(134,247725469376659478),(139,824246153117778006),(156,873790146729820294),(157,873792345753075846),(158,873796743799586950),(159,124804368777350),(161,20771621605575931284374485218900844591),(162,14905419600110310195234),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,107214464712872),(175,963870386017198219),(178,1035927976296177703),(186,8523413684433464967302),(187,1035923583082487942),(188,1035927981128999046),(189,1026942225236975816),(191,9335174030106943537182),(202,10994736874783114616842),(206,128654538801323),(207,128654404575370),(211,63140926257732844179407102635525439554),(221,262474119626695491017844785186),(225,1085495065290563751),(244,1414199006162493482),(249,11289920813158069854226),(253,1053969320827805900),(254,133053122248883),(255,133052988022930),(259,8892357585753643434160),(264,9298244509316563935374),(270,23021360642958481003216524867695062834831576784921),(294,276877924064535709366595629264373272119742924759056390),(309,117269494126181939113377821),(312,58337349292467648046801043),(319,138551150084252),(322,175930451402817),(326,1121528813870399654),(338,15571148995),(339,1805998431794724930),(345,9298280542513911234761),(353,2089335804690251633263741172465674),(354,30226318708691662163992582),(355,1765467134257324038),(356,1765467134794194950),(358,100067437764751),(359,113812943519879),(364,1040455772629491847),(366,8523413693231168536710),(367,1035941177416278150),(368,8486466158039662133442),(371,16108036313),(373,16617195862012337906097594810427957266),(376,423368604898287641),(379,12175328513094859710474),(380,12175328519691929477130),(384,128656552321162),(390,1053939081573400742),(391,1630361895557636173),(392,579425459774610574543091679366),(394,13624508557),(396,38689869415704284327763997),(399,100615380688935),(401,128107534688406),(414,58639654547857848767987850),(418,932353985255563403),(420,12470404365078758055954),(421,34458075595187426402336786),(426,133055269994707),(427,117661972979858),(428,133055135768722),(429,133055269986450),(434,931043344366755122988932988980),(438,1103500670391722134),(441,8966135552649935339698),(444,4722911480553876996184),(448,940907276197602744443893153852),(449,38689205319407381858934815),(455,977399330801049742),(457,139104932995265),(474,118211795427475),(476,8412692696941886718105),(478,9187505488733100589209),(479,157236001693727),(480,16242262243),(482,128657693171850),(483,12618090910408166268950),(486,121509726724252),(499,15053106169082507141186),(500,14942425704640249831490),(502,307039356319764441765379588124),(504,9335079443521531822237),(507,819750800968704143),(508,16913244316),(509,136905573990569),(512,1049465171377447046),(514,34760011924706101771681818),(517,284758853980834210783664201807),(518,396364600662286361),(524,194620672491619),(525,194621209362531),(527,13651113095329869389879),(528,1062978720112394410),(529,116009685147786),(534,124806650757288),(539,238051985383462),(556,1765472633627656232),(560,12618090910408166268998),(561,1121523315976298665),(564,75264635363109006095352008),(565,1117020816129196200),(566,1117024664621220008),(568,12618469214426132832278),(569,1035947225669755014),(570,517286689427102108695301729244003095109658),(578,53330676514847),(582,15704907945),(585,114852675792886373519163437),(586,309519165997517728723721584674),(587,720663362090942603),(588,5111781300644109008988172414296086),(589,13429788193594314162220),(595,75264524628591470422917293),(596,1135039063399415980),(597,1080994218401956012),(598,1135037413930541228),(612,563008783803490351),(615,128657290551497),(625,576517383460937775),(628,36272091640008665385680948),(629,38689869460746878073782314),(630,13724936103172250435636),(636,136905372827849),(637,1117027414004367540),(638,83021718601759),(639,968391031765778567),(642,1693423836756484184),(659,8215316762599021846871058198306882),(667,1414189110893363247),(669,113262583488576),(670,28455207006),(681,14351864145614343323654),(682,170432020275238),(683,14499438098204019736582),(684,549957784193497929607120731413282958934050),(685,14942272563556993163270),(686,15089733908562725388294),(687,15089887040847405711394),(688,27490945155098),(689,1058442130840871051),(690,1914089222441615402),(691,3514655),(692,3547451),(693,1035947225669820618),(694,1139544861981777981),(695,3416349),(696,1418684464183353370),(697,38690238436154701395755037),(698,3383583),(702,576512431430516758),(703,19261292638),(704,1769969634775760962),(705,28992077918),(706,788217906391629963),(707,2711851),(708,64684283546847403920375894),(711,76473450488747293545136322),(713,3547439),(715,19260629034),(717,113812541137055),(720,3547447),(721,127008761110697),(722,113261375897646),(726,58827899027503),(727,80273610948709),(730,104576031423286146071388186),(731,1080950782457413659),(733,3547457),(734,13355929156955451023407),(735,3948017612972643049501),(736,3187015),(737,1787984033285242946),(738,3252597),(739,1824012830304206914),(740,1837523629186318402),(741,3285347),(742,12618469225971206258775),(743,174243681585005869207664093169994271572002),(744,32040223946947669793529866),(746,106114416058422),(747,1508763056686776390),(748,576504187979350047),(749,3514703),(750,127008760471591),(751,4612122919274396975135),(753,3383639),(755,3449175),(756,75264524642054434038972481),(757,12655551931824233791558),(759,2842945),(760,2842911),(761,1026942225639629000),(762,32342381650910975959097375),(763,3514715),(766,711649014735487006),(770,3514721),(771,1035908187906162790),(773,1089951383434608754),(774,1080962878159519856),(778,4722789871818260496410),(779,8486326530506415587462),(782,563016481593032769),(783,2974017),(784,486447588594540586),(786,32342381650910976496230442),(792,1135012665723912256),(793,702641815480746012),(795,131955221053470),(796,576512433041326102),(797,16107700288),(798,35063092006408789468790858),(801,1116972981198831736),(805,15705358563),(807,3449209),(808,3449191),(809,16108011622),(811,136355079839911),(812,21475860545),(814,4612231017210527318076),(815,1288077325875011610),(816,2454431560583041301546289728946210),(817,4722911480554212614238),(818,1414199008578387997),(819,932332544376094859),(820,28186771550),(821,414381198463459350),(822,38689869442725882091987023),(823,7896138818633998917771),(827,684627416971264024),(828,576512434651783194),(832,106115020226720),(834,963870386016215063),(838,810742502202212376),(839,1117019161626460249),(846,68725987041368),(847,4243161012903637934105),(851,4722929484503468711962),(865,623996742093032377857938645192),(866,139104396050625),(883,824246703410593939),(884,1040450275608486035),(885,819735405792378934),(887,864771402066083904),(888,623996742093032377857938653384),(889,927821796849270862),(890,7140022261010309208664267222114391),(891,963869287847886934),(892,80273610948698),(894,58337312380965099768905774),(895,12013723794),(896,1135043453593067613),(898,569517707998561919609278292118),(900,1026919683100868776),(902,70374851338262),(904,175930450911261),(906,1135040712935071945),(908,1135006073687965820),(909,12618009843415447429145),(911,28413151371721600210911258),(912,53332622712861),(913,1139543211440201929),(914,10552402388157576249399),(915,125908511481958),(916,1089970077414260850),(917,12765570287955625000989),(918,136905372827865),(919,118761685573767),(920,3394610777814269681689),(921,5132066196709925222530980943110318),(927,6937183291558769729873703581966358),(929,927840490828922977),(933,819754099772031030),(962,4722789871818260430877),(963,4722848418613416312911),(969,1085489019990057121),(980,927840490828922958),(983,16107815009),(990,1747451636638908482),(991,238049569267738),(999,98967590600794),(1015,1035926881885814886),(1017,1053941280395296874),(1018,72539681625894415052931112),(1019,139104395731117),(1025,76171477310752275358351477),(1041,196819561537603),(1042,196819561537571),(1043,1135039612953886923),(1044,2629919),(1045,3800277004654618165270),(1046,2941231),(1047,113813010866315),(1048,1117019159009239136),(1049,1396163716932059167),(1050,1117024659184681049),(1051,118761685901447),(1052,128655545426058),(1053,13872496542763753201752),(1056,27717009502),(1057,138554572243041),(1058,576527280542302296),(1059,23690477662),(1060,131956831207521),(1061,131951999328286),(1062,8486470663288824971407),(1063,38689869460746878073749542),(1064,576527280542384222),(1065,4464634545523806421080),(1066,127008023109834),(1067,74962256293719262832951494),(1068,113813078196363),(1069,131957099675745),(1070,68916594069877852527411339),(1071,113813010735243),(1072,3547423),(1073,1360143716006092842),(1074,16643981425),(1075,16644964472),(1076,16106922074),(1077,1080949679992873053),(1078,131951865110621),(1079,28723642462),(1080,3468199578132176691222),(1081,13892698183),(1082,166033168457775),(1083,131954281029696),(1084,8633927503594411835530),(1085,157236471750687),(1086,8412526042313250930856),(1087,20267753519),(1088,968374535870169230),(1089,1035943925054292115),(1090,138555110105300),(1091,1711436585998581813),(1092,1288082823433150489),(1093,68723839156250),(1094,725165861937872960),(1095,139104396075240),(1096,1044962122311065775),(1097,559606930624056423382736355374),(1098,2596457950851484390714305753579580),(1099,968361891486441614),(1100,932341340871843994),(1101,963850593868234838),(1102,36573585135081779058147353),(1103,3481935),(1104,105563720523806),(1105,105563317870616),(1106,3449143),(1107,563009333223759932),(1108,118211594018951),(1109,247607957162471253891663323170),(1110,3383643),(1111,2892123),(1112,2842939),(1113,3416379),(1114,2580767),(1115,16913006721),(1116,12885958746),(1117,38690238436155800907563037),(1118,1134987379708313724),(1119,80273610948704),(1120,247613398103490327562007412770),(1121,788217906391621767),(1122,3481903),(1123,28521652262),(1124,5866722219609308266574),(1125,788217355561738336),(1126,7158129430351393734795),(1127,108203104088588605979025455),(1128,1878064824006098994),(1129,544999332492353596),(1130,810742502202261534),(1131,188569935560726),(1132,188572351324182),(1133,2170475350252355925755882562535503),(1134,3088727),(1135,2547999),(1136,73148498413213370851410063),(1137,869298093920985248),(1138,1139516820342284448),(1139,1040432131183337622),(1140,1117010367546597430),(1141,3416445),(1142,932333094467485835),(1143,968361341193633882),(1144,932341891634380959),(1145,113812742463627),(1146,720663362091032723),(1147,118207567044679),(1148,7084265876919165763648),(1149,7932924192900087103622),(1150,788217356300238987),(1151,14430003350),(1152,932341340804694166),(1153,2213857014314992615446),(1154,3416411),(1155,27506309415048039130251290),(1156,98967590600800),(1157,127008023109774),(1158,1139547611231748312),(1159,136352327802993),(1160,2744607),(1161,16913465473),(1162,136350046101534),(1163,16644964481),(1164,139104395829424),(1165,16644571265),(1166,136351656714294),(1167,128649303285803),(1168,1085473625686253728),(1169,1139543209829310624),(1170,932353986195079302),(1171,1035945575462789254),(1172,864790096045736000),(1173,1630427866859126826),(1174,1044962120432017583),(1175,1040432130981970062),(1176,8590704705),(1177,1089997560506671187),(1178,138548934615101),(1179,41210976791881934985081509031482941478),(1180,1058451471387484224),(1181,15503745190),(1182,13208413754460270542886),(1183,8633787858466026315806),(1184,599232500218713724553526886600),(1185,1053905541636317280),(1186,85768349671451),(1187,136354877939814),(1188,423364206046470166),(1189,1693419988130209817),(1190,972895731307430035),(1191,921139219441970303187357696050),(1192,70375052664854),(1193,132505715417264),(1194,869298093987979421),(1195,16912711773),(1196,3383659),(1197,72844938756707061037490322),(1198,127007485845639),(1199,16174678121),(1200,13873037007705393274968),(1201,11585118287070046167066),(1202,132506721984673),(1203,3449203),(1204,16174678125),(1205,13873037007705393274996),(1206,132506721845357),(1207,16174678185),(1208,118211392684167),(1209,105564995961004),(1210,1695939),(1211,563013731270271036),(1212,1035927975893524519),(1213,127008760782983),(1214,1855553423341846616),(1215,131955757424726),(1216,1135037413930401964),(1217,113809588076679),(1218,226507985788988),(1219,7084337941660231131200),(1220,247725470450532390),(1221,517972787932356655),(1222,131951194357894),(1223,132506923311277),(1224,1540282755446235158),(1225,13872528070710057959509),(1226,157236269932566),(1227,9298275992726473170974),(1228,3416435),(1229,166033436827686),(1230,16174129257),(1231,173176235835430),(1232,864749957629435968),(1233,1396146124410445865),(1234,132506721984687),(1235,113810661818503),(1236,13651153631026661179442),(1237,233653401935910),(1238,1053938531213361290),(1239,133057014022241),(1240,7158151948349799022735),(1241,1117021362126258219),(1242,87421510336535),(1243,113813010899103),(1244,37783101309053560886108186),(1245,932333094467453063),(1246,1400676665629884486),(1247,1966286),(1248,132502963724459),(1249,1666395090623021111),(1250,544751652661609759083395711116),(1251,118211393175753),(1252,1117027414004408500),(1253,7121240445803802927134),(1254,3481963),(1255,103915594293390),(1256,8486322025257252274310),(1257,1414193508939915290),(1258,114852675792886372848328764),(1259,3416427),(1260,8892141388229699272872),(1261,113262583357504),(1262,13825998912),(1263,7933045808232840503438),(1264,544755279439118144216222564490),(1265,74961333870937287085457558),(1266,170435509936150),(1267,14020088508102268911676),(1268,131954280882240),(1269,8486434611399444652175),(1270,824250002012627091),(1271,11745444009),(1272,1040449725315760270),(1273,864776898751234109),(1274,118211594215559),(1275,8412710711340798935190),(1276,118211594494102),(1277,1080969475833340072),(1278,9150670557827942875336),(1279,968361891486474387),(1280,247723820847513622),(1281,136352328163480),(1282,512568234323813404319970607168),(1283,1040449725315375251),(1284,13872528070710125060121),(1285,136904768684149),(1286,127008760193063),(1287,1040455773166624934),(1288,69519986919886462005698694),(1289,74960522106096258303393944),(1290,121510397894802),(1291,1121528813870096557),(1292,8486470663288824971398),(1293,138551351058529),(1294,7084261363420645294102),(1295,8523413693780991525022),(1296,563016481593081944),(1297,576514084926357592),(1298,1040450275608510671),(1299,1288081176313192473),(1300,563003285842837578),(1301,916185041101089603360561643547),(1302,73752592532275843088703636),(1303,4612167953620597465117),(1304,13356005721448725102666),(1305,136905372786864),(1306,12765709902292852490266),(1307,9298244509318241878237),(1308,1288081172555079702),(1309,1040449725517127830),(1310,157236673077279),(1311,932353986195153054),(1312,13892804747),(1313,316941969976585272188461531210),(1314,41875712350516959762397912185876766745),(1315,8389378113),(1316,1135020366264803421),(1317,576512433376804890),(1318,4722803383716654284829),(1319,1085494518957400233),(1320,47691166130092964563327650233873457177),(1321,14056995498251604688984),(1322,27918336094),(1323,4722929486155689426973),(1324,4722929486155689451608),(1325,3514711),(1326,7140032177226189398185275902640215),(1327,576512432705716250),(1328,7933045813180777070742),(1329,118761685926023),(1330,13893189767),(1331,69521204589670402503540930),(1332,1896072624640639046),(1333,1121528813870399686),(1334,76473708761179824573751496),(1335,307044495029306091031446962228),(1336,13208413754460270772294),(1337,136904701657257),(1338,136905372475561),(1339,1121523315976364201),(1340,70126220951343373106135234),(1341,1121530463808970968),(1342,11585037213480861949983),(1343,1558296054712582175),(1344,74961333870937287085834423),(1345,576512433376870426),(1346,788225053686874250),(1347,136905372827879),(1348,87971601760395),(1349,563003285842886721),(1350,355825057190371354),(1351,1121531013564825817),(1352,824246703410585742),(1353,128656753656006),(1354,1135039612953886933),(1355,596757829582322774115442065575),(1356,896304297448423559),(1357,1288158146892480606),(1358,576512435188654105),(1359,14020088512500852293692),(1360,1085497260689260609),(1361,96768767647783),(1362,85772309971079),(1363,76171514199766513923948765),(1364,1878060425422848074),(1365,117657945710681),(1366,1040449725516931207),(1367,106114684551229),(1368,21475827777),(1369,113261912268854),(1370,15237433993832704917530),(1371,8486466158039729242251),(1372,70730646913613846516687048),(1373,70730646913613846516662466),(1374,7708172398800220013494627191185437),(1375,13892640843),(1376,132506923172013),(1377,940873120095320660024565923891),(1378,129206508961931),(1379,846849518089057878094811643982),(1380,16108003425),(1381,576512435457089565),(1382,277331515939669829996165742636),(1383,87971600752663),(1384,118761685434451),(1385,104576695600647841765384221),(1386,8929260076152112210094),(1387,3039579),(1388,316950433269082898276803076125),(1389,8929048386624566739079),(1390,972895731106177177),(1391,131950053400672),(1392,972895730904776839),(1393,1089989871509602502),(1394,132506990485703),(1395,222108463186019),(1396,871585957584178507620251557976),(1397,127008761258150),(1398,235301998436383),(1399,1040450275608019079),(1400,16107618358),(1401,70377133555777),(1402,103367400792108542938767439),(1403,1089998117913944265),(1404,118761684885527),(1405,972895730300870791),(1406,1139547611097555175),(1407,8560329705972183711912),(1408,1089971726278901906),(1409,1089998115698892935),(1410,133054732320865),(1411,106393072761175213999898712),(1412,9187505488733838868674),(1413,4722888963654916227154),(1414,1139547610761887925),(1415,136905372827817),(1416,1139547611097555113),(1417,131953609941046),(1418,6715331001493094449206),(1419,70375925596207),(1420,9187523510829667762350),(1421,133055471313042),(1422,129206509478086),(1423,1121529362552316105),(1424,74960116147105199498666038),(1425,563016480385097753),(1426,1044962122311327951),(1427,932356185419800747),(1428,129206509420683),(1429,14020102025498287898653),(1430,13208386729564038815814),(1431,972895731106373779),(1432,113811198664779),(1433,921139219441970303187357958226),(1434,623995229939507505675071307807),(1435,1094493471136735379),(1436,15089733908563597942790),(1437,9187564043225576104141),(1438,6715326495140123959319),(1439,175930450911285),(1440,1094493471136465043),(1441,175928370536508),(1442,38689205305894383349112858),(1443,114852675792889122835365953),(1444,1085463729074946190),(1445,932356186829086859),(1446,1026919682631098536),(1447,1044962122311000233),(1448,113812742463647),(1449,1049465169229701254),(1450,1040428282691272873),(1451,188572083085343),(1452,11585118287072999104541),(1453,968374537145409671),(1454,117660630130774),(1455,132506990420143),(1456,16107421726),(1457,138554572021853),(1458,7969961822627082592394),(1459,170432020275222),(1460,139104395583661),(1461,238047421874214),(1462,13825351776),(1463,8929192521607073153170),(1464,8929192519404828639367),(1465,7932816107058786025568),(1466,16107815008),(1467,873796744135131270),(1468,1121528813870129327),(1469,968387731553378443),(1470,7158124910807975280774),(1471,932332544107593867),(1472,16308322400),(1473,138548934877277),(1474,1053938531213467790),(1475,69823804979453883109982342),(1476,195),(1477,1630362445917470767),(1478,73148498413213370851410054),(1479,1117012018761105560),(1480,9150287705671201398812),(1481,1116976276981891161),(1482,9150634525731381903510),(1483,1134993974026280990),(1484,8486322025807343861919),(1485,15704342607),(1486,737359),(1487,16913121404),(1488,7932924197847889428614),(1489,157235464626202),(1490,1121524963029123178),(1491,968383331963191431),(1492,62266099893248066636038278),(1493,510089935692546074918104678534),(1494,13825220698),(1495,7140022271288023457899419850752092),(1496,136353267253345),(1497,113259899002904),(1498,117661569392726),(1499,128656685744225),(1500,1040455770549117063),(1501,8892141388779454971934),(1502,1121528814205984944),(1503,53332488683585),(1504,16712081577),(1505,113260301656094),(1506,136905372336297),(1507,132506721837225),(1508,6936682921528617173085),(1509,111611034689682),(1510,76473561164692741804105885),(1511,6510329921),(1512,86871888322587),(1513,132503836164269),(1514,19193880607),(1515,136353804386393),(1516,13466420430076284846086),(1517,5829855740962542395422),(1518,7896134288640320413774),(1519,6752183951195412414550),(1520,70428415467721786926940354),(1521,1053925882802675799),(1522,1089954680358510679),(1523,96768768655499),(1524,6752219982737719935000),(1525,8892199937224012447774),(1526,1121502421631352862),(1527,128104850071694),(1528,1053956125949542538),(1529,1053956125748215946),(1530,10470252679),(1531,716158112726368391),(1532,128106460790951),(1533,113260167438364),(1534,1067481766359851174),(1535,5111781311226231937892171847663784),(1536,4929100957977402469016370397888576),(1537,108202698242195238399959087),(1538,869295345074798638),(1539,16175112368),(1540,9298194954321929101383),(1541,69521204589668203077222534),(1542,1085496164869333158),(1543,824246703410618515),(1544,1094475325906346131),(1545,601696894284332867983982583872),(1546,579425459516324627911827079302),(1547,4746653364357731243776642494054534),(1548,16242204843),(1549,9150666051479267508390),(1550,824246703410593945),(1551,599232500181676100323820912786),(1552,7637740263321761865758),(1553,9150675058121249792105),(1554,4624869764775942602002249773301894),(1555,579425458335593382413841268903),(1556,1116991675178483832),(1557,7195054434899507363926),(1558,104576031423285595711594522),(1559,576512435457089558),(1560,13355924648408021327914),(1561,76171477306278366437736661),(1562,9298023757610624966720),(1563,139104395591853),(1564,1058442681200779430),(1565,9150634513084380995743),(1566,139104396075184),(1567,13651113095330339184727),(1568,74962256293718160435437736),(1569,564559297457987292910505246854),(1570,9298249016208954138736),(1571,103367622207080622914215958),(1572,136904432951468),(1573,136904432869548),(1574,1089999768255258790),(1575,8486430115490425069607),(1576,289708195511483172388931690502),(1577,29059014703),(1578,28522143791),(1579,10469236763),(1580,157240632524831),(1581,59380809154607),(1582,75264524642109965081100456),(1583,1974501),(1584,1035891143395270746),(1585,113256879095883),(1586,1053942371987087403),(1587,118761685925911),(1588,576519582484127782),(1589,58829979377695),(1590,8929278100444279472175),(1591,4722830405312002252842),(1592,9150620988537844391975),(1593,233104854622302),(1594,1396163716931960863),(1595,138555110105305),(1596,134703060787329),(1597,16711983320),(1598,1360215745762869295),(1599,1441290434928705642),(1600,136355549028417),(1601,29058883615),(1602,4722803383716654194714),(1603,10604470407),(1604,170161290163813531935665755039884986646562),(1605,132506654736553),(1606,43435205845018),(1607,1914089222441812010),(1608,932341891634380939),(1609,8523413693231168536719),(1610,932345739992227975),(1611,8120942657),(1612,1024065),(1613,136905372786797),(1614,3383424),(1615,1048641),(1616,8590467132),(1617,7121240444704224657556),(1618,70375053156383),(1619,4722884448507866308634),(1620,8634004053787322966044),(1621,871585959134056320821640306782),(1622,74961296707188075134697564),(1623,8892366571509669748870),(1624,1049465169229701263),(1625,2312442312143882537840047045156882),(1626,12765583799854018740253),(1627,927837190616113290),(1628,55314186107630342338822174),(1629,14362869846),(1630,8412526040113757782044),(1631,3539072),(1632,9150548914451669524596),(1633,27649843265),(1634,13651108582384393183287),(1635,15052993577442286985282),(1636,1135035756072149085),(1637,139104395698349),(1638,170434436194342),(1639,170435510722615),(1640,1288135057148174400),(1641,19261120559),(1642,7084252339178893434944),(1643,1085495066230128813),(1644,104576031423285595711160331),(1645,104576031423285595711201291),(1646,1026919682966642856),(1647,2810231494005967970491403878685653692596871193),(1648,6937163509908092047330395982331991),(1649,170435510427703),(1650,8633945489401927565418),(1651,896338107433145284539848187932),(1652,10552465438552829419598),(1653,8892353066758370107560),(1654,9335169500120178032760),(1655,94909975115782900746747951),(1656,138554572284001),(1657,1080992560945946667),(1658,157247075500156),(1659,58830314922015),(1660,128653464436783),(1661,10552654586438845407263),(1662,76473708761159480387108984),(1663,9150512885652569923662),(1664,871584748658466996424765325404),(1665,157246269816863),(1666,9298275989428407902297),(1667,9298275991627162722397),(1668,9298239962829606887517),(1670,9298122867041077305433),(1671,1288116361155526682),(1672,599217387022443346185119580248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400177,get4 s2400177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c65189530f5d 0xd3466f8a45010e 0x1cbc64389f50676 0x6e411186170012) (w 0x87454e8b35019a 0x8bc11284990116 0x1bc43d740878a36 0xb4c1e182b9056a)) (q (w 0x13541ce83991432 0x8bc24c808b010e 0x2cd4066851b043a 0x32ca043c22b153a) (w 0x29f41e8841300d6 0xc1445989050bfe 0x265433585770aea 0x104a10ec0e907ba))) (q (q (w 0x3a43ed42d396c6 0x126619c88348887 0x29445118a391721 0xb5451f46f192ae) (w 0x20fe16a8924907b 0x28ea522c0cd0931 0x20c1cd4a5189aa 0x1eec10e87c0966b)) (q (w 0x20fa643c7b70f92 0x22c64380c30372 0x2a7426080870a36 0x328e0dc8924907f) (w 0x1f3c3f985af0439 0x1bc210ec0110e32 0x11c08346f1819a 0x8740a48a4104ea)))) (q (q (q (w 0x10cc442837b06ee 0x328c14f839509b2 0x1bc4260808b190e 0x30c05d883f0c96) (w 0x2a74045821f190e 0x146c11782250982 0x2f5c2ef4047810e 0x87606687b70f92)) (q (w 0x294416a8a3f0445 0x185c16b8a3e843f 0x2a541e143778446 0x2e541bb84d50732) (w 0x3340dc8715043e 0x87402380870a36 0x215a023ca9d045e 0xb5439384cf09a2))) (q (q (w 0x21e28d84351476 0x11c4238a4505a5 0xf0a023c22b045e 0x30c09f421f856a) (w 0x56c4a442d38176 0x1c646888c2886ef 0x134663487c086f7 0xf0c15c898f0e11)) (q (w 0x1f41ce839905c6 0x89410e8b010446 0x33402384fd045e 0x263c1bd46f1953a) (w 0x32ac304886119f6 0x27d427f8358907f 0x20fc41e81770012 0x8bc10e86f10372))))) (q (q (q (q (w 0x33454e804709fa 0x11e023851d044a 0x11c2bf83391a05 0x206c5108816808f) (w 0xb543938b34843b 0x87619c821c89ff 0x215a2bfc1911029 0xb54393808315ee)) (q (w 0x10d427f46f1886a 0x1c9e34e87d889ff 0x2c0447089a71719 0x2c040158b8c907b) (w 0x8ac023483f9106 0x215e4238caa808f 0xe6a4a4c42f088d 0x2c30b49f585aa))) (q (q (w 0x2c6214a3f8e12 0x33f2522c01102b2 0x21044be4a518726 0x8ac1128a5112fb) (w 0x294602386c508a2 0xe4c4098c6b1725 0x33452883b10a32 0xb8c1e14a51808e)) (q (w 0x1eba171c399073a 0x145c0234a9594a2 0x1f0463587b695ef 0x2cd41bb8a0e966b) (w 0x2a5428c83c10116 0xdde57b8047153a 0x306c27f815b09a1 0xddc54a822f0456)))) (q (q (q (w 0x146457b83c1153a 0xe621bbca51008e 0x191c599833b09fa 0x2e2c23e83090b8e) (w 0x295420b89d71332 0x1e643fe89b31026 0x14645eb868f103a 0x27241b684fa89a3)) (q (w 0x1bc0838c5886db 0x240db861700f2 0x14e4218883d147e 0x2b2c35941b787ae) (w 0x9e413b8a3f0f9e 0x2544045836d036e 0x25fc4378a230ace 0x8bc11582250372))) (q (q (w 0xebc1d884d0836f 0x2a5411781b7073e 0x3340dc8af706ee 0x2944023851f153a) (w 0x1b9434e86d2808f 0xdb60618924836f 0x6da1bbc1df1915 0x11c11786e30762)) (q (w 0x1b7a27dc51709a3 0x14e40a284a508ae 0x288c1eb830b0b8e 0x68436b86c10d96) (w 0x235426d84e104ee 0x8ac4c9897d108a 0x1b84420864d044a 0x1b8c1d884d109f6)))))) (q (q (q (q (q (w 0x78a023c047045e 0x296c1e344d18366 0x7ae0f5855889f7 0x13f6437856718b1) (w 0x15662bb88b312c5 0x198a41ec3dd0cb9 0x2f4452546638922 0xbb4035834a92ff)) (q (w 0x241453e8a3507a2 0xe0c1d685771166 0xf742ef80e910f6 0x1a2c28d86910d0e) (w 0x1a6411786970ce6 0x1ae2608047045a 0x1374420864d12d5 0x1a340ee80470d2e))) (q (q (w 0x1ac34a822b044a 0x8bc023822d0d32 0xfa40f5849485db 0x196c26e865d0a52) (w 0x7ae52a89991082 0x5160a284950a4d 0x9a4443849103d5 0x141c2298457028a)) (q (w 0x21041d6864d0cb6 0x137417686931442 0x19d4345806b0d2a 0x68411786970cfe) (w 0x1a6411582250d1a 0x1a42035c047045a 0x1ac0238519162e 0xcb43d64047845a)))) (q (q (q (w 0x5161ef86d280d7 0x21042ff8a5d1769 0x9a63598cbc83d7 0xbb651183391a11) (w 0x34021f4c9571959 0x29245114495908e 0x177e58b87f28a4f 0x19d634983a90f85)) (q (w 0x21a345cbe30f81 0x1ebc02383e90182 0x221e07888ec90f7 0x23b633883a90d55) (w 0xbb24b5cbd705d9 0xce433a44998932 0x22f452c86f88ceb 0x8b433b86430762))) (q (q (w 0x11c0938c0f045e 0x4460387ae9393 0xcc082828f04ea 0x894078811f009e) (w 0x49c607822b045a 0x28d62ff8caa851f 0x26ec117822d10ad 0xa3c4e480bd024e)) (q (w 0x2584677428f808e 0x182430185690c9e 0xa3c4ab86038826 0x8b41178bd70526) (w 0xa3c43d46098a36 0xbb242bc22f045a 0x11c0608bd70c12 0x21ee116828f045e))))) (q (q (q (q (w 0x180e4ab8bd70c05 0xe74171844506e5 0xd4c59b822306e7 0x8b430188fb03f2) (w 0x21ec149828f045e 0xec452b46038a36 0x19dc32188bd0c66 0x180c0bb822303f2)) (q (w 0xa3c115822f0372 0x25aa301c87b045a 0x2726116828f045e 0x2cdc11183730c2d) (w 0x272447d81f906a6 0x8bc11681b90c06 0x13c5bf437390f6 0x1adc2de86a88c07))) (q (q (w 0x16f43da49c98d5a 0x272459588150fb6 0x180447585ff12b2 0x242a300c9690b7b) (w 0xa4c3004959809e 0x256465589570a36 0x8b4147822f008e 0x16f2300c60906e6)) (q (w 0x2e544b245bd92da 0x1824300887b0456 0x259642b8601845e 0x2e424b4c4d51431) (w 0x35c1768d050d4e 0x25ac4b4804f1102 0x25940bb822303ce 0x6e443d83730c02)))) (q (q (q (w 0xa3c115822f008e 0x13545564373845a 0x2f40b982230c12 0x112a300c04706e6) (w 0x180442b444b89ae 0x15407b812289af 0x32aa300c009000e 0x7ac5ca89570b7a)) (q (w 0x88a0f5c51b0c02 0x48c1ce802309aa 0x7ac4b580f7174e 0x1c00480bd09ae) (w 0x8b4023829306e6 0x7ae147822b045e 0xdce0ee8cd70529 0xec07b8a07196d))) (q (q (w 0xfa4060811d0242 0xa3c11780470372 0x16f60f584d7845a 0xec02f8a0711f5) (w 0x240bb89ec8c03 0x182601d80f682ef 0xfa4060811d0242 0x5dc147822f045a)) (q (w 0x11c11581eb0b7a 0x288445e41eb8372 0x341a147c60b0c86 0x2104511864d12c2) (w 0x49c1498bd707d3 0x16f6116822f008e 0x1a9e6038ac10029 0x2c0409c8ac10021))))))) (q (q (q (q (q (q (w 0x30447f851d0d4e 0x8ac1128c070b7a 0x11c0f58b030526 0xb544568a348d4f) (w 0xe641cd833b0e56 0xbb41cf8b911726 0x1a9c4b580c112ae 0x8b41178047024e)) (q (w 0x1a9e0f5851c85db 0x12ec35384a1147d 0x6e42de80c1180e 0x11c149822b044a) (w 0x11c093849905da 0x2482176c22f045a 0x7741f4449984ea 0x8ac1128bd706f6))) (q (q (w 0x16f6116822f03d6 0xcc082827506f5 0x303c14780f1023e 0xa3e17684d6820b) (w 0x30a440183b11089 0x8b411284990d1a 0x8bc0f582ed0456 0x2384090437b8b7a)) (q (w 0x1eba26bc0c102ee 0x25ac08280bd1376 0xa3c26b8bd706f6 0x89402381b905da) (w 0x7ac115822f045a 0x88449d8148820b 0x145c38a41eb816e 0xbb602c8c20851f)))) (q (q (q (w 0x30aa1bdc2131679 0xff465a45bd8026 0x100e2018a3887fb 0x9c2204c40919b5) (w 0x10a4566427182a6 0x1c5609a88aa8d4f 0x129a0f5c0bd03d5 0x103c4a844a782aa)) (q (w 0x103e20786789007 0x225a1ffc3ff14b9 0x5c2de46798252 0x9c609382708b7b) (w 0x16d242bc54313a9 0x301c1034407880e 0x2f405b813a840f 0x21ee15a8a928b6b))) (q (q (w 0xa5c3ca84610ef1 0x22a40128b6e9157 0x24ee0d68b4c9243 0x2d12436c86d1445) (w 0xc64134496181c2 0x9a63e786f70e52 0xc6635d8ce70d6d 0xa4c4368c3704d1)) (q (w 0x49c082822b044a 0x9a6023812917ae 0x13440d881090a71 0x21b413c829503c6) (w 0x2f5c0dc8a2307ae 0x4141158225045a 0x1144362410984d2 0x8ac614897d03c7))))) (q (q (q (q (w 0x4241168bd7044a 0x9a40848923020a 0x204a084c22f020a 0x145c084426990fe) (w 0x49c4364109820a 0x28ec5d544d1808e 0x7fc007807900fa 0xff44578bae92cb)) (q (w 0x20fc16a8b9307be 0x2e441cd83990676 0x49c06084d1073e 0x6e402381090252) (w 0x2862268c1050a2e 0x2e52426c84d17ee 0x25a636288af8456 0x42402380c109a2))) (q (q (w 0x2e3c1ce496b820a 0x259411186570736 0x1b145818323044a 0x6e4268896b0a2e) (w 0xdfc2de80c1020a 0x8bc02381290212 0x134611584d68647 0x4842688b030c01)) (q (w 0xc8c28b80c1023a 0x6e402381050212 0x41624887e2808f 0x15a4084cb590f95) (w 0x13465c083238b06 0x49c3578ad90f95 0x1fac3f384dd0f72 0x134402387e9008e)))) (q (q (q (w 0x11c09386af0fd6 0x135e43f87e289a3 0x16f62c185930a32 0x1a22268c04709a2) (w 0x8b42c18861144e 0x13443dc86d5008e 0x2a743e344d1808e 0x1b4a300c6e30d2e)) (q (w 0x8bc26847b996b2 0x15662ac811089a3 0x33024b2c0d71569 0x1fa43f387eb09ba) (w 0x1f2a4b5c22d008e 0x38435f49c9957a 0x13ee27d886e8d7f 0x1f9c3f589570cb9))) (q (q (w 0x8bc4b549d58fd2 0x25ac02385bc92d7 0x25ae02389088b7b 0x231443f851b0fe5) (w 0x16f438c860d18e6 0xcdc4604a27844a 0xcde27384e508ae 0x25f422884710899)) (q (w 0x11c633485e70756 0xeac504833712f9 0x1c1c3c686910fe2 0x2c5c40988150f82) (w 0x203a19bc8410c9a 0x146c2c1833718a6 0x8ac1168a270342 0x3844dc43378b7a)))))) (q (q (q (q (q (w 0x2aac418897c944f 0x12645ac86ae947f 0x1fac3f189090f96 0x8ac0238a551166) (w 0x16f419b851b09a2 0x3843e84337844a 0x145c19b44d18d6a 0x26bc3f343378b7a)) (q (w 0x8b45eb821c8b7b 0x1fac51087e6843b 0x8b45eb821d14a3 0x2d8c511421d90ce) (w 0x8b45eb8a5117ae 0x1fa4393882094b3 0x29661168bd714b2 0x297624482930395))) (q (q (w 0x1f1a528c3e914a1 0x49c4f58a51126e 0x25f249bc15b17ae 0x24dc30089eb92be) (w 0x6b425081cb039a 0x89425d8c0710fa 0x2f5c115801b03b6 0x180619b821d045a)) (q (w 0x72c60389c110f9 0x6c0b781db044a 0x87419b822b0c02 0x18065ff84ba843b) (w 0x75c62082250859 0x144562493783a6 0x76c34089d894a3 0xa524ecc22b0036)))) (q (q (q (w 0x29644ec81dd17a6 0x235210ec337043a 0x276637b868d153a 0x28fa52cc9510db5) (w 0x2f5c4be84531092 0x6846448a22952b 0x18343f284e709ca 0x1c2c3c8881b100e)) (q (w 0x2f5c4be8845152a 0x894116822b10ce 0x1f9434e87d489cb 0x1fac1d387c889cf) (w 0x1b8c23886728e17 0x22c0f589510da2 0x8ac62084d30446 0x72c5f3819f045a))) (q (q (w 0x146c14984e502de 0x7ae10e83370036 0x21e2238c27511c5 0x24dc0b7829517ce) (w 0x146c0f584e50f93 0x7ae10e83370036 0xfa43f58b2b0d5d 0x210432d8bd712ae)) (q (w 0x76c25d848f03b6 0x6060c0830c87d3 0x27aa272c4bd0c02 0x1c9c3f4460197ae) (w 0x21bc2b38cf50c02 0xfa424c812717ae 0xcdc00d81db09ca 0xfa610e81eb0a36))))) (q (q (q (q (w 0x6c0ed816f1819 0x7ac28d833707d2 0xb120f5c22d043a 0x876538843b003e) (w 0x1fac26e883110a1 0xb163f387e50fd2 0xfa614f82ad1501 0x1f92272c3310f59)) (q (w 0x139a300c01b008e 0xec43f144e7906a 0x8b4331869106f2 0xde468287ea8cc7) (w 0x194e329822d0cc6 0x8b432984e71035 0x2c9c21044e790ce 0x1f9c4e486ae8843))) (q (q (w 0x196c2c185690672 0x194e52a89051082 0x9bc3ea83e50ae5 0x146c3298c450d72) (w 0xce43f5457389ce 0xb122b9c5731036 0x218468142c58672 0x20d436f85090caa)) (q (w 0x1802329c22d024e 0x8ac306865308e2 0x15cc1628c45044a 0xb1643384e70a36) (w 0x1fac357826f13a9 0x1bc4243832089cf 0x11c273448785aa 0x29741e045738036)))) (q (q (q (w 0x8ac2b9816f1882 0x255c4dc4601858a 0x1abc36a87e301b2 0x1b4c1f28a268ca7) (w 0x21a331c6dd0d36 0x1b7a1b6c2d506da 0x1ae440785b70ab2 0x1f940438b6c8ab3)) (q (w 0x21fc27245b78182 0xdb462c857b118a 0x11c2db851b0cc6 0x7ac16286010036) (w 0x11c28d85b70ab2 0x7ac16286010036 0xdb600d80470fd6 0x2f9c26982d30445))) (q (q (w 0x5bc11582931882 0xb140f5860106da 0x1fac32987e486db 0x156601d8aa489cb) (w 0xe742228c7709b1 0xd4c4f68b3703f2 0x48401d855917be 0x15661bf80c1023a)) (q (w 0xb542268221010d 0x11c2ac84e4810f 0x7ac2b9851b0036 0x9fa272c36d058a) (w 0x24dc14a81cb0356 0xb141b684e502de 0x94c22b824c84ff 0x444283818f0316)))))))) (q (q (q (q (q (q (q (w 0x23c046887f037a 0x164c430864d1332 0x160c4208a5512a2 0x33dc3f1408d89ba) (w 0x1a2404687e70a36 0x1f743c086fb0fca 0x49c09587eb0daa 0x11c13f82c5086a)) (q (w 0x3c45ef408f8036 0x2c0c0608c0f023a 0x234348418b86fe 0x1c1c3c687f11022) (w 0x2052126c01b162e 0x18dc3f2824d162e 0x11c21a83c10de2 0x6c0f5827f0316))) (q (q (w 0x936162808f045a 0x1bec344808d0fcd 0x10d400d87dd0f02 0x11c0c586d5045a) (w 0x6c02387e50036 0x7ac162827f011e 0x1f6c074840e811b 0x121c04686e50f6a)) (q (w 0x9fc047818b049a 0x2352046c1eb058a 0x112c111418b844a 0x2bbc0b982db05ce) (w 0x3c40908bdf1152 0xdfc0608c0f023a 0x11b415781fa82e7 0x2db4043c51b010e)))) (q (q (q (w 0xb140f580470456 0x31ac3ea41fb8036 0x21c31b81fb101e 0x5cc28d801b0456) (w 0x23c04681eb058a 0x24dc0e5408784fe 0x8ac62083c10912 0x23604382c502de)) (q (w 0x1f241498be705a5 0x23420e84d30446 0x21c0b7822b1882 0x21e43382c503d6) (w 0x1faa046c39f15a1 0x139a047c739008e 0x5ce00d8047024e 0x7ee36a8ca50f95))) (q (q (w 0x5ce00d804702e6 0x7ea126c87f0db9 0x8944b541fb824e 0x5cc11585730932) (w 0x1f8a0b9c01b010e 0x11c04786af0646 0x6444bf427f8036 0x1b9436e86d304de)) (q (w 0x9fa162c4fd0d36 0x11c0fd81730a36 0x5dc30441fb8036 0x5de060811d0242) (w 0x8ac0bb82c50035 0x7ac0b9851b03f6 0x126411285de82ef 0x6c0fd822b02ee))))) (q (q (q (q (w 0x5de04381730a36 0x17dc51d833b0e55 0x2d6438f85ab18c6 0x255c0c8826f01c2) (w 0x23c35787e30f96 0x6c02380c1024e 0xbbc42a8ce8811f 0x16ac38f856705d2)) (q (w 0x9bc3dc8bd107ca 0x1b9436e86d30322 0x9bc07f41fb8d36 0x3fe43f88150d6e) (w 0x1f6c3e989630d59 0x22cc4628c5701fe 0x31642bb857b0ade 0x23c67c40ff83f6))) (q (q (w 0x23e00d80470a36 0x12645ef842d12f5 0x8942ac80ef0076 0xdfc060811d0242) (w 0x146c07f41fb86ee 0x14942fa40ff8036 0x16542e58c5b0836 0x964032820303e6)) (q (w 0x196074819114fa 0x227c0e08a0d0639 0xbbc03285a9118a 0x334c08a8a1f0f52) (w 0x1fcc3e7819101d2 0x8940c58719085a 0x23c0fd80ff0932 0x5dc21a83770036)))) (q (q (q (w 0x84c0b984c10a36 0x12f2032c08703d6 0x12ec5fe8221115e 0x89443e408f83b6) (w 0x301c115808f1582 0x7ac043806503b6 0x89449d84ba811f 0x23c0b781cb0456)) (q (w 0x21c03281db180e 0x21e0c88a5e80cb 0x11c2c1859309ad 0x23e03285190036) (w 0x21b43f28a3f0fd1 0x3fe1168bd7024e 0x30a43f783ab06f1 0x239434686f70c1a))) (q (q (w 0x894116822b01fe 0x242207fc08f00ca 0x45637b8c29074e 0x1fd20b9c339147d) (w 0x11544c984e1066a 0x5cc40388170fca 0x19a43278cc112fa 0x27640d0886717ae)) (q (w 0x3fc112822d0456 0x1f0c1d387e481ff 0x145c07f41739032 0xde43f040ff80ca) (w 0x105c26f821c82ef 0x1ca43f984531076 0x1e24460418b8fde 0x308c27084df0e06)))))) (q (q (q (q (q (w 0x25f4422837908ae 0xc2c196818b0342 0x193c28281771446 0xdfc11286690ca2) (w 0x5de07f88650456 0x49c3ea8bd50dbd 0x1f94437856710da 0x145c032851902ee)) (q (w 0x145c0c5417780ca 0x193c328832d0666 0x183442986690856 0x8ac37e87ef1852) (w 0x147c0bb822511ca 0x3fc28c837f0372 0x1f2a0bbc065011e 0x22c06086d5132a))) (q (q (w 0x10e415e839b0317 0x21bc33485670ca2 0x1f8c41887e7082e 0x5dc1cf83390fc2) (w 0x3fe03280ff0a32 0xaf4265831f087d 0x7ae1cc839b0676 0x3fe032851701fd)) (q (w 0x5dc07f822d1069 0x2f4462b86d281ff 0x7ce04581ea82ef 0x21bc2b3818b12d1) (w 0x11c07f8065066e 0x8ac43e418b8036 0x76c5b48c07044a 0x3fe03280ff0316)))) (q (q (q (w 0x145c1e0822b1881 0x19407f8519011e 0x89461b887c81ff 0x8ac217808f03b6) (w 0x19603280ff0d8a 0x23e15482a307d1 0x7aa07fc9b1092d 0x59c5f3418b882e)) (q (w 0x7ee05a8bde83d7 0x215a0c5c0b50315 0x2c02101c3dd14a6 0x2df210ec22300fa) (w 0x13ec369422d8b36 0x162213fc6e10da2 0x2b465c42a9816a 0xb4e2ae8cc6858b))) (q (q (w 0x23ea16dcc2f0f45 0xe9c65d8117166e 0xe6465d42e7873e 0x19da18fc39f074e) (w 0x1db2154c0730552 0xc8e19c80651262 0x2d433989951725 0x15f45f4432d8116)) (q (w 0x7ec33b43338116 0xba4439890683f7 0x3341254337864a 0x23c0fd81470296) (w 0x33543b041fb86fe 0x1d84616875c86db 0x16442643e98ed6 0x7ec090807b181e))))) (q (q (q (q (w 0x198208bccbb022e 0x2d0c59f897d04c2 0x2ec2207c8410b62 0x220220dc0b71202) (w 0x2dc480441d809a 0x288c04683d08897 0x92a229c86f0bee 0x1fc0b3820d01a6)) (q (w 0x7e41a98b370446 0x22c22940d38176 0xe7c63344558afa 0x136428b8c7688af) (w 0x1184027887288db 0x21bc3368a5b0d52 0x1ad435586bb074e 0x49460e448787be))) (q (q (w 0x137e15f87b089af 0xd6415883691815 0x264169841289cb 0x1d7c1d383c7013a) (w 0x1d643b286ed0ede 0x132a169c60514b6 0x17242ae8135026e 0xd0c1e3809d0132)) (q (w 0x4d6022882e813b 0x1dbc3b5818b0cf9 0xf740d341378ed2 0x1dbc51087728317) (w 0x213c3b544e79262 0x24c4283c7690ede 0xaf41748a048a4b 0x64427586c90eba)))) (q (q (q (w 0x1dac1698af508c2 0xb400787690ede 0xb4e65d83a714b6 0xf1c1c584df1011) (w 0x1b3c26b868289bf 0x2f5437045598d52 0x15ce4208cc28adf 0x6c032886f05a6)) (q (w 0x2bd404e86ce85a7 0x16265ea86da813b 0x2ac42cacc2f0d91 0x21042d8808b0182) (w 0x16a6032800f171a 0x16de04580c114b1 0x2e34196c0c10659 0x16a416945cb8762))) (q (q (w 0xe2438782c285a7 0xf1c40483c70716 0x22c0078b8c8587 0x193c1ed85050586) (w 0x21bc3348a2314b6 0x16a665d83a7005a 0x22c0608c2f0dc9 0x28622efc519171a)) (q (w 0x1a742ef44e589ca 0x21bc2b385cb001e 0xb4c2d485cb801e 0xaf447942d380ca) (w 0x1b74370884f013a 0x4d40e845a9805a 0x16a404e815b00a2 0x296c0168ca50dc2))))))) (q (q (q (q (q (q (w 0xf64334896710de 0x23f42c48a2307b6 0x22ac28282c30116 0x159c52d864f07b6) (w 0xb443786691446 0x135c34842c3874e 0xb0c65d45898dba 0x1b04365840e8587)) (q (w 0x22c2db8595185e 0x165651183db07b2 0xaf42d4c28b0a0d 0x2c04028815b064e) (w 0x1074007859509ca 0x16de42085b10586 0xe7c1d88931026d 0x19a432889670b6e))) (q (q (w 0x4de16980650586 0xb0e40a8cc9168d 0x7340ea82270021 0x177e4238ae88b6f) (w 0x17d665d83a714a2 0x1a74300c56719e9 0x99441e463790de 0xec4682867d0d2a)) (q (w 0x294427280b50c6e 0x4dc28c85f5083a 0x4de007806505a6 0x1dcc38b879d081d) (w 0xf6c1ec83a705a7 0xe9c511869d0a2e 0x145c40645f59976 0x17d634e85f50ca7)))) (q (q (q (w 0x194331ccbb074e 0xf6c1ec82d28cef 0x19434e8a230a2e 0x1b2447c888085a7) (w 0x1e1c2c486b68d1b 0xff422980e90ab2 0x185a2acc86f0bee 0xec4196831f09aa)) (q (w 0x21bc2b381370cee 0xb4c329458980ca 0xb4e09b85890d3a 0x21ba2c4ca6d0575) (w 0x133c2c446018c02 0x1e1c07486d90d9e 0x2a6c009841108a6 0xf641ed840e899f))) (q (q (w 0x1dcc38b879d1446 0xe9c207c69d101a 0x28a459885588ca7 0x159c196831f0676) (w 0xf741d8806510de 0x191433083648ab3 0x1214153826104be 0x19a4074864f190a)) (q (w 0x1dcc38b879d0dca 0xeb42ac880d1002 0x194c65d841d0c6e 0xb4c28b84c100ca) (w 0x4de09b851b026e 0x1cfa0f5c1d903d5 0x13aa12fc08b016e 0x1dac2a9819105ea))))) (q (q (q (q (w 0x743de8ab10dda 0x22ac28283c708c2 0xa9e558876e84c3 0x97c5c6806104c2) (w 0x21bc52d864d0b62 0x17fc20983db07b2 0x97e65d801b1082 0x1b3a13fcc2f04fd)) (q (w 0x2bd4670809d0812 0x9842b742d38686 0x9fc0458b8d00c2 0x19342b385b104be) (w 0x17fc20983db07b2 0x21bc52d8cbb1082 0x11842b7425f8036 0x97a130ca93057a))) (q (q (w 0xf5212fc065026e 0x154c56380ed05e6 0x118400e87bd0b82 0x24cc4028061078e) (w 0x97c38186071012 0x17dc52d8cbb1156 0x1934282813710de 0x17fc20983db07b2)) (q (w 0x162200ec0651082 0x1861da84d70d66 0x27f4252853513c1 0xb8c09782b9056a) (w 0x2ec04786e700c2 0x1845588cd080c3 0xe6450c806f0e46 0x7ec05d88830c2e)))) (q (q (q (w 0x21bc2b385b1003a 0xf5c19184e7026e 0x21042ff841307be 0x20fc18f401d80ca) (w 0x32ec030c32d0736 0x741cf83a70762 0x76032886f0ace 0x7212fcbd50bf9)) (q (w 0x2cda13fc0650bea 0x7e444182e388da 0x4dc13f82f383f6 0x9fe032801d0c96) (w 0xb9c65d8b3704bd 0x159c13f839f074e 0x74032813710de 0x1a744988772803b))) (q (q (w 0x994101425f874e 0x159c030420389ba 0x146412f8cbb10de 0x103c1d8839f00ca) (w 0x146c00e80650a32 0x2ac4377401d803a 0x1d72030c8410b62 0x27f212fc44b1562)) (q (w 0xc8415782b70626 0x97c169427f9526 0x1da212fc5050cda 0xaf413f825f1562) (w 0x22ac03082a708c2 0x17dc4b383d907b6 0x288c2d8864d14b6 0xc8c420886f0cd2)))))) (q (q (q (q (q (w 0x4dc00e8cbb074e 0x112c31b406180ca 0x207c45e84611812 0xe9c437869d14b6) (w 0x182c10188bc84bf 0x97c65d42038dde 0x14640328137003a 0x194207406180c2)) (q (w 0x1942258cd084bf 0xbbc51583e8854f 0xa9c50c875d0676 0x2ec032876b082e) (w 0x259c43785f70ace 0x1dbc52a89d70cd2 0x21042d8828b0ed2 0x1940fd825f0a32))) (q (q (w 0x97e09b801d00c2 0x2032153c2b50b11 0xb0c143884f04ca 0xb0e32d85b10a0e) (w 0x62e420865b0315 0xa740c5828b0ee5 0x10f421f84270a06 0x194442085b1075a)) (q (w 0xa14406418b8cd2 0xb0c237818b0ed2 0x12bc03288410b62 0x2ec1cf839b057a) (w 0x75447583808317 0x89c14387290b66 0x207c34a83dd04ca 0xc8c032818b0ede)))) (q (q (q (w 0x1464292418b8762 0x56c0b386570316 0xc7c1cd821d057a 0x7ec05d825f073e) (w 0x7409b806500c2 0x62e34e88bc80c3 0x97e032866300c1 0x18412f80d303f5)) (q (w 0x760328137003a 0x18603285730ec1 0x34e0ec81670395 0x1f6a00ec01d00c1) (w 0x4de3b08517148e 0x220c5c6425f80ca 0xb4e0c586f88587 0xec418f832d1975))) (q (q (w 0x15d451a42e7874e 0x2d6272832d016a 0x1a8a101c2030df1 0x1ada17ac77307d6) (w 0x292c0c8857f14ae 0xbd651182f5126a 0x177a1b2ca410a4d 0x147401d8061158a)) (q (w 0x172c0304381803a 0x14741c083a71976 0x294405a43e980ca 0xe9c1d88cbb07d2) (w 0x1474032800f0702 0x3bc0888b96816b 0x21bc511856712ae 0x19405a820301ae))))) (q (q (q (q (w 0x1ec0fd4203803a 0xec465d82a9063e 0x19405a8203074e 0x293435140b5803a) (w 0x7ec44d42038ec2 0x3dc24380608553 0x29042724381803a 0x288c1c080c107d3)) (q (w 0x9fa1c0c01d01ee 0x1bcc52d8385057a 0xaa4336886f0686 0x3c437c860b0c0e) (w 0xc8c00e80650702 0xf5417787aa8703 0x2761a18ce1013a 0xc9404e8ca50dc1))) (q (q (w 0x32ec03083d91156 0xec0168bcb01ae 0x17dc52d801d01f2 0xc2c334896710de) (w 0x210432685051446 0x1392016c0650702 0xec5e583250b2a 0x1941c0801d01f2)) (q (w 0x4ba016c02d00c2 0x59c09082b90b6e 0xec02080f106b2 0xaa418f8b01171a) (w 0x1861d38cbb0182 0xec406b833307d1 0x18407c83a71976 0x194191801d005a)))) (q (q (q (w 0x1c8418c801a805b 0x12d45f9848f00b2 0x18613f8401124e 0x275c03086f51759) (w 0x80c4208a550bfe 0x298408b40619976 0x1e4007837f0c2e 0x184077807b00e6)) (q (w 0xc7c007832301de 0x74016807300f6 0xabc130406180ca 0x27208bc27f124e) (w 0x15bc1a18ce119b2 0x159c1ec88ab022e 0x259c43785f714b6 0x1414511830b0cd2))) (q (q (w 0x159c68788410c9a 0x1ec18f80d710de 0x74016807300c2 0x1860328cbb0646) (w 0xaf4111815b0b51 0x19403c88410b62 0x1ec0308073073a 0xd2016c01d005a)) (q (w 0x14640164035825a 0x21c35b402d816a 0x62c52085de80c3 0x10cc6198884810f) (w 0x21c03c807b09b2 0x4dc65d83a70a2e 0xb400e832300ca 0x3c431b40878c96))))))))) (q (q (q (q (q (q (q (q (w 0x6c06b82d305ea 0x3c40f38060813b 0x19406082f30c2e 0x18600d864b01ae) (w 0x7412f85170139 0x180204ec02d00ca 0xf7c03080f9099e 0xcec1a6845307ba)) (q (w 0x160c43082e7065a 0x21c00e80d70646 0xec4016825f00ca 0x3c1794061813a) (w 0x192c016806500c2 0x2c1c3ed4061810e 0x3c42ff86371482 0x341204ec3651082))) (q (q (w 0x114a05ac719044e 0x291c3b0411787ba 0x160c430832d022e 0x2741d880b500ca) (w 0x7ec02081eb12b6 0x21c047801d01ae 0xc8c01680610a2e 0x1ec171406180ca)) (q (w 0x74043806100f2 0xb428d864b005a 0xb620b8c30803b 0x22c0568bd7078d) (w 0x1f1c5d8804f0246 0x207433485e7183e 0x18600e86430fb2 0x13040a185171041)))) (q (q (q (w 0x1e6419184af00c2 0x1dc439b87d90ffa 0x2082030c065003a 0x13ec40e85170d3a) (w 0x1f1c04580ad17ae 0x190c030841d11fa 0x26ca030c01d0fb2 0x19640de88210a32)) (q (w 0x160c2d885930e6e 0x7403287711082 0x18600e80610836 0x101c043c7bf0bf1) (w 0x2bb42b38a3c811f 0x1943b880610dc6 0xa1a030c01d0fb2 0x15c4d6409d8b72))) (q (q (w 0x2456d40b582da 0x4de0048b70822f 0x8b20c5c0091241 0xa7c1cb41fb80b2) (w 0x2b412542038546 0x51c09c813d0446 0x122c0cf413d8296 0x10bc4134147864a)) (q (w 0x2524041422d8d86 0x97e0278ac48107 0x1ba45b2813f141d 0x22c5b3426185aa) (w 0x28e1bd80a28553 0xae632a85a116cd 0x2d02169c8370189 0x1c18042e38172))))) (q (q (q (q (w 0x2ae05589ba85cf 0xbce28a84db12ed 0x29e217ac2d715f5 0x5f45e2431988b6) (w 0x5f662e845b0892 0xe6a18fc6bf0fb5 0x2542196c0250042 0x231463e43338112)) (q (w 0xd96074876086b3 0xdee04480e907a1 0x1ea21c0c9950be2 0xebc0ea84e90402) (w 0x25dc0a18a8b0036 0xfd418183170976 0x17a42338be106d6 0x99444e87b305e6))) (q (q (w 0x1dd43d1875d0d06 0x13041eb87a50f4e 0x50e04484af0a2e 0x1dc433e8b230ec5) (w 0x32ac64b87e8870b 0x22432c85b90c0a 0x2efa1c2c8b7070a 0xe143e587611726)) (q (w 0xcb416f43858a2e 0xfa606088810736 0x1d82200c7871735 0x299c19d840115e6) (w 0x28dc1c28aa708ca 0x22dc28d83d718be 0xfe409381250286 0x25921c2c0890a2e)))) (q (q (q (w 0x2b742d8811d0676 0x9940a18287015e 0xe141eb87a30eba 0x50e0448517116e) (w 0x3c400c87870df1 0x47419d8353065a 0x146c0578add0242 0x1d8c1d8897c850f)) (q (w 0x2bcc04487710cfa 0xfe41eb8143050e 0x317c51b8451070a 0x22428b88b70a36) (w 0x48421189ac8287 0x54c0f089b101fe 0x3c4397813881ff 0xcb606083e90446))) (q (q (w 0xcb412280af0e09 0xfd418b84bb01fe 0x2f841a9836b09aa 0x50c553846708ca) (w 0x317c51b838507f2 0x288a07fc51b0a2e 0x50e04487a519fe 0x2240a18b171735)) (q (w 0x8dc14387a88287 0x146c1eb89130286 0x1e1a0a1c51707f2 0x1ea448487cf0a86) (w 0x2f8419d8239174a 0x76c00d8143154e 0x126425684bb03be 0xe141fc83d701fe)))))) (q (q (q (q (q (w 0x146c28b8c5f146e 0x3fe28b8b9f0112 0x1e8c07483d708a9 0x22dc3d286cf0112) (w 0x22457987628287 0x3a40438a7e850f 0xc5e0448af2810f 0x1b24196c0e908a9)) (q (w 0x2e740448287062e 0x145c45b83d70286 0x1cc436a414381fe 0x1d1c3f1868918c6) (w 0xc5e044886e850f 0xa1e0448495050d 0x1d14343809112a1 0xa1e04482870da6))) (q (q (w 0x2f841b5879307e9 0x145c62f8a37154e 0x19414343858a36 0x50c09583851226) (w 0x145c07f83f907ae 0x1f3a1c2c0890a36 0x77c5f587f318d6 0x8e4489828687d3)) (q (w 0x169424c83e9046e 0x16941f4822503b6 0x126425684bb03b6 0xfe41eb83850286) (w 0x2e7c28d851701fe 0xd2a07fc9bf0a2e 0xf3c29580eb06c6 0x16cc45688eb080e)))) (q (q (q (w 0xc0c13286590b62 0xfd43f587dd0ec6 0x13041eb837f05de 0x145c07f87a506e2) (w 0x2e0445b87cb0112 0x9bc38f41438a2e 0xa1e177808901c2 0xe1611b85130785)) (q (w 0x28dc10381df1212 0x1f7c0938499055e 0x146c28b83f907ea 0x50e0a180ff06e2) (w 0x11ec203825113cd 0x21044e685f70cb6 0x12442a08c7310de 0x50c5ba42518112))) (q (q (w 0x318c04386d48287 0xf5c3e587a50fc6 0x288a043c1430a36 0x22450d839f07ae) (w 0x50e28b808701fe 0x12640c283850e85 0xabc28d8a37040e 0x49c1b883f5056e)) (q (w 0x21c3d7851707f2 0xfa21fcc14301fe 0x7740ed85a5070a 0xabc28d8a37040e) (w 0xdc428b83f5056e 0x1ebc1fc814301fe 0xaac1fa4087810e 0x21e28b8087055a))))) (q (q (q (q (w 0x31ba07fc4f314f5 0x128446a41438112 0x81e25e84bb08ce 0x942155c32f0fd5) (w 0x1d437f425185de 0xab663d846880eb 0x288a082c1050fc9 0x32043b642b78112)) (q (w 0x2e4c5114371921e 0x26121c2c0890f96 0x31ac3b543e984c6 0x22439043f98d92) (w 0xf3615783cc8803 0x1db2196c0890659 0x96a204c54d0aa2 0x15243d9440f916a))) (q (q (w 0x1524614441b8f4a 0x15243f144239212 0x22400d81911366 0x1f642a487ca885f) (w 0x112e0c8892a887b 0xe12229cc6b0da9 0xe163ec87cb0a92 0x1ed2209c0890825)) (q (w 0x1faa22ac7a50a86 0x4ac1244461820a 0x11a60448c968493 0x12163ab869d0e8d) (w 0x121e40381630ea1 0x122e6788adf0fd5 0x125635185bf0ed5 0x2d7a267c0890c29)))) (q (q (q (w 0x2ec09d44d5893a 0x43a09dc22316b6 0x224089410f8112 0x44604481108227) (w 0xf42111c08907a5 0x2241e743d18112 0xe2e044838a879f 0xe221c6c0890719)) (q (w 0x2241ea43898112 0xe1e044838687a7 0x288218ec0890639 0x22451c43d58112) (w 0x13a6044863889cf 0x2112275c0891175 0x22433444f38112 0x140e0448a5489f7))) (q (q (w 0x297a283c0890a79 0x2242be45138112 0x149e0448abc8a4b 0x2b1a00dc0890035) (w 0x2243c2452b8112 0x14f6044872a8a6b 0x2f3a2acc0891615 0x22462c456f8112)) (q (w 0x15f6044865c8ae7 0x11d22c1c0891505 0x2241c144758112 0x138e04484e28707) (w 0x32122c4c0891439 0x22452545958112 0x16a604489908b4b 0xbc22dbc0891a01))))))) (q (q (q (q (q (q (w 0x22465342f18112 0x11e04480468b7f 0x27521bcc08906f1 0x22443845cb8112) (w 0x13f604484fc8bbf 0x25f22fac0891955 0x22403246018112 0x1856044889480cb)) (q (w 0x137a00ec0890039 0x22419144df8112 0xb6e04482da8647 0x18231bc0891485) (w 0xbbc18e40618112 0xe4c40f4089857e 0x18e62a68543102e 0x28e34280a30d8d))) (q (q (w 0x240a322c8d70711 0xa7c18c465384de 0x175c18e431994d6 0x218408945d7857e) (w 0xb8400383c48caf 0x8c0bc43118622 0x1976458853c878b 0x198611f823910f9)) (q (w 0x72c0e68023195d 0x72c65881cc8047 0x1edc60187448cc7 0x130428e46698fa2) (w 0x62e010818a8a3b 0xa1233bc20f0489 0x2b52142cbd51052 0xe640bd836b136e)))) (q (q (q (w 0x2ec4a6417b8182 0x1a160618ae08d07 0x44a355c0d90221 0x3c06345978b2e) (w 0x13d453d46b3800e 0x2a1c0d98a328d7f 0x244418a188d87 0x12862508bbc8da3)) (q (w 0x1b6611e82370e51 0x2332373c8eb0a05 0x64428946e9801e 0x1bce04981128a27) (w 0x207237ac1290239 0x1d8231cc5490c72 0x7544f443c7878e 0x132c56b83d28def))) (q (q (w 0x1bfe00e87708dfb 0x311c26e88dd1411 0x1c160b7844e8e07 0xf4a387c343099d) (w 0x2cb43b7471f8686 0x1c9e5ab838c8e43 0xf4a395c17f0dc5 0x218408845f18be2)) (q (w 0xaf420645f98bf2 0x1cc65ec849a8e5f 0x309239bc1bf0035 0x2d2239cc0110016) (w 0x242239fc7390332 0x1f8a3c2c9290aa2 0x31e43c2445388a6 0x11943c9c4a50a2a))))) (q (q (q (q (w 0x1aba3d7c8b709f2 0xa0e2a8828304c6 0xa0c3b487210ed5 0x15e42ba86510b62) (w 0x16415e872b0ae6 0x14e44d68ae307e6 0x82c28c817916f6 0x14044b987850452)) (q (w 0x143c2288b3b106e 0x1ebc15d84a3096a 0x80c63d88b70306 0x15441fc42839236) (w 0x24141fe43f388a6 0x15442c5833b0d46 0x9146368c7d15ba 0x146445c83f302f6))) (q (q (w 0x332c0ea85390036 0x2cec1418153179a 0xaec25184b50a1e 0x31ec45b81830f5e) (w 0x22dc28b891b0406 0x12ec232858e82f7 0x246c63d817b097a 0x1d8a0bdc203116e)) (q (w 0xa0e20487e50a9e 0x332c3c2417b82f6 0xfe628c88b687e7 0x1dac3b7898b0e75) (w 0x82c1f944098ed2 0x246c27a83fb07e7 0x114e45b817b0506 0x6c63685510811)))) (q (q (q (w 0x8a40a5817917ce 0x12942598785106e 0x80c1a7836b0a72 0x145c27a83fb0a2a) (w 0xa0c48d86bf07f2 0x26f45b34409916e 0x1dbc39d854f882e 0x1d1a2c5c7690ed6)) (q (w 0x1f843f187e70a9e 0x1454228858b0aa2 0x29a42bc454f8116 0x1a8c20184170b17) (w 0x1da43b5876f0d1a 0x162c27344038ec6 0x1f9c35786d5082e 0x100c2a887e10fc6))) (q (q (w 0x1e142528bcd01e6 0x153c34182290182 0xe641cb808b057a 0xfe428b84530812) (w 0x1afc28a83fb08a2 0xac4141891b09ea 0xc6c45b820302f6 0x5ee396828281e7)) (q (w 0x3ca201c8df16cd 0x5543c2417b82f6 0x5ea0a8c15702a2 0xa0c45b8b090946) (w 0x1d6a079c0f302a2 0x3cc0abc7830aa2 0x4d40cf40f39236 0x1f842a8876882f7)))))) (q (q (q (q (q (w 0x90c11d8b4c8813 0x1f8c2a8876a88a7 0x128c2328aba89cf 0x30f425d8a33097a) (w 0xfcc45b454f92ea 0x14e428c831087e7 0x119422d84b30a1e 0x1452188c54f12ea)) (q (w 0x1e4c25a458b98f2 0x22dc07983f30622 0x1cea2c7c91b1782 0xa0a346c7470aa2) (w 0x15443b7458f8b1e 0x2f041f947218fce 0x1c8c14147939236 0x3132391c58f116e))) (q (q (w 0x1b0c4b98517038e 0xc942a7845b15fa 0x1c8c48d815705c2 0x71e14188b701e6) (w 0x22dc25187330a9d 0xa0c55c858f01e6 0x71c3b385f301e6 0x11bc0dc87230b1e)) (q (w 0xa9e1538ab88e67 0x11bc39987af86e2 0xa8439180f3116e 0x2c32399c767038e) (w 0x76418087850946 0x22dc2a78ab703aa 0x163c0e385f301e6 0x1dac399801b0e46)))) (q (q (q (w 0x1ebc141876707f2 0x3cc45b876707f2 0x1cce0e382a10e46 0xdc43ff83f9054d) (w 0xa8439180f3116e 0xa9e399854b038e 0xc041b8c3130e59 0xa9c14183f9156e)) (q (w 0x71c391858f01e6 0x47c5e88906854f 0x41c390812f0686 0xdd415e87930a2e) (w 0xef4549803f0086 0x128c18a83010576 0x2bf454386c30be6 0xa0c0a88b5d1172))) (q (q (w 0xe7c07988b71236 0xa8417487230b1e 0x15aa079c2a7038e 0x2a4c584847305ce) (w 0x15443d241c792ea 0x17aa153c0f30eba 0xafc2058af5091e 0xa6c2e142e7882e)) (q (w 0x94c20383d306c2 0x17143c28201129e 0x126c00d862d03aa 0x2664618818d0322) (w 0x186430985f713ae 0x140445b851f0872 0xbbc14184af1236 0x94e2148417054e))))) (q (q (q (q (w 0x154c2ad834707a5 0x63424d862b0c5e 0x275c61881330326 0xbbc30c86130bee) (w 0xd1c0f886fc8603 0x64c0c6873083e3 0x9642b68406831b 0x189c2b485f7062b)) (q (w 0x7c40c68c310c52 0x13121a3c2ef0a3e 0x188c312896706ce 0x6343de8c310682) (w 0xd1c07680eb0aa6 0xa5c1608301104a 0x22dc28f842904a6 0x105c1538283095e))) (q (q (w 0x2ccc1b3863c8603 0x11dc31189670792 0x1f742a88764868f 0x3b40c9831486c3) (w 0x3ae07581f08327 0xd041e98347079d 0x3ac2ae86490b92 0x10ec21c801f0326)) (q (w 0x19442fb8823104a 0x18a431186270ad2 0x1434233830108ee 0x128c25d84b508a2) (w 0xb9c5ae8b090606 0xe7c45b851f082e 0x14040ab81510506 0xa9c17783611236)))) (q (q (q (w 0x64e28b8720803f 0x7e45b88b9003e 0x139a0f8c5510d45 0x22dc28c8409003e) (w 0x29e428b83c0803f 0x2a1c44784a31612 0x3cc45b801f08b6 0x55c0a882831236)) (q (w 0xb9e28b88b6803f 0x118c58681d50f09 0xa0c48d88b7177a 0xc5622d82a48603) (w 0x1bba1a3c1ef0c89 0x80c3bd436180e6 0xdd62ed831c86cf 0xef653d8be10a29))) (q (q (w 0x299c22d83011631 0xef4297853115ca 0x7c1cb80f3116e 0xf041cc80c11236) (w 0x22dc28c83671976 0x130419d8283003e 0x64c45b43018686 0xc0645c83010327)) (q (w 0xd521b3c4b50505 0xfcc29c43979282 0x7c079839709ea 0xd9c22d846708ca) (w 0x22dc48d85170506 0x102e27a839687e7 0xfcc1b58517072d 0x22dc1b3846508b6)))))))) (q (q (q (q (q (q (w 0x246c141801f01e6 0xf4c160855a86cf 0x191c21c88251046 0x189c27686510bee) (w 0x105c23b863d0c46 0xd7410082e70e42 0x116c15d87850812 0x147c228846508ce)) (q (w 0x55c0a88283116e 0x139c177891b0a02 0x105c505863c86bb 0x7c486872105de) (w 0xd521f9c8b71236 0x1afc22382bb05a2 0x24341e083f30812 0x128c24e84e706ba))) (q (q (w 0x22dc1b3848f094a 0x246c1808283003e 0xb4645c815702a2 0x22dc543852f14f5) (w 0xd56141891b003e 0x10e41298aa90c25 0x2d7415f88db0616 0x12d425d845117c2)) (q (w 0x55c180801f01e6 0x139c20b88b905de 0x64c1aa840907f2 0x246c587828305a2) (w 0xef45ae42538506 0x188c3288439057e 0x18f423b845109b6 0x139c177841707e6)))) (q (q (q (w 0x1024129848f093a 0x22e4168819306aa 0x3cc45b891b02ae 0x64e1808283003e) (w 0x1a32129c5190f1d 0x5340bf8233077e 0x246c14188b70326 0x22e417784e685a3)) (q (w 0x15ec44f831d111e 0x119c45b82bf05a2 0xf02168c91b0506 0x119c4868a731622) (w 0x2d7416884088603 0x7c141891b0602 0x244418e42d1916e 0x139c04882ef0226))) (q (q (w 0x228c15e88b90d1a 0xfec27a824315c6 0x5fc11982d11622 0x119c4868193029a) (w 0x22dc48d801f0506 0x15dc20b8aa88487 0xbbc5ea8721091e 0x9ec27385170a72)) (q (w 0x9ee3c28c790a32 0x12d2168c01f0b15 0x22dc1688785094a 0xb46121891b0506) (w 0x105c5f085d716b9 0x139c205872105de 0x129428c8bcd0a2e 0x55c00f80f3116e))))) (q (q (q (q (w 0x102423284511172 0x246c14182d108b6 0xb4422d840904f6 0x90c48d8283116e) (w 0x3ce45c81931142 0x11f418788250319 0x194416080eb08ee 0x23c546841713ae)) (q (w 0x1c842bb8579191a 0xbbc173857301d2 0x22dc28f851909ce 0x22e40c988a1095e) (w 0x116c204845101e6 0x2512075c91b0506 0x36e45c80db03e2 0xf4c1a18ae316b9))) (q (q (w 0x1c8445c8a8d057a 0x246c00f80eb121a 0x4442bb8905116e 0x64c45080f301b6) (w 0x63628c84e681e7 0x145427a80f305de 0x22e448d801f116e 0x7c28a40eb81d6)) (q (w 0x23c0c6401f9236 0x7c23283f101b6 0x54448d8283116e 0x22e40c988a102ae) (w 0x3aa00fc0eb07ae 0x7e45b801f0a62 0x23e07485f117a9 0x1ea200fc01f054d)))) (q (q (q (w 0x29ec27b83010d86 0x128c03880f481b7 0x10b400a80110016 0x13dc06d86c3150e) (w 0x116c15283010866 0x1452038ca7b0d7e 0x24a206dc4b50a5e 0x7c25280eb993e)) (q (w 0x3aa079c0db08ce 0x3ae06d8467003e 0x14e4122836b15b9 0xbf444082bb09ea) (w 0x13c5208325156e 0x54600f8c9e81eb 0x194421c82bd1249 0x1da43b7841709f6))) (q (q (w 0x52407a81510ed6 0x11942288c5f003e 0x14640ea80db08ce 0x12ec0758ccb0a2e) (w 0x2cbc18840f581e6 0xd6428341579106 0x3d40ab801b003e 0x332c28c81d501b6)) (q (w 0x3ce07984bb01d6 0x3cc41b8ccb0621 0x13f2075c0db01d6 0x2904333817f006a) (w 0xdf4516834f0296 0x7c299854f1526 0x12cc105820d02a6 0x317c23284a30576)))))) (q (q (q (q (q (w 0x3ac11d84f7093a 0xcb43b1403581b6 0x5fc00f8c9f0ec2 0x2dec02c89ac81e7) (w 0x14641eb80f303c2 0x5e401a84bb0a72 0x54c2338311106e 0x3ac27b820b0452)) (q (w 0xd0c1c6403581b6 0x25d4038803481b7 0x2405e8b00806b 0x1e84060839881d7) (w 0xfa2079c33b0686 0x11945e686a9193a 0x1ea425287770a2a 0xb6a07ac2330452))) (q (q (w 0xd0c36787a103e6 0x1564328896701e6 0x1eb43d1841709f6 0x136c27787b10a32) (w 0x1eac3ae801f01ea 0x1e82079c071006a 0x331426d833b077a 0x13ec4b384c70996)) (q (w 0x1e8c3d881ef082e 0x1ddc28c85170f5a 0xd407987410f56 0x2d32038c01f00e2) (w 0x161c0ca40f38332 0x68c018830705ee 0x96c12b837b07a6 0x190431f85690bee)))) (q (q (q (w 0xe3207ac0e90996 0x1b9c294415794b6 0x6362b3811082ff 0x23442814193862e) (w 0xa0400f828a832b 0x7c62b285068347 0x14520f9c3dd0825 0x273428342438cee)) (q (w 0x12442a0817e848b 0x7341e281ca82ff 0xa0e1ef822284f7 0xc9a0a7c14f13f5) (w 0xbbc0f8428b859a 0xa540c18cdc83e3 0xa0e0708282854b 0xa04131801f1941))) (q (q (w 0xb0626e84ea854f 0xf42168c3350f79 0x25ec49742db95a2 0xbde1d5840c85cf) (w 0x1ada187c08b0665 0x11f2188c81507ca 0x327c3644245848a 0xefc370432d803e)) (q (w 0x315428343558ea6 0x4d402c814686b3 0x7445fc8b50828f 0x54c02c8229028e) (w 0xd766418cbe828f 0x2c121b3c28102a1 0x27c393437d8636 0xefe0ea8708877b))))) (q (q (q (w 0xf1636f854d0da9 0x36a1f4c9430fc1 0x7c18740db857e 0x1dbc1e3875e861f) (w 0xfce00f8316878f 0x1b521fcc1130d91 0x15240234409972e 0x8944848c29180a)) (q (w 0xd7c2e840478456 0x103604983328817 0x1152214cc371225 0x1b9220dc41b0726) (w 0xf741c144338a86 0xea404a838a8707 0x226403981208717 0x2fe425e407380b2))) (q (q (w 0x166c528833c8877 0x11cc193433d80b2 0x21f40b3830c888f 0x118e117806488ab) (w 0xa7e14f82a10651 0xa86117891708c5 0xca6231822f1225 0xa841948393008d)) (w 0x11e15083290fee 0x95c1bd84c310ad 0x15dc459890511d6 0x95e1ee8bd501d2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,1425454),(14,74961887142613322904313953),(15,1572993),(17,8892366571509669814442),(19,752189109372567687),(22,109412029908202684592807978),(23,3911160149773885464603),(26,76473745654660274002067534),(27,66497856824778177679360139),(35,12953510062),(36,9334975834338937225364),(48,74961887142624318423302241),(49,14362787926),(50,136352395354240),(51,1360145918250639407),(53,1053955570086527073),(56,9335174030109896605774),(57,932341340871843987),(58,1466519),(65,9150666051479267909830),(67,133605495595214),(68,12322906983029065572431),(70,118207567044691),(71,50033282596895),(75,117570471175457090184601610),(78,235304078811196),(81,963870386419859479),(85,932333094467477639),(90,8634008572235994972295),(105,1085468127255675049),(109,103367400792108542871592982),(117,1089971726278975623),(121,8670996634326321684648),(122,2332739577330310856690096184606751),(127,9187573055923462799541),(129,119311374590104),(130,1080992561818869856),(132,11585118287073334648861),(134,247725469376659478),(135,157232243359766),(136,19193389082),(137,19193389078),(138,9150548929847785488473),(139,1089971726882881671),(154,13892935819),(155,1089989321216409735),(156,873790146729820294),(157,532372856547274895651708911754),(158,614076899472173896322188918918),(159,124804368777350),(161,576517380843626538),(162,711622073679855645),(163,9187528001232135643295),(164,873793445264703622),(165,873797843311214726),(167,131954281717937),(168,1572929),(171,1932092074401251350),(172,107214464712872),(175,963870386017198219),(178,1035927976296177703),(185,1117024663345430617),(186,8523413684433464967302),(187,10604478491),(188,1035927981128999046),(189,128656753393835),(190,9187564043226314096814),(191,563013732679901244),(192,8634125661978016186537),(197,133055336538247),(198,28789956634),(201,8590188570),(202,576524531696025650),(206,128654538801323),(207,128654404575370),(209,2621505),(211,63140926257732844179407102635525439554),(219,1134993974026240030),(221,262474119626695491017844785186),(225,1085495065290563751),(227,75264266383190435380715724),(241,139104395731049),(244,1414199006162493482),(245,1085468127255666827),(248,4722852930459380867114),(249,12987084357369814802520),(253,7637740263871517638790),(254,133053122248883),(255,133052988022930),(257,14497276099),(259,75264524660099074420359198),(264,9298244509316563935374),(270,1089987120582672534),(271,1117012018358452376),(273,1558296054712582170),(278,76171477306278366437531848),(289,75264192533143952200892568),(290,576519582752784426),(292,74960522079073560222245021),(294,1360215740929925150),(296,4612194984015327617103),(297,16980140138),(299,4612203985716956856351),(303,129206509101195),(304,69823436044572409723961478),(308,1360223442612191279),(309,117269494126181939113377821),(312,869294244556415123),(317,8486322025807343861928),(319,9150670556728431075526),(321,1558298803491651613),(322,576529477887598623),(323,37782879880570134352707613),(325,932353986732105895),(326,1121528813870399654),(327,133606837706953),(335,13893132430),(336,16107708599),(338,8412584595705812050080),(339,532509),(340,170434436685879),(341,16912449615),(342,9187577558973267247304),(345,9298280542513911234761),(347,70375254491224),(348,207265659805718),(352,38690238458685343916507165),(353,73148498539319109830754438),(354,6752197464743073595422),(355,1765467134257324038),(356,1765467134794194950),(358,100067437764751),(359,113812943519879),(360,1747451637511389250),(361,534855084371860353594118299794),(364,1040455772629491847),(365,104580053358461655569883162),(366,8523413693231168536710),(367,1035941177416278150),(368,8486466158039662133442),(369,1094493471136538771),(371,8523413676186657964167),(373,16617195862012337906097594810427957266),(374,932341339932188702),(376,30239925461017),(377,75264192533107112520720444),(378,972895730904850567),(379,544983388365512729),(380,12175328519691929477130),(384,9335174030110903435433),(390,1053939081573400742),(391,12886138911),(392,9298212941231439978587),(394,136905372786883),(395,3506304),(396,75264524642109967430238414),(398,183623744045126),(399,138548935098395),(401,1117024661265186913),(406,12886196254),(409,8590188566),(411,62567150450249943745183770),(414,8670902060383414247575),(418,932353985255563403),(419,4243147501554664661014),(420,12470404365078758055954),(421,34458075595187426402336786),(426,10552627581337849446487),(427,117661972979858),(428,8590811183),(429,133055269986450),(430,8590680095),(432,7084247865269100265536),(434,105557411487771),(435,65),(438,864776896872423488),(440,1121528812930703563),(441,1085495066498539680),(442,235850546364486),(443,132506654875817),(444,576527280341049432),(445,1558296054712647711),(446,133048558166095),(448,414381199000330262),(449,4722929486155488092191),(450,136349643145306),(451,12617969311018801217558),(452,1540279456911474710),(453,12618009843414642122777),(454,1540278906820018198),(455,977399330801049742),(457,139104932995265),(459,73148498561853053369696456),(474,118211795427475),(476,8412692696941886718105),(478,391858252256043039),(479,72846193157825370428661928),(480,16242262243),(482,131951999590430),(483,103372086765058349140017174),(486,14832705692),(487,1558296054712647754),(488,1558296054712647706),(489,1558295504352788506),(490,68727597850712),(499,15053106169082507141186),(500,1053968764360220768),(502,307039356319764441765379588124),(504,9335079443521531822237),(505,3506368),(507,819750800968704143),(508,1288135057147953174),(509,136905573990569),(510,1558298803491717149),(511,871585959134056323020663562327),(512,6510092317),(513,157787636555798),(514,34760011924706101771681818),(515,12765628834750780792858),(516,138549069062174),(517,262473514757885270783408300042),(518,70374582902809),(519,157783274373146),(521,1585337444088905816),(524,194620672491619),(525,1085480772847018062),(526,7932924206644854997131),(527,13651113095329869389879),(528,71335294362919492103053487),(529,1116991675178483841),(532,1117025210551607425),(534,124806650757288),(535,1117021362126331947),(537,1134993976173797406),(539,238051985383462),(541,1085476923818508455),(542,16644055130),(545,138546786852891),(547,8486479672687170011270),(549,1630427866859126831),(553,1121521663084945561),(554,70730572987011117943742636),(555,118211593576471),(556,1765472633627656232),(560,1135039063197065312),(564,991297),(565,1117020816129196200),(566,9150679559528766914738),(568,869290946961080477),(570,63145347830456800377835441619514777626),(578,1135007167763120182),(579,8855473083357954695207),(581,16913399937),(582,15704907945),(585,114852675792886373519163437),(586,579413972580698003049355411487),(587,720663362090942603),(588,1085473624679514269),(592,9187564045425672847533),(595,9187564032778806100141),(596,1135039063399415980),(597,1080994218401956012),(598,1135037413930541228),(612,563008783803490351),(615,576511335945879578),(616,126454307012635),(618,1139543212648046767),(619,824246153520562329),(623,846824135369716858559388114966),(625,70375656841263),(626,73148498557346151113310342),(628,70372435574806),(633,70376865300568),(636,136905372827849),(637,3440768),(639,74962256293718162583183510),(641,3408000),(642,1693423836756484184),(643,3473536),(649,576519579531337754),(654,16913350771),(658,70370824765462),(659,940939013525417482116043333661),(661,103375185313602399407587406),(666,576511335945814045),(667,1414189110893363247),(669,113262583488576),(670,1558296054712647709),(681,14351864145614343323654),(682,170432020275238),(683,14499438098204019736582),(685,14942272563556993163270),(687,15089887040847405711394),(688,27490945155098),(689,1058442130840871051),(691,3514655),(692,3547451),(695,794689),(696,1418684464183353370),(697,19194413087),(698,3383583),(702,563016481593065532),(703,1135035757279698987),(704,1769969634775760962),(705,70372771119130),(706,788217906391629963),(708,864777998464188438),(713,3547439),(714,576514084724908058),(715,25841342078998),(717,113812541137055),(720,3547447),(721,127008761110697),(722,70372771053594),(724,188022327369750),(726,58827899027503),(727,80273610948709),(730,7158160953350030549130),(731,106394622638973022024507484),(733,3547457),(734,16242311282),(735,576523978249003034),(736,3187015),(737,1787984033285242946),(739,1824012830304206914),(740,1837523629186318402),(741,9298276038908578627644),(742,12618469225971206258775),(743,174243681585005869207664093169994271572002),(744,32040223946947669793529866),(746,106114416058422),(748,576504187979350047),(749,3514703),(750,127008760471591),(751,211692274780987414),(753,3383639),(755,3449175),(756,75264524642054434038972481),(759,2842945),(760,1292583126337929242),(761,1026942225639629000),(762,106394770402106484475297889),(763,3514715),(764,23287029786),(766,711649014735487006),(768,70376865202264),(769,113810125013131),(770,3514721),(771,1035908187906162790),(772,85772310036623),(773,1089951383434608754),(774,1080962878159519856),(778,316950433453550340663233151036),(779,8486326530506415587462),(782,563016481593032769),(783,2974017),(784,486447588594540586),(792,1135012665723912256),(793,702641815480746012),(795,38689205310399632647012426),(796,1089977221353717857),(797,16107700288),(801,1116972981198831736),(805,15705358563),(807,3449209),(808,3449191),(809,37780961230006143796068374),(811,29058392086),(812,21475860545),(814,1418684466264162333),(815,1288077325875011610),(816,9187505475537081852076),(817,8597218666330316988586),(818,1414199008578387997),(820,886434589258986293865833160751),(821,414381198463459350),(822,38689869442725882091987023),(823,7896138818633998917771),(826,1080981568514433113),(828,968380033428299918),(832,106115020226720),(833,972895731307700371),(834,972895730905047175),(837,1053959970750283865),(839,1117019161626460249),(846,68725987041368),(847,4243161012903637934105),(851,33853944816845430664478764),(853,19193389085),(857,963857191877664907),(865,136905372786861),(866,139104396050625),(872,69521167655635012883234963),(876,1089977224239718514),(884,873795096478441611),(885,819735405792378934),(887,864771402066083904),(888,74962330121229603585056975),(889,157236001497113),(890,869282149592932502),(891,7084346957657390309440),(892,80273610948698),(895,614087779804550414239657631808),(896,1135043453593067613),(897,316950433453550337364362207254),(898,1040455772025577647),(900,1026919683100868776),(901,1135024762164027481),(902,70374851338262),(903,4722884447410435317786),(904,175930450911261),(906,30225580708309479234822183),(908,1135006073687965820),(909,12618009843415447429145),(911,12765664862997775466522),(914,10552402388157576249399),(916,1089970077414260850),(917,9335137963375833579550),(918,136905372827865),(919,896264710197075993),(923,20268302374),(924,68915929865478614002499726),(927,596758131740044746872449204366),(929,927840490828922977),(933,819754099772031030),(963,4722848418613416312911),(990,1747451636638908482),(999,98967590600794),(1015,1035926881885814886),(1017,1053941280395296874),(1019,139104395731117),(1025,70374046031894),(1043,1135039612953886923),(1045,3800277004654618165270),(1046,2941231),(1048,1117019159009239136),(1049,1396163716932059167),(1051,118761685901447),(1052,128655545426058),(1057,138554572243041),(1060,131956831207521),(1061,131951999328286),(1066,127008023109834),(1068,113813078196363),(1069,131957099675745),(1070,68916594069877852527411339),(1071,113813010735243),(1072,3547423),(1073,1360143716006092842),(1076,16106922074),(1077,1080949679992873053),(1081,13892698183),(1082,166033168457775),(1083,131954281029696),(1085,128657156333766),(1086,8412526042313250930856),(1087,20267753519),(1088,968374535870169230),(1090,138555110105300),(1091,932333094467510411),(1092,1288082823433150489),(1093,68723839156250),(1094,725165861937872960),(1095,139104396075240),(1096,1044962122311065775),(1097,559606930624056423382736355374),(1099,968361891486441614),(1100,932341340871843994),(1103,3481935),(1106,3449143),(1107,563009333223759932),(1110,3383643),(1113,3416379),(1118,1134987379708313724),(1119,80273610948704),(1121,788217906391621767),(1123,28521652262),(1124,5866722219609308266574),(1125,788217355561738336),(1127,108203104088588605979025455),(1129,544999332492353596),(1130,810742502202261534),(1132,188572351324182),(1136,73148498413213370851410063),(1138,1139516820342284448),(1139,1040432131183337622),(1140,1117010367546597430),(1141,3416445),(1142,7895909108658951888924),(1143,968361341193633882),(1144,932341891634380959),(1145,113812742463627),(1146,720663362091032723),(1147,118207567044679),(1150,788217356300238987),(1151,14430003350),(1152,932341340804694166),(1154,3416411),(1156,98967590600800),(1157,127008023109774),(1161,16913465473),(1162,136350046101534),(1163,16644964481),(1164,139104395829424),(1166,136351656714294),(1167,128649303285803),(1169,1139543209829310624),(1172,864790096045736000),(1173,1630427866859126826),(1174,1044962120432017583),(1175,1040432130981970062),(1178,138548934615101),(1180,1058451471387484224),(1181,1067478468093370536),(1182,13208413754460270542886),(1183,8633787858466026315806),(1187,136354877939814),(1189,1693419988130209817),(1193,132505715417264),(1194,869298093987979421),(1195,16912711773),(1196,1040449725315408011),(1198,127007485845639),(1199,16174678121),(1200,4722803382067185467421),(1203,3449203),(1206,132506721845357),(1207,16174678185),(1208,118211392684167),(1209,105564995961004),(1210,1695939),(1211,563013731270271036),(1212,1035927975893524519),(1213,127008760782983),(1216,1135037413930401964),(1217,113809588076679),(1219,7084337941660231131200),(1220,247725470450532390),(1221,517972787932356655),(1222,131951194357894),(1223,132506923311277),(1226,157236269932566),(1227,9298275992726473170974),(1228,3416435),(1229,166033436827686),(1230,16174129257),(1231,173176235835430),(1232,864749957629435968),(1233,1396146124410445865),(1234,132506721984687),(1235,113810661818503),(1236,13651153631026661179442),(1237,233653401935910),(1238,1053938531213361290),(1239,133057014022241),(1240,7158151948349799022735),(1242,87421510336535),(1243,113813010899103),(1245,932333094467453063),(1247,1966286),(1248,132502963724459),(1249,1666395090623021111),(1250,544751652661609759083395711116),(1251,118211393175753),(1253,7121240445803802927134),(1254,3481963),(1255,103915594293390),(1256,8486322025257252274310),(1257,1414193508939915290),(1259,3416427),(1261,113262583357504),(1262,13825998912),(1263,7933045808232840503438),(1265,74961333870937287085457558),(1266,170435509936150),(1267,14020088508102268911676),(1268,131954280882240),(1270,824250002012627091),(1271,11745444009),(1272,1040449725315760270),(1273,864776898751234109),(1274,1040450275608486038),(1275,8412710711340798935190),(1276,118211594494102),(1278,9150670557827942875336),(1279,968361891486474387),(1280,247723820847513622),(1281,136352328163480),(1283,1040449725315375251),(1287,1040455773166624934),(1288,69519986919886462005698694),(1289,74960522106096258303393944),(1290,121510397894802),(1291,1121528813870096557),(1292,8486470663288824971398),(1298,1040450275608510671),(1300,563003285842837578),(1301,916185041101089603360561643547),(1303,4612167953620597465117),(1304,13356005721448725102666),(1305,136905372786864),(1309,1040449725517127830),(1312,13892804747),(1314,1026919682631073959),(1316,1135020366264803421),(1319,1085494518957400233),(1320,129206509232267),(1325,3514711),(1329,118761685926023),(1330,13893189767),(1331,69521204589670402503540930),(1335,307044495029306091031446962228),(1338,136905372475561),(1339,1121523315976364201),(1341,1121530463808970968),(1342,11585037213480861949983),(1346,788225053686874250),(1347,136905372827879),(1348,87971601760395),(1349,563003285842886721),(1351,1121531013564825817),(1352,824246703410585742),(1353,128656753656006),(1355,596757829582322774115442065575),(1356,896304297448423559),(1359,14020088512500852293692),(1360,1085497260689260609),(1361,96768767647783),(1365,117657945710681),(1367,106114684551229),(1369,113261912268854),(1371,8486466158039729242251),(1375,13892640843),(1377,940873120095320660024565923891),(1380,16108003425),(1383,87971600752663),(1385,104576695600647841765384221),(1393,1089989871509602502),(1395,222108463186019),(1397,127008761258150),(1400,16107618358),(1404,118761684885527),(1407,8560329705972183711912),(1408,1089971726278901906),(1409,1089998115698892935),(1410,133054732320865),(1412,9187505488733838868674),(1417,131953609941046),(1418,6715331001493094449206),(1421,133055471313042),(1422,129206509478086),(1423,1121529362552316105),(1424,74960116147105199498666038),(1425,563016480385097753),(1426,1044962122311327951),(1428,129206509420683),(1429,14020102025498287898653),(1433,921139219441970303187357958226),(1435,1094493471136735379),(1436,15089733908563597942790),(1437,9187564043225576104141),(1445,932356186829086859),(1446,1026919682631098536),(1447,1044962122311000233),(1448,113812742463647),(1449,1049465169229701254),(1450,1040428282691272873),(1453,968374537145409671),(1455,132506990420143),(1456,16107421726),(1459,170432020275222),(1460,139104395583661),(1461,238047421874214),(1465,7932816107058786025568),(1466,16107815008),(1467,873796744135131270),(1468,1121528813870129327),(1470,7158124910807975280774),(1472,16308322400),(1473,138548934877277),(1474,1053938531213467790),(1475,69823804979453883109982342),(1476,195),(1477,1630362445917470767),(1478,73148498413213370851410054),(1480,9150287705671201398812),(1481,1116976276981891161),(1484,8486322025807343861919),(1485,15704342607),(1488,7932924197847889428614),(1489,157235464626202),(1492,62266099893248066636038278),(1494,13825220698),(1497,113259899002904),(1499,128656685744225),(1500,1040455770549117063),(1501,8892141388779454971934),(1502,1121528814205984944),(1504,16712081577),(1505,113260301656094),(1506,136905372336297),(1507,132506721837225),(1508,6936682921528617173085),(1513,132503836164269),(1514,19193880607),(1515,136353804386393),(1517,5829855740962542395422),(1518,7896134288640320413774),(1522,1089954680358510679),(1523,96768768655499),(1525,8892199937224012447774),(1526,1121502421631352862),(1527,128104850071694),(1528,1053956125949542538),(1530,10470252679),(1532,128106460790951),(1533,113260167438364),(1534,1067481766359851174),(1536,4929100957977402469016370397888576),(1539,16175112368),(1542,1085496164869333158),(1543,824246703410618515),(1544,1094475325906346131),(1545,601696894284332867983982583872),(1546,579425459516324627911827079302),(1547,4746653364357731243776642494054534),(1548,16242204843),(1549,9150666051479267508390),(1555,579425458335593382413841268903),(1560,13355924648408021327914),(1562,9298023757610624966720),(1563,139104395591853),(1564,1058442681200779430),(1565,9150634513084380995743),(1566,139104396075184),(1567,13651113095330339184727),(1568,74962256293718160435437736),(1572,136904432951468),(1573,136904432869548),(1575,8486430115490425069607),(1576,289708195511483172388931690502),(1579,10469236763),(1582,75264524642109965081100456),(1583,1974501),(1584,1035891143395270746),(1585,113256879095883),(1586,1053942371987087403),(1592,9150620988537844391975),(1594,1396163716931960863),(1598,1360215745762869295),(1599,1441290434928705642),(1607,1914089222441812010),(1608,932341891634380939),(1609,8523413693231168536719),(1610,932345739992227975),(1612,1024065),(1613,136905372786797),(1614,3383424),(1620,8634004053787322966044),(1623,8892366571509669748870),(1629,14362869846),(1631,3539072),(1633,27649843265),(1634,13651108582384393183287),(1636,1135035756072149085),(1638,170434436194342),(1639,170435510722615),(1646,1026919682966642856),(1649,170435510427703),(1650,8633945489401927565418),(1653,8892353066758370107560),(1654,9335169500120178032760),(1655,94909975115782900746747951),(1657,1080992560945946667),(1658,157247075500156),(1666,9298275989428407902297),(1670,9298122867041077305433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac032842910f9 0x76c6038225045e 0xe72023c2a1008e 0x19616a83530176) (w 0x104a112c467178d 0x154091422b874e 0xa86218893a845f 0x7a194c6570ca9)) (q (w 0x2c416244298c72 0x1c61c98070858b 0x1ba220dc41b003d 0x49447a44638026) (w 0x7ce2a181f288cb 0xa1a00ec5490039 0x14fc160428787ca 0x11ce62f89fc8583))) (q (q (w 0xb82101c20314cd 0x2842170cab712ea 0x7c37f44918012 0x131629f87028937) (w 0xa120acc1590e71 0x16460b42858a8a 0x13ae29f861489cf 0x13b6140801f0511)) (q (w 0x13be08985750b62 0xde200ec5010039 0x2ec36843798a8e 0x13f60ed801a89ef) (w 0x2e11e82370015 0x14365c3897b1215 0x1aba136c26d0925 0x2d7c48b449381c2)))) (q (q (q (w 0x74c4e782948a2b 0x1f2c1288b808a63 0x9464ab87e50fd6 0x1252299ca49056d) (w 0x1d843b1875d06da 0x12562fc83d086db 0x1b543728b230dc5 0x1d1229fc6730da6)) (q (w 0x11c22a2c6870122 0x6145aa45478256 0x3a43d14185969e 0x66413d454b8d9e) (w 0x154604885de8a9f 0x17207cc03b01f1 0x1b522acc009001e 0x24429244338866))) (q (q (w 0x30c22aec7470d12 0x19643f545658322 0x7c1ae87608ad7 0x15ee1ee87b48adb) (w 0x41a2c3c4691041 0x1e8a07cc03301f2 0x30d43b0457b8af6 0xefe0ec83be8b17)) (q (w 0x17422c7c05712e1 0x3bc0974305860a 0x160400082c68b8b 0x179c1e9838d0ba2) (w 0x15e41f083e3120a 0x3a44ca83810aee 0x7bc32987728003 0x1a8c0ad876f0a32))))) (q (q (q (q (w 0x1bbc07885630a36 0xcf439d8b510052 0x22c08f80d700e6 0x18a163c0590242) (w 0x104a1f0ccbb008e 0x21644e343e387ce 0x15c433243e78596 0x175e64c86e48ae3)) (q (w 0x13622efca8f0a71 0x11b459b81f90a22 0x7e41a980650c96 0x17bc111446d966e) (w 0x284a111c0e10512 0x1d12144c04704f2 0xeac33945eb81d2 0xfc13045ef8dc6))) (q (q (w 0x17e641b8855064e 0x2eb2309cc19089d 0x185615b8bfb07be 0x33aa159c4c10565) (w 0x6d4484461986ee 0x269c4e841b58416 0x1bba311c05903a2 0x162a312c11d01de)) (q (w 0x11c187458b8a2e 0x18ae00f83588c4f 0x18be023862d8ed6 0x1bbc31780b50035) (w 0x2f4117462f808e 0x11c06b80e90d92 0x17dc55f83d2845f 0xd0c117801f062e)))) (q (q (q (w 0x1d8428d80470ede 0x11c377862f008e 0x1eea117c0470ebe 0x10943e687f9187e) (w 0x844c144258856 0x54602381508857 0x8ba317cc990fd5 0x1c004863982a2)) (q (w 0x29941b88b088c7b 0x3462f863d0d0a 0xb5c02a8326801b 0x1d8c006887685af) (w 0x2d2006c151008e 0x2aac46940b5800e 0x15242a18ce486e3 0x2b4c351463d803e))) (q (q (w 0x61c60d46458ede 0xd0c1a346498892 0x3c40778642868f 0x195605786f48ca7) (w 0x195e522842d0519 0xa2e16a828b141d 0x283c5c383f712e1 0x199e520860687ef)) (q (w 0x28ea33bc0911329 0x13c09f83530172 0x242a342c90b00aa 0x49c24b468d80b2) (w 0x240148b00892f 0x184e60c861305ba 0x1afe0b78b0305b9 0x2fd231bc3a90c6d)))))) (q (q (q (q (q (w 0x2fc0908123024e 0x1b3e09389fe8247 0x1b460d58a170cc5 0x116c33089c10cc5) (w 0x1b9e60380470cc7 0x1f9a374c519103d 0xd743eb46f58852 0x1c5427446fd8dc2)) (q (w 0x32fc2c981bd037e 0x1bf637a86fc837f 0x1d4c3fc8795037d 0x248c36c41bf808e) (w 0x6fc04a86950252 0x1cd42de80470ea6 0x20720dfc6fd0dea 0x1a745f283a70482))) (q (q (w 0x1f5c0df881f0fce 0x63c0c8840a837f 0xadc2ca84cf0a6a 0x1aec40483df0286) (w 0x182c06b8465140e 0x2ac057804f023a 0x1d4c3fc81290cf2 0xb6a0c7c7b1008e)) (q (w 0x27fc05c86bb01c2 0xf7412f88370c16 0x1f141cf8519103e 0x1ba2205c3170bee) (w 0x1742205c40b0d3a 0xadc1af834b0006 0xf7c29a83fd066a 0x204420581270d76)))) (q (q (q (w 0xc5c2fb87b10ff2 0x7b60f6834a8007 0xcd428982b706be 0x1aec07083df07fa) (w 0x11c3a987f9024e 0x144a1afc3170bee 0x3841fe859503da 0x7b618b85f70ff2)) (q (w 0x8e43948499135d 0x207411f81ed0d76 0x11c3a983b1075e 0x7b63eb835f0d2a) (w 0xa54431828b1011 0x207c1ef86bb04f2 0xd7c0f6869d056e 0xc23781910782))) (q (q (w 0x11c3a98cbf0b26 0x1f5c3e2818f0f62 0x15602a81228007 0x1cd437e81bf0005) (w 0x1f9c1be87e70dea 0x16c432c881e8007 0x1dbc00f8c9d0a32 0x18ac408418f8006)) (q (w 0xe0018735031e 0xa320c7c0f10b09 0xc9a0dfc45b0386 0x26ba0e1c1cf0876) (w 0x5340c041ed83b6 0xc0f6876e8303 0xa2e10488e683db 0xce440b86630979))))) (q (q (q (q (w 0x11c0f680030ff6 0x1a521afc3670ede 0x2fe4193437d9112 0xc4c1dc440b839e) (w 0x2fe45a9832104c2 0x72c0d686d884c3 0x12ec3cb87fb04c2 0x12f4205805700a2)) (q (w 0x1f141be8003008e 0x12f461d86e106aa 0xd7c5828339102e 0x1dbc0f680470ea6) (w 0xc18b856706ce 0x333c09040038852 0x9865f3883883db 0x11ca001c0030fcd))) (q (q (w 0xec1b043558946 0x834096810086bf 0x11c4c382270416 0x1bdc49440338066) (w 0x23ac29386a30066 0x43c2bb88b3120a 0x14643b9876101d2 0x1443ae851b0006)) (q (w 0x7c4c386ef0d92 0x5bc0e589ef0116 0x11c473892f06be 0x6bc0d88bc88067) (w 0x241400a864506f6 0x43c3b885770452 0x1dcc3b080e9098a 0x146c28c89390006)))) (q (q (q (w 0xf1a096c0470ece 0x19f20d7c76111b2 0x1b4364875f025a 0xcc05b80bb014e) (w 0x24bc0e589ef06be 0x239c045804702de 0x1d8418d80008067 0x146430989390ee6)) (q (w 0x10d43b287590a36 0x4ec3af808b08de 0x1d6c2da86c902de 0x11c47380330336) (w 0xeac194850a8003 0x1d7c2288c4b0ee2 0x113422786c90cfa 0x840588b5b150a))) (q (q (w 0x40038029017a 0x11c00f88e70116 0x189c580400182de 0x1cbc496402982de) (w 0x11c0fa824b030e 0x1d7c01480cd0002 0x27a2014c501008e 0x27bc3ae84810972)) (q (w 0x24042d18183030e 0x4f410480790496 0x1b24581856316ee 0x5bc3ad85010052) (w 0xa606680470002 0x1643648093035d 0xefc3b683310eba 0x24a40cc8a850396))))))) (q (q (q (q (q (q (w 0x1d9c00781f50466 0x1dc43af800102de 0x131a019c0470052 0x8a40ff406d8a42) (w 0x401487710066 0x24c0964029808e 0xcc43ae80590d92 0x2a140e583bf0eda)) (q (w 0x3c03c806f0332 0x8a411981ff1252 0x1d9c01483ab0ee2 0x11c3af800102de) (w 0x1d841a180f48053 0xcc43ae80590d92 0x1db4324892f082a 0x7d41df8cdd046a))) (q (q (w 0x79c237816f0ece 0x1c740c180030002 0x89c0ff4033808e 0x19f43af80010066) (w 0xce023871d0052 0x72c104823101e5 0x1d9c014867d0066 0x11c38e800102de)) (q (w 0x2ee40c38c008053 0xce0b780470396 0x43b382090e11 0x28ec29d40b1808e) (w 0x7fc3b6807500fa 0x4058815303aa 0x1d628d8183008e 0x66438484890b45)))) (q (q (q (w 0xa403a81cb0412 0x5bc3b380010a36 0x1922000c0470e3a 0x41e0816f0976) (w 0xc72014c0470e3a 0x43b5875d1342 0x11c38e8705057a 0x1b24379875e80eb)) (q (w 0x227c03a8059141e 0x19f465f850710c2 0x5bc00f8029046a 0x11c38e80010782) (w 0x40b781c517fa 0xfe2014c0470e3a 0xb7465f888110c2 0x114580808b064a))) (q (q (w 0x26b4003800f0082 0xf040b7801f0052 0xa6023871d0002 0x24bc00f804d0b11) (w 0x11c38e80290116 0x19f417b86c880eb 0x2ec05380b70ebe 0x75449480750296)) (q (w 0xaf43ad87711836 0x6140b781cb0e0a 0xa400083c105ce 0x162203ac0470e3a) (w 0x22c023801f016e 0x1bbc028853a80fb 0x1d4280889300fa 0xf0417384350426))))) (q (q (q (q (w 0x1c74014892f0002 0x10343af4075808e 0x1d7402c8a0f0d92 0x192411a867d0662) (w 0x239c10483bf0eda 0xa449781cb00ea 0x5bc3b3801f0782 0xa602380010e3a)) (q (w 0x1bbc0fc830f11cd 0x1b24014805700a2 0x1d6023871d00b2 0x1d8407c8a2f0d45) (w 0x1acc28b80870ee6 0x44105820d044e 0x156402e8be703aa 0x843ae87670d92))) (q (q (w 0x11c6094021808e 0xefc269803280fb 0x61c01088e70412 0x1d4000876b0ece) (w 0x1c740b7802900fa 0x3e41b64021808e 0x89c47386b3010e 0x440fb820b041a)) (q (w 0x1740f58be703aa 0x1d9c010892d004a 0x1f42ac86c90002 0x1d438e816f0052) (w 0x1d43ae89e9008e 0x60c0f24021808e 0x840e7892f0352 0x96023871d02de)))) (q (q (q (w 0x1c4f889b7018d 0x89c4ee8045001e 0x76449481f711ce 0x73c49781a9004a) (w 0x1c74014816f0042 0x5bc01089ad008e 0x602380010e3a 0x88a010c51b0005)) (q (w 0x15f2012c26507ca 0x13740bf402984de 0x1760c084bc8067 0x160a03ac2d50bf1) (w 0x95203ec54104de 0x1ef2043c5551546 0xa053c3d907b6 0xe4c34940b18a2e))) (q (q (w 0x1a642a4854d0d2e 0x15343a340bb8a86 0x2ec34440c78ea2 0x1f542a687ca8177) (w 0x3ce19c8486819b 0xe4c679854d123d 0x6c2cb801b085e 0x1f8c2a6863c81eb)) (q (w 0x1c62096c19101f3 0x203209dc9090a86 0x7a0a5c7e10a86 0x20b446740bb8176) (w 0x150c3ab417f90c6 0x60600f80470e8e 0x61662b840f0ae5 0x82400f804703f9)))))) (q (q (q (q (q (w 0x1b0c0a541998a2e 0x8fc09d898902c6 0x82424589130302 0x6640f3812d003e) (w 0xddc50b813a8333 0x244a0d4c913003e 0x244a0d7c01f14ea 0xa4400f41c5894e)) (q (w 0x4740458a0083cb 0x58c4cf825901ae 0x4b40c0825d03ca 0x52c10581a883cb) (w 0x8e448941a983ca 0x42435741e5803e 0x296c459871b0fd6 0x25410c859f0b32))) (q (q (w 0xcec0e2834d00c6 0x66402384d90546 0x7c0ee818101f2 0x4240bf80028213) (w 0xa54094850f0176 0x4ec0b181dd12aa 0x116c233864b0296 0x244c07c812d08a2)) (q (w 0x7940d4801f0302 0x3e44b684788333 0x18a42c98862838b 0x52c0ee8417038a) (w 0xf0411f817d0276 0x4b40dc80470982 0x7c489818101f2 0xe620e2c19903ca)))) (q (q (q (w 0x22c04a8063099a 0x28040c0801f008e 0x4a405d81090a22 0x4ec0ee8955052a) (w 0x10d40b181af0c96 0x7c0c08913025a 0x71400181e50352 0x6a630c84bc8213)) (q (w 0x11c084814b02fa 0x79400f89130372 0x154405d41098332 0x424219812d0482) (w 0x7c489818102c6 0x5f411c81a88213 0x60600f804708b6 0x244c0c081090295))) (q (q (w 0x92449141098372 0xe4c0238153029a 0x2ec04880f48297 0x108a07ac01f046e) (w 0x6140a580f5030e 0x145c362800303de 0xe4c48a8047123a 0x4b40dc80f5803e)) (q (w 0x77c4b741818212 0x15243cd4185803e 0xb9413f41878f06 0x106c362819988d6) (w 0x7c0848393030a 0x3845eb84048353 0x255435e823707be 0x1fa410785390966))))) (q (q (q (q (w 0x11c03183930fb2 0x1fdc21141af803e 0x25740ba82bd035e 0x145c001839319da) (w 0x7c02383f70d8a 0x6e40d485170782 0x61420d81810212 0x248c11b84228353)) (q (w 0x6be00f83930252 0x2ec5eb8095068d 0x7c0238063123a 0x9dc1398422838b) (w 0xfdc0e241df803e 0x1f2c00183c10332 0x15240d785170d8a 0x11c0c081850352))) (q (q (w 0x4241c9841b0372 0x262c4a34181803e 0x3e40dc8055170e 0x4241c9891d0836) (w 0x13041e0801f008e 0x6640e2843c8333 0x4240d7801f0726 0x6a628b81088333)) (q (w 0x6660d481990005 0x11c48e81ef1055 0x17dc1bd41a9803e 0x29f403185ab0686) (w 0x7bc0dc843d07ee 0xf5c00f8047123a 0x31420f2c01f0726 0x131c26584270612)))) (q (q (q (w 0x233c21f847908fa 0x26c30d86290c82 0x105c0d48b6b013e 0x7bc0f2894702c6) (w 0x7c0238393123a 0x4b426083c10836 0x66448a818101f2 0x2c400f81090726)) (q (w 0x18820c0c1850212 0x604096843d05de 0x7c084839301f2 0xb3409181c48333) (w 0x3d42278175035e 0x10f4177831d057a 0xf0400180f9008e 0x3d600f83930a2e))) (q (q (w 0x3d44a381e302fd 0x11c48e80f90372 0x4b40de85910bb6 0x6140c085170006) (w 0x12ec084801f0726 0x1aba07ac199091e 0x85a084c6b90a9a 0x3d4063858d114a)) (q (w 0x4b40de801f008e 0x18342a6890882eb 0x60607080cc82ff 0x49c08e808b02e9) (w 0x42406680e9078a 0x7c0f780d70302 0x158407a85170006 0x145c001812d03de)))))))) (q (q (q (q (q (q (q (w 0x2442018676825b 0x22cc0c0825a82eb 0x2540f78b670b32 0x7c09381090162) (w 0x11c09680c6830b 0x122a096c0f5003e 0x1b2a07ac12d01ea 0x4b614b829b077a)) (q (w 0x4ea0ccc51901e9 0x5fa09dc239131e 0x8fc09d41a98472 0x4ee00f839301ea) (w 0x6a600f823f0351 0x3d409d85190915 0x3d40cc891281eb 0x3d428a801a81eb))) (q (q (w 0xd3c0e2413b803e 0x46c08c89b100fe 0xbbc23d8189039a 0x24542ce841b139a) (w 0x5d415d85551526 0x117421e815b17f2 0x145c3628bfd0006 0xa540c38047123a)) (q (w 0x76c6038c3d01f2 0x83410484a3091e 0x129421182370176 0x3d400d801f0276) (w 0x309c5fe4187922e 0x7c07a801b008e 0x7c0ed8c3d030e 0x4ec25280f50036)))) (q (q (q (w 0x245c0ed896f122e 0x4ee00f80f50036 0x11c1c98175018d 0x90405d80b1003e) (w 0xe4c066801f0276 0x5fa0bac01f0276 0x8fc11c895503a6 0x61e00f80f50036)) (q (w 0x6c0e988f1137d 0x7c09d839301ea 0x7c1c98175078a 0x26dc4df41998276) (w 0x144429c83cd0be6 0x5d41e28155030e 0x3d400d823f0542 0x7c09d839302a6))) (q (q (w 0x16463183d2835f 0xb6c0e7833b07be 0x1554045815b0732 0x169c2fb88a516ce) (w 0x60412d80cd0b56 0x42407c818500c6 0x4a405d81d3030e 0xf1407a801b11ca)) (q (w 0xe4c06381ef02ea 0x6bc00f80470276 0x6640c485170006 0x7c09d83930352) (w 0x75c0bf40bb8a32 0x9dc07a801b03b6 0x31e00f80bb04e6 0x31c48b805d03bd))))) (q (q (q (q (w 0x2ec28c80f50036 0xe4c13b81a880bb 0x17600f80bb00ba 0x11c01140bb9226) (w 0x7c07a801b03b6 0x6c0ed80bb1466 0x174245801f01ea 0x17602e848a8047)) (q (w 0x8fc11c82a10975 0x6c00f805d03b6 0x7e01180bb01ea 0x196c56140238666) (w 0x7c64e8583099e 0x1b0c07f865680bb 0x31e00f81928177 0x95a066c1d51871))) (q (q (w 0x2f6c37140f584ca 0x3fe26c800281f3 0x104a084c4c10781 0x7c284413b803e) (w 0x5fe00f850a82eb 0xa0c0c34d0005 0x13041ad418586a2 0x64e1a98002830f)) (q (w 0x12c20ccc01f0a59 0x7c29441a9803e 0x6f62788002835f 0xada0e2c1f90005) (w 0x7c27441d7803e 0x7962608ae283bf 0x32720f3c01f0bb1 0x7c27941f5803e)))) (q (q (q (w 0x7e600f8cbe83ef 0x140a0fec01f09f5 0x7c18b41ff803e 0x88e00f8506842f) (w 0x149a118c01f0f0d 0x13045814249803e 0x9de00f866c84e7 0xa13fc4c1163d)) (q (w 0x7c2e7428f851e 0xade2608b8c8523 0x2382166c4c11601 0x7c23a42e78982) (w 0xbde00f850485df 0x69a184c01f09c5 0x7c40141a7803e 0xc5e00f8594861f))) (q (q (w 0xffa194c01f0b49 0x7c2db4331803e 0xd1e00f85be8667 0x172a1a6c4c10de1) (w 0x7c4b043518982 0xd6e00f85f486a7 0x2caa1afc01f0c01 0x130426f4361803e)) (q (w 0xc8e00f832286db 0xb0a04ec01f0139 0x7c38642c38982 0x62e260818a86f7) (w 0x4da10ec4c10439 0x130427241378982 0x18600f806086fb 0x133a0a1c01f0285)))))) (q (q (q (q (q (w 0xb8c00143ab803e 0x3ae26080ea85c7 0xe5a1dec01f0e1d 0x7c38843978982) (w 0x91600f82448783 0x8aa0f8c01f03e1 0x7c292422b803e 0xe0e00f8382878b)) (q (w 0xa1e3c4c11635 0x7c299425184a2 0x65600f8194879b 0xa136c01f04d9) (w 0x7c30a406580ca 0xfe600f851287ef 0xf8a1aec01f06b9 0x7c2ae43e3803e))) (q (q (w 0x100e236800287ff 0xa202c6850005 0x1304212440b8b16 0x45e2608116881b) (w 0x18da207c4c10d7d 0x30440014413803e 0x9600f80248837 0xa00fc01f06b1)) (q (w 0x18bc3b140038176 0xd664cd87d28177 0x11c211c3670ec5 0x3ec1248250884b) (w 0x7fc47589051166 0x48a128c7eb0f96 0x22940fe442780a6 0x10be5d086ea8853)))) (q (q (q (w 0xf9413782ef04b1 0x1974332425981c2 0x1340cd89d085df 0x3c447e404d800e) (w 0x10a621485548337 0xda219c1ef03bd 0x105c64740378082 0x10ee3d587ad0446)) (q (w 0x27340f88c6108f1 0xe9c3ec443d8446 0x123c21e443f8f96 0x32bc5f3443d8312) (w 0x1136003804703b6 0x624241843d0875 0xe5c101443d891e 0xa8411480a28407))) (q (q (w 0x22c1fd88fd08a6 0x1f4c28e80db0a5e 0x67c020819d0862 0xe5e1f081ad0906) (w 0xe8c04c82eb03cd 0xe5c47e88130dba 0x9dc06d839f0116 0x1fc41f082bf0fa6)) (q (w 0x67c020819d0e0e 0x120c10b8a5b035a 0x79e1bd86dc8133 0x79c20e8b670e9d) (w 0x2643e9837d0116 0x3c02081f90b42 0x20140cf819d000e 0x624247843b087a))))) (q (q (q (q (w 0x1eb204cc1ad0906 0x41a0f3c4831736 0x12cc22440818102 0x10dc3a2427797fa) (w 0x1d02175c1f103f2 0x62424782eb0852 0x9dc0b7815b03ce 0x120c0d6819d0212)) (q (w 0x1a8a04cc9bf0132 0x79e3b5875d050e 0xc44143c1f10d51 0x24d445382eb87ca) (w 0x12b4106803703ce 0x2c424682a10416 0x2640d6819f033a 0x79e24781890906))) (q (q (w 0xc4629e8ca9079d 0x196c1b082870d6d 0x3fc19d8311115a 0x26941758be70882) (w 0x123c0f3844d03b6 0xad444284a90312 0x83401b82091302 0x82c0cf80b1095a)) (q (w 0x6b40ce848d0542 0x1ed20f3c0990906 0x123c0f3881503e2 0x26424180b10312) (w 0x196c4ab819883cf 0x1f6c356826f03ea 0x82c106803703ce 0x674247848d0542)))) (q (q (q (w 0x6b4241819f095a 0x1d7201bc0990162 0x31fc0f887b50cb2 0x11340ccc1f90b76) (w 0x6fc624819883cf 0x6b42548037033a 0x62424180990162 0x62424781e7091e)) (q (w 0x2c4254819d033e 0x6662418099035a 0x6fc22686590ec1 0x16ec4e68479082a) (w 0x1f4c3ed81f90446 0x67425480370332 0x123c04c80b1033e 0xde0d684830312))) (q (q (w 0xdc0d6848302f5 0x1b7449f8b8a806f 0xff435e40998db6 0x21a43e5417b8fd2) (w 0x67643f801a8333 0x56c0b783590035 0x6fe0f783f8835b 0x87a0f3c0e10779)) (q (w 0xf7c3a241f1855e 0x1a843a3839f03ae 0xa61f58028843f 0x1d12143c25d09d9) (w 0x39c08842af86ba 0x17540f884aa81cf 0x146436282950366 0xd7c26d84510a72))))))) (q (q (q (q (q (q (w 0x6ce1cf827903ee 0x1b1a0f8cc990ead 0x23ac0d741f7855e 0x54c12341af8b66) (w 0x1f820a9c14d0426 0x12942ef424780ce 0x2ef40ea8c5c85d7 0x107c3344311829a)) (q (w 0x75422880630036 0x12d432889670406 0xc440fe84f90976 0x42417580710636) (w 0x14e428c84db09ea 0x9f425280b10426 0x1e2c4c5801a8407 0x12ec1f881d504a6))) (q (q (w 0x2c4361815509f2 0x10ca0aac203094a 0x52c0a942038116 0xd0c0ca414b82aa) (w 0x55600f801a82a7 0x65c648425383aa 0x94e1298c36832f 0x1dac0708263068d)) (q (w 0x1fdc0a587d30d6e 0x52e12985190162 0x42129c4930f95 0x235213ec237047a) (w 0x2e45b942eb847a 0x1d1c34e87448623 0x68c39d4359873e 0x1d5c0fa85b10726)))) (q (q (q (w 0xd663a38b1306b2 0x1cea1cbc3430a55 0x49c0d943a386ce 0x75c1eb821f0746) (w 0x1a743ab83590eaa 0x7dc1cf87450e8e 0x7de5f781588367 0x87e3d282510d5d)) (q (w 0x1a2434383df03cd 0x259c0fe41e78ce2 0x21e0f7808684a3 0x195a1accbdd0f49) (w 0x7640ea8a7b041e 0x55e0ab821683b3 0x83e49a89f30ee5 0xd1c1de85230329))) (q (q (w 0x7fa1f2c1ef0686 0x2a4a1f8c9e711d6 0x317c56443f9857a 0xff605a801c87f7) (w 0x4da20ec0c3022d 0xfec3ef40c38186 0x21e12e808687f7 0xc8220fc0470659)) (q (w 0x10a61fd83e710ba 0x10c64ca80e90be1 0x107c21bc08b0045 0x10ee158866e883f) (w 0x107c03b842b0195 0x11063858820887b 0xe4403b841f05a5 0x2ca42fe42d3887a))))) (q (q (q (q (w 0x22c16980b30046 0x2ce21e839500ee 0x259c19d893f1385 0x20dc2fe42d383fa) (w 0x1b6c16981810852 0xe541c880770546 0x107c36380b3087a 0xe541c882a30bf2)) (q (w 0xc9a059c437087a 0x3041f041818236 0x10ec1ab42d38166 0x1dc151805916fa) (w 0x107e05980c1017a 0x1a2c68684c90cf9 0xa1c31d44378752 0x17fc09d8957020e))) (q (q (w 0xe1c2f685e30b76 0xe41b780b1086e 0xaf40c38357142a 0x22c1938a41064a) (w 0xb4c05680470676 0x1dc060804f0036 0x41e20f80b304be 0x1fac23d861f0cb1)) (q (w 0x61c17480b108c2 0x11c3b1804f064a 0x6c03b80c10322 0x97c08387e3083e) (w 0x2f403b898d0166 0x30431c41078166 0x17a2143c0770166 0x34341708bd70822)))) (q (q (q (w 0xaf405882b1070e 0x178c193818706ae 0xac6027833b0b62 0x47c01c836f1389) (w 0x29041928357142a 0xac4276825d009e 0xb4c056808b008e 0x2cc0608287020e)) (q (w 0x30d4209410780ee 0xba40c387610162 0x19f419280470676 0x1dc143804f020e) (w 0x2cc06080ad008e 0x22c0ab410785a6 0xaf4169811f8676 0x2f408388c9064e))) (q (q (w 0x41e05980770636 0x41c03b842b0191 0xa1e51488bc8193 0xd5a158c8ef0a32) (w 0x10a418842d3856a 0xa8e05983950546 0x6061ca81810165 0x1dc19d828711dd)) (q (w 0xd12143c0b3017e 0x2c415182870302 0xe441ca81e505d2 0xe5443d80b30192) (w 0xac418841818192 0x32405f818105fe 0xba405980770676 0x1dc0c380208193)))))) (q (q (q (q (q (w 0x60605980c9015e 0x22c19d83f902ad 0x2bc169810700c6 0x60403b80b30192) (w 0x2ce092818e80ef 0xe5403182bd023d 0x6440a140c9820e 0x1dc0648320820f)) (q (w 0x326027849680ef 0x9f40d8885f0201 0xfec0958295019e 0x8432580fe819f) (w 0x47e13a827c81ff 0x11c00380c5019e 0x47c08040cf87f6 0xe41f382bb010a))) (q (q (w 0x4c067804305fa 0x1c06580c50256 0x4e4df83fb008e 0x4ac009849904f9) (w 0xfec0238007018a 0xfec2a3887c8027 0x2161fd82ba8073 0x52062c3fb0771)) (q (w 0xfec008401587f6 0x32e1fd8b088023 0x27da067c3fb10f9 0xfec5a6410187f6) (w 0x6061fd873e823f 0x19820acc3fb02b1 0xfec0e3418787f6 0x6c61fd82a4831f)))) (q (q (q (w 0x11520e3c3fb19b9 0xfec52241e587f6 0x2e1fd800a84eb 0x195a13ec3fb077d) (w 0xfec001428787f6 0x7de1fd81f68007 0x1f2a0ecc3fb03b1 0x76c0aa42a384b2)) (q (w 0x99c13542a58fc6 0x37c06e85ad0aa6 0x5740b081bf03de 0xa8c3f580b101bb) (w 0x1d1c3ee87810df6 0x86206fc01b008e 0x37c4cd415d812a 0x85c2fb801b0fc6))) (q (q (w 0x15a42c981f50cb6 0x25bc48440df83f2 0x1abc09384990d02 0x123406740df81be) (w 0x49c24c82678d02 0x6d60da84ba84d7 0x15a415142b1852a 0x7d40fc85f70cb6)) (q (w 0x1fdc151c7eb042e 0x26d44f242bb8fc6 0x67c2318be7007a 0x1fc0c98062807b) (w 0x46c08c855502ba 0x72c0e6815b1362 0x8340fe88a5007a 0x1a2415d80cf0412))))) (q (q (q (q (w 0x1e0c24682b10252 0x9ac35780470e8e 0x2e1201ec2a501be 0x1d1c0fe88a503da) (w 0x232c3f2407f808e 0x2dd203fc03d00fe 0x1fc44c80cf807a 0x49c15186ae80ff)) (q (w 0x2e1203fc7e300fe 0x7f44da88a519c6 0x1d1c05881ef03be 0x33c03f8059008e) (w 0x1abc06c83fe80ff 0x90411f890908e2 0x1fc36a80470472 0x1a240488022819f))) (q (q (w 0x1b543a3823701bf 0x6c208cc04700fe 0x46e0e981cb0356 0x87a0d8c1c90a61) (w 0x72647284ff08e2 0x318c0c98b4b0291 0x1114518839d05d2 0x9ec0b881c9082a)) (q (w 0x864031808b0362 0x1e0c08d815b18ea 0x22943f581d30daa 0x23940ff89d703fa) (w 0x1fc06781191212 0x1f8c3f280470e8e 0x46c55780328237 0x24240e988e50fd6)))) (q (q (q (w 0x1fa43f187e50232 0x8f406f4033819e 0x1d1c03f86d50066 0x12340da4033808e) (w 0xce01981db052a 0x1aba067c09f0045 0x244344888d0d56 0xa0410b85670046)) (q (w 0xcc36a80470e8e 0x8dc175403380fe 0x1b5206fc54700ff 0x64412241199396) (w 0x46e14e82990036 0x5260ed80590385 0x4b20b8c47104cd 0x312096c2130292))) (q (q (w 0x1d442a84bb0626 0x289403b89f480eb 0x1b2c047877c80ef 0x1de4346829b0532) (w 0x85a096c12d0363 0x4b43ba81b586ea 0x4b614c82970236 0x1dd414c82970369)) (q (w 0x2cec0658076836b 0x274c13186a48387 0x240409080d7024a 0x254365867f00b2) (w 0x296c2d4808b013e 0x132c320863f0ad2 0x72614d829d03de 0xe9c1cf80030f31))))))))) (q (q (q (q (q (q (q (q (w 0x1a943c0877d06a6 0x19fc5c2812502d2 0x22c04a89010242 0x1d640e4846f0536) (w 0x6d408d8059025a 0x35c1e9877c82d3 0x24020e4c29b0532 0x6d408d889901a2)) (q (w 0x57c4f289ac81a3 0x24140e4890101a2 0x16a42f685e50b42 0x11bc109805902d2) (w 0x3461bf81b50236 0x20cc32f824f09d9 0x16ec43085a10eb2 0x1b2c04f85a90bda))) (q (q (w 0x46c0d8812d01a2 0x8dc01c40d1836a 0x270a01cc1db047a 0x1e3208dc29b053a) (w 0x1e02096c0d10042 0x1e743be83cf07ba 0x46c31f85f70a32 0x3443c6829b0532)) (q (w 0x94408d40d1825a 0x9ea096c0210237 0x11da0afc4bb006e 0x19444e68439133a) (w 0xa6414b81fd0446 0x1e340688789053a 0x2c43ce40d1825a 0x1e3411189cd1462)))) (q (q (q (w 0xa7414c811b025a 0x100a068c0d10f22 0x5443ac411b8042 0x346068873d008e) (w 0x2fe05f80b91179 0x4061fa836b0201 0x153a08fc1ab023d 0x1a74421412d829a)) (q (w 0x29ba0d8c67502d3 0x6d606883db07b2 0x3bc00780091751 0x2c466441c9816e) (w 0x39c04b80a6839b 0x34410b81d70ace 0xc742ab82c8812f 0x85c01185db0136))) (q (q (w 0xb5404140e781a2 0x1dc1dd834c8107 0x8264d5822283db 0x4ea106c34305dd) (w 0x82c040421990d6 0x5760b1815c8103 0x4ec0f982050369 0x15d432785ff02ea)) (q (w 0x436087810d0af2 0xfb2002c0d10009 0x3442e1420581a2 0x87e06885c68417) (w 0x1602122c0d10b91 0x344148424f81a2 0x98e0688b3884a3 0x69a135c0d10d4d))))) (q (q (q (q (w 0x3442ad41a781a2 0xa4606882d08503 0x29a14bc0d107c5 0x34406e40a781a2) (w 0x4e007801281a3 0x28ea06ec0470279 0x5e209ec077078e 0xd84357414d829a)) (q (w 0xca20bcc4610fd6 0x3194350875704de 0xde447b893c8533 0xa760ec8a328537) (w 0x88a151c4430221 0x60c0ac42a5918e 0x9c0fd42b1839e 0x2ac03981fa804f))) (q (q (w 0x230c31242bb910e 0x67c0a689ac8593 0xb460f78750829b 0x6240e5815b0429) (w 0x7bc2cf85ab04b6 0x32643da418d831a 0xb4e1ae87ca842b 0x32418889bb117d)) (q (w 0x115c5b340c993fe 0x333414d42eb87aa 0x7c3f1429b82c6 0x26fc24c80f685df) (w 0x26ec32a803b0012 0x2e0058897015e 0xee1cd83c70739 0x71a07bc9ad0035)))) (q (q (q (w 0x71e0e781d10306 0x2120e7c39f00ed 0xd1a17ec8ff13f2 0x6f407f42ff82ee) (w 0x6f6184801a81ff 0xc461cd838f0739 0x1a0414a8bd30fe5 0x1fca189c129047a)) (q (w 0x8f418981dd046e 0x2be41d541dd90b6 0x4c00c4313878a 0x4e1cc8a630152) (w 0x6c4d1829b0375 0x68449188e5101e 0x132c3f9881509c2 0x8f411b89a9032a))) (q (q (w 0x1adc09580130676 0x1fc438381ef0d56 0x77436e80470e9e 0x204c0fc85a110c2) (w 0x19440ff89990482 0x2a5c186401383fa 0x3640c640a983b6 0x1d3c0ed80390d6e)) (q (w 0x3660ee86dd008e 0x26c00285d305f1 0x25c07180e501ce 0x14343d680c7061e) (w 0x1d3c3f8870701b2 0xdfc0ee86dd008e 0x314181839f0212 0x1621a878f0026)))))) (q (q (q (q (q (w 0x42440781ed00d5 0x3640de4005800a 0x11c3a78005100a 0x33240eb400590b6) (w 0xde01b84ba8027 0x4e00280b10025 0xc4a002c0050161 0x143e98cc901d2)) (q (w 0x77436e8013073e 0x1f0404f837a800b 0x1b74023874f000a 0xd7a002c7d303ba) (w 0x1f4c34e8ce512be 0xce440781db101e 0x12dc150827a8027 0x2f143738a330472))) (q (q (w 0x216c409804703b6 0x1434880130762 0x17fc0e6813a8027 0x1b7404881130aea) (w 0xe7c2868109080a 0x1a44023874f00ee 0x3392035c013000a 0x25e280851f0672)) (q (w 0xcec1d5802f1451 0xe7c1d78ccd0732 0x25c40a8cc90d3a 0x1fc43e981f90b42) (w 0x58c18d80050d22 0x4c00d806b100a 0x31f2017c0470e9e 0x203c1c9882708b6)))) (q (q (q (w 0xe2c15e83210672 0x85c0fc8a5b0b26 0x4c00d86910e9e 0x1401780470f82) (w 0x1a7440a4013976e 0x204c1d881270512 0xbe00286910026 0xbc407481ef0219)) (q (w 0x1fc401786dd0122 0x204c1d880470e9e 0x1adc00286910026 0x10cc0da402f8fa6) (w 0x19340f9813b1296 0x1fc43e981f50bfe 0x204c1d880470e9e 0x80400286910026))) (q (q (w 0x1545db402f805e 0x49c08e80f10032 0x2443e086dd0d9e 0x1adc017808b012a) (w 0x1434880470e9e 0x1f4c1ef81d68033 0x6400988130762 0x6a002c0050d22)) (q (w 0xf041f7401383aa 0x16c410585fb0cb2 0x26541c08575060e 0x1f743b180930862) (w 0x178c66140198daa 0x1ae04984ee805f 0x24e1a183dd0701 0x296c1cb85c1014d))))) (q (q (q (q (w 0x2aca04ac21703ae 0xcbc2bd4097808e 0x11c0e9812c814f 0x366112801a818b) (w 0xc5a072c0e90f95 0x1064307821f0502 0x39e0ff8999198a 0x1a72086c5a31881)) (q (w 0x175c3644113874e 0x4cc09881c08343 0x6ee0238af08267 0x5e20dec3430581) (w 0x100435e417992ae 0x73617b87fc8383 0x71e0b7828b038d 0x74e085854b018d))) (q (q (w 0xc820e7c1cf07c1 0x15e417485e70b9a 0x23e1a18bd5011e 0x2d438288f3027d) (w 0x93c0a0845883ab 0x4ec1ec83db036a 0x11043f5817502fe 0x266a0a0c8011042)) (q (w 0x1d820bfc44f02b6 0x7520dac35d06ce 0xf82032c2d500ca 0x7561cf83a700ee) (w 0x662041c08300ed 0x694135419986ba 0x77664c8820834b 0x69a086c10d0035)))) (q (q (q (w 0x872100c3ad09ba 0xeb414b420b872a 0x6a112c32b048a 0x1ec1be4117822e) (w 0x2e8a122ca1900c2 0x159c0e9832f01ca 0xd545f841d3842e 0x72127c007059e)) (q (w 0xeb40d3426b92e2 0x7d432d83dd0d3a 0x85c2b382a28513 0xd0c19b42979932) (w 0xa861fe801a8537 0x6be24781af09d9 0xa8e00e82cf08e5 0x127444782e508e5))) (q (q (w 0x2d605a801a8583 0x6a167c39f0d39 0x8b419242e5992a 0xe7c18942118422) (w 0x7ca116c3dd0d3a 0x24142ff83d1011a 0x4441ee85770aea 0x15c135408d8116)) (q (w 0xa744b94111803a 0x9ae36183191466 0x2242001cbc10005 0x9d214ec5190212) (w 0xedc15942f18d86 0x2ef4252874a8567 0xc040ec82430476 0x2ef217bc45b0366))))))) (q (q (q (q (q (q (w 0x76413284db035e 0x6be0d9875714f6 0x1aa210ac32f0429 0x1d1a17cc7ad04b2) (w 0xaba180c047012e 0x4145c54303808e 0xe40f643078fd6 0xd742658545082a)) (q (w 0x28ec19d804703de 0x15cc0fe89670116 0x27c1f082170ace 0x4dc007805b03a6) (w 0xf84485810b027a 0x8c0e9808b013e 0x33c181400f8606 0x112c00d405b87c2))) (q (q (w 0xd7437c858f12f6 0x21540c982e9007e 0x844858a3b000a 0x7fc01189d70116) (w 0xb4c0e9805b001e 0x1f6c26e87d8801f 0xae44a5403f898e 0x1f6434387db09ba)) (q (w 0xda403a83c280b7 0x1dc4a98a3b11fe 0x4de01c8c5680eb 0x23ac48288b305f1) (w 0x1d1404987568327 0xc540e140938e8e 0x1600287e28387 0x132c26383630691)))) (q (q (q (w 0x74c184841883a7 0x4cc13186110bc2 0x11c09b85448267 0x6640748023026f) (w 0x31f400d41d3818e 0x3c02381f90b26 0x61c02d41d383a6 0x76c62b803909aa)) (q (w 0x3a40078137018a 0x74c01081d30332 0x6640ed818c80b7 0x16e0e9802100b6) (w 0x4de02d80470bd5 0x236023808d0ead 0xc40d384c304b5 0xd042e888b311d6))) (q (q (w 0xe0433583350aee 0x1d5c04683dd021e 0x1d1404b831b09aa 0x74c0cc846f095e) (w 0x11c09b805b0e92 0x11c2ea80a28063 0xf8428c80930216 0x16c0e980c50062)) (q (w 0x74c0108047001e 0x7bc04d81328063 0x7f44b380e301d2 0x86a02dc1f90b26) (w 0x16a046c01b12f2 0x7f4452808d013e 0x7bc00d846f01d2 0x3c0e98031018e))))) (q (q (q (q (w 0xabc0e98021008e 0x3e06380e5008e 0xc63d181930f69 0x19ca02dc0d11335) (w 0xa44a5869b01be 0x23637286e3132e 0x1b6c04c841700d9 0x75c11581ce80db)) (q (w 0xa52049c2170c0a 0xd1c00d825d1396 0x9c5c24097837e 0x9e44c805900e6) (w 0x6fc06b82a90239 0x6c26a884a80e7 0x1a041034099801e 0x23419c86df03b6))) (q (q (w 0x7d4326801b0132 0x58c2aa408d801e 0x26e00786db0133 0x77c1d080a101cd) (w 0x26c21a807707c2 0x146437281f3073e 0x85c30281ef011a 0x1b0436b81f90b42)) (q (w 0x11bc00786d30daa 0x123c29c408d8042 0x9e408c82948137 0x27e007851d0036) (w 0x2860c881430db5 0x65423d84db0135 0x275c1eb83c90796 0xe4c371409b83fe)))) (q (q (q (w 0x28404d80931096 0x7bc29b825d0322 0x26e00781f90ad2 0x24c36f817d0dc5) (w 0x1b94204833900da 0x27c0dc85370136 0x4240f7809702ee 0x259c0fc8569008e)) (q (w 0x1b540ff89d703fa 0x25e002800f0da6 0x212c34d81db02e1 0x6c05886e504b2) (w 0x7e42b482170bee 0x1b4c36a81f50cb6 0x1b8a04dc005001e 0x19c36d80930006))) (q (q (w 0x10240f9884b073e 0x25c04d80b10dca 0x1b54369808d000a 0x164c10b8605001e) (w 0x80c090408d83f2 0x1374144409780b2 0x11c4bc85548137 0x3cc257809a813f)) (q (w 0x2034023809f18e2 0x16842aa81630fda 0x8e43f7409f83f2 0x28e11f86b50932) (w 0x27c4bc80f30492 0x11c2aa8163101a 0x15a42d082170bee 0x6c0fa865b03f2)))))) (q (q (q (q (q (w 0x11fc543409f88de 0x2ac23286f8818b 0x252c063c8870d0e 0x1f6c04984dd1706) (w 0x3460fa864d0fb2 0x20041f084410129 0x27fc05f803a81bf 0xf7444380df05aa)) (q (w 0x37e21a831b1706 0x1dc1f083a101cd 0x75c049839f0ffa 0x34621a80d101be) (w 0x6c206fc0c50519 0x9040b4839f00ee 0x58406880df10d2 0x27c2aa815b0262))) (q (q (w 0x25c00d81f90b42 0x27e046851908de 0xf94662828115cd 0x58435780c907c2) (w 0x1fac2aa824902c6 0x146404f86fb0f96 0x168410b85f708de 0x7d432d81f90ad2)) (q (w 0x25c00d81fd12ce 0x1cc002409f811a 0x168404b801b013e 0x5ca04bc08d03f2) (w 0x27e43481690672 0x8ac0ae80c71705 0x82063c7d10fb2 0x290401340c9812e)))) (q (q (q (w 0x25c05840d19132 0x188c020802681bf 0x199c32a40279132 0x7cc1cf868f05c6) (w 0x154033880d0fa2 0x7e42c982170c0a 0x11c013801b000a 0x202c1d381f28083)) (q (w 0xf840638107101a 0x168410b86050082 0x9c00d800503f2 0x91c0024041808e) (w 0x28c42440c78036 0x28e40687d104b2 0x10405181630e6d 0x11c013801b018e))) (q (q (w 0x15a42c982170bee 0x140fa865b03f2 0x1542028b868083 0x9c437c4055808e) (w 0x221c24c895d0f9e 0x28e3ec80931706 0x33bc44384650c85 0x31e1f08bd7074e)) (q (w 0x31a071c1f30281 0x28c0718bd70156 0x15404f84af06ee 0x85c30280d10036) (w 0x7d432681f90ad2 0x25c0648041086a 0x67204fc0df011a 0x7e42c9809f0066))))) (q (q (q (q (w 0x6c204fc0c9000a 0xa1a051c8690482 0x8e411f845b06e6 0x34402a80a30157) (w 0x10542ee81a88147 0x6c3f283070412 0x1fac019803d020a 0x37c020809f0146)) (q (w 0x23404b80c9000a 0x7fc4eb81f50c6a 0x2360078b608083 0x19ea02ac68d00a9) (w 0x25447483a90482 0xc6c0d9807707c2 0x10d402387470e92 0x8e411f874a812f))) (q (q (w 0x26c35087550932 0x17dc2b487570492 0x85c0fc865b0a32 0x12bc3a2874903ea) (w 0x1d1c010804708de 0x55204fc0470376 0x1b1c04f8005004e 0x9e0208047001e)) (q (w 0x11c01380970e89 0xc47440978082 0xf743a381d7073e 0x25c05880550eae) (w 0x1d1c3a281bb004e 0x3c02380410d8e 0x181a013c9bf0007 0x126403f40418132)))) (q (q (q (w 0xa44a5869b0ce6 0x7d432686e3132e 0xcbc62740298dca 0x62c09140558aaa) (w 0x47403d8a1880ff 0x168403f80410172 0x22fa020c01b03f2 0x136023804d084e)) (q (w 0xa5204bc00f1785 0x15a42d081db010e 0x80c544408783f2 0x10604b80870082) (w 0x5944ff804d0035 0x15a412485550d5e 0x7e432d85f70b42 0x1f2c3f581f5042e))) (q (q (w 0x3c02380410daa 0x15400d40418a32 0x11c0fc80870b42 0xf945678156809b) (w 0x1e943f58343057e 0x13436a87cb0fc2 0x9c28c804107c2 0xd6a020c003001e)) (q (w 0xbac1f0404d815e 0x13744d481530676 0x259c0fc85a103de 0x8043ed405583fa) (w 0x22f2043c7cd0fb2 0x27e32185af0136 0x474051c0d705b5 0xe7c043809f0172)))))))) (q (q (q (q (q (q (q (w 0x85c2fb80a703ae 0x2a22043c1f50cb6 0x181403f8087009a 0x11bc2578029042e) (w 0xfa026c00f0a32 0x113a01fc1ef198a 0x105464982dd1532 0x56c02683e1007e)) (q (w 0x16844b380290aaa 0x146400781f903fa 0xfe02080270006 0x1f2c3f580550fd1) (w 0x9c28c80ab007e 0x76c133403f8082 0x52c050801b0083 0x1400786d50052))) (q (q (w 0x11c0ed8b98809b 0x154130829480ab 0x155400d815b03b6 0x1684002804d00e6) (w 0x1b445f6404d83f2 0x11c0ed8295097a 0x6c0368536810f 0x3c37281ef010e)) (q (w 0x47c14a406d8726 0x1560ed80550d02 0x1b402a80730035 0x259c4eb804d047e) (w 0x7f40ff85a10ad2 0x672026c00503f2 0x7e40a585930082 0x1400786d50052)))) (q (q (q (w 0xa540d581ca8053 0x6c0ad81db0082 0x7e42d080730aaa 0x1340558029000a) (w 0x16a014c027007e 0x8201fc1f90b26 0xf436a40418052 0x4402f403d801e)) (q (w 0x225c11b800b0072 0x2e24c835b047a 0xd6c32a8609112d 0x2e0c0eb839f05c6) (w 0x25c10b86050016 0x1c6434e87ce8017 0x126411e8237022a 0xf410b860506b6))) (q (q (w 0x10fc12c86bc8073 0x15a432d8441074e 0x7e40fa81d70bee 0xe45c183e1042e) (w 0xf405880050016 0x126411c87428017 0xcbc0184039847e 0x2c01c803183fe)) (q (w 0x104013803d0162 0xc02005c0290006 0x212a001c00b0006 0xce410c400b801e) (w 0xf841d481e6804f 0x341433283848053 0xe7c03b868e8073 0x343410686868083))))) (q (q (q (q (w 0x1365c188ed0752 0x1f5413780e10ae1 0xce416886b91036 0x49c02385191706) (w 0x1faa02ac003011a 0x7bc129851900fa 0x49c02a87e50d5e 0xd8202ac003011a)) (q (w 0x26dc00d405b87d6 0xa0c0df82e900bf 0x17dc5c98b9101c2 0x105c424406d842e) (w 0x1dc15684db098e 0xa40fe896704fe 0x9c1cf806d03de 0x15400282170c0a))) (q (q (w 0xc04681270252 0xcc01f801a804f 0x9c3ee86fb0d5e 0x154002808d024e) (w 0x84013c9bf0006 0x9e01380b08053 0x1ae440d82590fa9 0x196c00581270672)) (q (w 0x7e40fa85f70ad2 0x140018027042e 0xbbc00d400b8052 0x2e014800b0066) (w 0x9e37180f907a9 0x3c1498239040d 0x2c28c86e5004e 0xbfa013c00f0006)))) (q (q (q (w 0x9c095869b04de 0x3c00185190dca 0xfac01c40278042 0x15a40f78d051722) (w 0x255c09d402983f2 0xa4019c2170c0a 0x9c09381290042 0xb6a014c5190006)) (q (w 0xe63ed831f017e 0xfe33882490d0d 0xcec07685d11451 0xcd405c839905b6) (w 0x15635886ad0c66 0x16c19a81a504a9 0xfc1d7805504de 0xbd45c1825f0072))) (q (q (w 0x17dc18d846f095e 0x196c0fc8569042e 0xf8201cc39f03ea 0xcc0f78039009a) (w 0x9c09381290016 0xe6a01cc5190006 0xf342d0839f0552 0xb7c001812703f2)) (q (w 0xa4159802700fe 0xfe01c85190016 0xfc1e6832f06b1 0x9c09381290072) (w 0x9e01085190006 0x2de411f80c515fd 0x11c013802908b6 0x338c18640278016)))))) (q (q (q (q (q (w 0x1684050801b03b6 0x2c4007814b03f2 0xa60058027000a 0x4ac34d82590da5) (w 0x85c2fb80050006 0x7d432d81f90ad2 0xe600786e5004e 0x8fc00d84fd02bd)) (q (w 0x164c023853f00ce 0x2c002803903f2 0x3c01386db0052 0xe602381488053) (w 0x6c0df806709a1 0x140fc85930072 0x2c0018029024e 0x6a01fc0b1004e))) (q (q (w 0x9643e8404d8072 0x6c03386b5101a 0x164c2b4865b0072 0x85c0fc81f50bee) (w 0xa4093800b000a 0xfe013803f0006 0x2c0a580470151 0x3f435a4055804e)) (q (w 0x6c0df85ad00ce 0x164c093800500aa 0x85c302833303f2 0x4a4005839303de) (w 0xfc01380030052 0xa409380310162 0xa60138003007e 0xe4c07c81e306bd)))) (q (q (q (w 0xc0a5872b0256 0x24a01fc00b001e 0x2f0c007872b028a 0x1a6c005814b0052) (w 0x2f5a01fc00f007e 0x25435640418082 0x6fc2d683e101fa 0x257401c801b170e)) (q (w 0xc6c02081cd03ae 0x42421a8005008e 0x7bc0fa864d004e 0xc09481270726) (w 0x2c014803f0162 0xf7c5c983f6800b 0x18140028bfb0666 0x49c0948393042e))) (q (q (w 0x16005803f0006 0x1437184090125 0x28ca01cc00f0052 0xa401c823917d6) (w 0x3c5e1800b001e 0x10d402080328073 0x49c0948029000a 0xa1a019c0030072)) (q (w 0xcc11c803f8d86 0xc4014800b06ee 0xe40938027000a 0x146401e40058006) (w 0x841298346804f 0x9c3f5826f007a 0x3c36a81270d5e 0x16001800b000a))))) (q (q (q (q (w 0x6a005c1670035 0x15c00d402782da 0xc6029801a8053 0x6a019c1b903c1) (w 0x5bc00d403983a2 0x146028801a807b 0x6a029c0590035 0x158c00d40558cde)) (q (w 0x1664e8801a80af 0x185a02dc1b9056d 0x2d4400d40678372 0x1ce0dc82e680db) (w 0x6a03ec59b0035 0x2da400d407f9186 0x2365dd801a810f 0x6a04bca850035))) (q (q (w 0x240400d409f85da 0x29e497801a8143 0x6a054c4e70035 0x108400d40ab9122) (w 0x2e60dc82c2815f 0x6a05fc1b90921 0x294400d40c781a6 0x3460f5801a8193)) (q (w 0x6a069c1b902f9 0x60400d40df981a 0x3960dc84f681c7 0x6a073c1590035) (w 0x9ec00d40f391ce 0x3f60a3801a81f3 0x6a082c1e50035 0xb1c00d4107867a)))) (q (q (q (w 0x43e13e801a8217 0x6a08ac6230035 0x33400d4119881e 0x2ce059801a819b) (w 0x6a08fc1f70035 0xb6400d412383b2 0x4c60cb801a8257 0x6a099c2770035)) (q (w 0x66c00d413783f6 0x5065c2801a8277 0x722096c12d0035 0xb2400d41438372) (w 0x51e158801a828b 0x6a0a4c14d0035 0xaec00d414b8516 0x54e14e801a829b))) (q (q (w 0x6a0aac1c70035 0x44400d406580ca 0x55e20e801a8223 0x6a0acc2f70035) (w 0x174010401b835e 0x1d5c13783df01c2 0x1d1c3a787450a32 0x1b1c00181270d42)) (q (w 0x1760028047001e 0xec43a883930ea9 0xf7c02381d70672 0x49c35087470e8a) (w 0x1b1c00181290cf6 0x4a60238005001e 0xfc414c804d0ea1 0xfac137805d08de))))))) (q (w 0x3843a381290eae 0xc09386a10e8a 0x11c002800f0d8e 0x11c00287471566) (w 0x16234863b0007 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,193),(2,1966201),(5,100616656707630),(6,136903090692231),(8,98967590600843),(9,132503030833198),(10,98967590600851),(12,475416731197645540966382845977),(13,623997044324473744317131178030),(14,1035928528602734689),(15,876591),(16,1925234),(17,253974),(18,562999986166964253),(19,100616522227758),(20,113809051148334),(22,109412029908202684592807978),(23,23019331649),(24,87420772081710),(25,864788446778294319),(26,76473745654660274002067534),(27,16174678187),(28,93469629595694),(29,968382781603332211),(30,127005875298350),(31,1121528813870022824),(32,1117006517242740825),(36,9334975834338937225364),(40,113809051181102),(41,113810124955694),(42,7896138818633998622766),(43,1058437182568620078),(44,8486322022506594091054),(45,69519986811792372689428527),(47,113813010767918),(48,9150620989089882620001),(49,14362787926),(50,70730683811605592153145390),(51,8486326530504804843567),(53,391848905735921689),(54,113812742332462),(56,1139547611097399374),(57,69519986811792373293408303),(58,74962293187200262151209110),(59,127008090284239),(62,113812541005870),(63,720663361822449710),(64,8117382630286755520652),(65,9150666051479267893455),(66,116561924391106),(67,139104395567150),(68,12322906983029065572431),(70,8892141388778313203742),(71,7637470010506587332639),(73,1040445321497026652),(74,284757040333823350210204196942),(75,779214004530790446),(76,1396179113316114479),(77,309521584070644009649606238299),(78,28723126332),(79,932325396811464734),(80,932332544376094766),(81,104580053358464408241274971),(83,1040432130646196270),(84,579425459516324605921326055470),(85,1044962122311065646),(87,71335294362919492103053358),(88,2072690),(89,716158662683484206),(90,1053956124540198958),(92,69521019978081487150800943),(93,16913006688),(95,8486326520609804279855),(97,968387731620159603),(98,1121528814138876131),(99,1085468126920122414),(100,129206508937262),(101,1121515618656944322),(102,1085496714423746606),(103,5838921759),(104,1085468126852767790),(105,9187564043226314096687),(108,136905372278830),(109,103367400792108542871592982),(110,74960558977053760920043654),(111,1085496164869259310),(113,72846451475293346297135150),(114,8486470661088258187311),(115,810742502202130478),(117,824250001945321587),(121,1040432131183132718),(122,4612203985716956897311),(123,1053933581800390702),(124,8486322025807008301102),(126,9187528001232135512110),(127,9187514493733734596722),(128,1135028616562311318),(129,119311374590104),(130,8633900484195738026030),(131,8670902060382340440110),(132,15705333875),(133,71032029719185079824547886),(134,9150666051479267631150),(135,1085466478256726062),(136,69521167660138608953401390),(137,563016480385097815),(138,8486434619096227373102),(139,824241204241522734),(140,571996610354788219238677897262),(141,968387731620257906),(143,1049437680767713326),(145,9187564043225642967086),(149,1040455772629164078),(150,8671005642625155178542),(152,932341891499909166),(153,72846525442441667669180462),(154,13892935819),(155,7637668199130117226542),(156,873790146729820294),(157,716158662482157614),(158,8523364149783218503795),(159,124804368777350),(160,1053933582672838702),(161,7600882804521855770671),(162,3894618832774286339539710081761326),(163,810742502067912750),(164,579425458335570846271480578094),(165,1040432131384459310),(166,7637672709877845401646),(167,131954281717937),(168,1499201),(169,9335097463416457945134),(170,1040432129304018990),(171,968374534259236910),(172,626472924403044510372339302446),(186,206716307144792),(188,14020660535082456678496),(189,12766263877484558377042),(191,11142873876292594130991),(194,117112149532786),(199,9187532517478562914508),(207,128654404575370),(208,138551351296030),(209,2621505),(214,11142887389839249170522),(217,14564114486),(218,1572895),(219,1134993974026240030),(222,4612231017210325950493),(224,1116978477548707905),(225,1121528813870309583),(226,100617327632498),(230,206724829847640),(234,1040445321497026649),(235,6510313560),(238,138555109081153),(244,1414199006162493482),(248,138550679445558),(249,1585335794821455960),(250,413),(252,432),(254,420),(255,416),(258,37480390175752495332687900),(261,7933050320630171615347),(263,138551351279677),(264,76171477306278366437564558),(266,138552290320449),(267,428),(270,950360137830416499),(271,222657816199244),(273,424),(274,123323420671536547930841167),(278,7932662954980949614618),(279,7896138809285666750528),(280,481935743771099215),(289,75264192533143952200892568),(290,5030607099111049227151262566211681),(292,114860719424487788796141597),(294,1360215740929925150),(295,626472622171603138406327107719),(296,2332729673507802052770283804803106),(299,4612203985716956856351),(300,114860719424487788259270685),(308,1360223442612191279),(309,75264524642109967228846272),(310,1711436585663029293),(313,1040432129907941491),(314,98967590600871),(322,68725584175135),(323,9187564043223227007144),(326,1121528813870399654),(327,132505044328562),(328,213311967469652),(331,16911966239),(333,62567150558337984136667162),(335,13893132430),(336,70730646882075449414656046),(337,5030634340139659610314185108299873),(338,385062),(339,532509),(341,16912449615),(345,9298280541962410467443),(352,9335169526511544615111),(354,824242854582894622),(358,824250001341431923),(359,119305401016411),(363,118211392823431),(368,1035945575932559499),(370,932345739991900206),(375,15704260655),(376,9187564043223226974375),(377,75264192533107112520720444),(382,968390482211733654),(386,3911160149773885464586),(392,968387732626915470),(394,136905372786883),(401,136355549470817),(406,12886196254),(408,106394770402106484743479383),(421,34458075595187426402336786),(422,74962256293718162583183475),(424,9298275991626827169852),(425,436899197540253725),(428,963883580156223566),(429,12987642871350889218145),(431,8121024600),(434,105557411487771),(435,65),(438,846820507706404471567714803734),(440,7895891077219287048252),(446,69521167655616869062197363),(449,563003285842878495),(452,1540279456911474710),(454,1540278906820018198),(465,12886392886),(474,118211795427475),(478,517964540790104090),(496,1753174),(500,1053968764360220768),(505,3506368),(507,113260167438424),(512,6510092317),(515,12765628834750780792858),(516,138549069062174),(517,864753807128240192),(518,203424013377637),(525,824250001945419890),(529,1572960),(530,1499232),(534,124806650757288),(535,7932816104309470052406),(543,136345482371159),(547,8486479672687170011270),(564,991297),(578,1135007167763120182),(586,414381199000330266),(589,74961887183172657987985472),(592,9187564045425672847533),(595,9187564032778806100141),(619,824246153520562329),(629,37783396492990289057349692),(630,21475369020),(654,16913350771),(661,103375185313602399407587406),(682,170432020275238),(687,15089887040847405711394),(690,13355924648408021327919),(692,3547451),(693,175938772664385),(694,12885426207),(695,794689),(701,1135020362305347662),(703,1135035757279698987),(707,138555109113921),(713,3547439),(720,3547447),(721,127008761110697),(736,3187015),(738,7084274891266051997843),(753,3383639),(756,75264524642054434038972481),(759,9150296712869919252510),(763,3514715),(766,711649014735487006),(769,113810125013131),(770,3514721),(782,563016481593032769),(790,128655745876015),(791,16912220225),(792,1135012665723912256),(796,963884131992879242),(797,16107700288),(808,3449191),(809,9150301219222755262584),(812,21475860545),(833,972895731307700371),(846,68725987041368),(847,4243161012903637934105),(857,963857191877664907),(865,136905372786861),(887,864771402066083904),(892,80273610948698),(896,1135043453593067613),(911,12765664862997775466522),(914,10552402388157576249399),(918,136905372827865),(1043,1135039612953886923),(1048,1117019159009239136),(1066,127008023109834),(1072,3547423),(1073,1360143716006092842),(1081,13892698183),(1082,166033168457775),(1083,131954281029696),(1088,968374535870169230),(1093,68723839156250),(1103,3481935),(1110,3383643),(1118,1134987379708313724),(1119,80273610948704),(1124,5866722219609308266574),(1140,1117010367546597430),(1164,139104395829424),(1172,864790096045736000),(1173,1630427866859126826),(1180,1058451471387484224),(1196,1040449725315408011),(1203,3449203),(1211,563013731270271036),(1227,9298275992726473170974),(1233,1396146124410445865),(1254,3481963),(1259,3416427),(1261,113262583357504),(1262,13825998912),(1263,7933045808232840503438),(1265,74961333870937287085457558),(1270,824250002012627091),(1281,136352328163480),(1287,1040455773166624934),(1292,8486470663288824971398),(1300,563003285842837578),(1301,916185041101089603360561643547),(1305,136905372786864),(1309,1040449725517127830),(1312,13892804747),(1319,1085494518957400233),(1325,3514711),(1339,1121523315976364201),(1349,563003285842886721),(1352,824246703410585742),(1359,14020088512500852293692),(1360,1085497260689260609),(1365,117657945710681),(1397,127008761258150),(1400,16107618358),(1418,6715331001493094449206),(1422,129206509478086),(1424,74960116147105199498666038),(1426,1044962122311327951),(1433,921139219441970303187357958226),(1456,16107421726),(1459,170432020275222),(1476,195),(1477,1630362445917470767),(1497,113259899002904),(1499,128656685744225),(1504,16712081577),(1515,136353804386393),(1530,10470252679),(1543,824246703410618515),(1546,579425459516324627911827079302),(1549,9150666051479267508390),(1573,136904432869548),(1586,1053942371987087403),(1599,1441290434928705642),(1612,1024065),(1613,136905372786797),(1658,157247075500156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b2007c1250299 0x7743b840478582 0x1628c8003000a 0x1d94237809b0ec1) (w 0x1425780210006 0xc28c87730ec6 0x14640ee400588d2 0x1600180050ee2)) (q (w 0x1fc0a280a50ddd 0x1f6401286bc809b 0x1760018724804b 0x26e00183670c75) (w 0x7e44308c9919e9 0xc1b38876814b 0x21d43b440e18176 0x49e0fc85930006))) (q (q (w 0x4a63b083650459 0x19f41dd80350ee6 0x1b2403180230122 0xc6c04d821300ba) (w 0xc00281f910c2 0x90c07e80e28047 0xe7c351812501b2 0x14643b986310492)) (q (w 0x84c029810b0ec2 0x1d8c01180990eb6 0x196c04d80030ed2 0x7e42b485a103ea) (w 0xd9c00282170bee 0x2bc25d40238042 0x4b202ec49f05f6 0x33c36440918026)))) (q (q (q (w 0x1ed464c875c8133 0x277464c82aa815f 0x8c0018519015e 0x2cc092804c8047) (w 0x2be351867d009b 0x382021c04300bd 0x17a202fc5190006 0x15bc3f540b387ba)) (q (w 0x33e28c80030ee6 0x2f04143823b0485 0x1d8c3b0869d073e 0xc0678c9908b6) (w 0x17c00280230426 0x14361805e819f 0xcb2002c0cf0046 0x15b2011c003036a))) (q (q (w 0x265a067c3670006 0x18b2070c003036a 0xc094410b8006 0x14c0a080a08253) (w 0x56c04589db025b 0x7e42d0855516ce 0x6d43648003000a 0x2c400187630006)) (q (w 0xc002876b003e 0x7c409414186ce 0x53600984a6828b 0xde06c803701f1) (w 0x1b24094809900c5 0x84c00187630ee6 0x50405240998282 0x96405740998132))))) (q (q (q (q (w 0x1dcc31887610762 0x15a40fa865b014b 0x26410b85f703f2 0x50400180050ed6) (w 0x24a407e89da815f 0xdc02680130486 0xe7c12c86a301b2 0x2bc3b886310ec2)) (q (w 0xc3b587630ee6 0x15a40fa865b0426 0x50410b85f703f2 0xd9c04c809b000a) (w 0x1360a08586806f 0x164c2bf88631019 0xdc002814103f2 0x49c01b40999932))) (q (q (w 0x2943b140378132 0x7e42b481f50cb6 0x1b243b882170bee 0x7d42d88c7f036a) (w 0x26600281410006 0x13604c8c99009a 0x8943ae81d502e9 0x13744d1826d0abe)) (q (w 0x19342ff803703de 0x1bb42d081f50cb6 0x15a40c881e90eca 0x504001877303f2) (w 0xc20580928133 0x1a42034093806e 0xeb41d382310696 0xcac3b0863107ba)))) (q (q (q (w 0x17dc04c80930eba 0xc3b98765042e 0x31fc3b887630282 0x50400181f50b62) (w 0x772026c04d000a 0x136026814108d2 0x28cc091839f0c61 0x26c01b804d0ec6)) (q (w 0x2e2a034c0030282 0x1a406984151936 0xc3b581ff13ae 0xdc002809b0426) (w 0xa32002c367009a 0x126a01bc13f0272 0x136001876317ea 0x1cea034c0030341))) (q (q (w 0x14049c00303e2 0x25c0a781468133 0x3bc09b802705ca 0x25e05080530006) (w 0x25c107832306a1 0x1a40648099020e 0x29600181b50a32 0x1b1c37182a10da9)) (q (w 0x2be00181b5000a 0x10e2064c00515e1 0x1f841f4883110e6 0x14c06483230fca) (w 0x2940fe8651015e 0x25e09d809681a7 0x26207cc0d30041 0x2aac1af41238162)))))) (q (q (q (q (q (w 0x49e00780970182 0x196c09380b102f1 0x1f943f4883103ea 0x3e405781230646) (w 0x44c3a240d381a6 0x1dc28c80630eae 0x1d1c3aa80f98366 0x41c0aa4123800a)) (q (w 0x23a404a8744824f 0xd343a4874700c6 0x140528109021a 0x29606984350636) (w 0x43600181b516c1 0x75405884850e89 0x34c05287470eaa 0x4d407b4129800a))) (q (q (w 0x4a401e80a7814e 0x294010810d00a6 0xe0c1f040a581a6 0x1dcc3b08365045a) (w 0x146403482970006 0x1a600185190176 0x4ba04cc5190131 0x25e0908097046a)) (q (w 0x1a40298099020e 0x16205dc0a50006 0x28ac38f40598292 0x7f44b382170bee) (w 0x34e1a181ff13ae 0x14c00180c1012d 0x2841108038812f 0x2a41928a41008a)))) (q (q (q (w 0x434029800d012e 0x11605280bb0192 0x204bc1310209 0x11602280c906ce) (w 0x29602981070241 0x1bba054cc15064d 0x1be404f88bd050a 0x2ee0298126813f)) (q (w 0x1d5c13282570e89 0xc39d86c70a32 0x32601080050e8e 0x2c8445680a30141) (w 0x2a7c27580630cb6 0x9940d987550226 0xf7400280030e76 0xbcc07e811e80c7))) (q (q (w 0x6cc02983dd00c6 0x14001873b04ca 0x1d5c3a280910e8e 0x1406485190042) (w 0x146400d4063808a 0x14001873b008a 0x18e031812300c6 0x93c08a813500b1)) (q (w 0x1b1c0298063008a 0x1cec0f88005019e 0x147202cc0050006 0xc6c0d9805900e2) (w 0x1660028063008a 0x1402c80b10125 0x6cc038801a80b3 0x22c017838c8123))))) (q (q (q (q (w 0x2c5403680a1057a 0x1d141a183530d42 0x1dc1f0874711d2 0x1b1c09587550366) (w 0x11439d8091036a 0x16400280030636 0x2a2a017c0630212 0xc39d874703aa)) (q (w 0x2cc00287550eae 0x2c43a287570e8e 0xc39d8059005e 0xa8a017c045000a) (w 0x1b8c00e8029093a 0x4441f083a7036e 0x6d4371802f008a 0xc0da86d50006))) (q (q (w 0x32c34180848053 0x8a407140598566 0x16404f4063853e 0x1dfa02cc051001a) (w 0x1d6c3cf86cd01ea 0x114001805880db 0x1ac3434059805e 0x1d843ed8265046a)) (q (w 0xf7411a869880d7 0xd0c04784950752 0x2a2a035c06b01d2 0x1b4c11a86730752) (w 0xf8403586c90dca 0x1464001806d00b2 0xa4119806300ba 0x62035c045005e)))) (q (q (q (w 0x1a241a1869f074a 0x1f2c02c823507c2 0xc03587830daa 0x8cc031805d0a32) (w 0x66022802f0052 0x2d42234029815e 0x53411480e680b3 0x16602280590766)) (q (w 0x114001818f0069 0x17600c80290636 0xd402e84a30e59 0xc6c01480450006) (w 0x11c00cc0190a3a 0x89c0974029808a 0x304090888101e2 0x89c2e2403580a6))) (q (q (w 0x2c13a8035026e 0x3044408121025a 0x2e05a80530006 0xfa43e580d30fc5) (w 0x2a41748a4100c2 0x2c05a83e1064a 0xa4022808700a6 0x1712005c019005e)) (q (w 0x2840528137076a 0x41c18882cb010a 0x10c061807d00a6 0x1aba014c1070142) (w 0x1fa43f587cb037a 0x740128820806b 0x3bc174804d006a 0x10c0298137064a))))))) (q (q (q (q (q (q (w 0x641f081070142 0x1f6a012c02f0016 0x6245eb888b0536 0x2fd41178039001e) (w 0xf840128009004e 0x10c00580d700a6 0xbc00c81070142 0xad44ef89e2801f)) (q (w 0x10bc01482cb00f6 0xc00780c30622 0x2840218053000a 0x8440178019020e) (w 0x6402980450016 0x147402c80708017 0x1f4005823300c6 0x11418d801900a6))) (q (q (w 0x6d40d0400b805e 0x3e00580b10006 0x3440088013012d 0x61407f4011808a) (w 0x53406c80148033 0x8a400b81c50032 0x2c40108210802f 0x4200cc053008a)) (q (w 0x5c01081370452 0x2c0078019001a 0x25da005c02f008a 0x38437282650812) (w 0x146400181b50002 0xbc05d802f0016 0x89c5eb400f8016 0x37c099808d1542)))) (q (q (q (w 0xf45078001008a 0xbc00181b50dc6 0x14c00781090016 0x283c575805501ee) (w 0x2c01e800f0212 0x4c250400f805e 0x8cc14682870212 0xf4022800f0452)) (q (w 0x1b52007c02f0016 0x3cc16285ef03e6 0x1b9436985fd038a 0x89c35940138162) (w 0x4c028801102aa 0x1b9432c85b90c0a 0x1941f080b50002 0xc0da80210162))) (q (q (w 0x46005802f001e 0x840088053014d 0xbc005800f007a 0xa343618c4a801f) (w 0xbc005803d001e 0x141d1400b808a 0x714033400f8006 0x7c3a74011816e)) (q (w 0x5e00580050027 0x93200cc10b0015 0x2c0fc859300d2 0x1d8a012c003036a) (w 0xa600780030936 0x7403086530381 0x10e28c856a805f 0xbc022c1f50b62))))) (q (q (q (q (w 0xa6012800f0052 0x7e42c9801d04d1 0x2c014800f05de 0x304301842e8053) (w 0xb5c31c40478236 0x940148009000e 0xba44954009801e 0x64416a885502fe)) (q (w 0x1d5407c80088053 0x1360028747000a 0x75428c80030c61 0x12c04040518012) (w 0x4040978a030496 0x5ac08e8b1d01aa 0x256409e821d00f6 0xb5403b80c11476))) (q (q (w 0x9400485190006 0x17042f1852a8097 0xf640d182910b62 0x1f6c029c2510686) (w 0x10d418d87171002 0x75402583e10a32 0x187402680510012 0x146028800903aa)) (q (w 0x4945488c0f1191 0x1fac13284dd06e2 0xc0288763006a 0x146402583e104e6) (w 0xc6c0268009004a 0x14632984d6806b 0x1440bd85f70139 0xd0c13282510082)))) (q (q (q (w 0x1c4c3f488210e02 0xf8401a87d90ee2 0xc6c00182730096 0x1340128519086a) (w 0x5c01ac0210012 0x6b40e68094802f 0x7d41f085930c9a 0xc6c0418c1b03f2)) (q (w 0xd408485a3086a 0x10600481d5002e 0xf842c989d70051 0x1d8404a81f903fe) (w 0xc6c00187650ed6 0xa60ea84350016 0x2c9403a84b31541 0x14c1f0404b8182))) (q (q (w 0x42421a831b0096 0xa402081d5004a 0x1c1c3f88009002e 0x2c00f80350fa6) (w 0xbbc01a800b028a 0x18c200bc0350016 0xc0ea80b106ce 0x18ba004c0170012)) (q (w 0x9600187630162 0x2c01280090289 0xa92004c017006a 0x264009401782b6) (w 0xc92009c00b000a 0xd9c00c4025904e 0xb3c1cc401980be 0x2c0e180c10172)))))) (q (q (q (q (q (w 0x4c00680230032 0xe8418240298012 0xef434e8a2901da 0xa41f0893907ba) (w 0xc3b287730ec2 0x8428c846f0636 0x840a880128043 0x8402287628043)) (q (w 0x60c01940218006 0x1e448c812f0092 0x2e417e80bf00de 0x8d41d9805b00ce) (w 0x3400580030182 0x2c4004831b00e2 0x8d408140298046 0x1c40108029031e))) (q (q (w 0x6400480130636 0x29dc11482f08053 0x2c40848029051a 0x8400480130032) (w 0xa4010851c8053 0xd600680468067 0x22f2020c2e10ddd 0xa3c002803505c2)) (q (w 0x3401480230066 0x326400480190026 0xa3c00280350082 0x4c00680230066) (w 0x4400180190012 0x4c00680230016 0xda005c0330012 0x13c0124011862a)))) (q (q (q (w 0xa4010800d0022 0x2c22d80130046 0xbc2006c0090032 0x2c006841b0466) (w 0x8c00c80330452 0xdf2004c0090026 0x55c06082cd007a 0x2f408b400b8012)) (q (w 0xdf401582cc801b 0x2406080e50076 0xc00489dc8023 0x66066842c8027) (w 0x1400180010e75 0xc0a981588003 0x8604d845b000a 0xf411980190211))) (q (q (w 0x6a00cc0ab0452 0x84000809b000a 0x604d845b0032 0x1d8a00cc02f0935) (w 0x16c42ff833109da 0xc107800903ea 0x194c00e88be8037 0x49426b807f181e)) (q (w 0x91200ec0ad0276 0xd441f0802182ae 0xc10780090036 0x6e00780ad003a) (w 0x17fc1ad856b0ec5 0x9600480030b62 0x8c28c801b03ea 0x8600480208037))))) (q (q (q (q (w 0x10fc3d980891015 0x841f08bb7074e 0x24111889f07ee 0xc40cf80388043) (w 0x62003c007004e 0x21c00384230006 0x8c007809b0006 0x841a840078036)) (q (w 0x94056801d041e 0x3c00d81f5000e 0x1d12003c0230006 0x14643a78c65005a) (w 0x88c4e68c990eae 0xc39d87410e9a 0x1f8a002c009000a 0x1f2c02183e90aca))) (q (q (w 0x16c400187630f4a 0x2411189cd03ea 0x4940398a908033 0x9419880ad0286) (w 0x1400883e10a32 0x241f9860503ea 0x2eda002c0190006 0x1c00c8005003e)) (q (w 0x92a002c0230012 0x120425f400781aa 0x43c063845f149e 0x2dc0a580f3002a) (w 0x26c066805701ba 0x4601e802304e6 0xe640a5800713d9 0x464060800b0416)))) (q (q (q (w 0x440848a4f089e 0x24001800f007a 0x1604d80050046 0xd9c004800313b5) (w 0x1d8c02282ee800f 0x160018005000e 0x1e31780090429 0x8a41a7814d0029)) (q (w 0x24060800b1432 0x3c00682330002 0x2e01180050136 0x1eb432384171665) (w 0xd0c1ec8519043e 0x1eac64c87a30af6 0xea40eb832f0616 0x140400484251766))) (q (q (w 0xf8400782350026 0x40fe8967081a 0x1f2a000c00b000a 0x8a401f400b81b6) (w 0x30402d82cd02d6 0x3600481430136 0x1964185833f0409 0xd640eb836d0712)) (q (w 0x85c52d85b10f4e 0xf8400481f50026 0x1f82008c0fb065e 0x296c00887a50016) (w 0x50c02d82170116 0x2e00683e10012 0x2c13580c50211 0x26c0018235001a)))))))) (q (q (w 0x8c004800f000a 0x5c07540058002 0x8c000800f000a 0x24200875c8003) (w 0xcbc00486a90006 0xa9c35740058002 0x1400080030ec6 0x4c05880068003)) (w 0xb890002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h92 h95 h109 h112 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400177 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4151,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1288,(R u63 Z2390 63),Z3759⟩,⟨Z491,Z1606,Z2733,Z3927⟩,⟨Z718,(R Z1903 u109 109),Z3071,Z4004⟩,⟨(R u82 Z1000 82),Z2172,Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1375 92),Z2538,Z3803⟩,⟨Z532,(R u98 (R u65 Z1692 65) 98),Z2783,Z3944⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3195,Z4021⟩,⟨Z1076,Z2224,Z3579,Z4103⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1439 92),Z2624,Z3841⟩,⟨Z557,Z1765,Z2912,Z3961⟩,⟨(R u18 Z891 18),Z2070,(R u63 Z3266 63),Z4038⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2271 u112 112),Z3633,Z4119⟩⟩,⟨⟨Z406,(R u29 Z1502 29),Z2681,Z3879⟩,⟨(R u29 Z628 29),Z1796,Z2969,Z3978⟩,⟨Z934,(R u34 Z2122 34),Z3331,(R Z4069 u109 109)⟩,⟨(R Z1229 u72 72),Z2335,Z3706,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u82 Z1316 82) 92),(R u63 Z2398 63),Z3764⟩,⟨(R Z511 u66 66),(R (R (R Z1630 u16 16) u24 24) u31 31),(R u125 Z2744 125),(R Z3931 u112 112)⟩,⟨Z723,(R u34 Z1911 34),(R (R Z3094 u28 28) u59 59),Z4008⟩,⟨Z1023,(R Z2193 u59 59),Z3536,Z4091⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1424 92),(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨Z542,(R u98 Z1730 98),Z2801,Z3949⟩,⟨Z809,(R (R Z2010 u111 111) u119 119),(R Z3199 u61 61),(R Z4025 u112 112)⟩,⟨(R u82 Z1103 82),Z2230,Z3594,Z4107⟩⟩,⟨⟨Z293,(R u92 Z1444 92),(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨Z562,(R Z1770 u36 36),(R (R Z2935 u59 59) u61 61),Z3966⟩,⟨(R u82 Z902 82),Z2086,(R u63 Z3270 63),Z4042⟩,⟨Z1167,Z2283,Z3641,Z4123⟩⟩,⟨⟨(R u1 Z424 1),(R u29 Z1507 29),Z2696,Z3883⟩,⟨(R u29 Z634 29),Z1852,Z2989,Z3982⟩,⟨Z950,(R u98 Z2145 98),Z3339,Z4073⟩,⟨(R u29 Z1236 29),Z2343,Z3721,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1334 82),(R u40 Z2446 40),Z3774⟩,⟨Z518,(R u92 Z1644 92),Z2755,Z3935⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1936 98),(R u92 Z3113 92),Z4012⟩,⟨(R u29 Z1038 29),Z2200,Z3542,Z4095⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1428 92),(R u98 (R u82 Z2586 82) 98),Z3817⟩,⟨Z546,(R u98 Z1736 98),(R (R Z2881 u24 24) u55 55),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2021 8) 40),(R u125 Z3209 125),Z4029⟩,⟨(R u82 Z1114 82),Z2242,Z3614,Z4111⟩⟩,⟨⟨Z342,(R u29 Z1455 29),Z2647,Z3861⟩,⟨(R u92 Z597 92),Z1780,(R u125 Z2955 125),Z3970⟩,⟨(R u82 Z909 82),Z2100,(R u63 Z3274 63),Z4046⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3661,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z441 65),Z1538,Z2706,Z3918⟩,⟨Z646,Z1867,Z2994,Z3992⟩,⟨Z962,(R u98 Z2154 98),Z3456,Z4077⟩,⟨(R u29 Z1254 29),Z2374,Z3735,Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4163,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2511,Z3791⟩,⟨Z525,(R u34 (R u1 Z1666 1) 34),Z2776,Z3939⟩,⟨Z752,(R u98 Z1949 98),(R u127 (R u125 Z3152 125) 127),Z4016⟩,⟨Z1053,(R (R Z2219 u111 111) u123 123),Z3574,Z4099⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1433 92),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z551,(R u98 Z1742 98),(R (R Z2908 u104 104) u119 119),Z3957⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u8 Z2031 8) 40),(R Z3229 u128 128),Z4033⟩,⟨Z1129,Z2258,Z3618,(R Z4115 u112 112)⟩⟩,⟨⟨Z346,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2670 u36 36),Z3868⟩,⟨(R u29 Z621 29),Z1791,(R Z2962 u123 123),Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2115 u109 109),Z3321,Z4065⟩,⟨Z1215,Z2330,Z3684,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z449 65),Z1542,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R (R Z670 u93 93) u109 109),Z1877,Z3013,(R Z3998 u109 109)⟩,⟨Z967,(R u98 Z2161 98),Z3463,Z4081⟩,⟨Z1277,(R (R Z2378 u109 109) u112 112),Z3741,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4152,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1293 18),(R u63 Z2392 63),Z3760⟩,⟨Z492,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R u125 Z2735 125),Z3928⟩,⟨Z720,Z1905,Z3085,Z4005⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2174,Z3495,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1393 u95 95) u123 123),Z2539,Z3805⟩,⟨Z534,(R u98 (R u65 Z1694 65) 98),Z2793,Z3946⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2006 u104 104) u111 111),Z3196,Z4022⟩,⟨(R u18 Z1081 18),Z2226,Z3589,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1440 92),Z2630,Z3845⟩,⟨Z558,Z1766,Z2922,Z3962⟩,⟨(R u18 Z894 18),Z2076,(R u63 Z3267 63),Z4039⟩,⟨Z1156,(R Z2275 u112 112),Z3635,Z4120⟩⟩,⟨⟨(R u1 Z417 1),(R u29 Z1503 29),Z2682,Z3880⟩,⟨(R u29 Z630 29),(R u98 Z1827 98),Z2972,Z3979⟩,⟨Z935,(R u34 Z2125 34),Z3333,(R Z4070 u112 112)⟩,⟨(R Z1231 u72 72),Z2337,Z3716,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u82 Z1325 82) 92),(R u63 Z2399 63),Z3765⟩,⟨Z512,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31),(R u125 Z2746 125),Z3932⟩,⟨Z724,(R u40 (R u34 Z1916 34) 40),(R (R Z3096 u28 28) u59 59),Z4009⟩,⟨(R u29 Z1025 29),(R Z2195 u59 59),Z3538,Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1425 92),(R u34 (R u18 Z2561 18) 34),Z3810⟩,⟨Z543,(R u98 Z1731 98),Z2802,Z3950⟩,⟨Z815,(R u40 Z2013 40),(R Z3200 u61 61),Z4026⟩,⟨(R u82 Z1107 82),Z2233,Z3595,Z4108⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u92 Z1446 92),(R Z2644 u123 123),Z3854⟩,⟨Z564,Z1777,(R (R Z2938 u59 59) u61 61),Z3967⟩,⟨(R u82 Z903 82),Z2088,(R u63 Z3271 63),Z4043⟩,⟨(R (R Z1177 u95 95) u119 119),Z2285,Z3642,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z426 1),(R u29 Z1508 29),Z2697,Z3884⟩,⟨(R u29 Z637 29),Z1854,Z2990,Z3984⟩,⟨Z952,(R u98 Z2148 98),Z3341,Z4074⟩,⟨(R u29 Z1242 29),Z2345,Z3722,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1341,(R Z2458 u16 16),Z3786⟩,⟨Z519,(R u92 Z1649 92),Z2762,Z3936⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1937 98),(R u92 Z3117 92),Z4013⟩,⟨(R u29 Z1043 29),Z2205,Z3543,Z4096⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1429 92),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z547,(R u98 Z1737 98),Z2898,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2025 40),(R u125 Z3211 125),Z4030⟩,⟨(R u82 Z1115 82),Z2252,Z3615,Z4112⟩⟩,⟨⟨Z343,(R u29 Z1464 29),Z2652,Z3862⟩,⟨(R u92 Z607 92),Z1781,(R u125 Z2956 125),(R Z3971 u109 109)⟩,⟨(R u82 Z910 82),Z2106,Z3317,Z4047⟩,⟨Z1210,(R Z2300 u61 61),Z3665,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z443 65),Z1539,Z2707,Z3919⟩,⟨(R (R Z667 u93 93) u109 109),Z1868,Z2995,Z3994⟩,⟨Z963,(R u98 Z2157 98),Z3458,Z4078⟩,⟨Z1259,Z2375,Z3737,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4164,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R Z1367 u31 31) u59 59),Z2512,Z3792⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),Z2779,Z3940⟩,⟨Z755,Z1958,(R u127 (R u125 Z3161 125) 127),Z4017⟩,⟨Z1065,(R (R Z2221 u111 111) u123 123),Z3575,Z4100⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1436 92),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z554,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,(R u63 Z3235 63),Z4035⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2259,Z3619,Z4116⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2678,Z3873⟩,⟨Z622,Z1792,Z2965,Z3975⟩,⟨Z917,(R Z2116 u109 109),Z3325,Z4066⟩,⟨Z1217,Z2331,Z3686,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z450 65),Z1545,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z671,Z1881,Z3015,(R Z3999 u112 112)⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3464,Z4082⟩,⟨(R Z1282 u93 93),(R (R Z2379 u109 109) u112 112),Z3745,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1297 18),(R u63 Z2394 63),Z3762⟩,⟨Z498,(R (R (R Z1628 u24 24) u28 28) u31 31),Z2736,Z3929⟩,⟨Z721,(R u40 (R u34 Z1906 34) 40),(R Z3092 u59 59),Z4006⟩,⟨(R u82 Z1009 82),(R Z2191 u59 59),Z3496,Z4089⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1421 92),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z539,(R u98 (R u65 Z1695 65) 98),Z2794,Z3947⟩,⟨Z804,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3197,Z4023⟩,⟨(R u18 Z1083 18),Z2227,Z3591,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1441 92),Z2636,Z3847⟩,⟨Z559,(R Z1768 u36 36),(R (R Z2933 u59 59) u61 61),Z3963⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,(R u63 Z3268 63),(R Z4040 u109 109)⟩,⟨Z1158,Z2280,Z3637,Z4121⟩⟩,⟨⟨(R u1 Z420 1),(R u29 Z1504 29),Z2690,Z3881⟩,⟨(R u29 Z632 29),(R u98 Z1828 98),Z2977,Z3980⟩,⟨Z936,(R u34 Z2131 34),Z3335,Z4071⟩,⟨(R Z1234 u72 72),Z2339,Z3718,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4157,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 (R u82 Z1328 82) 92),(R u63 Z2401 63),Z3771⟩,⟨Z513,(R (R (R Z1632 u16 16) u24 24) u28 28),(R Z2749 u119 119),Z3933⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 (R u34 Z1917 34) 40),Z3111,Z4010⟩,⟨(R u29 Z1032 29),(R Z2196 u59 59),Z3539,Z4093⟩⟩,⟨⟨Z194,(R u92 Z1426 92),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨Z544,(R u98 Z1732 98),Z2804,(R Z3951 u109 109)⟩,⟨(R (R Z828 u72 72) u112 112),(R u40 Z2019 40),(R Z3201 u61 61),Z4027⟩,⟨(R u82 Z1109 82),Z2235,Z3596,Z4109⟩⟩,⟨⟨Z340,(R u29 Z1452 29),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z565,Z1778,(R u125 Z2944 125),Z3968⟩,⟨(R u82 Z906 82),Z2093,(R u63 Z3272 63),Z4044⟩,⟨(R (R Z1179 u95 95) u119 119),Z2294,Z3644,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z434 65),(R u29 Z1509 29),Z2699,Z3885⟩,⟨(R u29 Z638 29),Z1860,Z2991,Z3987⟩,⟨Z960,(R u98 Z2151 98),Z3422,Z4075⟩,⟨(R u29 Z1247 29),Z2354,Z3724,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2488,Z3787⟩,⟨Z522,(R (R Z1656 u95 95) u128 128),Z2767,Z3937⟩,⟨(R (R Z750 u7 7) u31 31),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4014⟩,⟨Z1046,Z2211,Z3559,Z4097⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1430 92),Z2594,Z3826⟩,⟨Z548,(R u98 Z1739 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2026 8) 40),(R u125 Z3212 125),Z4031⟩,⟨(R u82 Z1120 82),Z2253,Z3616,Z4113⟩⟩,⟨⟨Z344,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2656,Z3864⟩,⟨(R u92 Z610 92),Z1789,(R u125 Z2957 125),(R Z3972 u112 112)⟩,⟨(R u82 Z912 82),(R Z2111 u109 109),Z3318,Z4048⟩,⟨Z1212,(R Z2302 u61 61),Z3670,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z446 65),Z1540,Z2710,Z3920⟩,⟨(R (R Z668 u93 93) u109 109),Z1872,Z3003,Z3995⟩,⟨Z964,(R u98 Z2158 98),Z3460,Z4079⟩,⟨Z1264,(R (R Z2376 u109 109) u112 112),Z3738,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1369 92),Z2525,Z3794⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),Z2781,Z3942⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1984 u7 7) u55 55),(R u125 (R (R Z3175 u93 93) u109 109) 125),Z4019⟩,⟨(R Z1071 u93 93),(R (R Z2222 u111 111) u123 123),Z3577,Z4101⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1437 92),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z555,Z1746,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4036⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2265,Z3620,Z4117⟩⟩,⟨⟨(R Z348 u72 72),Z1500,Z2679,Z3874⟩,⟨(R u29 Z624 29),Z1794,Z2966,Z3976⟩,⟨Z922,Z2117,Z3327,Z4067⟩,⟨Z1223,Z2332,Z3697,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z452 65),Z1546,(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨Z681,Z1882,Z3016,(R Z4000 u112 112)⟩,⟨(R u82 Z997 82),Z2166,Z3465,(R Z4083 u109 109)⟩,⟨(R Z1283 u93 93),(R u63 Z2385 63),Z3756,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1306 18),(R u63 Z2396 63),Z3763⟩,⟨(R Z509 u66 66),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u125 Z2743 125),(R Z3930 u109 109)⟩,⟨Z722,(R u34 Z1910 34),(R (R Z3093 u28 28) u59 59),Z4007⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2192,Z3525,Z4090⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1423 92),(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨Z541,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2795,Z3948⟩,⟨Z806,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3198 u61 61),(R Z4024 u109 109)⟩,⟨(R u18 Z1094 18),Z2229,Z3593,Z4106⟩⟩,⟨⟨Z281,(R u92 Z1442 92),(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨Z560,(R Z1769 u36 36),(R (R Z2934 u59 59) u61 61),Z3964⟩,⟨(R u82 Z901 82),Z2083,(R u63 Z3269 63),(R Z4041 u112 112)⟩,⟨Z1161,Z2281,Z3639,Z4122⟩⟩,⟨⟨(R u1 Z421 1),(R u29 Z1506 29),Z2691,Z3882⟩,⟨Z633,(R u98 Z1839 98),Z2978,Z3981⟩,⟨Z948,(R u34 Z2134 34),Z3337,Z4072⟩,⟨Z1235,Z2341,Z3719,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 (R u82 Z1329 82) 92),(R u63 Z2402 63),Z3773⟩,⟨Z517,(R u92 Z1643 92),Z2753,Z3934⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1922 34),(R u92 Z3112 92),Z4011⟩,⟨(R u29 Z1037 29),Z2198,Z3540,Z4094⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1427 92),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨Z545,(R u98 Z1735 98),Z2859,(R Z3952 u112 112)⟩,⟨(R (R Z829 u72 72) u112 112),(R u40 (R u8 Z2020 8) 40),(R u125 Z3208 125),Z4028⟩,⟨(R u82 Z1113 82),Z2236,Z3613,Z4110⟩⟩,⟨⟨Z341,(R u29 Z1453 29),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u92 Z594 92),Z1779,Z2946,Z3969⟩,⟨(R u82 Z907 82),Z2094,(R u63 Z3273 63),Z4045⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3651,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z440 65),(R u29 Z1510 29),Z2700,Z3886⟩,⟨Z645,Z1866,Z2992,Z3988⟩,⟨Z961,(R u98 Z2152 98),Z3452,Z4076⟩,⟨(R u29 Z1248 29),Z2355,Z3733,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2499,Z3789⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),Z2768,Z3938⟩,⟨Z751,(R u98 Z1948 98),(R u127 (R u125 Z3151 125) 127),Z4015⟩,⟨Z1052,(R (R Z2217 u111 111) u123 123),Z3572,Z4098⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1432 92),Z2598,Z3829⟩,⟨Z550,(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2027 8) 40),Z3223,Z4032⟩,⟨(R u82 Z1121 82),Z2257,Z3617,(R Z4114 u109 109)⟩⟩,⟨⟨Z345,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2665,Z3866⟩,⟨Z618,Z1790,Z2958,Z3973⟩,⟨(R u82 Z914 82),(R Z2112 u109 109),Z3319,Z4049⟩,⟨Z1213,Z2329,Z3683,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z447 65),Z1541,(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨(R (R Z669 u93 93) u109 109),Z1875,Z3004,Z3996⟩,⟨Z966,(R u98 Z2160 98),Z3462,Z4080⟩,⟨Z1265,(R (R Z2377 u109 109) u112 112),Z3739,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1370 92),Z2537,Z3801⟩,⟨Z531,(R u98 (R u65 Z1689 65) 98),Z2782,Z3943⟩,⟨(R (R Z774 u95 95) u111 111),Z1997,Z3177,Z4020⟩,⟨(R Z1074 u93 93),Z2223,Z3578,Z4102⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1438 92),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z556,Z1763,(R (R Z2911 u104 104) u128 128),Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),Z2067,(R u63 Z3265 63),Z4037⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2269,Z3632,Z4118⟩⟩,⟨⟨(R Z349 u72 72),(R u29 Z1501 29),Z2680,Z3875⟩,⟨(R u29 Z626 29),Z1795,Z2968,Z3977⟩,⟨Z924,(R u34 Z2119 34),Z3328,Z4068⟩,⟨Z1226,Z2333,Z3704,(R Z4134 u112 112)⟩⟩,⟨⟨Z455,(R Z1551 u93 93),(R u125 Z2731 125),Z3926⟩,⟨(R (R Z695 u6 6) u16 16),Z1894,Z3017,Z4003⟩,⟨(R u92 (R u82 Z998 82) 92),Z2170,Z3467,(R Z4084 u109 109)⟩,⟨(R Z1286 u93 93),(R u63 Z2388 63),Z3758,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
