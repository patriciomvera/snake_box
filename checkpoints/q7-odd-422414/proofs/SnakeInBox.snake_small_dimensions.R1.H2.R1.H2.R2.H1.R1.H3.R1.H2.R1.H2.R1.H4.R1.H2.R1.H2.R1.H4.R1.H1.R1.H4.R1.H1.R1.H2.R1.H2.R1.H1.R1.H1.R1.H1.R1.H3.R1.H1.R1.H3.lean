import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568178 : Store4 := (node (node (node (node (node (lf 155659) (lf 10994520700901422022666) (lf 14832804051) (lf 3318163)) (node (lf 96216999387275) (lf 102816485367955) (lf 1859683) (lf 102264782405656)) (node (lf 118208171548823) (lf 12550815898) (lf 16175177933) (lf 102266258800686)) (node (lf 2080612369) (lf 7315497035) (lf 1999068) (lf 131955757547606))) (node (node (lf 11208302727) (lf 11879686315) (lf 119311441748119) (lf 3178861)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 1612345298024710182) (lf 102265050841116)) (node (lf 101715094462613) (lf 696397) (lf 1657386792527921200) (lf 113261912113206)) (node (lf 6509764625) (lf 1504246261309030414) (lf 3383707) (lf 16242221170))) (node (node (lf 900812294652502150) (lf 1071953480082833550) (lf 66526426882073) (lf 3375481)) (node (lf 3422773267) (lf 1515577) (lf 66528037642281) (lf 105563719991326)) (node (lf 87421711769739) (lf 127008023060679) (lf 134156727894194) (lf 133053390143546)) (node (lf 1876137) (lf 62128917192783) (lf 3506479) (lf 1876137))) (node (node (lf 112710479093899) (lf 132504104607919) (lf 6107586635) (lf 105562780467216)) (node (lf 954862087250813074) (lf 136902151184565) (lf 15906660523) (lf 12885426211)) (node (lf 990878240020267148) (lf 15638077641) (lf 1693419988130267192) (lf 786499)) (node (lf 127005338427527) (lf 1080978823360118928) (lf 3227973) (lf 127005338427527)))) (node (node (node (lf 1138823) (lf 102815948431499) (lf 16443449557) (lf 3490145)) (node (lf 113809185431687) (lf 133603213631667) (lf 827491) (lf 117657945423896)) (node (lf 100615985488019) (lf 1581121) (lf 1974511) (lf 117659421818926)) (node (lf 4362330137) (lf 14832738507) (lf 3162371) (lf 1876058))) (node (node (lf 13355835527) (lf 15906218125) (lf 122609976533143) (lf 3285391)) (node (lf 97316511015053) (lf 31339772698647) (lf 128108608413863) (lf 10469720092)) (node (lf 119309428007061) (lf 1876169) (lf 132507057856689) (lf 15369420854)) (node (lf 417827) (lf 131405532684431) (lf 3473695) (lf 136355548954736))) (node (node (lf 10403029131) (lf 62125695688745) (lf 136903762043093) (lf 3506553)) (node (lf 14161191059) (lf 66524279136297) (lf 136904835915977) (lf 10603937822)) (node (lf 102815008776339) (lf 118211393151111) (lf 13724904574675183108148) (lf 117660629778496)) (node (lf 1026919682631073954) (lf 62128917192777) (lf 3309875) (lf 1026919682631073954))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 53332555817045) (lf 9664413712)) (node (lf 47832447000599) (lf 136902151184537) (lf 130857723248842) (lf 13825761358)) (node (lf 1302559) (lf 15638012041) (lf 136905641107641) (lf 16643981379)) (node (lf 8486322021408760414342) (lf 47834460741651) (lf 3359055) (lf 8486322021408760414342)))) (node (node (node (lf 1335435) (lf 12550791339) (lf 16443416725) (lf 3260771)) (node (lf 96217938911371) (lf 8929043885775664726162) (lf 1876195) (lf 126454038577176)) (node (lf 118208171532423) (lf 1581240) (lf 1958119) (lf 15369355310)) (node (lf 6510092319) (lf 15906513101) (lf 3285391) (lf 16643981402))) (node (node (lf 7305658333200028598407) (lf 1360113478899384334) (lf 972895731106496662) (lf 3482023)) (node (lf 792713258540826760) (lf 1396146124410372118) (lf 1071984270166999206) (lf 131951865233436)) (node (lf 972878684850667668) (lf 125358554317000) (lf 1085498367650955440) (lf 12482797626)) (node (lf 1466531) (lf 8781650092566125297806) (lf 3227941) (lf 1466531))) (node (node (lf 11476787339) (lf 62126769446929) (lf 136903762043033) (lf 3383707)) (node (lf 12013756563) (lf 136901614297269) (lf 136905372803241) (lf 126454441230366)) (node (lf 837756402579759242) (lf 1035941177416278150) (lf 16443662549) (lf 15369502784)) (node (lf 100617059377319) (lf 114912858316945) (lf 3506487) (lf 100617059377319))) (node (node (lf 43433863553039) (lf 132504104607889) (lf 14832738461) (lf 131951059927056)) (node (lf 47832447049751) (lf 9150449853405433594008) (lf 130857051963562) (lf 786467)) (node (lf 122606218076303) (lf 50033081278475) (lf 136905573990584) (lf 126457662455886)) (node (lf 11342766217) (lf 133605092925651) (lf 3539279) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 3288703019) (lf 1540279456911376406) (lf 3424615)) (node (lf 113810124955783) (lf 7852204085) (lf 1892455) (lf 86871887822876)) (node (lf 7896026205551422750854) (lf 581699) (lf 16040911023) (lf 136351119769646)) (node (lf 4362313745) (lf 15906480269) (lf 3449251) (lf 16107044960))) (node (node (lf 92919001391241) (lf 131403519221903) (lf 66526426882133) (lf 3277173)) (node (lf 936845489248256136) (lf 101167352135846) (lf 1908841) (lf 10940039198)) (node (lf 1269787) (lf 56630687883271) (lf 134706483716275) (lf 12483035194)) (node (lf 1417379) (lf 53331750412365) (lf 3162411) (lf 1417379))) (node (node (lf 13624500363) (lf 106114751783081) (lf 977398781112287384) (lf 10939924496)) (node (lf 86321931657363) (lf 101717107875993) (lf 9150634525732254580904) (lf 11677319203)) (node (lf 121506572230805) (lf 14564270279) (lf 9150688575524852891828) (lf 136352327729216)) (node (lf 127005875314855) (lf 132505178579089) (lf 3440961) (lf 127005875314855))) (node (node (lf 43433863536647) (lf 32439284424723) (lf 14966972575) (lf 86871619387416)) (node (lf 100615582834835) (lf 1531963) (lf 16175177933) (lf 16107462768)) (node (lf 122056462254230) (lf 13758980235) (lf 745531) (lf 14362034262)) (node (lf 15637815465) (lf 1744981) (lf 3424599) (lf 15637815465))))) (node (node (node (node (lf 548875) (lf 102816082665643) (lf 16443416787) (lf 3375457)) (node (lf 113809185431691) (lf 133603213615283) (lf 13060808269526108487714) (lf 105563317338136)) (node (lf 100615582834823) (lf 12550750362) (lf 16175177901) (lf 105564793733166)) (node (lf 4362330141) (lf 7315529805) (lf 1933532) (lf 136353804124246))) (node (node (lf 13355786375) (lf 15906218155) (lf 122609976631495) (lf 3244397)) (node (lf 7600842271574514024582) (lf 12416622741) (lf 131407277777123) (lf 105563585773596)) (node (lf 119307280507029) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 117659958689846)) (node (lf 6510092313) (lf 1504245711217672206) (lf 3211535) (lf 16644874360))) (node (node (lf 2885804043) (lf 1071952929991475342) (lf 66526963769429) (lf 3424633)) (node (lf 10134659219) (lf 66524279136309) (lf 136905372803303) (lf 10603749406)) (node (lf 102815008792731) (lf 118210990497927) (lf 134156727763122) (lf 136351925076026)) (node (lf 1482925) (lf 53331750412305) (lf 3522863) (lf 1482925))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 6107586587) (lf 9664225296)) (node (lf 954862087519248530) (lf 136901614280857) (lf 15906463915) (lf 12886237248)) (node (lf 120956816408724) (lf 14027399305) (lf 1693419988130136120) (lf 827459)) (node (lf 127005875298439) (lf 1080978823360086160) (lf 3293509) (lf 127005875298439)))) (node (node (node (lf 1204359) (lf 12550774955) (lf 14564368533) (lf 3514795)) (node (lf 96217938927759) (lf 133602945163411) (lf 860261) (lf 10201284632)) (node (lf 118208171532435) (lf 1441187618913452080) (lf 16175194343) (lf 11677679662)) (node (lf 6509813785) (lf 15906480331) (lf 3187075) (lf 15435874394))) (node (node (lf 11208417415) (lf 1433647) (lf 999917878962176198) (lf 3375473)) (node (lf 114908697059469) (lf 1396146674501828646) (lf 131407143526599) (lf 10469769244)) (node (lf 119309428007049) (lf 1745101) (lf 1085498367919587536) (lf 126456051843126)) (node (lf 811043) (lf 8781650092566125297862) (lf 3490079) (lf 811043))) (node (node (lf 11476770955) (lf 35737416622097) (lf 119311441764505) (lf 3539321)) (node (lf 10403111059) (lf 66524279136281) (lf 136904835915945) (lf 10603986974)) (node (lf 102815008776331) (lf 127007486173319) (lf 16712114419) (lf 12885639232)) (node (lf 1368103) (lf 62128917192721) (lf 3359031) (lf 1368103))) (node (node (lf 918828892453707914) (lf 106114751733905) (lf 53332555817037) (lf 9664462864)) (node (lf 30238650327059) (lf 136901614182553) (lf 130857723248810) (lf 14362632278)) (node (lf 1288046537603203086) (lf 8560262142083443769480) (lf 136904835801273) (lf 13825163342)) (node (lf 3825606697) (lf 63228026216531) (lf 3440975) (lf 3825606697)))) (node (node (node (lf 1335443) (lf 11745452171) (lf 1761367) (lf 3309923)) (node (lf 113810124955787) (lf 8929061900174174208146) (lf 1908965) (lf 131951596797976)) (node (lf 118209782210711) (lf 1581232) (lf 1958095) (lf 126455514972206)) (node (lf 1946361873) (lf 14027432077) (lf 3293443) (lf 827488))) (node (node (lf 84122371432583) (lf 1360112928808026126) (lf 999917878962077846) (lf 3506545)) (node (lf 936828446616682632) (lf 101717107957927) (lf 8781695141208057757862) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 1630279) (lf 1085497268139327664) (lf 113262180548666)) (node (lf 1859747) (lf 8781650092566125265038) (lf 3260709) (lf 1859747))) (node (node (lf 13624270987) (lf 106114751783085) (lf 136903762026649) (lf 83572547584016)) (node (lf 14161240211) (lf 106115288719529) (lf 132506789159081) (lf 131951999451166)) (node (lf 837755303000948874) (lf 1035945575462789254) (lf 16443662517) (lf 126456722931776)) (node (lf 96218610196615) (lf 132505178595529) (lf 3522871) (lf 96218610196615))) (node (node (lf 25840603750411) (lf 8855301943827497320616) (lf 121510263619740) (lf 133050571571216)) (node (lf 47832446984199) (lf 9150418326558640242840) (lf 1941613) (lf 1335392)) (node (lf 122606218043535) (lf 12175256454401242972170) (lf 136904768684216) (lf 131955220676686)) (node (lf 15637749927) (lf 133604958691475) (lf 3244369) (lf 15637749927)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 1540278906820018198) (lf 3457383)) (node (lf 113811198697607) (lf 7852236853) (lf 1612345848116297798) (lf 10940022812)) (node (lf 1253401) (lf 614467) (lf 16040714415) (lf 102266795671606)) (node (lf 6509797393) (lf 1695823) (lf 3482023) (lf 16241279072))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 66526963769431) (lf 3309941)) (node (lf 936845489248239752) (lf 101167352135830) (lf 66528037642343) (lf 95668115193886)) (node (lf 50029859659795) (lf 118211393167559) (lf 134706483585203) (lf 15369453626)) (node (lf 1482915) (lf 62127843434573) (lf 3359023) (lf 1482915))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 1117012018828214424) (lf 95667175669776)) (node (lf 117108257235091) (lf 136901614297257) (lf 9150666052578913616040) (lf 11678277678)) (node (lf 121506572230797) (lf 15638012103) (lf 2039929) (lf 13825065027)) (node (lf 127004935774343) (lf 132505178546321) (lf 3522881) (lf 127004935774343))) (node (node (lf 43433863667727) (lf 92487031319405306755432466) (lf 122609909481630) (lf 10939990040)) (node (lf 118207768879251) (lf 4094124083) (lf 16175177901) (lf 16241680498)) (node (lf 122056462254222) (lf 13893197963) (lf 16443613405) (lf 14362083414)) (node (lf 15637881001) (lf 6241820755) (lf 3473751) (lf 15637881001))))) (node (node (node (node (lf 548883) (lf 96218878664843) (lf 14295916693) (lf 3440993)) (node (lf 87420906365063) (lf 133602810945683) (lf 16309346531) (lf 10201096216)) (node (lf 118207768879239) (lf 102816283967642) (lf 132507057627309) (lf 11677491246)) (node (lf 6509813789) (lf 7315628109) (lf 1958111) (lf 786522))) (node (node (lf 10134610055) (lf 11879686285) (lf 122609976631447) (lf 3309933)) (node (lf 1187857) (lf 16443187381) (lf 128108608643271) (lf 113260167282716)) (node (lf 101715094462601) (lf 1679561) (lf 1657386792259289136) (lf 12214550582)) (node (lf 6510092305) (lf 122609439694991) (lf 3211543) (lf 136354877866086))) (node (node (lf 5033287691) (lf 1450033) (lf 66526963769417) (lf 3449251)) (node (lf 10403094675) (lf 35737953558553) (lf 132506789404873) (lf 113260301500446)) (node (lf 102814874558611) (lf 127007083520135) (lf 133605831098546) (lf 12885450816)) (node (lf 1876141) (lf 62127843434513) (lf 3195187) (lf 1876141))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 6107521051) (lf 113259361976336)) (node (lf 1237015) (lf 106115288604825) (lf 16040878251) (lf 548899)) (node (lf 120956816408716) (lf 15638143177) (lf 1693419987324829752) (lf 15435874371)) (node (lf 6715398561535624495238) (lf 1728595) (lf 3244363) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 11611234443) (lf 16443482325) (lf 3539297)) (node (lf 113810124972175) (lf 133603213598867) (lf 893029) (lf 10201333784)) (node (lf 118209782145171) (lf 12953518256) (lf 16175194319) (lf 11677728814)) (node (lf 4362330129) (lf 13758980237) (lf 3195139) (lf 16107044954))) (node (node (lf 13355901063) (lf 1360113478899417126) (lf 8191327264458147414166) (lf 3441009)) (node (lf 97316510998665) (lf 1396146674501828630) (lf 131407143526567) (lf 15369207836)) (node (lf 828746454143238280) (lf 1876173) (lf 1085498367919587504) (lf 133053121708086)) (node (lf 1368227) (lf 8191291231262545068174) (lf 3522847) (lf 1368227))) (node (node (lf 13624254603) (lf 62126769446959) (lf 136903762043081) (lf 3187075)) (node (lf 12013723795) (lf 106115288719541) (lf 128108608430249) (lf 10604027934)) (node (lf 711654513434574986) (lf 127008023044231) (lf 136905641320661) (lf 12885688384)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 3424567) (lf 30239724216359))) (node (node (lf 1171471) (lf 132504104607913) (lf 53332555816989) (lf 15369109520)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 130857723052202) (lf 737315)) (node (lf 87421577519247) (lf 1663051) (lf 136905574121688) (lf 13825212494)) (node (lf 11879653543) (lf 50033618214931) (lf 3457359) (lf 11879653543)))) (node (node (node (lf 89070240874630) (lf 12550758539) (lf 1540279456911474758) (lf 3342691)) (node (lf 113811198697611) (lf 3825639475) (lf 1941733) (lf 133051108442136)) (node (lf 118209782145159) (lf 12953518256) (lf 1958063) (lf 131953073193006)) (node (lf 4362313753) (lf 15906611405) (lf 3326211) (lf 1876064))) (node (node (lf 92919001325703) (lf 97318524510375) (lf 999917328870719638) (lf 3539313)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 1071984270166769830) (lf 136349911810076)) (node (lf 972878684850667656) (lf 56630687899719) (lf 1990771) (lf 117660227125306)) (node (lf 10773348927599370633250) (lf 8781650092016033906830) (lf 3309861) (lf 10773348927599370633250))) (node (node (lf 11476885643) (lf 97318524526737) (lf 136903761928345) (lf 85771570872336)) (node (lf 14161436819) (lf 106115288719513) (lf 136904835670185) (lf 133051511095326)) (node (lf 837756402512576650) (lf 1646665) (lf 16712114389) (lf 131954281152576)) (node (lf 127005338443943) (lf 114912858284177) (lf 3350935) (lf 127005338443943))) (node (node (lf 43433863536651) (lf 8855234388183685070992) (lf 14967038159) (lf 136349106503696)) (node (lf 84023517438318590189256710) (lf 9150449853405433495704) (lf 1639370194458083372) (lf 1876131)) (node (lf 87421510402190) (lf 13893214411) (lf 942171) (lf 133054732320846)) (node (lf 12416589993) (lf 133605092909203) (lf 3342675) (lf 12416589993)))) (node (node (node (lf 9597689991) (lf 7315234859) (lf 122610110882003) (lf 3506535)) (node (lf 113811198828687) (lf 12416622771) (lf 1612345848116297766) (lf 95667980976156)) (node (lf 5972893719) (lf 680003) (lf 1974385) (lf 105565330604086)) (node (lf 6510092317) (lf 1504246261309063238) (lf 3514795) (lf 16643981408))) (node (node (lf 110512261177481) (lf 1071953480082866342) (lf 53332287348761) (lf 3342709)) (node (lf 3422740499) (lf 101167352037526) (lf 62129454243913) (lf 100066161770526)) (node (lf 50029859659787) (lf 127007486189767) (lf 133605898215603) (lf 126456320278586)) (node (lf 1417385) (lf 53331750412361) (lf 3440943) (lf 1417385))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 6241869907) (lf 100065222246416)) (node (lf 99516339658901) (lf 136901614297241) (lf 16040960227) (lf 12215148598)) (node (lf 121506572181645) (lf 13490512009) (lf 66528306077753) (lf 14362001475)) (node (lf 100617059360903) (lf 1080978823360118984) (lf 3547567) (lf 100617059360903))) (node (node (lf 81605370651179753903570950) (lf 102816619602099) (lf 6510288977) (lf 95667712540696)) (node (lf 87421443301511) (lf 102816351084699) (lf 1941709) (lf 16644333688)) (node (lf 122056462221454) (lf 113263389532298) (lf 16376496348) (lf 15369683030)) (node (lf 15637749897) (lf 7852433491) (lf 3490135) (lf 15637749897))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745468587) (lf 14832836821) (lf 3473761)) (node (lf 96216999387271) (lf 102816619585683) (lf 1089997568963535010) (lf 113259898847256)) (node (lf 118209782161559) (lf 102816283967642) (lf 15906480301) (lf 113261375242286)) (node (lf 2080579601) (lf 14027432139) (lf 1949918) (lf 827482))) (node (node (lf 11208351879) (lf 15906250925) (lf 118211661586583) (lf 3342701)) (node (lf 5435957263) (lf 1499191) (lf 131407277777063) (lf 117658213859356)) (node (lf 101715094446217) (lf 1745097) (lf 132507057856721) (lf 12214599734)) (node (lf 352291) (lf 122609439662223) (lf 3440927) (lf 133057014022256))) (node (node (lf 9597722763) (lf 62125695688749) (lf 66526963769369) (lf 3473785)) (node (lf 12013707411) (lf 66524816023607) (lf 132506789404841) (lf 117658348077086)) (node (lf 102814874558603) (lf 127008023109831) (lf 2007157) (lf 113262583201856)) (node (lf 1876149) (lf 62128917192781) (lf 3277107) (lf 1876149))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 1810525) (lf 117657408552976)) (node (lf 30238650343447) (lf 136902151184553) (lf 15235375275) (lf 1335363)) (node (lf 120956816359564) (lf 14564270217) (lf 136905641238713) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 3342667) (lf 8486285992611741450374)))) (node (node (node (lf 1204363) (lf 102816082649227) (lf 14832803989) (lf 3162467)) (node (lf 113811198713999) (lf 6863008549520194945170) (lf 958565) (lf 15369175064)) (node (lf 100615985488007) (lf 12953518256) (lf 16175194287) (lf 11677769774)) (node (lf 6509813777) (lf 14832771277) (lf 3227907) (lf 16241279066))) (node (node (lf 13356032135) (lf 1360113478899417102) (lf 999917878962176150) (lf 3457393)) (node (lf 114910844559501) (lf 1396146674501730326) (lf 1071984270166999238) (lf 126454307012636)) (node (lf 972861642219094152) (lf 1876181) (lf 1085498367919390896) (lf 105565599039546)) (node (lf 1400995) (lf 8781587041621250719886) (lf 3178789) (lf 1400995))) (node (node (lf 10403045515) (lf 62125695688721) (lf 119311441666201) (lf 3219847)) (node (lf 14161207443) (lf 101717107974297) (lf 136905372803273) (lf 15369224222)) (node (lf 837756402579759250) (lf 963883583378350214) (lf 136905641320629) (lf 12885729344)) (node (lf 56628540203047) (lf 132505178595533) (lf 3473719) (lf 56628540203047))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 14832803997) (lf 126453501706256)) (node (lf 30238650327047) (lf 9150449853405433594024) (lf 129757540335786) (lf 1335386)) (node (lf 122606218076311) (lf 50033081294923) (lf 136905574121656) (lf 15369617486)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3490127) (lf 12416524455)))) (node (node (node (lf 1105927) (lf 6862972516324592599178) (lf 1540279456911474710) (lf 3359079)) (node (lf 96217938911367) (lf 4094074931) (lf 2007269) (lf 136349643374616)) (node (lf 6715326495144419672198) (lf 12953518256) (lf 16040911055) (lf 133052584837166)) (node (lf 6509797401) (lf 14832738445) (lf 3350935) (lf 15435874400))) (node (node (lf 110511187370119) (lf 97318524477583) (lf 1777753) (lf 3178869)) (node (lf 936845489248256140) (lf 100617327796375) (lf 1071983720075411622) (lf 10603487262)) (node (lf 972878684850651272) (lf 56630687948871) (lf 134706483716307) (lf 12482986042)) (node (lf 1384611) (lf 1712209) (lf 3326245) (lf 1384611))) (node (node (lf 13624369291) (lf 132503030849709) (lf 1117012018962530504) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 136902151184567) (lf 8855486620552901755048) (lf 136350046027806)) (node (lf 86322065875085) (lf 14027399367) (lf 16712114357) (lf 133053792796736)) (node (lf 100616656707719) (lf 132505178595473) (lf 3375425) (lf 100616656707719))) (node (node (lf 25840603750407) (lf 1466419) (lf 14967038111) (lf 85772107743256)) (node (lf 87421443301523) (lf 9150449853405299277976) (lf 1974509) (lf 15436374118)) (node (lf 999886538786652302) (lf 113813212455051) (lf 942139) (lf 136353267253326)) (node (lf 11879653513) (lf 117661972979858) (lf 3359063) (lf 11879653513)))) (node (node (node (lf 10134560903) (lf 7315267629) (lf 119311441748167) (lf 3539303)) (node (lf 7600770206283894702214) (lf 12148170901) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 84122774184073) (lf 811075) (lf 1657386792527921232) (lf 12214362166)) (node (lf 4362280977) (lf 1504246261309063182) (lf 3547567) (lf 16108003440))) (node (node (lf 900812294115631238) (lf 1071953480082866318) (lf 66526426882121) (lf 3252619)) (node (lf 5570224147) (lf 100617260679318) (lf 66527500755017) (lf 102265185058846)) (node (lf 87421711769747) (lf 113812943986823) (lf 134156727894226) (lf 131953878499386)) (node (lf 1482921) (lf 62127843434569) (lf 3457327) (lf 1482921))) (node (node (lf 95118293049483) (lf 106114751783057) (lf 6241869899) (lf 102264245534736)) (node (lf 117108525703317) (lf 106115288703129) (lf 15906660555) (lf 12483584058)) (node (lf 86321998758028) (lf 14564335817) (lf 1693419988130267224) (lf 737347)) (node (lf 127005875364007) (lf 941365585509941392) (lf 3178821) (lf 127005875364007))) (node (node (lf 87420906365067) (lf 133602945179827) (lf 1585320401323098192) (lf 100065759117336)) (node (lf 100615985504407) (lf 12550815914) (lf 1941677) (lf 100067235512366)) (node (lf 2080612377) (lf 1679437) (lf 1999084) (lf 126458199326806)) (node (lf 1400875) (lf 14564368595) (lf 3539287) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a246c48d09e9 0x19823d5c24f04a2 0x1eae3d5865b049a 0xcc23d6c3c10739) (w 0xd5c1d847af86be 0x194430b47b1876a 0x1ed632285bc8f67 0x12ec3ce47b78c32)) (q (w 0x32c18047b98f2e 0x1ef61e883b08f77 0x190a2edc59f0bb5 0x191431647bf8c8a) (w 0x1f0e29287c18c86 0xcc23e2c485095d 0x19442dd47c7889e 0x190c32286048f93))) (q (q (w 0x1f3625d855e8f97 0x19023e7c6510c81 0x1f3424d87d18f66 0xf2c32b47d38976) (w 0x166c30d47d58da6 0x1f660f782ba8faf 0x1f3c2e547db857e 0x1f7e0f984da8fbb)) (q (w 0xcc23f0c6510c55 0x158a1e8c3d107aa 0x167c2d647e38f96 0x188e31f86228b5b) (w 0x16c60da84f50b62 0xc8c27a86230bc1 0x1f9610882428c47 0x1f323f3c1cf0459)))) (q (q (q (w 0x12ec12883cb0f86 0x1fa63e4862a8f87 0xc023f5c28905fd 0x1fbe14687ed8292) (w 0x1fc625081cb057d 0x19aa3f9c1050865 0x523fac191031a 0xaaa3fbc1b1051a)) (q (w 0x130429047f9858e 0xd7c21942498492 0x1f8430b44c186ae 0xa3a3fec51f0ff7) (w 0x13dc29547ff853a 0x178631f85e09003 0x722401c54b0a85 0x4040be480585be))) (q (q (w 0x202604e817a900f 0x4b2405c6eb0029 0x182c304480d85b2 0x17b631885ec901f) (w 0x17ba318c26d0629 0x20462e085ef8c16 0x52409c5990b99 0x5140a386ef8dde)) (q (w 0x1b8c00a48158e6e 0x1bce37980148dc7 0x50436fc6df0029 0x89c1894817827e) (w 0x201240dc5831033 0x112c3e3480585ca 0x16fe2cd85be8f8f 0x125440ec4970afd))))) (q (q (q (q (w 0x16842dd8230903f 0x544007814e8b43 0xcc437a8014829f 0x16ee32885ca82a3) (w 0x169c2e5c6450bf1 0x1bd632885f68bf3 0x204c2d348218c82 0x14942cf86349047)) (q (w 0x209e2de8230904b 0x170a414c6dd0029 0x172c2f5459f8b3e 0x20b612983129057) (w 0x180a417c1df057d 0x16742d548318dea 0x16ae0f981c88b3b 0x1c9c3a682c70f39))) (q (q (w 0x52c049817a9067 0x20de04e823e906b 0x16cc13d85910b8d 0x1df437581c88b23) (w 0x171e2ef83228b67 0x1bae0d781b105fd 0x1bae375881f1009 0x165e0da85970b6d)) (q (w 0x542dbc04f0485 0xc0c17f80d10566 0x3dc0bc477d8406 0x15c241dc1491073) (w 0x153c2d5483d8a96 0x6b42b88573092e 0x124424b85408b57 0xc0402a82fe907f)))) (q (q (q (w 0x1b7441d80149083 0x24c37146dd8e36 0x6b40d882be9087 0x52c0a486ee908b) (w 0x2126108823c908f 0x13b2421c8430e8d 0x152c2a0484b8422 0x213e24284ea909b)) (q (w 0x127a428c6510bd1 0x152c2b648538c32 0x16662cc885290ab 0x214e0ea84c70969) (w 0x173242bc7d70bf5 0x99c18945cd8f6a 0x216632285ea8f6b 0x127a42dc1df0485))) (q (q (w 0x16dc181485d8976 0x522dbc585041e 0x211400a485f8db6 0x103c0ac80e2908b) (w 0x1ba400a4861818a 0x218e14f80e28dd3 0x219624884970a7d 0x13620f3c1ad03cd)) (q (w 0x219e297852d06c2 0x21a624984970add 0x21ae07c82870575 0x21b61af83650a61) (w 0x13b2317c59b0c5d 0x10ec38c486f80ae 0x6fc17848718e12 0x14405842f185ea)))))) (q (q (q (q (q (w 0x4040bc42f58096 0x6f40e182ee90e7 0x1c940e7878a90eb 0x21e613b82fe90ef) (w 0x7ec1b5487b83fe 0x21fe14e830090fb 0x1622440c5cd0465 0x12e42b048838c9a)) (q (w 0x1afc046865e910b 0x21433448878e66 0x102c0714889908e 0x162c2c480069117) (w 0xd4e1ab83528b13 0x162e15787dd0ac9 0xd4e1da83530761 0x158a446c3d30661))) (q (q (w 0x73c250488f8596 0x6cc24884869123 0x224e04c817c890f 0x13c22cdc59b0b9d) (w 0x13aa44ac05500ae 0xf7a44bc1ff09e6 0xf7e296852f06c2 0x2266028805309e1)) (q (w 0x226e1e5824f0a49 0x17a244ec4f709d5 0x227e29287e18fc2 0x11ca450c5470af9) (w 0x13dc2be48a3881a 0x229e16386c0914b 0x10b63e380fb0859 0x186a454c1ed047d)))) (q (q (q (w 0x151c2bf459b8b36 0x160a455c4f30c37 0x131429548ad89e6 0x22c62068582915f) (w 0x126a459c5470ac5 0x92c33848b58972 0x8ac12688b78e2a 0x22de3d588b69173)) (q (w 0x186245dc6f50c55 0x101c19848bd8c8a 0x1d1c04c8842917f 0x1f3e3e785e89087) (w 0x14ac29781f909b1 0x230e1a484349183 0xc1a459c6411165 0x166c15748c584ee))) (q (q (w 0x7ec26b459b893e 0x15ca463c56d0ae2 0x20942e148c983f2 0xaec0f781e68b87) (w 0x344465c2bf104b 0x52466c10902f2 0x9d4189467b8cf6 0x1492467c1bf0386)) (q (w 0x10405948d18c5a 0x10603f80b704d6 0xc8c00388830bbd 0x234e3ff83109107) (w 0x5246ac05f02bd 0x8e418941b7836e 0xc440fa82f28473 0x1fc0bd42f38626))))) (q (q (q (q (w 0x2366240854091af 0xc1a46dc289057d 0x10242be48dd8512 0x70401e833091bf) (w 0x1c042bc870a807b 0x18ca471c14b11c3 0xa2418048e58c16 0x1fce3e387f291cf)) (q (w 0x15b2474c40d0a7d 0x15c226ac4d5089a 0x6d2475c56d03f6 0x15e43c645918b22) (w 0x213e288884e91db 0x220a477c2890a89 0x14fa478c36f06e2 0x130c29848f3890a))) (q (q (w 0xc8c2f085f291eb 0xf9c44143cd879a 0xa8417f45e187da 0x11d41a384348be7) (w 0x22a645482429107 0x239430448f78a36 0x23e6144854091cb 0x23ee1508303051d)) (q (w 0x23ec0ec84ff0391 0x12c429f85450542 0xd3c193835b07ee 0x23ee242858509d6) (w 0x239c47ec5790e01 0x12dc0f981e50e16 0x12142c286db095e 0x14fc2a8833091ff)))) (q (q (q (w 0x23fc47d84230682 0x13c41bd837900ae 0x12142c287110db6 0x85418148fb801e) (w 0x24062bc870111ff 0x1c2a481c3110e05 0x1fc0ba49019202 0x206640c8804920b)) (q (w 0x61409b80df0d39 0x12ec27b8714920f 0x242e40c83109213 0x13ec0e4490d8e06) (w 0x15c447588c7053a 0x1aec0c5870c921f 0x644486491188f2 0x1c4436d89110cfa))) (q (q (w 0x243623c86bb0e1a 0x19f2488c3c10a3d 0x6440c587031216 0x1b6c23b86bb0e1a) (w 0x5a423d490b8e22 0x244c47186ba9227 0x1874484849a91c7 0x240448588e29213)) (q (w 0x154429f48e3921a 0x150a485c4851203 0x9ac18a49138aa2 0x245e0c2869c922b) (w 0x246630984830935 0xc1a48dc2d50621 0x23843fb854509c2 0x2384068891291c3))))))) (q (q (q (q (q (q (w 0x238636d88e3002a 0x243c471c4070b01 0x1c4436d854d0a86 0x244e27082fe921f) (w 0xaf248ec8ef0512 0x23f248fc1d705b2 0x160247ec70b123a 0x2064483491d88ce)) (q (w 0x196c381844b0066 0x62c0c781910cfa 0x11dc35d87110db6 0x1bfa40cc8e10e1a) (w 0x9bc0e448fd91fa 0x13ec04280330172 0xf0c33e87150cb6 0x11fc07483b70782))) (q (q (w 0x182c2fe86090832 0xcdc38886db1212 0x241e2a8891d0506 0x19f448ec0330259) (w 0x6940d180e50cb6 0xc442fe87030832 0x1ffc14f89090c16 0x150c2408907051e)) (q (w 0x1b6c23d85510a7e 0x1c1c38483370016 0x1c6443888fd054e 0x243c48688190e1a) (w 0x2066485871311c2 0x126a470c5130b0d 0x149c2b647fd8ffa 0x12ec1e087fc91fb)))) (q (q (q (w 0x17f630585fc920f 0xc52484c2150fed 0x1f0428f4805900a 0x1c4c38a84bb0f9a) (w 0x174e2ee85d2921b 0x1776215802d085d 0x154429f84dd0b0d 0xf0448648199032)) (q (w 0x239423f490d8e2a 0x7ec18a48e58a3e 0x5f400e812e921f 0x174c158492181fa) (w 0x17741a8842a9247 0x249e1e08522924b 0xae415d802b03cd 0x24ae27e83309253))) (q (q (w 0x105240cc7111032 0xf0419b851f1176 0x183c32685de925b 0xc4c38145df8646) (w 0x10042c0492f8322 0x1c4427e83310806 0x12ec24d48199032 0x19f413888049263)) (q (w 0x63c0c587030cb6 0x201638886db0322 0x12c2499c1ef0ae5 0xbc1a7493583b2) (w 0x24e625789378962 0x24ee0ed834b096d 0x1f7e25787df096d 0x15fa49ec4c30ad9))))) (q (q (q (q (w 0x250640c893f8a96 0x24624a1c54b0af9 0x17842c984bd0c02 0xdc41f68019000e) (w 0x1eb41d084150832 0x194430e85e90bee 0x11fc30486030c16 0x11fa25ec3c1066e)) (q (w 0xc8a418c4191062 0x120429f49198bc6 0x117c3d649458a8e 0x180c2f5847f128f) (w 0x185c30c86510c8a 0x87c46849498782 0x190c27a864511a3 0x19342af890d0c42))) (q (q (w 0x120c29f860f0a8e 0x1c3c36c87050902 0xf0438984bb0a6a 0x119c2be44f58e2a) (w 0x1944301847f0c43 0x126c3e986170a8e 0x1c541e087130976 0x1f3423388a08c87)) (q (w 0x1916301864108fe 0x1f4e2bf853905fd 0x15e4380821509de 0x41407d801506f2) (w 0x13d43218333086a 0x1c1c492843708b6 0x206436d870d11c2 0x1c64388833106fe)))) (q (q (q (w 0x13d432148a19282 0x238427ac707066e 0xdfc389881910e2 0x228438687090e32) (w 0x250438883310e16 0x188e10f86228c87 0x147c29284450886 0x1c3c382862b0c8a)) (q (w 0x1f2c2af46458976 0x15fc233854708fe 0x1c4c1e084bb0b06 0x85427648a18e2a) (w 0x41407d801506f2 0x120c24d83330862 0xc8c2f186010c26 0x111c22284430cfa))) (q (q (w 0x15e438088a1086e 0x1c3c36d86d90e0a 0x194430b84bb0a6a 0xdfc38a83c10c8a) (w 0x1c34383870b0e26 0xc8e2c2871908ea 0x1aec2c18471122d 0x1c4c43884f508f2)) (q (w 0xc8c384871906fe 0xcc44a086430e1a 0x14ba191c8190e22 0x3ec33e437987b2) (w 0x13d621b8447085e 0x23c22f1c5090b0d 0x12fc00d83ed07ce 0x126c250839d082a)))))) (q (q (q (q (q (w 0x194430e85e90bee 0x20c430486030c16 0x160a00dc33708fe 0x20644a088c1071e) (w 0xc8c28487110662 0x1c0c138865a8647 0xab225fc191031e 0x142446045e981e2)) (q (w 0x13a402c837c8bef 0x24c438a460989d6 0x216430c460b8e26 0x1c14310801a8c2f) (w 0x219a30cc70f0db2 0x1c4440284bf037a 0xc8c2a8857e897f 0x50c18043239032))) (q (q (w 0x190e233847e8c43 0xc8a322c3370f59 0xe242c146519216 0x1c4432883310db7) (w 0x144440c848509d2 0x130c29543238646 0x5e4027817c8ca3 0x208420a48058b0a)) (q (w 0xaec01582b890b3 0x242e16b85709143 0xa4a431c0c710c5 0x6b40f242938362) (w 0x156624b855883cb 0x85a148c1b10521 0x6b40f44217835e 0xa3e0d8828e83d3)))) (q (q (q (w 0x136a26bc49309ad 0x124c26c44db8926 0x1ffe0d887fe89b3 0x152245bc309116d) (w 0xc6c1b94549891e 0x69e0d3820086e7 0xfba100c1a904f5 0x6ac241427b863a)) (q (w 0xfbe23a88c28357 0x234a241c103123d 0xc6c47848c38362 0x178618e85e091a7) (w 0x6a3bec1b90ef9 0x164c003401b8876 0x16562ca80068b27 0x1a2c6c58d000d))) (q (q (w 0x16bc0da40078b1e 0x6d62da81b48b1f 0x16e22d7c64d0c1d 0x193c2e245b58c9a) (w 0x1636327858c8b73 0x1842003c63f000d 0x18042c945c58c52 0x180630089188b27)) (q (w 0x522cac5d50b29 0x6ec00a41ad835a 0x6ce0d980148377 0x520d7c1af0029) (w 0x6e400a41b18362 0x175637380148373 0x52307c6b90029 0x1bec00a46118dee))))) (q (q (q (q (w 0x18fe37c80148c53 0x52326c69b0029 0x196400a464f8dfa 0x3600681c8802b) (w 0x722008c0110391 0xc7c0d540138026 0x15443741ab8912 0x10fc21c86008393)) (q (w 0x196642c87cc8913 0x6c234dc02103cd 0x232a35cc011001a 0xc02373c00b019e) (w 0x164c2e446f781a6 0x158c41084168b93 0x1bee20088e88df3 0x1bf62a084030a89))) (q (q (w 0x1f7a42cc50b0b0d 0x11c0b0486f8666 0x6ca474c14102f6 0xfda478c10f0212) (w 0x3541fb4917819e 0x4c006885e9233 0x9dc46c491f8022 0xa2c08482ba91b3)) (q (w 0x252e1a6885e9283 0x247a37cc0e90df1 0x253638882e105ce 0x253e28f87e10739) (w 0x1c4a4a8c6eb0621 0x9c0d649538fbe 0x1be616586f892ab 0x5f24abc4f70c11)))) (q (q (q (w 0xcdc4a94959810a 0x5f24a9c7110666 0x914292495b81ca 0x1594160855d062a) (w 0x19042af862b0c82 0x257616982748abb 0x382373c0d50dcd 0x257e0b38165018a)) (q (w 0x13a24b0c0290869 0xedc30c49638712 0x121429b87131182 0x206438c87110902) (w 0x247a30cc5090646 0xe3c452491f8e22 0x142424285371182 0x259e233858292cb))) (q (q (w 0x1c4c242851112a5 0xc8c1f28415066e 0x8544a587de92d3 0x1c4442784850a22) (w 0x252e19183f51032 0x22942638553123d 0xe2410588c10a56 0x182427484eb070e)) (q (w 0x25ae28488190e22 0xcc24b6c80f08fd 0x160c4b7c46f08e2 0x25c638881850d3a) (w 0x16c24b9c5750e15 0x149410f829903d6 0x1f3425d88e50aca 0x237e20388de8b63)))))))) (q (q (q (q (q (q (q (w 0x12ba4bac1a30cf9 0x13161a0850b098a 0x18224bbc2710625 0xb7c48f4979864a) (w 0x14aa4bec2e512f7 0x14b24bfc35b06ae 0x10ca4c0c52f06c2 0x14443e249838202)) (q (w 0x261624284e88f8b 0x21bc3d649878a22 0x13a4304836d064a 0x21be1cd8511090a) (w 0x26262b282990a91 0x262e2a883f10a7d 0x15024c4c9890abd 0x263e13f898d8aa6))) (q (q (w 0xe7402280190b29 0x2fc13d85f50742 0x240a05fc4150832 0x1141b9427b833a) (w 0x2ca2fac3a1073a 0x25f433e4903871a 0x6740cb827b0e06 0x2006284880084f7)) (q (w 0x147c29283850c45 0xd9421543858976 0x188e19183410f8a 0x161a4bec05d02c9) (w 0x12e43e249918a22 0x105428f83331327 0x180c30386f50c5e 0x12dc1ad84b0932b)))) (q (q (q (w 0x1f8e3f1847e932f 0x160a4ccc4f30af9 0xf0438a899b89ee 0x22d645a8800933b) (w 0x120400dc01b0e25 0x259c4ce86091322 0x1c14387850909ee 0xc94385839b0db2)) (q (w 0x11fc3e58988933f 0xf9e2ba845d07ce 0x196449685471331 0x6ac2d7863707ce) (w 0xcdc25d89490936 0x1c541e089910e26 0x15d438b8323133e 0x18644b543e78e16))) (q (q (w 0x1c641cd899f0b5f 0x15e438088710e12 0x186638585750e2e 0xe7431bc45f08fd) (w 0x17ec2e585ed0c0a 0xcdc3894659882a 0x1c541e086591322 0x1c641f383e50c32)) (q (w 0xf9e38588710e12 0x259c24084850035 0x1b64382870f0c12 0x6e2c2870b0736) (w 0x76c42f890911f5 0x265c141828d123e 0xc8c2c284850a8a 0x12ec4a287fc8c33))))) (q (q (q (q (w 0x1864389890d066e 0x13cc27b84ff0e2a 0xc8c192899d0036 0x14dc4bc896a8037) (w 0x4a30cc4f7114a 0xfdc27f80d5131a 0x133419283270c12 0x1c4c24287c512a6)) (q (w 0xf0432c8333066e 0x6c1f286190e2a 0xe6c38883e70b0a 0x1c0443887090e32) (w 0x1c2c2ba87170af2 0x21bc2bd853e8037 0xdbc32243e7890a 0x21441f38713097a))) (q (q (w 0x1c541e0847f0c06 0x1c1438787110bc6 0x1c5c43887090db2 0x6c233870b0aea) (w 0x26141c4860887cf 0x13cc4ca44bd890a 0xcdc3898511097a 0x1c541e0847f0cb2)) (q (w 0xe6c1f383e50bc6 0x15d438b88710e12 0xf9e00d84670e16 0x1f2e18085390afd) (w 0xc9c23986090286 0x13dc2d787fd864a 0x12ba2d7c70b0736 0x24242708713068a)))) (q (q (q (w 0xc0c18084b90976 0x11cc279814311ca 0x25a419283270ffa 0xf0423f86030dea) (w 0x161423d85af0e2a 0x1c5c00d846707ce 0x1c2c2bc85750e02 0x1c641cd870910e2)) (q (w 0xf9e1a684328037 0x16be1e088010e29 0x26223fec97f0855 0x189c31e848d0642) (w 0x87c0f582990b2e 0x1efc29287cd0aca 0x239430386050c5e 0x200210fc4bb08fe))) (q (q (w 0xab214cc35f06ca 0x1ff2313c5d304ee 0x18f628484f70532 0xf0436c870f043d) (w 0x26223fec7150e26 0x1804316863b0f7e 0x87c2358469070a 0xdbc2ef43858976)) (q (w 0x12ec483894f0356 0xccc45684698782 0x10dc221842b08d7 0x1c4c38a83c1070a) (w 0xc8c31183550c7a 0x1c2c36c87050e1e 0x142430c45df8e2e 0x123445e88d08c33)))))) (q (q (q (q (q (w 0x20642c1448d8c16 0x1c2c2ba87170c17 0x154c14185408c47 0x133427f891f10df) (w 0x14441a087c50c12 0x25f2438c325090a 0x63c34e865b028e 0x1c0427f827b84f6)) (q (w 0x160c08086bb0af2 0x10cc3f988ad90be 0x15d438b83f50e22 0x111c33e84370e16) (w 0x13bc02b830691a3 0x15f410a85370a76 0xd0c234885f09e6 0xe1422188d10666))) (q (q (w 0xc941aa88710e26 0x186438a83c10c46 0x1c1438785df07ea 0x6c38c839b0db2) (w 0x15d438b85790e02 0x41445645df8e16 0x1866223867d01f6 0x64409a86eb0e05)) (q (w 0x188e2bc8701006e 0x13fc311827b10bd 0x182213dc5790e02 0xfd413d857d0a6e) (w 0x11dc35d85850862 0x1c2c2ba8717064a 0x19f430c846b0736 0xe1421b8443088e)))) (q (q (q (w 0x182c1aa88710e26 0x177c4cd87150782 0xe6c36c87050e1e 0x1c5c2bc87010e32) (w 0x9ee00d870b0aea 0x25ac1f889650661 0xd5627b87110646 0xe1630485370afd)) (q (w 0xd54192846b8c7a 0x1aea1aac50909ee 0x10cc33e8101030a 0x11c421b84470d3a) (w 0xfc43898331043e 0x1c3c38883231296 0x119c38b87190db2 0x51c18145df8e2a))) (q (q (w 0x217c30cc2150c17 0x10ac33e83f50fe6 0x1c4c10f8437088e 0xc94193887108e6) (w 0x1b6438787110bbe 0xd5438a84670e32 0x6ac24645df8e2e 0x11a430086130c4a)) (q (w 0x12ec222844306fe 0xfc438987fd0662 0x1c3c38883231296 0x15e438087190e0a) (w 0x1c541e085750e2e 0x217c1fa84f488d3 0xd0c23987fd0c32 0x11a4192832710e2))))) (q (q (q (q (w 0x1c541e085df0666 0x1c0438c839b06aa 0x1c2c2ba87170af2 0xd5613d84670036) (w 0x15d438b881912e1 0xd5423b86bb0e16 0x13dc25f44698036 0x3ec42f448d90e2)) (q (w 0x36406b44bf820a 0xd0c42f87f7028a 0x111c33e84bf0862 0x1c541e0821f086e) (w 0x1c6436c870f091a 0x11dc35d858508ce 0x15d438b88710e26 0x11cc30c839b0036))) (q (q (w 0x9ec2348327064a 0x1c2c2bc870106aa 0x111c311867c891b 0x13fc38a83c1043e) (w 0x107442f838509ee 0x186424683f5084a 0xc9c43884730e26 0x11dc35d8469064a)) (q (w 0x9ec23383550b0a 0x15e42ba87010e2e 0x1b64387801b0e16 0xaea00dc7190736) (w 0x3c1fb421f81a2 0xcdc20a427b86fa 0xe16105830286ab 0x38a234c2890571)))) (q (q (q (w 0x123609a81370186 0x1c3225fc9930a49 0x9c418a401b8036 0x177e3f0852289eb) (w 0x12c4257802f03c9 0xaf414e82928c47 0x43c0f18625857e 0x1a7626783308c7b)) (q (w 0x1b6622684490661 0x24e2387c4c9095d 0xcc238ac4af06b2 0x1eba38cc45508a6) (w 0x160a3d7c407071e 0x155c2c047fd89fe 0xc0c068829090bf 0x121a456c2ff10e3))) (q (q (w 0x16542f348d18a22 0x179e14382be8b2b 0x15ca47dc2d10ae1 0x1424268852d03ea) (w 0xe409a490789ee 0x24b625c8800921b 0x1bfa4a2c9750e05 0x141c2c146ff81d2)) (q (w 0x16be1db85ae9293 0xc8a38bc9730e2d 0x14441ac8715083e 0x23ea20fc7c5090a) (w 0x82c17f48fb8a9e 0x206425e89429297 0xcc240cc5110992 0xa0c2a1494f871e))))))) (q (q (q (q (q (q (w 0x13f42bf49538a9e 0x152c38886d912cb 0x126a388c7170036 0x15042fd84810fae) (w 0xfdc19b80d5082a 0xc8c38983e507fe 0xe6c25c83651032 0x2066384854b086e)) (q (w 0x115433e82890dfd 0x20c41f283230a86 0x15e432c870108ba 0x16bc3898337086e) (w 0x1c341cd8819083e 0x1c2438b801b0a96 0x2512191c70b0e22 0x107e48f894d05c6))) (q (q (w 0xc841f4859506e5 0x2fc20a80450032 0x214437a87ad0742 0xf0423f88310c06) (w 0xc8603180b08033 0x1c3449f84ff083d 0xc8c2a5857111d6 0x15fa00dc01b0e2e)) (q (w 0xdce2a5832389ee 0xfa629f89190a81 0x1c1a20fc1f909ad 0x85a2cac01b11c2) (w 0x155446345af8446 0x13fc2bf4659864e 0x13ec134852e8dff 0x1c2628b85868e03)))) (q (q (q (w 0xdec27880510761 0x237c22b470b8a26 0x11ca388c4f70532 0xedc4964713864e) (w 0x206616b83108e2f 0xc4418982650dd5 0x247e1ad83aa9233 0x24b61fa810d085d)) (q (w 0x22323dec3750f79 0xfd421743cf879e 0xa6446f8330911b 0xcac22b48df89ee) (w 0xa341834945864a 0x9ac132897a929b 0x62c33e892f0622 0x644381818f0cb6))) (q (q (w 0x1806300863a8cb7 0x165423c865b0d75 0x6e386801b0e0e 0x220a2cac4750b0d) (w 0x1f7a31dc0d30196 0x160a32dc4af06ca 0xcf4387467d8a02 0xe44198470f8a2e)) (q (w 0x24be14d85609107 0xc024b3c7c71305 0x4240bc49698fee 0x25c62a9858092d7) (w 0x5f24b9c5530afd 0x12143ef497581fe 0xac06781ac92f3 0x25f609f882892f7))))) (q (q (q (q (w 0xc1a4bfc19d0e4d 0x121427849838422 0x25f60a0897c930b 0xc1a4c9c19b0e4d) (w 0x444144995842a 0x266600687290026 0x267620483ff0a7d 0xc0a4cfc0870481)) (q (w 0x12144ce49a18422 0x269612b823e9347 0x90a4d3c3ff07ed 0x12c24d4c8f703d2) (w 0xffc48b49ab83aa 0x26b614182fe922f 0x13c4275838b06f9 0x18063008988935f))) (q (q (w 0xc524c4c7291331 0xc424ccc26b05ca 0x99418949b185be 0x1c942bc871a9367) (w 0x26de1468300936b 0x26e62b287d1093d 0x26ee0b280c502cd 0x1f324dec1f303d1)) (q (w 0xd9419849bf8f7e 0x121428889a30e2a 0xa0c2a785409383 0x27160ea823c9387) (w 0x271e18180d105fd 0x272616f82e51311 0xeec1ce83810a3d 0x1ecc315861d0bde)))) (q (q (q (w 0x272e0cd86988703 0x27361a480890759 0x10ca4e7c2a10521 0x162a4e8c42b12f6) (w 0x12bc25b84b90396 0x33401281b093a7 0x6f412b886693ab 0x170e2e1823090cf)) (q (w 0x6c24ebc1110de5 0xa8414749d9819a 0xd424edc5450a7e 0x277621a842f06b2) (w 0x90a4efc1df0579 0x1bba4f0c1af035a 0x7924f1c1110216 0x79625784b703e6))) (q (q (w 0x10ca4f2c1a30d15 0xfbe1a483ef07fe 0x92c3cc83d70cd5 0xd040f243ff849a) (w 0x27a61a684b693cf 0x16be27885af09d1 0x19ea4f5c10b02f1 0x12da4f6c6890216)) (q (w 0xa4c15d4347868e 0x18940f381bf03de 0x15fc1ca847293df 0x21a43d149f18b02) (w 0x27d6150857e93e7 0x27de1b2835b0865 0x27e62eb85bb0555 0x189230dc61b0ac5)))))) (q (q (q (q (q (w 0x12da4f7c9ef004e 0x10ca4fdc0270052 0x73c3cb49fd8682 0x28062a1879a93ff) (w 0x280e07b80fd0ddd 0x14aa47cc54b11f1 0xfa2267c50d099e 0x26742a589650db2)) (q (w 0x259424a893e92cb 0x124c37f86b892cb 0x15c4475856d053a 0x150429f80d512ca) (w 0xe2c27849658a96 0x1ec32b438b89d6 0x1bc3324a0580e2 0xe82503ca050d8a))) (q (q (w 0x27fc3934a09866e 0x282e078841693ff 0x1982506c0650175 0x1d343608a0f831e) (w 0x284e0fa856e9423 0x13ee28484fb09d5 0x285605d87f51421 0x17aa50bc3c1073d)) (q (w 0xcdc32285998b32 0x1d1c03d86c09433 0x13cc2ef87ac9437 0xf0427884eb06da) (w 0x19cc12f87568bbf 0x440068628943b 0x94c35c4a1f8f42 0x3436f4a2184b2)))) (q (q (q (w 0x5f2511c73b0022 0x7a2512c0fd012e 0x8ee11f823b0a32 0x340d781ad0479) (w 0x13c4aa4a278022 0x288a4aac23f047a 0x11e44494a238026 0x28a60a583029127)) (q (w 0x289a515c9c712a9 0x28ac1814a278026 0x183a516c2031457 0x4c367800d0022) (w 0x10342ac4a2f8d9e 0x28ce2c18a318afe 0x3400880130dc5 0x40c15f4a358ea2))) (q (q (w 0x25c3714a3783ba 0x28ee287823c9473 0x6ba51cc0911471 0x143c1208205012e) (w 0x1d32102c2571476 0x28f623b87490876 0x5f4449809d03cd 0x5240a586e2947f)) (q (w 0xa7415982ee9483 0x265c1a742b383de 0x291624284b69487 0x291e3a983370e91) (w 0x8f2524c4850961 0x1ff2525c1f503de 0x1272518c4ff1462 0x10041fb4a4d8f66))))) (q (q (q (q (w 0x11dc2c08543149f 0x1566458855894a3 0xafa458c037025d 0x11cc2be4a5381a2) (w 0x125c196832f092a 0x140c287886694ab 0x295e27f84ea90cf 0xc0a52cc515040e)) (q (w 0x144425a4a5b8406 0x297e14e82fe94bb 0x29861e183cb0ee5 0x1ce40a581490de5) (w 0x29963df861a94c7 0x27aa533c4f70a59 0xfd44ee4a69827e 0x11dc0a489ea94d7))) (q (q (w 0x22c048801493d7 0x234c1cf4a6d812e 0xb84173800c91a7 0x29c628a89ae94df) (w 0x44c03f80851089 0x29d6104830294e7 0x52c0bd80510605 0x29e6270857e94ef)) (q (w 0x27560bd89d50601 0x2c405c839300d5 0x275653b89d494f7 0x222e09a888b0259) (w 0x297a53ec0fd006a 0x3dc0ba4a7f8422 0x8445384a818292 0x1f9628a87e494e3)))) (q (q (q (w 0x20c2541c21109e1 0xb9c18a4831887a 0x26dc0698542950b 0x29fe53f8310950f) (w 0x2a264fd81e10481 0x183a4cfc1d3133d 0xc2a545c0870102 0x149c1ee49f993f2)) (q (w 0x902293c39106c2 0x1614546c0250056 0xaf415c89d9151f 0x253e206894e9523) (w 0xf8a4d2c5151349 0xc021f0c3e1064a 0xf8e15085f300aa 0x2a4e04180890c1d))) (q (q (w 0x93454ac4bb0a41 0x9a41378a2e952f 0x2a6e29c84869533 0xe7254ec03b025d) (w 0x1b22415c4151056 0x22ba54fc6d50aea 0x253c2c148af8a16 0x142c296494f8afe)) (q (w 0x6943604aa18986 0xf6c32b86cb04ce 0x2a9628489809547 0x1b22551c5031546) (w 0x2aa635f8aa78af2 0x1b3c2818aa3129d 0x14cc28584d89547 0x155c2bf4aab8a5e))))))))) (q (q (q (q (q (q (q (q (w 0x2002557c4f7155b 0x134436789070f5e 0x2ac65578a2f1336 0xcc2559c5770da9) (w 0x1b644d34ab587b6 0x2ae61b284da956f 0x1f122b5c56b03f6 0x261a55dc36506b2)) (q (w 0x1afa55ec37509fa 0xdec27889090af2 0x14441f986c90c1e 0x188a1f9c4850dfa) (w 0x14440de820709b6 0xcc41f98900957f 0x1b3c1a5833d157a 0x12f42c1433d890a))) (q (q (w 0xfce288833d09c6 0x177a271c8110461 0xc3c36586c1049a 0x7bc0f681d50d76) (w 0x13dc27f86d3145e 0x9ec29f85450542 0xccc1938341132e 0xe2c275833d0d8a)) (q (w 0x9ee242851107e6 0xdf4004898b069d 0xfcc1c5827b0662 0xcf424285110d9e) (w 0x24ac242898a84f7 0xfce13d89870d9e 0x147c1df83bb0c01 0x17ec37a862f0c82)))) (q (q (q (w 0x4cc33c8441082a 0x14fc0fd83e5080a 0x13dc2a886d309b6 0xb449583f91346) (w 0x24e41a784b90046 0x1b0c36783f30d8e 0x121428885350d9a 0x1b5c19e86c50666)) (q (w 0x8e13d898709e6 0x8b450382450169 0xf0c36543bb8466 0x2d432b8a050742) (w 0x28bc4c78622816b 0x17042f780b503da 0x84c02586bb0776 0x88c36283331132))) (q (q (w 0x9ec27881ff130e 0xcf41ae835b06ae 0x144401189970396 0x110437c40b5890a) (w 0x25ec06481330cf2 0x16bc146854507ca 0x7bc0ec81d50d7a 0x261c1118553145e)) (q (w 0x151c242851109e2 0x1b1c05a860f07d2 0xd041a2835d132e 0x9ec011832706b2) (w 0x8e24285110dae 0x8c05ac48512c9 0x7944c78a2e8047 0x7cc0048213041a))))) (q (q (q (q (w 0x1f142428511096e 0x78410b40c98046 0x150406a82830c1e 0x12dc0e185530a7e) (w 0x14440648023090a 0x28bc1058aa88193 0x144425b81f30192 0x32601187c5090a)) (q (w 0x2aa2106caa30a5d 0x28bc2a985410506 0x1f1425b81f309fe 0x121406484eb0046) (w 0x16141d740238a22 0x143429840c9875a 0x10ec220868c84f7 0x1a5c21e879c867b))) (q (q (w 0x111c3444345867a 0xb4c18a43ad8ef6 0x424529896a875f 0x14ec06a82928777) (w 0xeb43c142938542 0x146442d4345868a 0x10ac1ad8924875b 0xfce129830e877f)) (q (w 0x161a1fcc0510479 0x22ac2b044478a2a 0xfe61fc82408b5f 0x177e1368267145d) (w 0x1aee17382e1145d 0x902366c0230da9 0xc0237cc1f903e6 0x83c4ec42818502)))) (q (q (q (w 0xc42408c3010606 0xd7401f485b85d2 0x195c0d286ca9203 0x13f42c147f58fea) (w 0x994135898892f7 0x294e06e8136940b 0x2a8e07b80fd1051 0x13641b28369026d)) (q (w 0xc94195845889b3 0x10862108916957b 0x1942425c5151095 0xb544e446518a16) (w 0x27263fa8a10922f 0x2a8a508c08d1525 0x142c4294a9381fe 0x273623a89cc90a7))) (q (q (w 0x133a35cc0130d71 0x11d41f744cf87a6 0x271628c89c487df 0x219a551c0fd12b1) (w 0x81c4d24867838a 0x299e2848a669583 0x28c21a3c517068d 0xcbc32c4a318386)) (q (w 0x18f6005863c8cb3 0x259a4d4c51b1351 0x5a450a496788ee 0x28fe23c8a3e942b) (w 0x10253ec1bf14f9 0xa3454340418012 0x29f60058a7c950f 0x25e225ec5110979)))))) (q (q (q (q (q (w 0x1c41d049798a22 0x288a561c3370786 0x944b04a238e76 0x1f14242893692c3) (w 0xbc25489bc926f 0x2b16166830e8953 0x6aa563c337093d 0xe1c1be4ac98c2a)) (q (w 0x2b3624a86089597 0x2b462488acf865a 0x2b4e24984950a59 0x25aa56ac54b0add) (w 0xa2c15f4ad7827e 0x65c3514ad98212 0x2b7630b83a095b7 0x2b7e258899709b5))) (q (q (w 0x25aa570c0cf0a89 0x5ea084c109043e 0x1bec1f4421f8282 0x2b8e07f81788df7) (w 0x13ac2748059042d 0x2b9e19a85e095cb 0x2ba633583c50ed9 0x2bae04d80950c1d)) (q (w 0x193a576c01313c1 0x1e8c00680110026 0x290e52184b695df 0xd4e004837b06a5) (w 0x832578c2111455 0x13dc519420d8a06 0x2bd608382ba95e7 0xbfa57bc4e10a59)))) (q (q (q (w 0x4c0d94af98446 0x2bee248800d0022 0x6b257ec27d0d71 0x9641874aff8026) (w 0xc0c02b814c9603 0x17cc2b84b03938e 0x135c1b0891e960b 0x247e25d856089af)) (q (w 0x2c1e10885151455 0x8fa584c5fd0835 0x21c1214b0b84c6 0x13b446884ee961b) (w 0x11a401582ba91a3 0x2bf415d4b0f8512 0x28c2588c02b03ae 0xaf2589c20b0fd6))) (q (q (w 0x15ca58ac027004a 0x32258bc36106be 0x14542784b19867e 0x2c760ef82b89637) (w 0x162a05fc337017d 0x2c7e165844101d2 0x2c8652f8a4b15f5 0xb6e16882db15f5)) (q (w 0x27b2591c2ed0ae1 0x19ea4f6c4130222 0x3434780110026 0x74415e468f8d1e) (w 0x80c4e34b2585b2 0x4c00681ae964f 0x4400686e89653 0x1c823b7c76f0026))))) (q (q (q (q (w 0x14ba595c771039e 0x1edc1184b2d929e 0x15fc294856e8f6f 0x6bc44e4b2f861e) (w 0x2bec0098011001a 0x18c459784970aae 0x2cbe284830f04ce 0x6bc598c5091139)) (q (w 0x2cbc17082e715f6 0x2ccc40e800c9667 0x13dc59782e705c2 0x2ccc40e80109667) (w 0x2cbc17082e709ee 0x2ccc40e80129667 0x2cbc17382e109ee 0x15fc2b38a66903b))) (q (q (w 0x13dc40e8267165e 0x166e0e7859a8acf 0x44009800d0de5 0x66c0cb8652903b) (w 0x61c0c5866a965f 0x2cd600880149667 0x287a40ec7951039 0xf5c13d4a1f8026)) (q (w 0x2cde03d83a284f7 0x236259cc0f1055d 0x15843fc849d0a8e 0x23663df8813117a) (w 0x1faa52bc20b14ad 0x2c4415e4b3b8416 0x9e613c82b09623 0x6b259ec5530f35)))) (q (q (q (w 0xaec01583e30f76 0xf8e15082a50572 0x2cf259fc5790f09 0x15b259ec7850aea) (w 0x1d525a0c4970926 0x9ca45cc8b90f56 0x97c189427383ea 0x73c2d0855c9687)) (q (w 0xa242a1455d8976 0x2c2e0458b0a8b43 0x2d162bc82110e85 0x2da5a3c5790ef1) (w 0x5d2114c229044e 0x202a5a4c09701fa 0x5e25a5c17b0282 0x2d360a189d593aa))) (q (q (w 0x2d3e25886f915bd 0x165e16482c30b2d 0x265c1984b51848e 0x20e609f883896a7) (w 0x290a5aac213047d 0x50446b4b5793f6 0x13e41ba84ec96b3 0x3dc09f817496b7)) (q (w 0x151437e83f696bb 0x2d7e0f681e88dfb 0x16ca5b0c50f0b0d 0xc4c4d8825904a6) (w 0x2d961ab834e96c7 0x12da5b3c0ef0b11 0x22121d3c241074e 0xd8c29848858a8e))))))) (q (q (q (q (q (q (w 0x2d1c39a436386d2 0x2da62008472968f 0x1c624dec0271379 0x6743bd4b6b89fa) (w 0x2dbe2a5858096db 0x2cb25b8c2a50b01 0x13fc49f4b2d9302 0x5ac0758b6696e7)) (q (w 0x2dd6222847e96cf 0x15225bbc06d0461 0x6ac22185c50c72 0x152624e85610aca) (w 0x164e03b80730b25 0x152206ac0d5051d 0x16ec3eb8641125e 0x14ba2a4c2ab0b9e))) (q (q (w 0x2d4a2e2c4f70a12 0x18e628884850aa2 0x13b2497c4851485 0x1a725a9c221044e) (w 0x141629785310a0a 0x14141ecc3d91569 0xfe454689d88a0b 0x1a760ef89df0572)) (q (w 0x2a42546c2a50afd 0xd9420f4a9187f2 0x25ba20fc83d15aa 0x20f456a8b6f06ca) (w 0x24d60fd8934956b 0x22ba5bcc485131d 0x13f431c48af87b6 0x2dee1678a528c73)))) (q (q (q (w 0x182a2e4c5c90401 0x884181460b841e 0x440d682be96fb 0x2dfe57e8013001a) (w 0xc0a5c0c4c704f5 0xc7420d4b838446 0x3042e44b858632 0x25447b40c18352)) (q (w 0x172619b88908353 0x2c324d3c0d3134d 0x14f44b24b0d8422 0x2e1e04d82428a7b) (w 0x19c25c4c369007d 0x19c653086650782 0x15bc203836508b1 0x95411f4a618ae2))) (q (q (w 0x13ee10584fa9717 0x2e3612d81d10481 0x15c2594c0111651 0x1cb25c7c55705c6) (w 0x15d43ab472d8aea 0x2e4e2a589f09723 0x1b525cac54b07d1 0x15d43cd4b978aea)) (q (w 0x2e6e4758afa9733 0x5325cec54b109a 0x1e125cfc0130022 0x15d43d34ba19732) (w 0x15d430c86289747 0x19f633e8330974b 0x2e9e41e84531725 0x2dfa5c8cb910e95))))) (q (q (q (q (w 0x15fa5d4c2d9059e 0x2ea415d43e387c6 0x70c11188709753 0x287e3d08a1e90e3) (w 0x161457d8b2909d5 0x1ae45b588ea9757 0x2eb624a854b0506 0x2ebe3d385750f19)) (q (w 0x2ec63b585750ee9 0x17125d9c5750e95 0x9344934bb5876e 0x2ede0d682b8924f) (w 0x2c425dcc00d0022 0x2c4616e88690206 0x28ca5ddc41308f5 0xc0435c82891706))) (q (q (w 0x10440714bbd903e 0x14e427840e3818a 0xbfc4e38b030522 0x13c0a64b038b0a) (w 0x2f061a88430977f 0x13fc1058b030afd 0x2ca45cf83069607 0x8cc2e687f8973f)) (q (w 0xa2459d8ba89787 0x2ea25e3c107178b 0x15e439c4bc995fa 0xf5c4004bcb8f0a) (w 0x2f3e2bc8668979b 0x282224fc7b7093d 0x2ac2271c1cf09c6 0x91412686d3041a)))) (q (q (q (w 0x12042e4420d8b0a 0x1cbc2bc874a9563 0x21a64348ab497a3 0x122e247848b0abd) (w 0x14b2247c4791551 0x1ae45ce452d83da 0x2f4e42081b2973b 0x2f561448b0f0dfa)) (q (w 0x24fc4b284ff15f5 0x2f564358bd497af 0x2ca25eccb3b0019 0x1ae25edc2ff15f2) (w 0x21c640f8bdb10e2 0x13dc2e282691755 0x2f7627f86b897b7 0x1bba5efc1cf0ee1))) (q (q (w 0x2bf25d2cba50c32 0x18c0b24be19462 0xa241438ba497c7 0x24005814c974b) (w 0x4b4205886297cb 0x15d43144863826a 0x2bf41804be78dde 0x2e7e35c8b9e97d3)) (q (w 0x2fae18086190fed 0x2cd600680131669 0x218a5f6c2a10d71 0x40c45082bd0042) (w 0x1cec2bc878890c7 0x2fbe26885729143 0x25225f8c0dd0259 0x1ae45dc4bf388e2)))))) (q (q (q (q (q (w 0x2fd606e81629773 0xaf4006802117e1 0x2eda5fbc1030906 0x1740584bb78362) (w 0x2fee2bc879097f3 0x2ff61ed84f7129d 0x2cb2486c2d91219 0x2b4e5698bff89ee)) (q (w 0x2bce57984f707c5 0x3006167827f15e9 0xf6c4c0826f17b5 0x15fc2c1855312de) (w 0x9bc5c043db89ee 0x9bc269827a9703 0x1c062c2870084f7 0x1e5c3dc85af1529))) (q (q (w 0x51437945af8ab6 0xb3c4944bdb828e 0x2072494c1bf04fa 0x24fc17182eb09fe) (w 0x2072601c795156a 0x17142bf826f167a 0x1c061eb84f70e02 0xffc12685c50f31)) (q (w 0xac09a43ff848a 0xd2c32d84b70566 0x18bc32085af090a 0xab401985cf0b76) (w 0x1e542c282770fee 0x2c62159c7990f3a 0x139c2c1896f07aa 0x2f6c37e808909c2)))) (q (q (q (w 0x1e5418082ff028a 0x20cc07882b28697 0x1c041a582890e4e 0x1e6c1ff86191806) (w 0xace3bd87850aea 0x11ea1a5c8810561 0x1fd40c186ab0566 0xace00d819102d2)) (q (w 0x2f2a1eacb3d0ab1 0x13b2159c1910566 0x2fcc10584ff06fa 0x15fa1ffc4750b0a) (w 0x2cf443782831226 0x1efc31585ae8e03 0x73c11885bd0f92 0x7bc25845af8932))) (q (q (w 0x2faa440c58503f6 0x76c4f4491397b6 0x2cb24f4c585090a 0x16bc3cc84f704de) (w 0x207448989e90f2e 0x1e7441983ff0e02 0x1fd435586191806 0x1e540b485850306)) (q (w 0x6c23a876d00f6 0x1e142ba879b0e72 0x16be0c887270566 0x9141268bff0f31) (w 0x16ba380c7950b0a 0x15d43cd8701178e 0x1e143ca801b0e72 0x160a159c1910566))))) (q (q (q (q (w 0x15e415945af897a 0x1b22159c1910f0a 0x2c663b5891388f2 0x50c30c8a0302e9) (w 0x2cf601c812c965b 0x50c0ba80fd17d5 0x12144fd8908978f 0x16145ab4c038b0a)) (q (w 0x1c64293856c980b 0x29445d685070452 0x2a0440f854b127e 0x149e2c289ae8453) (w 0x2cb44d7c19d0d51 0x301e15986c900da 0x13fc2708bad05fd 0x2e3a604c93f12ca))) (q (q (w 0x29f25b5caad16d6 0x211c53ecb2905d6 0xa4417f83010416 0x282596ca81165a) (w 0x2c06382eb167a 0xe1414882151652 0x5c40b983010606 0x207c6048b6b165a)) (q (w 0x151c53c84b0965b 0x1e2c2b285630972 0x16f40e581cf0f7e 0x9dc0ff822f1786) (w 0x1aa40a183010606 0x1e4421d82c7033a 0x301c3648779165a 0x6c2c289130e4a)))) (q (q (q (w 0x30245cb47798566 0x1b4c54c8a669227 0x27e42a484b90976 0x14d416382770506) (w 0x29922a4c0230da2 0x8b437e85bd09c2 0xbfc18081ff028a 0x8c36881cf0a92)) (q (w 0x2e5c16386c70876 0x1b5c0ce87f50d32 0x69432a49139226 0x50c11489f9833a) (w 0x2a045288bad1706 0x8a649f854b08f2 0x5c41808b831759 0x11ca114c93f0452))) (q (q (w 0x2e3c42f839508a6 0xc0c4568143155a 0x2dac53e81ae90bf 0x299610582150286) (w 0x29941808b6b0521 0x25ea532ca81103e 0x29f622a871912de 0x29f4596c19d0d65)) (q (w 0x29f4063813094fb 0x2dac594829105d6 0x5c40b983010aea 0x217c40f820b14ca) (w 0x6c3bc89130452 0x101c0974a658566 0x21840068473006a 0x15fc2c084ff072a)))))))) (q (q (q (q (q (q (q (w 0x52c29381b30a72 0x271c141816f0286 0x11e440f82ff0606 0x11cc4a2812e94fb) (w 0x6cc5948583006a 0x154c2a880e309c2 0x5bc17e8a510dfa 0x29f41058215103e)) (q (w 0x5d407e890881c7 0x2a045e380e30602 0x1de44898a6514fa 0x2f0a528c2b30036) (w 0x7fc3bb8c0317be 0x1e9259ec27700da 0x300c33a8b6b9586 0x8543c1864f010a))) (q (q (w 0x160427086fa9707 0x10ec3bf4bad8afe 0x151c29c8563180a 0x2f0c0e581cf175a) (w 0x17bc59e8b83058e 0x16f42e082770f7e 0x5c41178301136e 0x29f40ff8a5100da)) (q (w 0x6c3bc891308f2 0xcc23bfca650566 0x6cc1ca8407006e 0x15fc2c08131025a) (w 0xa7c2f98a5f0a4e 0x271c456816f0296 0x11e440f82ff0606 0x50c2ba8b2c806f)))) (q (q (q (w 0xa4407e81ba94a3 0x2a04528830102ea 0x28ca528c037042a 0x249c3d349f593ea) (w 0x1f2431585750eea 0x27d427984f7045e 0x294403681710602 0x29943bf803703fe)) (q (w 0xacc00d891308f2 0x8a439640378ef2 0xacc01b86bd0ef2 0x50c0a480e28eeb) (w 0x17042f78ac281c7 0x27ec117865d0e56 0x14e4414806d010a 0x38c18089b702ea))) (q (q (w 0x7fc5d682151526 0x1c84391858514fa 0x1af43ba872d08f2 0xacc00d8779006e) (w 0x1c645c78b9a806f 0x24fc4b284ff09fa 0x249c39f47218a96 0x1d02391c4f309ee)) (q (w 0x1cec390872b8aea 0x1c8c30d472d8e6e 0x24c230dc62b0c82 0x2614240873d066e) (w 0x85c39f837d0a4e 0x161427f84f709fa 0x7d417747758e66 0x21840ad812d0162))))) (q (q (q (q (w 0x1dd42bf85830aa6 0x4fc0a086df0066 0x1d0c23c816f02e2 0x203c32181648ef3) (w 0x1cfc319805d0782 0x1ccc27b87230eea 0x2ac430447758876 0x160c25e84710e7a)) (q (w 0x1ecc2c287790eea 0x1d0c163843b0c36 0x1cac38d84790e66 0x6740d286a10cbe) (w 0x2d1c35f87370e5a 0xde159801b006e 0x1cae43181b30a4d 0x2ea408180f90c1d))) (q (q (w 0x1fac59d8289042a 0x1dd640f8a9f0e5b 0x50c0a582fd0e55 0x3fc15d886b08f2) (w 0x8545888be68e57 0x21ac3958303070a 0xacc3ba82dd0452 0x1cac47f8be68453)) (q (w 0x2ea416c8483050e 0x8a45e28a311792 0xacc40f877501fe 0x120e4348ba68453) (w 0x1cdc16e85750e82 0x1ff4430812c8e57 0x50436f8bf70042 0x1dd607f82bd0e76)))) (q (q (q (w 0x1dd43bcc19d0d41 0x18ac39184ec8eeb 0x1b7c3e4805100a6 0x5d40368b150462) (w 0x250413f81cb0eea 0x3fc2c282bb057a 0x1fc2391c4790e66 0x1cf42408539066e)) (q (w 0x160c5f984bd0c12 0x67427f86a10afe 0xb3c30d8a230f66 0x1d0439182c105b2) (w 0x1cac3a1843b0aea 0x1ccc39b80ff0b0a 0x8a45a386bf08f2 0xde159801b006e))) (q (q (w 0x1b243678721172d 0xef45ba422988ee 0x186e43d87f8877b 0x16ee3e485bb045a) (w 0x3d410085b90b49 0x1fe415780bd052e 0x183c2de80171026 0xc040ff8145045a)) (q (w 0x1a642a4861905fe 0x175c185819d0fea 0x8c36881cf0b76 0x1b5c16385750daa) (w 0x104c08d86bd0452 0x8e23b86c90d7e 0x1b24011872d172d 0xdc23b86bf0d9e)))))) (q (q (q (q (q (w 0x2fba011c2b30036 0x13e41bc403785d6 0x1bd405f40bd8b0a 0x2ff42e240bf90a2) (w 0x91436786d30cae 0x8c07ac24b049a 0x2b1a100c2b30036 0x10ec2b24229839e)) (q (w 0x103c0974379858e 0x30245d74549880e 0x13445568b288b4b 0x82c2d28a6709ee) (w 0x169640f8c0910be 0x18fc07e808502e9 0x29f407189b7042a 0x22dc3c685750f4e))) (q (q (w 0x38e122824d0b4a 0x171427b8361129d 0x207c071836194ce 0x80401182450036) (w 0x1cec1b0873e81c7 0x8c126824501c6 0x1cb457940e38036 0x1afc36786d3041a)) (q (w 0x2f145d14201849a 0x9343cf873f0f1a 0x38c1008ad301fe 0x914159801b0b0a) (w 0x11dc07a40e38046 0xacc00d802301c6 0x4457d85268047 0x1e42071c4791652)))) (q (q (q (w 0x193207ac725058e 0x806008800d0026 0x2412106c3b70c85 0x1f0449345a58282) (w 0x160c2a384f30ac6 0xacc55345b98b02 0x67435245bb8046 0x1e24390878e8baf)) (q (w 0x1a9601185790aee 0xcdc31784bf0f15 0x11fc00c86070666 0xf043c7875f0dda) (w 0x12fc23385b8897f 0xf6c3c645b98876 0x69435486690b72 0x1e2458c8585033a))) (q (q (w 0x2ffc3c643db8f1e 0xf6c2dcc245049a 0x15dc3c4879101ea 0x6c2c286a50af2) (w 0x8c17c8b470566 0x2fc1fd841481eb 0x64292862b0dea 0xcdc21d83c10976)) (q (w 0x15dc241878e8033 0x2f721fdc2dd0af2 0x119c3c5858303b2 0x1d7c37684bf0032) (w 0x1e3c13f843b0f12 0x12f40f8869a8033 0x13dc3888583026a 0xaf415d80190f1a))))) (q (q (q (q (w 0x1e4458c83db0582 0x15dc3c485b90f1e 0x11e407f83fb0af2 0x6c2c280f50b76) (w 0x8c17c8b470566 0x14fc06a85408033 0x6423b8aa681ab 0x299a00cc0230566)) (q (w 0x6459f40238972 0x182436d84e881eb 0xf561ea857e87b7 0x3d439c8c091741) (w 0xe1c46043fb8032 0x161430484e9064a 0x8b40ff8a7c8907 0x13dc24144bf8b3e))) (q (q (w 0x12043dc87990907 0x12fc30f85c90452 0x1e543cb8ba1039e 0x11e4380877b0eda) (w 0x16bc1ea44bf88ee 0xe1c263880087ab 0x261c304820b1652 0x21bc2c284f7113a)) (q (w 0x3f409a45af890a 0x7cc0fe88811486 0x13f427f89c1103a 0x11dc3ca858507aa) (w 0xf56242886f08f2 0xc9c5318beb0919 0x24dc0f881db03de 0xf5425886230e2a)))) (q (q (q (w 0x15d43cd848510de 0x1e1423c84770b0a 0x1c3439c8727097e 0x3d415986cb07f6) (w 0x2f145cc43d58032 0xfee07f87850f2a 0xf52246cbc51461 0x1b2c07a873907f6)) (q (w 0x79200cc2b30032 0x39407e84190666 0x7c409a40f58b0a 0xf5625887150567) (w 0x1cba1edc58507b5 0x645e843fb8af2 0x15d46048756897f 0x1d42f045b98e96))) (q (q (w 0xef423f83a30772 0x106422e846101e6 0xee62fe880f082a 0x8a422f896d0c39) (w 0x73c1e084bb1432 0x18742f783b8877b 0x1d5424184810b92 0x16e43ac8a3d077a)) (q (w 0x1c74370874f0ea2 0x291c3a9874b0e92 0x12fc23b84790e8e 0xef600c87030e9a) (w 0x1d2c2ba80b50ead 0x29f4601830088bf 0x11b43518143178e 0x1ff40ed800c88db))))))) (q (q (q (q (q (q (w 0xccc23381e5096e 0x17bc40783b908fe 0x16141ea43b98b0a 0x2d4429243d59102) (w 0xf5431144bf8aca 0x12f42be43d58b0a 0x23942af84f30a8e 0x1bd407a83d50972)) (q (w 0x11e423b847f0c06 0xee4324846d090a 0x16bc43787550782 0x28f42ba8757090a) (w 0x1d445e8845f0eb2 0x1c0c3a686e10e9e 0x1d1c23b87490e3a 0xef400c874b08f2))) (q (q (w 0xee658485d081eb 0x1d521dec58514ad 0x2e42f0826f078e 0x5ac1db806d00e6) (w 0xce422e846308fe 0x203c20c8a0b066a 0x1b843a7859d0bfa 0x1bdc37e433981e2)) (q (w 0xac413b83d58a8a 0x272401c83390ba2 0x21bc3ac8a350876 0x73c3a68965077a) (w 0x1c7436080f10826 0x15d43ab85790e5e 0x302439743398e96 0x139c26f87d288bf)))) (q (q (q (w 0xedc03680c888db 0x1174231847f02d6 0x203c20c8a0b0666 0x139e078859d0bfa) (w 0x12e425d8bcd0ea9 0x11b4273861d093a 0x117c3ac843b1392 0x1cbc3ab83390902)) (q (w 0x2eec3a585790aea 0x1d4c0e786c10e9a 0x18dc50b43398e3a 0x117e1e085ef101e) (w 0x18cc24e84bf1591 0x73c22f86490c3a 0x117e25d83c10aea 0xdc42328b670b8d))) (q (q (w 0x16742f78a1706de 0x8cc44b851e86df 0x11141b785c10c66 0xf0425d845f0886) (w 0x25943ac84830eaa 0x1b843a787510b0a 0x1c743a981cf0e8a 0x1d2c2ba87570e8e)) (q (w 0x120e3a8872086e3 0x12fe0b581390f95 0x203c2f78637073d 0x9143db849c89cf) (w 0x147e40085c50972 0x8c424e82450045 0xedc27385c10c3a 0x1d3c22f87550a3e))))) (q (q (q (q (w 0x234a011c1cf0dc2 0x12fc1db80eb01de 0xdbc3aa84f70a3e 0x1b843a7859d0bde) (w 0x15e439781cf0e8a 0x3ae24085750eae 0x12e425d8a670ea9 0x1874118849d048a)) (q (w 0x110c22280eb0b82 0x120424187590046 0x1d2c2ba875706e2 0x1d2423a87471436) (w 0x73c360874d0672 0x1c0c07a871d0ea6 0x153c2b740238032 0x3be484838a81d7))) (q (q (w 0xd0421183310a8a 0x21bc51a89e903ca 0x11ec397898b077a 0x12143a885850af2) (w 0x3d45d987570e96 0x24ea19cc0230032 0x514371436f8b0a 0x1a8c30c836f17d6)) (q (w 0xef44378a35030a 0x15e43ab872f090a 0x1d3419c874b0aea 0x8c00c80f50d82) (w 0x3d6228883c8047 0x643ab80191765 0xaec14483fa8673 0xb745dd80ff0e96)))) (q (q (q (w 0xdbc07a874886df 0x3d6011801905ba 0x1cbc144848d1751 0x3fc1b7c74b0af2) (w 0x3d4209847b0ea2 0xdc600c80230672 0xdc43a4810706dd 0x8c3a8833901ea)) (q (w 0x2b9c20c40f58032 0x2cec51a436f882e 0x614351437185b2 0x15e45ea872e8827) (w 0x24a41b884178e96 0x1d2c5c885790e5e 0x6401180f508ea 0x110e0a386e286e3))) (q (q (w 0xfea20bc475082d 0x105c16c8a35077a 0xce4242874b16f2 0x64011837101ea) (w 0x8e1108b288033 0x61435040f583f2 0xdc64388a328673 0xfee35c80130df9)) (q (w 0x105e36481850d51 0x1cf439f891f0e85 0xb7c3da8afa888b 0x195222fc31105ca) (w 0x1bf2241c185031e 0x11dc1fd448d8d72 0x4c5dc44bf95f6 0x120c4e5865689cf)))))) (q (q (q (q (q (w 0x1ccc03d86be8907 0x13dc22f83da8a3f 0x117e5e7865e87b7 0x2b922afc3110031) (w 0x16be57d80e3092a 0x621edc3db0031 0x16142d745b98626 0x57c09081748b5f)) (q (w 0xdf22ddc14100a6 0x2d4c11285bb17e6 0x157c17282df0b5e 0x16ee2c285b90032) (w 0x206c2bf83891145 0x16bc1138b530b76 0x16e416f82e50b0a 0x149a2d7c0190abe))) (q (q (w 0x2b9424a8b290022 0x16ee2c2826515f6 0x15e42e8c18f0cd1 0x11143e7839e8bc3) (w 0x121455485e10e66 0xb042bf85470ab2 0x88427585af140e 0x9d45a9836d044e)) (q (w 0x16e42dd86710b0a 0x157c17482e505be 0x2f2c1ed80190036 0x38c57d8ace87b7) (w 0x2ca2222c5851362 0x2bec2c28527159e 0x2d4c23685268b5f 0xc4c0a585b9915a)))) (q (q (q (w 0x161422283850416 0x1bac10585b8888b 0xb7c2c286190626 0x16e600c83db0abe) (w 0x16e437582df1605 0x642af82df088a 0xb9418843db87b6 0xf6e00c83db088b)) (q (w 0xf6a0c0c1810d55 0x2eaa1edc0191236 0xf3c2e282671362 0x160c2bf840d092e) (w 0x157e1ed801909ee 0x15dc3c483fb0f1d 0x11d45118afb0af2 0xf2c21d855c87f7))) (q (q (w 0x1d0c39e873f00de 0x17442bc871b0cbe 0x9942bf8559109e 0x123c1fd8221044e) (w 0x2d1c5e58313048a 0x26c418882e908ea 0x157c00c801b07b6 0x2d4c23683bc8797)) (q (w 0xc4418983710dd6 0x642c289b110b6 0xdc600c84450796 0x60636581810cd5) (w 0xf2e18088410299 0x6600c891b06e1 0xdc634981a30ea9 0xf6e2ba85790e81))))) (q (q (q (q (w 0xfee0c8818b0d05 0x11b634585790d01 0xf6c39b85770f1d 0x6440d18678891f) (w 0x157e0a1887e8abb 0x15de34585750d29 0x12322dcc3fb0d81 0x1bba246c01315f6)) (q (w 0x16ee0098011001a 0x62c32982650d1d 0x15e43c545c5831e 0x61433b45d18e7a) (w 0x65c34c45e18316 0x1afa2f0c5e10cf2 0x2ca417f46379566 0x1e242dd46498d72))) (q (q (w 0x140c13383de8b77 0xf7e2c28bf31366 0x1a4e51185790b75 0xc4c16682d30b89) (w 0x171611580190622 0xb341698265145d 0x68418883130cae 0x642e286790d37)) (q (w 0x8ac00c85b90456 0xe7c1b68b528b73 0x16144d983df0ce2 0x149a2e2c60310a2) (w 0x16ec2bc8a230c32 0x8bc0ff85c515f6 0x1716122860d0b3e 0xb342e2807108bd)))) (w 0x1a240d086668b8b 0x19c4321881a8c1b 0x64384ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,14966702233),(13,1425454),(17,1026919682966642856),(27,1121528812863299737),(30,954875282531164297),(32,515043509754858294182025461899),(90,16712098023),(94,1085490119501545617),(95,562165413741641321675455296180960576946210),(96,282270278373146871828672757766),(100,936862535504150670),(106,9003105606937009897652),(113,8412719699296049758367),(117,1121529913448792245),(119,73451025209694036388372614),(122,1049464069583937707),(132,999900284628230291),(167,102265185861787),(168,7822338331537795268742),(192,86871888756832),(211,1342104577746755594),(212,932341341543014539),(213,23757471843),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,130857722667147),(242,71939609680754869359984774),(243,1035923583082487942),(244,1035927981128999046),(256,8412526040113757782044),(258,8892118868581690892434),(262,1585388578895831128),(267,837765199746654346),(271,999886538987913355),(276,108202698242195238399959087),(284,131404592963727),(285,55012618834602977764950150),(292,13577348635934796931113),(313,8855301948225745174700),(316,11437247068317056942099),(317,1085481323140030609),(320,102816485163155),(327,837769598330101906),(328,1089971177462849682),(329,134704335896755),(332,16175014089),(345,7969822195093903450262),(365,1121521114201645228),(376,1116998273120780440),(377,1116998822675251352),(378,792727552393306248),(400,6494033123002691993736),(401,1999089),(412,837755299107913759),(414,83571004612695),(418,136353804386393),(419,1040455773166624934),(421,16624574905800796888285198),(425,71939572769261121201881227),(426,12618036865563303231567),(432,16175104176),(433,1085498365570318473),(439,465523393786755840861655188370248951742470),(440,1080969473886650465),(441,16712098033),(444,113643491624268673533354039),(448,13245271208861257801798),(450,12550774938),(453,130857051988138),(467,589329282504856493531709431974),(470,1040432130981970062),(471,106115154444457),(476,1400667318371532822),(477,999899733731565715),(478,124259780747437),(479,70428415494743934782554318),(485,842270997457633426),(486,2028478670243140771177216585777168),(487,1085492868750647503),(488,1026937277300465809),(490,1094498968627798194),(492,1085492868750647441),(493,16241868891),(495,8892335059507558588573),(496,131955422773392),(497,129754922934453),(499,8523395679932774531207),(500,1099011914909532372),(503,968391031765778567),(505,106115221545133),(508,1071953480082833547),(509,105563317608479),(511,8228216233610292994186),(521,864776896872185887),(523,86871888371802),(527,9187573055373639614641),(528,14564352151),(534,564567761230167837053526679699),(545,58035339130936131205513280),(546,12953395353),(547,1818799),(559,12483428368),(564,1094477526137757862),(565,4929222292726085596502238846091465),(566,12483493912),(577,86871888756833),(579,16242229475),(580,122408203798455938494070850),(581,206716307021912),(582,8966144558197707735208),(583,1982650),(591,31435871654537908059422734),(596,128106460790951),(606,1094504467327066318),(607,73450656261288018413158559),(608,999917328803635350),(610,1085494518957662409),(615,1121528814205788361),(618,1121530462063894697),(619,594283158540468290710104785064),(620,74961998034774438123348116),(621,1117024664621220008),(625,255041945181199821217651351566),(627,8412544060560386654376),(634,132504104665233),(637,132506319282349),(642,616566986126428274668372074641),(655,7600896314764337471503),(659,1017936125158047882),(662,8892402629997260775591),(670,136905506840755),(676,995412625906122888),(684,1117027414004564148),(686,86871619936321),(687,842274847291859101),(691,16712081601),(693,131957033476281),(699,16241590296),(708,14351864145614343323654),(709,36573843362457421347078166),(710,14499438098204019736582),(711,14315123789751604543522),(712,2312442300355490579888528234397714),(713,122406174417886809864421391),(714,15973671119),(715,123617129618052973334986786),(716,1508763056686546982),(717,31435871654542306642878486),(718,3514655),(719,3547439),(720,1099011913835569335),(722,716158662482206859),(725,9187573042176412975271),(726,3547423),(727,8228175697365288943754),(728,4193041013074730375604873156469451559906410530),(729,963869287847886934),(730,3186987),(731,1004405532986228875),(732,8228072102474197499951),(733,98967590600794),(735,3481903),(737,34155991687194967395319822),(738,264166331900947853628104394770663967137065065142411311),(739,14315123807345938333762),(740,108202661326189092844003375),(741,3449175),(742,2548015),(744,15436562534),(745,3547447),(746,80273610948675),(747,927827291655487553),(749,3547457),(750,999917878962176135),(751,8892199937224012447774),(752,86871888822369),(753,1974494),(755,842273746773524627),(756,11437373169657520209951),(758,3481935),(759,3514703),(761,134702725243050),(762,100957481194278136622710854),(763,74962293209726508034818248),(764,2810143),(766,3514711),(768,62476170255734852596722090179832643650),(772,1071986468854546636),(773,102816082534539),(774,963853892805468246),(775,711649014735487006),(776,1035908187906162790),(779,2941263),(780,12550643851),(781,93698650647388621143105574),(784,102816283877533),(785,71939646596776408078729384),(786,8929061901822569136274),(787,1950157048700657686),(788,1089951383434608754),(791,3481969),(792,132504104665257),(795,133053390503966),(796,9039999101134763229350),(797,1040449725315375251),(798,8929264565456209174663),(799,1080944184179867760),(801,58490900102930808195973457905747501144),(802,100949475365906288218857546),(804,1026923531458674856),(806,702641815480746012),(807,1116972981198831736),(808,1121528814205984976),(812,1121528264047395029),(813,614090803816416130059611087046),(824,1080977169931051089),(829,684627416971264024),(830,1085492869287542984),(839,810742502202212376),(841,102266662387880),(845,7121267458051624124441),(846,8781690611767021273263),(860,1026919683100868776),(861,9187347845151808798750),(870,127004197142558),(876,1121521666105204940),(878,549700389434255049740580765750),(879,837749804301860922),(881,864771402066083904),(883,1035943925054292115),(884,927821796849270862),(885,869297544836251801),(887,80273610948698),(889,80273610948704),(890,3383639),(892,1071984816164249742),(893,1099011914909589718),(894,1094498968627724434),(895,1999021),(900,15503966415),(901,1017935575536754827),(903,1121523315976560841),(905,121509726724252),(907,16174096465),(908,1121521666105114777),(951,927840490828922958),(956,837755299107971130),(958,71937986182620551390273670),(981,864786795631353905),(982,12322934001327489499206),(983,125359158403281),(984,8781650092016033931406),(985,3383655),(986,16174817453),(988,1117019159009239136),(989,102816283811987),(990,8781650092016234799246),(991,3449209),(992,3088753),(993,299616552525258935523852427281),(994,133606233923782),(995,1026940026482163865),(996,3383599),(998,13872496542763753201752),(1000,3088743),(1001,1094504467058352298),(1002,8855148803293056737310),(1003,3481959),(1004,824256599686439062),(1005,100617260703894),(1006,3088695),(1007,614090803816416130059610947782),(1008,3023183),(1009,36574286124867380446887992),(1010,102816082608270),(1011,11142297321521979711530),(1012,3023151),(1013,133603213631658),(1014,102816283877523),(1015,133603213435027),(1017,68916963040788673358667911),(1019,1094477525801844870),(1020,11437526296992653131814),(1021,3023207),(1022,1802413),(1023,837771247731761298),(1024,16175136976),(1025,136905506832562),(1026,131402311057547),(1027,999917325447798926),(1028,999912928475078810),(1029,963850593868234838),(1030,6752269523437428572296),(1031,3514721),(1032,842269347921715334),(1033,3449143),(1034,707150362641645626),(1035,6862904954082770862138),(1036,16711688375),(1037,14765531309),(1038,98967590600800),(1039,229),(1040,3088727),(1041,2547999),(1042,69519986937908557633470598),(1043,1891538234929102862),(1044,819735405792378934),(1045,26599578134329822517215302),(1046,12953444525),(1047,1040432131183337622),(1048,29319845718421472788291606),(1049,1116998272918749241),(1050,999912929280385163),(1051,8781582520977380950175),(1052,999886538988003475),(1053,999901932285010067),(1054,136905506881720),(1055,16309330098),(1056,12550815883),(1057,7084265876919165763648),(1058,824241204979908742),(1059,842260551895662682),(1060,1071959527463968934),(1061,129755929600175),(1062,136905506963634),(1063,133606502359210),(1064,3383631),(1065,1085494517078286505),(1066,136905507012824),(1067,2941271),(1068,16175128798),(1070,13208413754460270542886),(1072,121508115734677),(1074,16309330130),(1075,1117025214175502509),(1078,1085498366644265136),(1079,133605830910133),(1081,999917325447807129),(1082,1116998273120780461),(1083,1035927975893524519),(1084,12550750259),(1086,65289669010057027776749704),(1087,102816753819802),(1088,1040455773703315625),(1089,1067478470241165512),(1090,1693488165703065656),(1091,6862832853051513225232),(1092,6899798441129872670736),(1093,55617229232785142051913864),(1094,8966117537701803770003),(1095,13872496542762075086873),(1096,13208332681418425950255),(1097,113810125013127),(1098,130857051578507),(1100,130857051480203),(1101,13577312602189237444625),(1103,1508768004556062768),(1104,1876154),(1106,16376537308),(1107,7084261359569871495198),(1108,1071952929991499918),(1109,958573),(1110,1089973926376145066),(1111,1085497268072161425),(1112,7969898747490334834823),(1113,1855617744771940408),(1114,13208954238642357551174),(1116,8855301942176215605295),(1117,3023191),(1118,3449191),(1119,1026942225639637192),(1120,614091106047893552814687387848),(1121,869296994879168658),(1122,102815746965555),(1123,75264635363109006095352008),(1124,1121515066820534441),(1125,8486326530506415587462),(1126,69521425806464304578453638),(1127,1080970025589129360),(1128,133056746307754),(1130,779209057533853835),(1131,999886538786611339),(1132,8539496118570289373311757392994342),(1133,1094477526070509718),(1134,1094477526070542490),(1135,132506453745868),(1136,1818831),(1137,16376340693),(1138,34156139369260889183813712),(1139,133603213631642),(1140,8191345248066774139019),(1141,136905573990569),(1142,16107044923),(1143,1094498968359362743),(1144,1022417731398590602),(1145,134156727935186),(1146,9187564047074940551344),(1147,932341341543014542),(1148,1121529913046163639),(1149,1121529912375042229),(1150,9187577559523492823249),(1151,12550619275),(1152,896308694488260742),(1153,7674768884196946591880),(1155,136905372663977),(1157,1121530462130938039),(1158,7969817691493336531089),(1159,128106058088617),(1160,13577312604388730871887),(1162,106115221495953),(1163,869296444452053046),(1164,106115422691473),(1165,12953510041),(1166,6789090952341408063623),(1168,8191327233667996221575),(1169,1950088878576943126),(1170,69521425955105635693084872),(1173,130307430449352),(1174,8966117537701804040339),(1175,73451025232216983602512006),(1176,13208413754460270772294),(1177,1121523865060974759),(1178,8781690634856899731625),(1179,73451025236729929615917256),(1180,71939646596776410226475208),(1182,1121530463808970968),(1183,16712098028),(1185,136905507045596),(1186,136354006221005),(1187,100949475338882491699814470),(1188,14765629613),(1189,12550815917),(1190,1094477525197996179),(1191,129757674610888),(1192,106115422847129),(1193,1121529911972421813),(1194,8781442908838840983698),(1195,1085498367248285900),(1196,999886538518175879),(1197,122056462155799),(1198,594269556353898501132059508880),(1199,8117522254519789093004),(1200,999917328870269063),(1201,1071986468854669517),(1202,16712098018),(1203,8412683683694915084441),(1204,1094477524124123270),(1205,999899733261762707),(1207,125359158263965),(1208,16309256373),(1209,16309387445),(1210,999899733261754510),(1211,16174817425),(1212,74962367014717751138255046),(1213,1802445),(1214,6715331001493094449206),(1215,100059920646173),(1216,1085498367919333552),(1217,102816284008602),(1218,1094505566838538410),(1219,133606502359242),(1220,819754099772031030),(1221,133605831139541),(1222,133605830860978),(1223,133605830877365),(1224,1892574),(1225,100059182243857),(1226,102816283836555),(1227,1071983720075436198),(1228,106114214731921),(1229,1974492),(1230,133605831155925),(1231,8781442908838773792903),(1232,12550791322),(1233,133606166700245),(1234,1085463729074946190),(1235,119311374639259),(1236,69520872399639044158505094),(1237,8781695141208057569449),(1238,133603213615274),(1239,85768417263681),(1240,12953493657),(1241,12953428113),(1242,12483739702),(1243,133603213394067),(1244,36573843430029008950460454),(1245,120956816351372),(1246,1049465169229701263),(1247,15532703509397612847192),(1249,1121529913046163637),(1250,1040428282691272873),(1251,12550750355),(1252,12886196368),(1254,7933036814230610911367),(1255,1103514961828012178),(1256,8191327264457341853834),(1257,4827785482278861670450123736801302),(1258,122058341343386),(1259,7932816107058786025568),(1260,98416425255046),(1261,8966135548799832473746),(1262,69521425950599287017750662),(1263,1040432681274695830),(1264,8781438389294415822982),(1265,968361341193633882),(1266,83569394008129),(1267,589329282504820461436558229638),(1269,118210050646163),(1270,7932816107608877383704),(1271,599232499111764944048062873743),(1272,16376299676),(1273,15369437304),(1275,1049460773398061206),(1276,85771571437633),(1277,1071983720074961031),(1278,8523395679932774949014),(1279,1035927976296177703),(1280,1098993769745629280),(1281,716156463526002778),(1282,7121262966551994310710),(1283,927828394320977935),(1284,12322888959833724805134),(1285,12617969311018801094687),(1286,7674768869354344947848),(1287,864770299802419231),(1288,932325396946477086),(1289,1121530463204548777),(1290,7674710322558048206879),(1292,279805884750272098667825020966),(1294,8929021365024385925136),(1295,1089970077414260850),(1296,68915892971992665942253714),(1297,837768498281513018),(1298,999895335215243399),(1299,71939498793112749145948328),(1300,102815747006603),(1301,1071959527463968938),(1302,1071959527463968941),(1303,810742502202261534),(1304,16644980909),(1305,136355684122804),(1306,864790096045736000),(1307,824256600088977543),(1308,7084337941660231131200),(1309,1085464278964977830),(1311,8486434611399444652182),(1312,7084391984856363483200),(1313,71939609680763667063554182),(1314,1094505566838505638),(1315,8486466149785069477952),(1316,1094505566905884838),(1317,1071958427885191337),(1318,1860043827621675046),(1319,121510397894802),(1321,7969822201690302128264),(1322,1876124),(1323,130857051840685),(1324,15168037037),(1325,102816082665626),(1326,127558852591782),(1327,102816753819818),(1328,9187577548526832779416),(1329,716157561896435770),(1331,16175136944),(1332,999917325447831699),(1333,601708380518645410685210747014),(1334,788217355763310608),(1335,9187505475537685807239),(1336,1017926778034184330),(1337,7932924197847889485967),(1338,102815948292235),(1339,122058341343371),(1340,16376422571),(1341,53199082445646305766228104),(1343,106115422920879),(1345,1071980969685639343),(1346,136902151110825),(1347,134156727574675),(1348,8781690634856295686279),(1349,6457072074813548388382),(1350,15839207605),(1351,1004399485672153223),(1352,71939314343690258917744806),(1353,716156463526002742),(1354,13577348635934797389872),(1355,111225640025577860217970735),(1356,8892141388778314014750),(1357,134705611301043),(1358,7969898747490334834833),(1359,16241639454),(1360,1121528814205984944),(1361,999886538719502471),(1362,132506990485680),(1364,12483543070),(1365,74962293209714411527602344),(1367,16712081589),(1370,1121529913180356765),(1371,9187505488733570433170),(1372,1117024664621359272),(1373,133606166700233),(1374,119311374590104),(1375,614090803558139179633424572587),(1376,132502896615566),(1377,100949106403997718168330257),(1378,106115154485424),(1381,114912791191690),(1382,1071982620563849420),(1384,15973785806),(1386,136905507012792),(1387,999899733261787283),(1388,1094475325906346131),(1389,864776896872185881),(1390,1616836251993292814),(1391,74962256325246109491724454),(1392,1094498966211584147),(1393,999899733261762713),(1394,8781713152855103619244),(1396,927820695659610193),(1397,7637740263321761865758),(1398,4827778040735130712100415426609286),(1399,1116991675178483832),(1400,130854434504879),(1402,968375087236792473),(1403,8892402627797902033067),(1404,130304678707373),(1405,124806650757288),(1406,8412557571359201657000),(1407,68915413320611904489603206),(1408,106115221545129),(1410,9187451429043555442858),(1411,12550799535),(1413,8892402596457995296913),(1414,8781492448434473541767),(1415,1094477526137757831),(1417,136351992701101),(1418,101167351849095),(1419,136903225057464),(1421,124258371362986),(1422,1040432681274720431),(1423,4464580488031405129753),(1424,71939461931154746920763562),(1425,616567892008974100318041473176),(1426,824254950418882710),(1427,102816082665619),(1428,1026919682631098536),(1429,8486430115490425069607),(1431,83572548182045),(1432,16175087786),(1433,9663930393),(1434,8412526040113757683728),(1435,12322780866295170981919),(1436,11437373169657520111647),(1437,133603213631661),(1439,786491),(1440,16711983320),(1441,12953444497),(1442,1116988926331912283),(1443,14362820694),(1444,788217356300263559),(1445,549710060840829985571071901782),(1446,122058341343389),(1447,614090803816416128956676489358),(1449,130855441146029),(1450,1071953480082636939),(1451,71939609680763667063554191),(1452,999886538987937931),(1453,1085498365973209258),(1454,716158662683549838),(1455,1035927981732978822),(1456,16175055023),(1457,963876434874671190),(1458,963885233048445062),(1460,121510196510876),(1461,6774938895396805753530597645869073),(1462,117653516066845),(1463,16712098012),(1464,14765465781),(1465,16712097965),(1467,1360165705768886310),(1468,133606166421685),(1469,7969817698090674757768),(1470,102816216883354),(1471,68915671624575129729958038),(1472,1085494517682217105),(1474,188022327369750),(1475,8781582520427289559175),(1476,1049431081818857606),(1477,8781438404139701903502),(1478,8781474434036165386382),(1479,136903694655641),(1480,16241918016),(1481,136905506848924),(1482,1121529913046384852),(1486,75264598415569963344822440),(1487,68915671611059932532818076),(1490,842273747645997190),(1494,134156727795883),(1496,16242032718),(1498,16174678097),(1499,828762946549137542),(1502,9150427334307650797722),(1503,711654513434574991),(1504,569517707998579937309006938246),(1506,8966144543354501931158),(1508,68915671624570731414888598),(1509,1523808),(1512,12886425664),(1513,1022419931696873606),(1515,136905506586792),(1516,73450656099160081632133255),(1517,842259452384034912),(1520,74962330067162215914823848),(1521,990887036314665105),(1522,86871888846983),(1523,133050705985670),(1524,8412557571358731862170),(1525,1094477524325580934),(1526,1103507265045233832),(1528,6789217056979600720008),(1529,13758734493),(1530,990891434361176217),(1532,6493961058811382947976),(1533,16643981371),(1536,1094492919233421465),(1538,69823805015486530030190735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568178,get4 s2568178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x684352c66d1669 0x190c1ef86db8d1e 0xb5c1a282cd0b8a 0xf7e189822b0032) (w 0x11dc1ef82650d25 0xf7e1898479059a 0x19922e2c1431779 0x1a1c3b781a11366)) (q (w 0x8ac00c85c507be 0xf7e16b82cd08f2 0x2cbc33b81a10ca9 0x1a3c0cb82008b8b) (w 0x29542e289b30c87 0x8ac00c82cd07be 0xb4c18843df8622 0x31c07043df87be))) (q (q (w 0x1d5c14486208cab 0x1a8c2bc85750e5e 0x64341874b032e 0xf7e2dc83df0456) (w 0x16e60c781a10cf1 0x16e432b818b0ca5 0x1dac03886688b73 0x195c12782308caf)) (q (w 0x1ab232bc78d0cd2 0x190e321868f032e 0x1a1e33a8b6b0f05 0x57c0b2840f01c1) (w 0x1c06132830c8def 0x2b92386c6b91099 0x236a388c50909ee 0xe2402d4715804a)))) (q (q (q (w 0x1c8e195845a8e43 0x1cae08681150365 0x189631281e31089 0x232a396c493095d) (w 0x2bfa39bc6b9001a 0x14fa3a0c011001a 0x129c25182bd0842 0x128e2a58ad5107a)) (q (w 0xd64255898b08b5 0x1daa253c42f086a 0xf04255c7330af2 0x1dfe476873e8eeb) (w 0x10bc21a835908b5 0xb4c58781ae8f07 0x263c4778b290dce 0x15440f8b3b09ca))) (q (q (w 0x1b9e3f582890602 0xaec15e81ed15f9 0x1cda3cfc81f061e 0x62c34d473785a6) (w 0x19b44d88b348d37 0x89c13a466d831e 0x1ede25d889a8f4f 0x11b23e5c0d90259)) (q (w 0x12c23e7c69b1236 0x8023f8c1d903f2 0x2c4c34742018d5a 0xb3416a82d705a6) (w 0x1a6e3e7869b0622 0x1aa23e7c10f12b1 0x18ec42247f58af2 0xeea31dc04f0142))))) (q (q (q (q (w 0x5f20f3c00b03ce 0xeee08981e713de 0x22e2426c09d15d5 0x4044f6485b8456) (w 0x218e288898490bf 0x2c2a434c14714e9 0x144c3de486b8a1e 0x21c62898b5a8f7b)) (q (w 0x24da43dc51b170d 0x3343dd48978a22 0xd4e28983528f77 0x1a7244dc5151641) (w 0x1614548469d8a32 0xffe43483fe913b 0x141231cc4970c71 0x11dc1dd4505838a))) (q (q (w 0x122e24586008777 0x2c32300c477100d 0x9a428248a38a2a 0x1a1e34387768a0b) (w 0xbfa111c2231651 0x22de519822317c2 0xb4c1668b130c91 0x22e640f83111032)) (q (w 0x246c1a248d3891e 0xebe13583ae91db 0x1a1a166c2cd0621 0x181442887bf0ac6) (w 0x119c2a3847f0c06 0xc4c13a87fd0dfe 0x19c418882c105a6 0x178c476899111c2)))) (q (q (q (w 0x1a1e115830907be 0x1a1c4d983af0d25 0x161c11589910dce 0xb3418483df11a6) (w 0xc54251841e8d0f 0x161c34382d70ace 0x128e18483df11a6 0x1e32343c7370f3d)) (q (w 0x1e2c33487910f6e 0x1a1e40f86868e6f 0xc4c1138a7312b9 0xb3451989eb0622) (w 0x27bc16981088f3f 0xeee089817d0776 0xb543c1832f0025 0x42406989b3075e))) (q (q (w 0xeec31e86250c76 0x5f402782cd0f3e 0x2112197c11302f2 0x5f40278109162a) (w 0xc4a084c11302f2 0xafc29d857f0f4e 0x29cc4228961004e 0x44c0bc817d009e)) (q (w 0x79a1d7c10905a6 0x161c1d783f5094e 0xb541698113065e 0x42416b85e30212) (w 0x8ac1ef869b0946 0x1f8450441098612 0x2d6437941e78a4a 0x43e0878892865f)))))) (q (q (q (q (q (w 0xbfc4e381470361 0x2bf417f43af8606 0x128e40f88b68777 0x2122253cb850eb9) (w 0x1ce2312c1d10a2a 0xfa31dc7350876 0x10ec4df403f86c6 0x606241818086c7)) (q (w 0x54a241c17f0d55 0x128a0a9c179100a 0x128e166831105a6 0x111c25186e70b0d) (w 0x6c0848bca8947 0x1502251c4a30213 0x15fc57d84950d72 0x111c251463d8dfe))) (q (q (w 0x1e0421d87988947 0xfcc35c469b8f52 0x128e4c884a28e6b 0x1e0a040c08116a9) (w 0xa2c08685430812 0x1b02086c3f5125a 0x19823c0c3fb0aba 0x69453647838342)) (q (w 0x68c340479f9472 0x209446d47a98e5e 0x41c42247b78512 0x2016045817c8fc3) (w 0x179e14388250bcd 0x20963c08a4113a9 0x2116181820917d1 0x6143518ba50601)))) (q (q (q (w 0x110a428cae30d82 0x1b040c286a3028a 0x209442884439482 0x2d3433b48258946) (w 0x128c0ce81a30f02 0x27641834851904a 0x2f9a07cc0f9035e 0x3e43db8301050e)) (q (w 0x1a6207cc85111fe 0x1932428c14b028e 0x183a45bc1490286 0x214445b8699028a) (w 0x20940ce819101f2 0x2b8c46b865281f3 0x6940c881a31552 0x1e0c341482597a2))) (q (q (w 0x3e425188248f07 0x3e42518bd0904b 0x1b7c2bc86ee90a3 0x644554896b11a7) (w 0x209607c882510a2 0x19da209c4130d81 0x13c0be814101fe 0x233446948519552)) (q (w 0x6440d188511552 0x128c4128bd1033a 0x150a07cc44701f2 0x1f8433d482587e2) (w 0x6ec08d82f68fc3 0x1f863f08bb7036e 0x21460ce81910d31 0x64436244138826))))) (q (q (q (q (w 0x64436848cd8e8e 0x64430748ed8ea6 0x104c221814511ff 0x23fe47f86e2920b) (w 0x2ca484c19117a1 0x145404049138076 0x246e5fd87428103 0x247e0a4814b0c9d)) (q (w 0x143c12e81d10479 0x24a65238746924f 0x1512496c0550fd5 0x194a49bc0d101a6) (w 0x22da329c1a50346 0x24ee221814b033a 0x241620981471209 0x1982484c9091551))) (q (q (w 0x25064fc86a30336 0x257636781910ea1 0x2782017c02f0865 0x20924b5c51b013a) (w 0xfd42a248258aa2 0xbda4c2c28b12db 0x6c45db82bf01fe 0x26fe0dd81b7035a)) (q (w 0x270624984950a55 0x256232dc72d0cb5 0x42c446472d8222 0x256607e8892911b) (w 0x272e0a4814b0c7d 0x10ca4d4c20f1351 0x1b2a4eac029004a 0x16e62dc868d1666)))) (q (q (q (w 0x1d2a466c8cd0ed9 0x62434649e98322 0x19924f7c74d13db 0x19963b68747034a) (w 0x27d633481a50e95 0x1b024f4c9e90d91 0x27e6351868302fe 0x1d2a50bc1890ced)) (q (w 0xb8418849e593ca 0x28ce2488acc9437 0x194c346819f0cd5 0x28f64f487848ca7) (w 0x17de1c783950bed 0xd461a889d502f9 0x10ca523c3f5051d 0xd4623b811306a2))) (q (q (w 0x14fa463cb41118d 0x291a252c56d094a 0x15c429f854105c2 0x23245424a479216) (w 0x129421548c985ce 0x285e0c18a1694a3 0x2a12532c11302f9 0xb945804a6d84b2)) (q (w 0x29d61a187f294e7 0x1d3435581830d95 0x3342a241838826 0x12ba209c42f13b6) (w 0x124424988650846 0x3ec09744938b0a 0x13dc552486581b2 0xe544c5847294fb))))))) (q (q (q (q (q (q (w 0x1c4a540c4bd090a 0xa3c2a04713864a 0x25bc0e38491092e 0x9cc05d435186a2) (w 0x2a4609a815d10ea 0x299653289d501f1 0x1b4a552c4470035 0x2da2553c6c50782)) (q (w 0x1d2a556c9250bee 0x26be59f8579135e 0x1424519846b0661 0x11bc238846b89ee) (w 0x12f444683509563 0xd464b7849512ba 0x4ba559c24d0615 0x111c53284c11522))) (q (q (w 0x27d44f481010076 0xd444c8857913ca 0xbe459f89af1562 0x11dc4848b3e86a3) (w 0x2a321a8c2f906a2 0x2594176858709ba 0x10045c941138226 0x194c3c1874c935f)) (q (w 0x44e4b381128f07 0x2cfc3c082e317ad 0x25bc1ad89f70226 0x26441df89af08e2) (w 0x15b44758b41107a 0x10c2089c3510a96 0xdcc46343bf894a 0x2e3c3c08b3e86e7)))) (q (q (q (w 0x44c23b8b73173a 0xd442a58b4111d6 0xd740ac812e8227 0xbcc080896702f2) (w 0x2ab21a8c96f08e2 0x142425e871315a2 0xac0f244a589ee 0x12141a089970866)) (q (w 0x1fa432b41e58a22 0x1044f144bd8e6e 0x105c2c381530202 0x1c943c581cf097a) (w 0xe3c1cb85790f0a 0x24941fa840108e6 0x6c25287131502 0x10617c8113088e))) (q (q (w 0x71c0e084970c79 0x6cc5ac88ce82a7 0x24c20e0c88d06a2 0x1e2c03d83c115ba) (w 0x1e443c2878d0d92 0x12040e085790ed6 0x10ac2ee84130666 0x79423582f90036)) (q (w 0x11c423781530662 0x70608984470082 0x230c54684dd1319 0x54c18883510b0e) (w 0x13cc3158910838f 0x14dc24e857f0f66 0x1ffc52944138902 0x7d42dd428f851e))))) (q (q (q (q (w 0x263418983111366 0x12f401d8413051e 0x62c0e784bb0d16 0x1e3436487250f16) (w 0x15e43b587910f0a 0x7940e083f5038e 0x11bc23581530662 0x111c00d804108e2)) (q (w 0x44c25182f90226 0x54e0c5868a8083 0x16ea0e0cb430b71 0xc444d8882d05ca) (w 0x640a941c78382 0x15e43c286c9038e 0x10602084770226 0x300459287350575))) (q (q (w 0x2bea0a9c10705aa 0x23ac52382e10dfe 0x44c020854b107a 0x175c3a3404185f2) (w 0x1c4c54085f68227 0xa3e46f8471038f 0x1502209c9770b71 0x154c546829d09ba)) (q (w 0x105e188858705e6 0x11cc3c5837f0b61 0x18bc37687871502 0x11fc30287bf0c0e) (w 0x1e14233876b0782 0x1f3445588e48857 0x25bc55d878b0976 0x11fc30287bf0856)))) (q (q (q (w 0x1e14147878d0782 0x15e43c4876b0f22 0x104203843708ce 0x10ae1e08370851f) (w 0x27c2252c26b1509 0xa3c2a584bd880e 0x207c4b745378082 0xa3c22685370b63)) (q (w 0x65434c40418082 0xa3e4fc8a170cf2 0xbe46d802f0f6d 0x14ce555890f0a65) (w 0x14de14182030d71 0xc022ebc60b12d1 0x236a29bc3030a6e 0x6ba2eec1e3022a))) (q (q (w 0x1fac4738055028a 0x50c23b887280ab 0x181e0a281b28bef 0x14641a681e1096d) (w 0x5140d782fe8caf 0x182c2eb86798fee 0x181e0a386068baf 0x19e22eec5dd00a9)) (q (w 0x21a40084679828e 0xe541c4884a8d33 0x1bfe16388d88ddb 0x1c9620084071249) (w 0x1cd6200840d0b41 0x2c8a39bc7bb035d 0x1004206895311d6 0x1dae0c58680881b)))))) (q (q (q (q (q (w 0x1de639787790e71 0x1bfc31647878082 0x1e2e25d824d0a4a 0x73c558873f0782) (w 0x1d0c39984470036 0x1044c8873d0e5e 0x10439c87870e36 0x1fa60c886be8f1b)) (q (w 0x1ce4397878d08ee 0x914189478d8082 0x167c5bb86008fff 0x14940cb86350d02) (w 0x18d639f83c10ffe 0x18d43ffc1850d7d 0x71c0e7873f0976 0x1c9422384730036))) (q (q (w 0x1ce43a187330e76 0x2a0439e86a10e26 0x11dc3ff41c78082 0x1ce438d86a1038e) (w 0x7920e3c78d0082 0x113c1a841e59576 0x25bc188841705be 0x105e090815e86a3)) (q (w 0x2ec05884c1009e 0x1742e18245061a 0x197c01d88650dbe 0x1a042278a75031e) (w 0xd4435f851f0316 0x79439e81cf0976 0x11ac00d873f0782 0x1d0c38d8733088e)))) (q (q (q (w 0x25bc23784710e72 0x1e340e380410e76 0x2d0c00c876a838f 0x11dc35f818f0cbe) (w 0x10439c878d038e 0x1c4c25e8372838f 0xb8c3d443518a96 0x1b6426a8afb107a)) (q (w 0xd44238896f16e6 0x25942a587390e76 0x12f44634351816a 0xdce2b3854b0e26) (w 0x135455a82e10c79 0x2d41a8837312de 0x10439d81c70a96 0xd4625d86fe838f))) (q (q (w 0x216c1e280710b85 0x1db21b9c7550cc2 0x6743cc41138226 0x298c0bc451f8d62) (w 0x1a3433581011546 0x11dc35581950332 0x170c0e7869e8c6b 0x19dc40384bb00da)) (q (w 0x68c1e086b50d5e 0x147c1268635033a 0x111c2f1801b0226 0x2a04020818308ee) (w 0x2a8c22181788227 0x11dc34186610202 0x1d340c181970336 0x44e0e381130d46))))) (q (q (q (q (w 0x110e3ce81910dad 0x147e39381910d79 0x93403d8351104d 0x1e5c3cc86cb039e) (w 0x1b4c0e7878a86a3 0xd440c888ed154e 0x11ac223801b03ca 0x2d3446684430a3e)) (q (w 0x11bc238881f12de 0x1b8a0f2c113038e 0x29d401d88650c32 0x2d344e48781089e) (w 0x7943a8874d12de 0x79608981c708e2 0xd462ae89ed0d95 0xa0c35c825b1391))) (q (q (w 0x11ae1088a2b05fe 0xffc235801906a1 0x79440f84770b0a 0x283a1a8c113038e) (w 0xbfc14186b904b6 0x1e02235c2111456 0x1b041ff846b0032 0x11dc40f83510e9a)) (q (w 0x71c08981e50b0a 0x139426e87d28227 0x82c4a882f283cb 0x11cc1ca838909de) (w 0x161c0f2886f1316 0xeba1a8c113038e 0x29d418986eb0442 0x21bc17943af8622)))) (q (q (q (w 0x11c44b783af03ca 0x44c40f858706a2 0x9645cf41e5838e 0xbfc515828304a6) (w 0xd462c2881f0422 0x2f941fa87bb1781 0x209418083cb08b6 0xe241ca84e8875f)) (q (w 0xbca1e5c98b08e6 0x11dc1d7846b8506 0x2a041a880190e26 0x79423b81c70226) (w 0xa0c12c86b886a3 0x207c10882ff1456 0x21bc2708a8c875f 0xbfc18882f309df))) (q (q (w 0x640e3811308d6 0x16141a883ff075e 0x44e08981c703ca 0x10320f2c1f5083d) (w 0x71c1a8c9f1080e 0x27c21d7c1130a96 0x44c2a583ff8e4a 0x2bec386440d8e26)) (q (w 0x294420089f0883f 0x152c1d78451081a 0x152c1a843af8226 0x24fc1138a2a86a3) (w 0x644758b9f0406 0x29541a88451171e 0x71c1d7858508ee 0xffa1a8c1130a96)))))))) (q (q (q (q (q (q (q (w 0xebe540854b0e26 0xefc23b8be5022d 0x27c4463840114a2 0x88c18189c70e26) (w 0x20f447582e105d2 0x15fc40f83950db2 0x152c0e383510ace 0x297c57d43518226)) (q (w 0x13544b284ff09c2 0x207c4b7854b156a 0x71c0898351127e 0x71e49688e68227) (w 0x264407c8a750f51 0x1e1c238896f0e72 0xd46020873b0226 0xd4423b87e90e71))) (q (q (w 0x1f821a8c0410e5e 0x116c0178115038e 0x343db402f821a 0x41c6008af505b2) (w 0x11cc19686ed005e 0x1cd414487131502 0xbe08983511676 0x8401380b11391)) (q (w 0x45458788db04e6 0x239c02a814302b6 0x2cec2f1802f088e 0x1eda017c11306a2) (w 0x2e7c39588db03ae 0x1bb427683e3042a 0x2a0423983950712 0x2cec39a8a550796)))) (q (q (q (w 0x43623b85850226 0x2f140eb84ef05ed 0x1fac08a8b0f11b6 0x4342388a3300aa) (w 0x44c1a8802f0b0a 0x6c0a9876a805f 0x1afc39d830907be 0xbc251873908ee)) (q (w 0x1b9a0a9c0410226 0xbfc10885871322 0x45434342738512 0x4342ee8055059a) (w 0xbfc59d821104e6 0x44c01781530512 0x288a02ac3af005f 0x25bc36c84d511f6))) (q (q (w 0x1cec2a5847116e6 0x11dc4288738821b 0x104397810d00aa 0xaea02ac02f0226) (w 0x2cec16d883d0842 0x152c47c82890b42 0x1b641ca893e821b 0x43439d80551216)) (q (w 0x104089802f0a96 0x2bf452f82ba805f 0x94121404196fe 0x15614382b70362) (w 0xd2a086c9230c3d 0x15344754113839e 0x9ce2fc841a82a7 0x8fa196c02703d1))))) (q (q (q (q (w 0x24f21a5ca3b137a 0xa9417643518aaa 0xebe2808aa0872b 0x1944113850b11e9) (w 0x5e409f8628877f 0x18a21e5c5a51546 0x19ca1efc08500fe 0x67435981a50796)) (q (w 0x64436a81a30d2a 0x25bc1ec89128797 0x2d6431443ff88de 0x19cc1e580f701fa) (w 0x69436a86950d66 0xf2e0c881a3033a 0x18a2206cb4d091d 0x123a210c0fd01ee))) (q (q (w 0x52c1ed445b8286 0x108403f817b0f1e 0x65c0cd86950ce6 0x287a1edc40d0d66) (w 0x374058870104d6 0x123a206c11f0242 0xb7c50f4421828e 0x994135813708d7)) (q (w 0x2cc05881670f5e 0x287a239c7a1081a 0x1acc031826b1362 0x11ae172846a89df) (w 0x18c27785a1861a 0x18a4012801f08e6 0x1a543ab80cb0842 0xc42210c6b30ce6)))) (q (q (q (w 0x1acc031847388d6 0x13bc206815e89df 0x1ebc09b440d8d66 0x3740af44ef82c2) (w 0x2a41358a1f0b4b 0x105c38040a98b42 0x108420680a900c6 0x61434a86730d66)) (q (w 0xf6c36a818b031e 0x287a054c3cb0eae 0xf6e23580dd122a 0xc32206c15f1366) (w 0x10341ed812d015a 0x19cc35989b308d6 0x5e436a818f030a 0xf6e05483cb0eae))) (q (q (w 0x103609787af0175 0x63c33989b308e5 0x123a1e5c3cb0eae 0x66c33983df0292) (w 0x1b540be845b0d66 0xf2e05483db0796 0x5e409f83df02f9 0x65c36a86730d66)) (q (w 0xf2c34a818b0342 0x56c05940a98152 0x2be057816682b7 0x2652060c13d0181) (w 0x2a43cd413d8296 0x68c00c86948153 0xf6e20488e28797 0x74415c80550579)))))) (q (q (q (q (q (w 0xeea1efc5150422 0x7241be43bb8f42 0x1ff41c2884b0dda 0xf7a0e4c58509fe) (w 0xeec0e88a4b0b6e 0xeb21ddc2110b0a 0x7244258487074a 0xeec10884ff077a)) (q (w 0xf2c3cd41c9891e 0x21ec04a81b0875b 0x296c45480108363 0x2b0c3a643bb841e) (w 0xf7e16782ba8797 0x5aa204c67917d5 0xfac500427384e6 0x284c29843eb87ca))) (q (q (w 0xdf220bc58509a2 0x3457644218712 0x11ae560845b8022 0x1992239ca5f1159) (w 0x142c1a8876f0a0a 0x141649e8557120e 0x34280870f02a1 0x194457d80130022)) (q (w 0x155c28283cf077e 0x24f41a88907092e 0x2bec5948b3086a3 0x143440084d11382) (w 0x14160a58844877f 0x88449f84871661 0x143427b83bf0a5e 0x25bc4f843bf955e)))) (q (q (q (w 0xefe1a883be8aaf 0xf3c2aa88fd129d 0x19221e7c3d31682 0xf3c1df43d3903e) (w 0x13a41c38608877f 0x15564b28bb0879f 0x13dc2aa893f090d 0x29321a8c351077e)) (q (w 0x148416d862b1656 0x12043b884f309fe 0x121c3a3824d127e 0x226c25543bf8972) (w 0x1c1c49f84ff09c2 0x121c41e8855077e 0xefe1a887730aaa 0x2ec22aaca5f0ae1))) (q (q (w 0x12ba1dfc3bf016a 0x10822d0c93906ae 0x2d4c3fe838500ae 0x1be425840578b0a) (w 0x17762c28adf180a 0x2c022fcc2071715 0x10842c1461985a6 0xf5c286852e8c53)) (q (w 0x2d6441d880a8c6b 0x1d2231ec0191546 0x157c363464996da 0x1dec0cb818b0d4e) (w 0x2d1c18882df0d12 0x16cc13583128abf 0x19242afc9b30abe 0x5d407e88108b67))))) (q (q (q (q (w 0x1b1c31e81430116 0x1dec0d181910d12 0x2d1c3a485b30d4e 0x2d745a5455f8abe) (w 0x2d8c00c818f0d8e 0x6943a4819b0d4e 0x157c3bd860d0cce 0x1441818b468b67)) (q (w 0x20e42d9880b009e 0x63c3638b630032 0x6943a4819b0d4e 0x157c3bd860d0cce) (w 0x5e40a18b468b67 0x2d8c00c85b301fa 0x63c3a486a70d8e 0x1dec0d2819b0c1a))) (q (q (w 0x20322afc55f0cce 0xbba2d9c0350206 0x4ba2b4c569054a 0x23c23d460d804a) (w 0x131c28585308c7b 0x194628780a28c93 0xdaa0b0c0d902c1 0x94c515465f805a)) (q (w 0xb8407546678406 0xd3e014834e81d7 0x15ca339c01908b1 0x29821cac56d072a) (w 0xfda2b6c83d0e32 0xa0c1ea467981a6 0x8fc196823c8d03 0x1a1e10889ac865b)))) (q (q (q (w 0x11ca344c7191079 0x1a8e1108227127e 0x22b214bc2970b21 0xd5c1a746a78386) (w 0x75432482410966 0xeca1a7c50f098e 0x2a321abc08d08f2 0x2a1c52744b389ee)) (q (w 0x154c357c5810a86 0x1ebc20b46b18506 0x100433c441791d6 0x1b1e10882fe8cf3) (w 0x8a36fca9302f1 0x1b9e189831103ea 0x1c0612188a903d1 0x149a383c97d02f1))) (q (q (w 0x13c02a470d890a 0x1e6202ac2b70486 0xb1c397470f8322 0xfec3a647258e86) (w 0x1cae12e89c487f7 0x2c6a1a8c8df06a1 0x1aa39ac37b0426 0xe1c4814757808e)) (q (w 0xc4443f86e6870f 0x16ea3b5c1430606 0x1f923b8ca1f0aea 0x84428a823f03da) (w 0x1e1e0a183028ee7 0x65c36a876b0d65 0x645c885770316 0x1e6c3d0848f075a))))))) (q (q (q (q (q (q (w 0x68450e43ad8152 0x26c4456478b8346 0x1b543c386b28f1b 0x1e345c88191033a) (w 0x2c1c0e4878b0d2a 0x1e6c05483ad0422 0x1e1c35440a9891e 0xc244f4819d0393)) (q (w 0x84405485750f0a 0x72436443ad891e 0x29c20e4c18d0332 0x29fc5104695890e) (w 0x2e4417f8af1138e 0x123c28a8211075a 0xeb605485750f12 0x15da359c0d1177d))) (q (q (w 0xe14247817f12a2 0x2a42ba86a90d66 0x1b9a0bfca9f091e 0xc0c1c2c311053a) (w 0x123c05485750f12 0xb4c51880408dab 0x15d43c4847305ae 0xc44020c48f0152)) (q (w 0x1b5417e8815004a 0x2a42ba82f902fe 0x5b4020417f891e 0xc4414e86e70606) (w 0x2a42ba878902fe 0x62c3c2417f891e 0x15dc36ac0a90aea 0x123c17f820b0dd6)))) (q (q (q (w 0x7d425982748f17 0x222418986e7014a 0x15d43c4878b0d92 0x82c18083ad0152) (w 0x5fc188848f05fe 0x2a42ba8a3d02ff 0x1e2e4f2878484eb 0x5fc3c6c1790032)) (q (w 0x15d41d680d104ea 0xa443c7c0cd0152 0x264314479b853a 0x82c27f81b911a2) (w 0x15d43c487710a0a 0x1e6c143829d0152 0x67c3344505891e 0x2e440548575010a))) (q (q (w 0x211c3c6419f82fe 0x123c0bf83ad033e 0xb642bb80a90aea 0x28f43cd82b50a0a) (w 0x67e0bf80a90aea 0xc0c0278b150ddd 0x123c14380a90aea 0x2c540d74505833e)) (q (w 0x67c2828287042a 0x4b42bb4505891e 0xd9c45f46298312 0x28f21b3c12d0262) (w 0x22223b8c0a90aea 0x123c13a83030392 0x2a42ba817f1722 0x6bc012878c8393))))) (q (q (q (q (w 0x2a42ba817f075a 0x123c0e482fd042a 0x1e6c066878c8f37 0x5fc24781c905fa) (w 0x1e6e0548575075a 0xa7c012801d0c51 0x2a7c3c78291035e 0x14140e482150f36)) (q (w 0x5fc5c8848f033e 0x6640a186a8833f 0x1bbc04286690f1a 0x2a42ba8a030fda) (w 0x4f40bf8b91075a 0x1e2c2478275033e 0x5fe054857502fe 0x5f20cfc2151451))) (q (q (w 0x123c0bf819f1406 0x2a42ba83ad0032 0x67e459832282ff 0x5fc05485750f15) (w 0x11cc15a80408393 0x65c3c2404185fe 0x15dc0e4876b0d52 0x15d43c4848f02fe)) (q (w 0x1b5454f40a98152 0x82c37585770152 0x123c0208311091e 0x2a43b840418622) (w 0x95c35c40418082 0x2a613e89271476 0xfea0bfc5151505 0x1a3436581c98312)))) (q (q (q (w 0xa2402042758f02 0xa464ae879484fb 0xad63388ae90f31 0x2c7411a848709d5) (w 0x2a3456282a10572 0x8d62bf85850aa6 0xba15cc3f309cd 0x12fa1d6c5850b2a)) (q (w 0xae416a81c1105a 0x18642bf82350ab2 0xb4c44e41c1903e 0x1b6a11ac25903a2) (w 0x289c273825f05aa 0x186424a82cd0b0a 0x7060e084ff0382 0xfca15cc27f07bd))) (q (q (w 0x22e45e581c105ae 0xb5645c8bca85a7 0xb5c4f9823509cd 0xb5416981c10ab6) (w 0x42645c8109059a 0x10f40e0c0e90831 0x2024065817c846b 0x128a166c09d08f2)) (q (w 0x2cec57d41098212 0x9c38a42d394be 0xb5e39b87ea85ab 0x24dc28a84ad0f6d) (w 0x2c3dd82bf11ce 0x139416943df8512 0xafc15d81ef0b0e 0x7bc5ec42d38512)))))) (q (q (q (q (q (w 0x15041528497057e 0x6b21f9c2890576 0x161c1ef83f3038e 0xb4e14482d3057e) (w 0x1fac14484e507a9 0xb4c0e382d7022a 0x10ec3e642d38b0e 0x1344287853087ab)) (q (w 0xb5e0e382d687bf 0xbda111c4950445 0x52c45b42f78032 0xfee2a5853e87e7) (w 0x2922243c51b106d 0x46c0e4448f8a22 0x7261d686fa8237 0x179a251c5191355))) (q (q (w 0xc9453a44bf8016 0x13964e088c089a3 0x2e72273c81f129d 0x143c1a545059682) (w 0x15617e80548697 0x11aa1a8c56706a1 0x52c1dd446b8a12 0xd3e12e834e8777)) (q (w 0x15661088515047d 0x13422adc55b01f1 0x14244ab44d18652 0xeee04883ba8aeb) (w 0x15de17282df0019 0x2c7a2f3c0c30231 0x229c35e46198976 0x165628d85948c53)))) (q (q (q (w 0xec2338c9b10dcd 0x15f21d8c7b11106 0x125c24a87a1005e 0x16bc5688010892b) (w 0x1b5602386f68b5f 0x28222d7c5850b5d 0x4222ccc3370b32 0x1ea439c41099032)) (q (w 0x1784241868c8db7 0x1bbe2f086ca8907 0x1bee53888990ee5 0x121438aca590b5d) (w 0x14bc07a852a8e6f 0x3d61c584f9079e 0xc0a147c163051d 0x13e62c28527112a))) (q (q (w 0x16142db8b5f1455 0x1240b3420f841e 0x1e020a7c155029e 0x1614077452785e6) (w 0x131c29684b081df 0xcc437d89e68a5b 0x161452b80ef0b5e 0xa24249898b08ea)) (q (w 0xd0432d843081df 0x16142c083310a76 0x271232dc493075a 0x46a3b8c4a303f2) (w 0x1b2c34685b91366 0x59c03185b88237 0x262c07083ad0bc2 0x76c35c811b051a))))) (q (q (q (q (w 0x16141a684b70926 0x11dc07786570032 0x46e57c858281df 0x12bc25b81f30e82) (w 0x161407785450846 0xaea077c493075a 0xbde084882f05ee 0x12dc0f987fd0e81)) (q (w 0x16142a28423095e 0x16020f9c493075a 0x7cc07783ad0526 0x2b7c15b865a8527) (w 0x6f42c285030a0e 0xade1d6854b0b06 0x76415e8429096d 0x161415b86b91102))) (q (q (w 0x14fc0f984931316 0x2ec04f42b78526 0xf3c4c386f9071a 0x18e40fe81f915ca) (w 0x2b7a15ec4b10d72 0x152c15e81bd01ea 0x11d42c289970662 0x2c249898b08ee)) (q (w 0x3bc15b89db001e 0x3d6149853f03e6 0x1c3215ec4c50cf9 0x108e0de81d5042e) (w 0x108c35c89490cb5 0x11d42a580f5057a 0x14fc249898b075a 0xadc4ed80cd001e)))) (q (q (q (w 0x3360f980ef0526 0x16bc077c2070659 0xe3427440f58b0a 0x15120f9c5850732) (w 0x552146c3f5051a 0x31c4b64293809e 0x41c59242b781c2 0x5940c141078032)) (q (w 0xe362218758857b 0x1c6a1ccc6290dad 0xb9438a44238e4a 0x11d418882f30032) (w 0x110e5e584771212 0x41c08487811795 0x11d430484ff0b5e 0x110c4bd84770b0a))) (q (q (w 0x2dba083c965075a 0xeb42c04443875a 0x41c37d80188927 0x27ba257c58508ea) (w 0x12de29386cb0a4e 0x13161f0836b1255 0x11dc25782f3096d 0x1f6446d44af8886)) (q (w 0x1094249853b095e 0xe442c14425820e 0x85610a84f88723 0x8543fb83431255) (w 0x11d429a84951316 0x124e0838545042b 0x41422182f305e1 0x124c218810711de))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc37588fe85e3 0xa3423b82f1022e 0x124c218810711de 0x16dc00c811685e3) (w 0x124c21882f10012 0xeb423b81ef0b06 0x109447781bd051a 0x1fdc08342f1820e)) (q (w 0x64082820f0a8a 0x41c21288ef019a 0x13e417e828e819b 0x11d41d6830f041f) (w 0x262c15b82f10a8a 0x11dc0838425019a 0x41c23a820e85e3 0xeb423b898b056e))) (q (q (w 0x9b413584c4841f 0x262c1d68583041e 0x10a423a8535092a 0x23bc0668117003e) (w 0xbc40fc8107051a 0x7e23b84250a8a 0x41c23a85850df5 0x160c10a8106819b)) (q (w 0x7c2188545075a 0x64147401f884a 0x11d427c82fd05e6 0x15141d6810711de) (w 0x6415b8477083a 0x7c221898b019a 0x3363fe86b8803f 0x7c066811b0b5d)))) (q (q (q (w 0x11d429a8495020e 0xeb43fe401f875a 0x267a066c01f15f6 0x160a083c25b0b0a) (w 0xeb42c2823d09c2 0x46e066825b003e 0x60c107c0fb0f95 0x41c0db847704ea)) (q (w 0x20408d81ef03e2 0x2192040c0cd04b6 0x11240a9411b8f8e 0x54c26a892a82a7) (w 0x12441d6854b1286 0x11a200fc0cd003e 0x54e0e8862503ea 0x20623b80811391))) (q (q (w 0x20410ac01904e9 0x29cc00c408188ee 0x7c1798081019a 0x25c200fc0810212) (w 0x35a00fc01f075a 0x53c0b1408181f6 0x35e0d88242819b 0x13c20a7c9b10b71)) (q (w 0x13a20d8c4e90446 0x185c42e428f8842 0xee415842b78742 0xbf6074883085e3) (w 0x19621d0c5150035 0x27c4203840111e6 0x152c2f188a112de 0xa7457d43ad8082))))) (q (q (q (q (w 0x106a1dcc3fb1006 0x3a424d83fb90ae 0xbc2558b47066e 0x120426e84df09ae) (w 0xb8c4b289b508da 0x174425c85e305a2 0xee41f283ad0992 0x23ac20f804109fe)) (q (w 0xee638983ac85c7 0x107a200c42b08fd 0xca422a8b8f05d6 0x2ad41718854883b) (w 0x13fc2a583ad0652 0xb8e020893f0772 0x17ec3eb85c91549 0x12ac07483370832))) (q (q (w 0x137c16d83ab136a 0x2d1c1f4848109ba 0x10dc1af8359089a 0x174420e846d05c6) (w 0xee455a899109fe 0xc9c020854b127e 0x19aa171c3ad0652 0x2504355874d0332)) (q (w 0x1d541e087468333 0x152c24281c88653 0x10721acc04105c6 0xeae192868916e6) (w 0x11b41d5896f0671 0x11e439c8aa90316 0xd6439e83370e66 0xb8c39d801f168e)))) (q (q (q (w 0x25bc25e43398082 0x62c23683ab171e 0xb8c23c87391552 0xd66020854b0e76) (w 0x101c1d6c4550aad 0x1042a5873b171e 0xbf41e0873e8773 0x298416d89b50646)) (q (w 0x7c5a384670e72 0x104171854b0392 0xee423683590956 0x11e43ba82fc86b3) (w 0x62c16d8aa9136a 0x2d1c233846d14c2 0x10417181c9003e 0x101c39f8739075a))) (q (q (w 0xd6420f88eb082e 0xb8c2a5873b16e6 0x279216dc3390082 0xbf616d857905ce) (w 0xbf424680eb13c9 0x2dcc1d5836514c2 0x15e43c2801f12de 0xb8c0e4849105b6)) (q (w 0x101c4f880410a96 0x2792075c0410a96 0x231c28283ab05c2 0x23ac49f832309fe) (w 0x15e43c280eb107a 0x724242849105b6 0x3ae02082e30a96 0xf7a16dca731391)))))) (q (q (q (q (q (w 0x17bc32242e384ba 0xce6019812e85fb 0x1b6a086c10d0939 0x2f4423681a3167e) (w 0x1040758b6e86b3 0x234a1b2c91b01d7 0xeae008800d0026 0xeb654a87fb1261)) (q (w 0x195216dc2db0b71 0xee60b183010822 0x166a0f3c4bb03cd 0x138a1efc33701e2) (w 0x4ba127c071049e 0x1822208c1350546 0x1acc17f44178af6 0x1d5c05c441d8606))) (q (q (w 0x10962a588ea8843 0x107a214c10905e5 0x25e4494441f884a 0x118c0b544258666) (w 0x17ac2d685cb0836 0x208c0b5442b8be2 0x1e740d286748863 0x2c00f8a6a8887)) (q (w 0xc0c14186e6889b 0x3b413c43018602 0xfc4225842e84f3 0x27444cb444b803e) (w 0x121400f83411576 0x67434144558a22 0x1aaa234c6770d1a 0x12045984195832a)))) (q (q (q (w 0x8c42e481ff10b6 0x17ac2cf88bd0466 0x2722249c1cf0be2 0x12be04c84958112) (w 0xf2a25bc5111489 0x250a1e5c6610926 0x12ec3ac8ab709fa 0x216c0e783c50b86)) (q (w 0xb542f1871d0eaa 0x1d4c3a8806d17a2 0x2c4218027096e 0x21433080970036) (w 0x942198099005e 0x124e23b89610052 0xf2c38e88db17a1 0x210c00d84930e92))) (q (q (w 0x2c0368097010a 0xa425b8753004a 0x12bc49443cb804e 0x118c182827705e2) (w 0xb5438e80f10272 0x40d342f18e92 0x8642c785910b6a 0xabc118829503d6)) (q (w 0x16a440985bf0562 0x7fc178816b0b4e 0x1b843a7853500da 0xf2c36080f10af2) (w 0xb5438e81cf0e92 0x9c01484b70ea6 0x5ac14a80c08003 0x1704409859d055e))))) (q (q (q (q (w 0x73c11981130b7a 0xb5438e80f10002 0x14d40368bd10af2 0xf2c36080170e8a) (w 0x12dc3a987490e96 0x600d80270052 0x40438a0f0e99 0x1f1a000c3cb0d82)) (q (w 0x10cc3a8827512f6 0xf2c014801f004a 0xf2c24a8001005e 0x5e3fb89828003) (w 0x15d2013c01f0b0d 0x30628484f712c6 0x2a12089c01f0081 0x1abc4d686b903ca))) (q (q (w 0x152c2b641e58a96 0x8660fe8b8883d7 0x8ce4d18abb0661 0xa5604280fd02ed) (w 0xbc6084810f04e9 0x2722182c2d30081 0x1021e5c109021e 0x641784463896e)) (q (w 0x62436b449385a6 0x1c3c36941898d2e 0x124e2498040892b 0xf2c24981dd1145) (w 0x124e13e894a83bb 0x2382257c1dd01d5 0xe1c4e644bd88ea 0xd2423a87f307a2)))) (q (q (q (w 0x1f3c14880330112 0x40c1f784750212 0xb3e1678bf08693 0x37c0978407015d) (w 0xc8403180b307a2 0x37c19f8456815f 0x75c2d9890d0062 0xa4416780af001a)) (q (w 0xcc1a4810f0306 0x12bc08483cb0112 0x239a018c2f10206 0xa2447786fd01a6) (w 0x32c36384be815f 0x7c05784850512 0x2bc5e982d311ce 0xc41698289003e))) (q (q (w 0x154c53c410f8082 0xafc0e88013131e 0x746145883f040e 0xc446582f70b0d) (w 0x70c289810f01d6 0xa2c0e88217037a 0xc40d78041021e 0x75e2ad8bca83a3)) (q (w 0x2f2a10bc7db0025 0x11e448442899212 0xc40848bcb0ab6 0x121415fc10f06ca) (w 0x263c27f821685a7 0x20fc28982d309d6 0x43c0e888d30516 0x8520e8c0410062))))))) (q (q (q (q (q (q (w 0x11b210ac10908f2 0x10540fe84410266 0x76449a86f5091e 0xd4c31583e5080a) (w 0x2674291853f168e 0xedc19985511316 0x85438583b50762 0x13cc27b877f049a)) (q (w 0x226427481b10036 0x2f441b2898f0e6a 0x10408788a10212 0x6c60e8837b0a26) (w 0x12141b2803103ad 0x6c608780410362 0x4240d884790511 0x43c14441b1821e))) (q (q (w 0x106a0e8c4790212 0x9341f285211176 0x12e45a3801b0a7e 0xd1c34e83330c72) (w 0x24d43f884b7091e 0x12145bc83ab03b2 0x4245e881b101ca 0x13cc28980411142)) (q (w 0x43c27b877f09fe 0x43c1b2803103ae 0x276457041d183a2 0x12144c3837b11a6) (w 0xc402081d1057e 0x26a2018c1b1021e 0x2d3a04ac009012a 0x2b7a087c9fb03c2)))) (q (q (q (w 0x136a0d8c4b103f6 0x5da0e8c36903fa 0x520ebc14100fe 0x42c088885f0342) (w 0x856033816683b3 0x29a210bc27f0df9 0x19c4181427f88ee 0xa8e151815e8517)) (q (w 0xafe19b843b0831 0xb4e01580250fc9 0x17ca0e0c4410381 0x139c29742f18422) (w 0xb7415d42f79302 0xcfe17c80ea85bb 0xd3c39584c715ed 0x28d21a3c25d0b0a))) (q (q (w 0x1cac12b8b1d14be 0x8f408487510152 0x227a054c51903be 0xf1452e839f0972) (w 0x1df41b686610052 0x7d457e8b5304aa 0x9143f2806d0ea2 0x146406b8747047a)) (q (w 0x2a43aa81df050e 0x2682054c1090422 0x146405489df00aa 0x4245e8821105fe) (w 0x24ba02ac1090e06 0x1b540bd40a98a22 0x204c46282b0847b 0xd62143c2310b7a))))) (q (q (q (q (w 0xa3a158c1750286 0xa0c1dc8a9b0af6 0x18843c38bad096e 0x11e423b85850082) (w 0xb4015816f0012 0x1a3423483590aba 0x11a404282b10612 0xc24346855d0ca6)) (q (w 0xd642048040805b 0xb6184802d08d2 0x2d64396827f0cf5 0x15745a68358851f) (w 0xb418484690d1a 0xcc419d8356805b 0x259402042b187a2 0x5ec0a5846c8613))) (q (q (w 0xd26396867b00fe 0x17841a489eb08d9 0x1a1c1e943498d1a 0x104583825904a6) (w 0x42410586a6869f 0xc4c35182f286a7 0xd5e0e181090622 0x154422b89210fed)) (q (w 0x218417f857f0e26 0xc0437382e9044e 0x206c188831314ee 0xd4c0e1881f0ed6) (w 0x1e721b4c34f0032 0xdee36b8675031e 0x19742b187dd0bd1 0x10c21cfc18f0876)))) (q (q (q (w 0x19ac2f480f100de 0x1f8a037c39f0e4e 0x1bc36587d50876 0x15fc13b854706f6) (w 0x89c09c846705fe 0x206c37382c105d2 0xc4c3da83011366 0x70c40f855f0622)) (q (w 0xd3c084801b06a6 0x792037c35706d2 0x24fc05a896509c2 0x4e62b3806f103e) (w 0x1abc02041e58082 0xc4417982a5053a 0x1020f2c1e50212 0x11e42c342a58d62))) (q (q (w 0x123c02042e98a1a 0x1bc4a881e485e7 0x16f42e5836e80df 0xc0624b8bec83cb) (w 0x1021a7c5450081 0xbc4a143538aa6 0x93e1e2824e86af 0xda635a81850f39)) (q (w 0x193a1bdc94d0081 0x23dc0d4809b138e 0x1d6412f86748353 0x4b434b8189030e) (w 0x182c327802b0042 0x2bbc14e829f06d2 0x35c0b489550352 0x271c28d830305fe)))))) (q (q (q (q (q (w 0x1d640c686748313 0x25540c4866704aa 0x62628d89c70606 0x247c121802b1125) (w 0xc0c0c486d7109a 0x1020c4c9c70a36 0x63402a41a98506 0x1a5a02ac6d70456)) (q (w 0x12d455c8133030e 0x19d416985150646 0x22b414f81bf08e6 0x1544e78211096e) (w 0x15633a86d7096e 0xa0c510818d0eb1 0x2c1c06887a30d2a 0x62433a86d71342))) (q (q (w 0xa400e80550422 0x193c11b8097010e 0x268402780d1160e 0x10200ec21105fe) (w 0x7ec09b4029889a 0x2f202ac1d109b6 0x14a430440bd84c6 0x14f41fb810f0656)) (q (w 0x78437e89db091e 0x7c2c2800b1512 0x14a411d40d1890a 0x84c44c87df0c12) (w 0xfa40dd83270656 0x2b4439b82a1050a 0x12a40ea84850b0a 0x1232087c01f0152)))) (q (q (q (w 0x7c34084fb098e 0x7b43244133890a 0x7ac00c82ec830f 0x15fc1138507145a) (w 0x12442c28afb0b02 0x1a0a00fc01f0272 0x68433d4139805a 0x63631e80188313)) (q (w 0x161412d825508b5 0x7ee112895e83d7 0x10211bc84f0081 0x153c020423b850a) (w 0xa162a080408507 0x102150c5430081 0x1fdc02042d3890a 0xc8e29c804085db))) (q (q (w 0x1021b4c54b0081 0xfd4020439f87e2 0xec62a680408757 0x1021dac7ef0081) (w 0x250c02043c58b56 0xfbe46d80408797 0x1021f8c98b0081 0x261c02043f58f8a)) (q (w 0x102649f8040880b 0x1021f4c3e90081 0x2674020441992f2 0x11064e180408863) (w 0x102226c9b70081 0x1fac0204467912e 0x11ce4c6804088d3 0x10223acad50081))))) (q (q (q (q (w 0x21bc020448592a6 0x12465b78040891f 0x102254c83d0081 0x2d402044af956a) (w 0x12c64318040816b 0x10206ac0d50081 0x23cc02044b5975a 0x12fe4c28040896f)) (q (w 0x102262c5350c6d 0x175c020402f805e 0x71e0e38040898f 0x102264c5370081) (w 0x1bfc02044d596e6 0x136e29e804089af 0x10226ec8dd0081 0x2e54020448d891a))) (q (q (w 0x139e340804089bf 0x1020e4c1c90081 0x239c02044eb8a6a 0xb5e16b804089e3) (w 0x10216ac2d50081 0x25c4020441f883e 0x140e39b804089f3 0x102146c28d0081)) (q (w 0x54c0204425884a 0x9e013804082a7 0x10222ac4550081 0x85c0204505935a) (w 0x8ce1198040842f 0x102000c0010081 0x112c0204017802e 0x2be05780408897)))) (q (q (q (w 0x102283cad90081 0x25cc02040a98152 0xd5e1ab80408a5f 0x10215cc2b90081) (w 0x43c02040d181a2 0x4ce0998040821f 0xd9200fc01f0081 0x662020c9b5058e)) (q (w 0x143c013413f827e 0x24410987008a6b 0x59229bc5150012 0x14ee4dd853982aa) (w 0xcba29ec1a30059 0x2a4c383432f8e5a 0x150619287228a7f 0x1a7c2a1c76b1369))) (q (q (w 0x68c0cb86bd0e3a 0x19fc39387290316 0x26cc48b83108a8b 0x152c4c9865c8a97) (w 0x15364bf871d0a8a 0x69435e85430e39 0x1a7c3938729031e 0x36441445438a9a)) (q (w 0x2a4a2a7c1d7153a 0x1ca44b7854f16b2 0x3f40ac8a9c8a9f 0x1ca44b7854f052a) (w 0xa54042815a8a9f 0x154602e8a92852b 0x1b7a0bbc1770166 0xa544be817700fe)))))))) (q (q (q (q (q (q (q (w 0x25bc01d854f0f5e 0x15440ba42958e52 0x26d20adc15b0166 0x22c0ba80fd1022) (w 0x5640b78a9c81fb 0x22c0ad87af01fa 0x25bc01d82950032 0x152c38e40fd8e52)) (q (w 0x197407e851f02b7 0x15142a6869f0a86 0xc443fe891681fb 0xa5607e851f0e3a) (w 0x2144be81611051 0x2ae0bd80ab00fe 0x2ae0558aa312f9 0x4b42c081f50ad1))) (q (q (w 0x25f40ab8a930672 0x2e4059817700ba 0x14fa055c0ab0a96 0x2ae055807f010a) (w 0x25f45f18bf51311 0x2a4a0abc0330072 0x2fd40ba81eb17f2 0xc844c441618116)) (q (w 0x2fc20bac72903d6 0x5bc083817516e2 0x64045816112fa 0x3f414a81570156) (w 0x25fc0ad40ab8e52 0x2812055c0ab0d3e 0x41e188831316e2 0x41c38e81a30e4d)))) (q (q (q (w 0x2ae055867f01fa 0x2ae05585430cb9 0x14b207ec2d30391 0x8c59841078a16) (w 0xd4c24b850b05ee 0x110c3ac4107820e 0x2f2c0d2845e82af 0x8c3c3815b97a2)) (q (w 0x7140de81c304ce 0x6644e481c506c2 0x7141b040238f6a 0x1ce2011c02304d2) (w 0x11fa0b0c6a10ffe 0x53c4e44175878e 0x5de27b852e829f 0x9a426c8a8d0025))) (q (q (w 0x22bc31a852b099e 0x25bc286827b09ee 0x11bc4e4829107b2 0x2ea0e2c27501b2) (w 0x14c2134c26900c6 0x9bc26980b90ca2 0x7140bb82690026 0x9d44b783d90076)) (q (w 0x3c00589c90522 0xb9400941c588de 0x207c13dc36705be 0x1a406c815f0196) (w 0x71401189770b72 0x1ab2065c00f08e2 0x7163ca86cf030a 0xf64198803b0175))))) (q (q (q (q (w 0x15e4350429184e2 0x9ea14ac0fb00de 0xa44354829501b6 0x14ca14ac00f00d6) (w 0x159c1928501071e 0x15e40b0433984e2 0x9ec0b0c0fb00de 0xa440c280db0f0a)) (q (w 0x1ac0e28483052a 0x8c00781810672 0x1b2214ac0cb0306 0xa4406d827b02c2) (w 0x1ac14a86cb0bc2 0x60401181c50672 0x32e00780cb0306 0x36e2bb8033026d))) (q (q (w 0x58616f82e50021 0x36c307827b861a 0x108206dc407081e 0xf6419882910076) (w 0x32c36585e101b6 0x60419c8271038a 0x193206dc1830046 0x29ea14ac6f3030a)) (q (w 0xcc1488549004a 0x120c13d806b052a 0x9c419c802301b6 0x32c0c18181038a) (w 0x1bcc0c7801480d7 0x15dc318800c81b7 0x1a40af80dd01b6 0x11c4065815512ee)))) (q (q (q (w 0x1a6011806b12a2 0x8c03481610621 0x12cc09b40698826 0x9bc51a80dd0532) (w 0xec134819114fa 0x55603589c904ea 0x17409781050de5 0x2f6c14941c582ba)) (q (w 0x374208815f020a 0x28541ff826f103a 0x9d401d8269038a 0xcc44e483d902aa) (w 0x1ac23784710196 0x14a432f41c580d2 0x10445298a8d0232 0x32c137881d16f6))) (q (q (w 0xa46035803b04d2 0x17409780250de5 0xa4450a80b902ba 0x55413a803b038a) (w 0x32c19889c907b2 0x1a4035846f08e2 0x11c423783310532 0xa64198406980d6)) (q (w 0x556035846f08e2 0x2844545860d0145 0x2ec05c815d00ba 0x2a642598a52838b) (w 0xf6401d8155038a 0xcc406589c904ea 0x1ac237847100d2 0x1ae4d885de8077)))))) (q (q (q (q (q (w 0x9ec18685770c1d 0xec209802300d6 0xee40f80cb00d2 0xba034ca73145d) (w 0x2aa2035c11311c2 0x55603580cb80de 0xac20e2c1690905 0x1cb4371427b8a26)) (q (w 0xa4623b827f16b2 0x652085c10b13ad 0x2b6c3a641958346 0xd2214ac139032a) (w 0x6409c429988ee 0x1eac55186e28563 0x137219cc22b049a 0x14c25843499482))) (q (q (w 0xe3e00086e300a2 0xc1c4ee84db0eb1 0xa1c23b84bb01ca 0x93c0e7874906e6) (w 0xd2438e838f0ea6 0x1fc028866110b6 0xe6c00086e31482 0x147451c88430e06)) (q (w 0xff41aa428780da 0x2fe37a83c1017e 0x1bca183c32708cd 0x24604880970f3e) (w 0x2c00681e10409 0x1bcc0d286e2840b 0xd40964349802a 0x25c0f08242806b)))) (q (q (q (w 0x115c1d7833083c3 0xdce47f86f286ab 0x15921c7c9c90106 0xf4406443af9042) (w 0x1602064c81f0106 0x33c1fb8403149e 0x36c30740cf897a 0x134489833081b7)) (q (w 0xf4404180c906ee 0x11e441a404d903e 0x109c20d855e8107 0x3261f280e50666) (w 0x87a145c81f0515 0x12f408c40938126 0x57a1bbc1090012 0x25bc06643e580c2))) (q (q (w 0xfde2278147103e 0xfdc40f83e50f8d 0x2408b81190246 0x7dc18b41238212) (w 0x45c092831083ef 0x582092c1090012 0x45c092813711aa 0x207c09181090012)) (q (w 0x17c0178164824b 0x184390816480bf 0x12ac0e782b6862f 0x26d42e8877f06ca) (w 0xcc41b583330682 0x1841f082b50606 0x281c01781650096 0x26640fc82590036))))) (q (q (q (q (w 0x464186805f0022 0x47c090812306ee 0x45c09280df01ba 0x12e40f81090012) (w 0xc44090802f0199 0x45c1bb804b028e 0x12e08480090232 0x12c18887b502c1)) (q (w 0x207c0848009022e 0x143c4168a268097 0x207c198405f903e 0x45e40f87c680c3) (w 0x4a08cc81f0859 0x207c0084013903e 0x3640f800c8023 0x1eba08fc81f0db1))) (q (q (w 0x207c38c4123903e 0x96640f8418824b 0x1ae215bc81f12cd 0x207c5374331903e) (w 0xdae40f84ae8683 0x2ca21bbc81f1791 0x207c07143e1903e 0xf9640f84c881c7)) (q (w 0x11aa1fbc81f0d31 0x207c1ec43ff903e 0x100e40f840c87b3 0x1232203c81f08b5) (w 0x207c277440d903e 0xeee40f83ba881f 0xf421b3c81f06cd 0x207c1a843d1903e)))) (q (q (q (w 0x104e40f874086a3 0x107a20cc81f0aed 0x207c212441b903e 0x8ce40f8232883f) (w 0x4ca1c2c81f0709 0x207c0f54133903e 0xd8640f836083d7 0x58208dc81f0235)) (q (w 0x207c13d4161903e 0x81640f820484f7 0x1a21aac81f06a9 0x129a034c82d1362) (w 0x1ba210c75d01e2 0x15e43af44258226 0x2e0402f8018884f 0x198c34289b104e2))) (q (q (w 0x6440c7818b0e8a 0x9c6089847a80bf 0x17e3b0805f02d2 0x1cc2216c24506c1) (w 0x17c4c84427884e 0x110e0c7876080bf 0x17c361847910b1 0x16840c382f288af)) (q (w 0x178c273813301c6 0x17c361850b08ae 0x142c01382d309f6 0x1f94213405f884e) (w 0x23c22186628267 0x174c59c81cb0266 0x1b0c07884a70bfe 0x126a099c75d05d2))))))) (q (q (q (q (q (w 0x17b43eb839d0e2e 0xc6425381878bf6 0x17c3b2831f0636 0xc6c18c818685d3) (w 0xb8c1ff4187863e 0x1d8421d8769171e 0x22f445a42e3886e 0xb8c03683a30bd6)) (q (w 0x61c20a831f0636 0x1d82171c319063a 0x98c3a28663034a 0x126c25c8a6704c2) (w 0xedc1ce85eb117a 0xba4074868505c6 0xc643ae81330eb6 0x17c3b2831f0636))) (q (q (w 0x109a099c509004e 0x174c155827705fe 0xc6418f84a10c3e 0x1d940998705039e) (w 0x10b411642e380be 0x187c2cf82e303fe 0x4cc38281cf0942 0x17c3b2831f0632)) (q (w 0x1d1412586628267 0x91427b830f0c6a 0x128430f859f0fce 0x1d9418f8319039e) (w 0x92e09982c100be 0xcb4243808f05b5 0x142402f82a70ab2 0xd443b442e38422)))) (q (q (q (w 0xb8c1308745058e 0x1c14108826190e2 0x92e099839b0496 0x17bc1ce83c30ec1) (w 0x126c131861d0cc6 0xc6c18c84b90696 0x17c3b282a7063e 0x14d425342638422)) (q (w 0x17ac45e84a10552 0x98c40083b7073a 0xc7c18d8319030e 0x61e02f87650266) (w 0x1f9c1ce82451769 0x187c30e859f0bde 0x61c38281cf0942 0xc6c18c824b0eb6))) (q (q (w 0x92e02f8765063e 0x1d7425380e90d09 0x1d12131c1130032 0x256c25342a989ea) (w 0xaa2171c6010032 0x198c1718685058a 0x2cdc03680710d86 0x17bc160831b0746)) (q (w 0x73c250861d0bfa 0x1d9418c831f0e0a 0xc443a2405f80be 0xb041a88769058e) (w 0x92c0ff875b10e2 0x1d6a02fc13300be 0x7fc02f818704c2 0x17e21381330496))))) (q (q (w 0x1c618f83191121 0x161a099c8790ff1 0x1c430e85fd04c6 0x2d43b241878e0a) (w 0x186c3f34187830e 0x24c430f859f0ba6 0x93418f8319039e 0x1582125c05f0ece)) (w 0x12e414d85210f82 0x72c0e682f30b1e 0x17c3b386e50ec6 0x39b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105562713940032),(3,14647012050793696149510),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,842269347921608838),(12,14966702233),(13,1425454),(14,1116995523670302840),(15,616567892414942084277013479592),(17,1974445),(19,1949911),(20,1035946125620854931),(22,10201079832),(23,14832820430),(24,1695927),(26,6789163011584847675527),(27,1121528812863299737),(29,16175046814),(30,954875282531164297),(31,72846562074686396581355654),(32,102266795728953),(37,7121154867514808877195),(38,7822351841237635571851),(42,74962256302719863272710292),(43,1004415979152089261),(47,16173785143),(48,14228750536),(52,869290945954390046),(53,1810647),(55,14362878139),(56,1612345295944212527),(64,64987511238522682488291475),(65,113812004135051),(72,864787346394071183),(73,999912927401320587),(74,8486434621845811880075),(84,1040449175492542598),(85,1490998),(87,124259176767671),(90,2040039),(94,1085490119501537425),(95,4605263154588083785193258374979610622590205986),(96,132506319560910),(100,188030649950359),(101,117660697477150),(102,8117405148834849521810),(103,14161666199),(104,69823694258445499334254727),(106,1099002566376079540),(107,71938724025357503626002578),(109,711649015138173062),(113,1004401684494221471),(117,2039994),(119,71939572589096243238903976),(122,569519823286596754498462802088),(124,9150621010532305518689),(126,134155922563293),(131,1103514415696503010),(132,1581239),(133,968361341193633888),(134,31435871780642546117820438),(135,5030614531587615510790321420492934),(137,1827031),(139,119311441690777),(140,67103316034431699526033555),(141,7933018772341022417032),(143,136903762043084),(145,14832836817),(146,136903761952921),(153,93698650868095789881024550),(156,12886147096),(158,102816283877515),(159,864778550032621712),(167,12147998864),(168,7822338331537795268742),(169,102816619552937),(170,121508988174366),(171,136352327925880),(173,12886425744),(176,869296444452053131),(186,12987016787981905887309),(187,1974453),(191,124258371461295),(192,10604478608),(193,12886196380),(195,1121527160776450103),(196,5608467799828595482641),(198,8228211714066404745359),(202,10469515289),(204,12886179984),(207,1855615545748684856),(211,1342104577746755594),(212,12550840499),(213,23757471843),(214,91819019944070),(215,94018043199622),(216,74962256325246109491863718),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(224,12618117929805699014681),(226,10470227999),(227,12550856843),(228,134155587018973),(230,4326659009528739938984619910380057733672304679),(232,136355549880457),(235,8191070527389523124363),(236,7932816107058651807841),(238,113812004331655),(240,8781690606818346393735),(242,412439344547089440561368749610893110755334),(243,299615645461887276137289482254),(244,1035927981128999046),(245,8228058602125911007374),(249,124259780894861),(251,106115221495945),(253,66498742309037108775592088),(256,810742502202245148),(258,72846303838287613058605191),(262,1585388578895831128),(263,7932928700348475007112),(266,990904629574475924),(267,1017931175812309138),(268,128102769434758),(271,999886538987913355),(273,130304208887976),(276,108202698242195238399959087),(281,15503925452),(282,12618009843414642122777),(283,15839584426),(284,131404592963727),(285,12148170899),(286,549699784971363265621804597387),(292,13577348635934796931113),(293,56521746642957351250223151),(295,34155954825249060334985233),(300,1117024664487002310),(308,8892267487368790024328),(312,14966964382),(313,26297162157915291007500302),(314,12886196376),(316,11437373171306787553299),(317,7933054828629254725777),(318,12550856883),(319,118208171581587),(320,102816485163155),(321,16712114357),(322,16376414386),(323,58035339139938382456430656),(324,12886425758),(325,106115422699673),(326,124259243876499),(327,67103315804722276919812120),(328,7932964730245274017856),(329,837756402512576655),(330,12886179992),(331,2312442301262406305528384630046738),(332,7932816109807967805464),(336,16376283314),(337,833265447403208844),(338,14362828981),(344,122608432824344),(345,7969822195093903450262),(346,131955220938833),(347,968386083359547545),(348,100617461899414),(350,990897481742237836),(351,103367622153040725921095702),(358,113811198828691),(359,6752323568832181616776),(361,1892579),(362,102816619290759),(363,102816619356294),(365,96218610122896),(366,1121496924475826326),(374,102816350814342),(376,134702725243055),(377,15571148966),(378,792727552393306248),(379,132507124990128),(382,129661463581753731118129226),(384,134702188298408),(386,14899699895),(387,1044962121506005198),(388,2040034),(395,7563930768479567855755),(400,6494033123002691993736),(401,16443531443),(404,8855365002463449587776),(406,71939572589096243238879400),(407,67103315804722276517159008),(408,98968060395688),(412,4503170349046203111111335348674607),(414,83571004612695),(415,2039867),(416,1121502422503882887),(418,136353804386393),(419,72846304031963840062546089),(420,864771402468769926),(423,15168323762),(425,2007221),(426,72846304004942242701181104),(427,136905037111502),(428,12886425752),(432,1974448),(433,127243907148985244444270679),(434,1523832),(435,8154379716068944035988),(436,2040053),(437,16711614621),(439,465523393786755840861655188370248951742470),(440,1080969473886650465),(441,864777999672754310),(443,6899906536868456636566),(444,113643491624268673533354039),(445,102815746965651),(448,13245271208861257801798),(450,12953477291),(451,923349533773119624),(453,130857051988138),(454,136352328040568),(455,7637816824515427164294),(456,14765662413),(458,75264192533143952200892568),(460,9150449851754554531870),(463,14430150867),(464,1957934),(467,589329282504856493531709431974),(469,14430134419),(470,36574175493948582075613232),(471,1544801199621603384),(472,16712114389),(474,12550660243),(476,74054823861060566055600280),(477,8781492451183856705675),(478,124259780747437),(479,1121515068297052238),(482,1121515066820493479),(485,16712040668),(486,2028478670243140771177216585777168),(487,1071986468854571214),(488,116562259992721),(489,102816418201768),(490,113643491678320666228826199),(492,132505379938449),(493,1777877),(495,257522661221303457866307723295),(496,98967590625448),(497,129754922934453),(498,102816082624666),(499,8523395679932774531207),(500,134155586945236),(501,9002812801486598889555),(503,102816619479190),(504,15168364757),(505,842260551895662620),(506,15571148998),(507,842272097640358027),(508,1071953480082833547),(509,1616840100485316630),(512,871582330290318916059782643791),(513,547222695745580433061920735368),(514,15839584458),(515,8781460923237484789902),(516,2040044),(518,117659825176744),(519,517514552801962505459857457288),(520,972877035583225992),(521,98967590600871),(523,9039976577088641155276),(524,869296444452053127),(525,136903694647468),(526,842266599411122319),(527,614090802930859809135422660672),(528,1540348724801626143),(529,9150449853955188408377),(530,14966857915),(531,1523779),(532,136352395329688),(533,101250895091998261088796686),(536,15168381141),(544,136904365793461),(546,12953395353),(547,1818799),(549,118211795427478),(550,12550619283),(554,127008023060618),(559,12483428368),(561,15503769766),(563,1044962121505947848),(564,12550856874),(566,12483493912),(569,15168086194),(570,16712007864),(578,136903292051637),(580,122408203798455938494070850),(581,7626485626920758319577906935300162),(583,15168135349),(584,2040028),(585,12550856877),(586,131951999451201),(591,31435871654537908059422734),(593,1044962122311000233),(594,136902151053457),(595,188030850195478),(596,16711876792),(597,13825949774),(602,16376316075),(603,16376455378),(606,1761487),(607,124259243843731),(608,999917328803635350),(610,102265185525790),(611,102816082534534),(616,999917328266371207),(618,2039981),(619,127243907094936548807204902),(622,102816619511962),(623,136904366014676),(625,255041945181199821217651351566),(626,74962293218737005958660296),(627,124259176767669),(629,115),(632,12550856858),(636,1802421),(641,8523400178032495157416),(642,12550840490),(643,100616455315603),(659,9150404814658769977441),(667,1035927981598695563),(668,66497782979255087148400778),(669,8117405148834849456266),(670,10201342017),(672,136354006147224),(682,9187577545776241746090),(684,102816149790862),(687,1753174),(691,16712081601),(693,131957033476281),(708,14351864145614343323654),(709,36573843362457421347078166),(710,14499438098204019736582),(712,2312442300355490579888528234397714),(713,122406174417886809864421391),(714,14430101679),(715,123617129618052973334986786),(716,31435871731116696058249230),(717,31435871654542306642878486),(719,3547439),(722,815237854552858764),(726,3547423),(728,14832697501),(730,3186987),(732,10604445840),(733,98967590600794),(737,34155991687194967395319822),(738,85772108693601),(739,14315123807345938333762),(740,108202661326189092844003375),(741,3449175),(742,2548015),(744,15436562534),(745,3547447),(746,80273610948675),(749,3547457),(750,5030631862748276263157399928823974),(751,8892199937224012447774),(752,86871888822369),(753,1974494),(755,7896026205551422775430),(759,3514703),(762,100957481194278136622710854),(763,968376734893449369),(764,1071952930192629902),(768,118208171548814),(771,1022419930287661190),(772,1071986468854546636),(776,1035908187906162790),(780,36574175471421784959795225),(784,102816283877533),(785,71939646596776408078729384),(787,1950157048700657686),(791,3481969),(797,963872582959571002),(799,1080944184179867760),(801,6641602578040793268321),(804,1085494517749383337),(806,702641815480746012),(818,113262583742542),(822,58337017233056073467568159),(825,8228225255655572308142),(828,121510397894811),(839,810742502202212376),(841,102266662387880),(845,1117024663345430617),(850,810742502202146832),(861,9187347845151808798750),(867,12550815919),(870,127004197142558),(877,105565599760442),(878,549700389434255049740580765750),(884,927821796849270862),(886,121509793718447),(887,86871888822302),(889,80273610948704),(890,3383639),(891,6641535016349532831884),(892,1071984816164249742),(893,8781668105863780753577),(896,71939572589095693147291782),(900,15503966415),(904,1085491767493902508),(918,999917325447733383),(951,927840490828922958),(952,1040455770481967273),(953,102816082632846),(956,105565599793210),(959,16107651184),(961,12886147216),(963,102815747006621),(965,12886147162),(979,8855504605810728960144),(982,12322934001327489499206),(985,3383655),(988,1117019159009239136),(990,999912930488230030),(991,3449209),(993,299616552525258935523852427281),(996,3383599),(997,6789108968389319221384),(999,999899733261688967),(1000,3088743),(1003,3481959),(1005,100617260703894),(1010,102816082608270),(1011,11142297321521979711530),(1018,10469466140),(1020,11437526296992653131814),(1024,16175136976),(1026,999895335215218833),(1031,3514721),(1033,3449143),(1035,6862904954082770862138),(1037,14765531309),(1038,98967590600800),(1045,26599578134329822517215302),(1046,12953444525),(1049,1116998272918749241),(1052,999886538988003475),(1053,999901932285010067),(1056,12550815883),(1060,1071959527463968934),(1061,129755929600175),(1065,1085494517078286505),(1067,2941271),(1069,1080969473349263407),(1070,13208413754460270542886),(1072,121508115734677),(1075,1117025214175502509),(1077,1085463728873529489),(1078,1085498366644265136),(1081,999917325447807129),(1082,1116998273120780461),(1083,1035927975893524519),(1086,65289669010057027776749704),(1087,102816753819802),(1090,1693488165703065656),(1091,6862832853051513225232),(1093,55617229232785142051913864),(1095,13872496542762075086873),(1097,113810125013127),(1101,8375664084311025746090),(1106,16376537308),(1108,1071952929991499918),(1112,7969898747490334834823),(1118,3449191),(1124,136903694753961),(1126,113262583857230),(1129,102264380407942),(1131,999886538786611339),(1136,1818831),(1140,8191345248066774139019),(1142,1035933478015516769),(1144,1022417731398590602),(1152,896308694488260742),(1154,7084391984306607669345),(1164,106115422691473),(1166,6789090952341408063623),(1172,8486466157489234174016),(1176,13208413754460270772294),(1177,1121523865060974759),(1181,7084391984856363483233),(1186,136354006221005),(1187,100949475338882491699814470),(1196,113810125037703),(1205,7637740263871517638790),(1210,999899733261754510),(1217,102816284008602),(1224,1892574),(1227,1071983720075436198),(1228,106114214731921),(1229,1974492),(1232,12550791322),(1234,1085463729074946190),(1235,119311374639259),(1240,12953493657),(1241,12953428113),(1242,12483739702),(1244,36573843430029008950460454),(1245,120956816351372),(1247,74960485190077466081837190),(1252,12886196368),(1253,8855279415932480438384),(1257,4827785482278861670450123736801302),(1258,999917878961627271),(1264,8781438389294415822982),(1266,105563317608538),(1268,105563720261722),(1269,118210050646163),(1274,105562780737626),(1278,8523395679932774949014),(1279,1035927976296177703),(1285,12617969311018801094687),(1286,7674768869354344947848),(1292,279805884750272098667825020966),(1293,16711688373),(1297,837768498281513018),(1298,999895335215243399),(1303,810742502202261534),(1306,864790096045736000),(1307,824256600088977543),(1310,12886196314),(1311,8486434611399444652182),(1312,7084391984856363483200),(1313,71939609680763667063554182),(1319,121510397894802),(1323,130857051840685),(1324,15168037037),(1328,9187577548526832779416),(1329,716157561896435770),(1331,16175136944),(1334,136902151102633),(1337,106114617516185),(1341,53199082445646305766228104),(1349,6457072074813548388382),(1351,1004399485672153223),(1354,13577348635934797389872),(1355,111225640025577860217970735),(1358,7969898747490334834833),(1361,999886538719502471),(1363,8855364983771751915550),(1364,12483543070),(1369,11806425149670160793647),(1374,119311374590104),(1375,614090803558139179633424572587),(1381,114912791191690),(1387,999899733261787283),(1391,74962256325246109491724454),(1393,999899733261762713),(1394,8781713152855103619244),(1405,124806650757288),(1410,9187451429043555442858),(1419,136903225057464),(1426,824254950418882710),(1427,102816082665619),(1432,16175087786),(1441,12953444497),(1442,1116988926331912283),(1443,14362820694),(1444,788217356300263559),(1446,122058341343389),(1451,71939609680763667063554191),(1454,716158662683549838),(1456,16175055023),(1458,963885233048445062),(1464,14765465781),(1470,102816216883354),(1478,8781474434036165386382),(1479,136903694655641),(1509,1523808),(1512,12886425664),(1517,842259452384034912),(1529,13758734493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x188c0f681f10171 0x29c25c866305e6 0x18bc2918521076e 0x4cc11885cf00da) (w 0x17c3b3824d054e 0x1d9411b84f305a6 0xa5a099c7050496 0x204c31582ab0492)) (q (w 0x73409985bd0f92 0x8dc0d384f30b6a 0x1b943b181ff0436 0x93417c80050006) (w 0x1d94163805f0ece 0xaca001c7050496 0xbcc311868503de 0x158c25c8437023a))) (q (q (w 0x9dc14285470ac2 0xa9c15782ab01ca 0x1640987bf05a6 0x14942b2847d0ec1) (w 0x140e582f30972 0x16f43e487bf0c56 0x1a12099c05f0ece 0x9dc09a82ad023a)) (q (w 0x10dc25b82850192 0x172c2b085650a8e 0x32616987bf1026 0xedc05380b90cc5) (w 0x7e4064862d0a4a 0x2b7c0d884b903a2 0x72c036846305e6 0xc099822d045e)))) (q (q (q (w 0xb1c02f8767049a 0x1da4125876505a6 0x74406440038e0a 0x118c17981b10972) (w 0xc2c2ec80050396 0x17c3b3824d0006 0x92c3b282d3058e 0x1d140c387050ed2)) (q (w 0x82c1f0400389d6 0x132c29084f3046e 0x1616984410972 0x17bc053c7ad0ec1) (w 0x1c408ec61d0193 0x144428987650eb6 0x1d9c382831b0632 0x29a001c00300be))) (q (q (w 0x1d92053c31b0632 0x17ac45e80710a22 0x1c602f8767014e 0x1c603885130eb5) (w 0x1c14038802700dd 0x1654001c4270006 0x1c040158a3e80e3 0x1cc410887e50ee6)) (q (w 0x146c153875f0af2 0x198a04ec003013a 0x1d843f2818f011e 0x12843b481cb01d6) (w 0x10842fd87d71262 0xc64038809d0d86 0x1d9c3b28003063e 0x474498407180be))))) (q (q (q (q (w 0xc640758769013b 0x1d9c3b2831f0636 0x29e038875b00be 0x47608984470005) (w 0x1d9c18d83190191 0x326038875b00be 0x25c2ea8149002d 0x172c21086c30a6e)) (q (w 0x1f9403683a30bd6 0x1d6c00182a70636 0x72c08e80a700e2 0xc7c064861d0942) (w 0x2b7a038c7650632 0x123c52b87710826 0xb4c28c8211016a 0x1c4001805f084e))) (q (q (w 0x1da407282dc8007 0x10f421d84a70d0a 0xf042f5882b0b96 0xc7418d83190f5a) (w 0x17e3ae80030e3e 0x2292038c25d0481 0x1cc2053c801041a 0x23c43ed40c98af2)) (q (w 0x11ec1f18afb027a 0x9f42498587015e 0x15e428484f70e62 0x1d7c001871f0062) (w 0x39408985e281cb 0x1d1429e876081cb 0x476001871f0212 0xc38f85850609)))) (q (q (q (w 0x161a09ec0270267 0x3fc16e41338266 0x9f41cd811d08f6 0x4cc001871f027a) (w 0xc6018875a823b 0x47608e80030e3e 0xc38f811505ad 0x17e02f8760822b)) (q (w 0x9f40728767022a 0xb5a08ac0030e3e 0xc38f875b03ba 0x12b40134115822a) (w 0x71c2ea413387de 0xfbc0f18133051a 0x456001871f022a 0xc6408a809d0ec9))) (q (q (w 0x4743b4831f0636 0x1d9c02f80e50ece 0xc38f827d01ca 0x324001871f0062) (w 0x44c22340038ebe 0x17e037874c8063 0x1c628c81d500e1 0x2763f2877303d1)) (q (w 0x3ba064c3ab035d 0x1be423a40e5837a 0x4562c2884881df 0x27d401b845307b1) (w 0xde3c2856713ca 0xe4058839307b9 0x27d423c808b04b6 0xbac5398b1713d2)))))) (q (q (q (q (q (w 0x2e201bc0370f0a 0x27d412d80390116 0x1e2c01b878513d2 0x6843c2403794da) (w 0xb9c18a826b0cd2 0xdc00c868b0f16 0x4760fc8474806f 0x3aa099c2e7062a)) (q (w 0x1fc0db8171089a 0x2af401e80b9010a 0x9d4089867306be 0x106c1ed81330f06) (w 0x47201ec1bd037e 0x116201ec03d03ea 0x2e42b78b170762 0x1be412081f103de))) (q (q (w 0x9d43c1825b0116 0xf409981130b0a 0x1be44998240827b 0x9d43c1825b0116) (w 0x1614099803d027a 0x6341c7809e807b 0xfe41208a8f0122 0x4d406185850032)) (q (w 0x15cc0fe81f9026e 0x6f408988c9078a 0x2e204fc03d05d6 0x96c01c808f07a2) (w 0x23e00c827105b6 0xbac2c2808b01dd 0x27c2298019011e 0x5cc3e540c3807a)))) (q (q (q (w 0x2782077c0190122 0x22a45ae81d30426 0x11d209ec5850482 0x4f404b80ef0432) (w 0x23c17580c30332 0x27c229801914da 0xf4175811d007a 0x23e0b88016807b)) (q (w 0x25c0b8837b0359 0x27e2ac81150422 0xe4045813d14f5 0x10c426f40c3837a) (w 0x25c04740ef8226 0x1dcc1d286fa811f 0x16140bf83bd081a 0x9ca08ac11309ce))) (q (q (w 0x10ac1d1846108ca 0x2214142407b80f6 0x9dc0e582d305e6 0x204c3df82ad055e) (w 0x18411989fc823b 0xf9c064413d8226 0x4b2064c113085e 0xcc425181fd0ad6)) (q (w 0x31c0838abf15ca 0x12fc1a784b70476 0x150419283ab051a 0x14441c580590192) (w 0x13f4202837506ae 0x31e16983f1027a 0x6bc1a6899b04b1 0xdd41c48357018e))))) (q (q (q (q (w 0x13f41c5840500b2 0xb4c1f8813d064a 0x178c12c40598a22 0x241a684550612) (w 0x266a063c2d30226 0x11e402b40c18182 0x103444d8b048193 0x14dc04f82110192)) (q (w 0x32623b803d022a 0x5bc010889b0269 0x268404e87e500ae 0x2d1408a8537013e) (w 0xd94064801d0d2e 0x10f421d8479086e 0x7624c84770abe 0xa141f4810f060d))) (q (q (w 0x290c0ea850306a6 0x1614169811501a2 0x10ec3d2847708f2 0x15e00e84770abe) (w 0x3d404ec2270811 0x1a445c7809f81c6 0x7402b803d016a 0x157c23c8437087a)) (q (w 0xf404f401d88ee 0xfea02bc0b508f2 0x3a414e849b07d6 0x1a3424085710972) (w 0x2e3c1848283072a 0xf423b855f0e4e 0x2d43cb833700ae 0x122202bc4770abe)))) (q (q (q (w 0x6ac304861306fe 0x27e00185850902 0xe4180847303d5 0x7cc1c383e9016e) (w 0x13a41e786090656 0x22c2fc847708f2 0x1bb42be40b78b0a 0x19042b08bcb0a8e)) (q (w 0x1e743dc89310f66 0x2f434d40c98f2e 0x2f2a05ec4770192 0xcdc05e837d1096) (w 0x2dc16985370f2e 0x157c3c98479013e 0x27e23b83450f3a 0xcdc12283ad0d35))) (q (q (w 0x13843cb823f10d6 0x11dc2c2848105a6 0x2de279808b0f3a 0x2dc05ec1151795) (w 0x27e23b855f013e 0x1a6a05bc2111795 0xdf419280c909ca 0x11e423b85851596)) (q (w 0x32405b84ec8193 0x2de3cb83370b0a 0x13dc34d82510759 0x1e5c19b80b709e6) (w 0x2f424082d30a6e 0x1e74419809f0cd6 0x743a6843700ae 0x7627584770abe))))))) (q (q (q (q (q (q (w 0x166c25c803d0729 0x1d341628797066e 0x157c393868d01d2 0x141b2405788ee) (w 0x130c3cc85cf0c5e 0xd943108194800b 0x93400282ad04ee 0xf41ca84c30f32)) (q (w 0x1a3416280e900ae 0x6c21b87270e9a 0x641a2855f067a 0xac2002c477003a) (w 0x157c00e8005087a 0x11e41df400588ee 0x1db421d84790eee 0x157c23c8437000a))) (q (q (w 0x274072400588ee 0xdc2dd8585016a 0x1e443458019171e 0x143c2843b087a) (w 0x1621b84770abe 0x1dfa00ec4950ea9 0x272c3bf4037889a 0xde005803700af)) (q (w 0x20204ec1df0a0d 0xc00340818756 0x27e00185c6800f 0x163205bc0030b11) (w 0xc24540bd8006 0x3d600185928193 0x2fa083c0030799 0x3c02540038006)))) (q (q (q (w 0x2fe0e286ee8097 0x1cb2087c5150bf1 0x24ec482413d88ee 0x61e0178a4e82ff) (w 0x7ea0c6c517074d 0x145407241a78386 0x6b608489be81cb 0x2fa06bc51b01ad)) (q (w 0x44c25a41af8532 0x6de007823c8363 0xc0a04fc0b7013d 0x2de0a18621070a) (w 0x59a0c4c1890029 0x113c2d841bd80c6 0x95412989c8838b 0x72e14086f2838f))) (q (q (w 0x97c0e3866d00d1 0x1042034ca730626 0x16c20e3c1050066 0x37c03041cd953a) (w 0x1a5c0c586d683a7 0x78e27c842883bb 0x76444941e9805e 0x12f40f441ed802a)) (q (w 0x16e44d986ba83d3 0x7a40c581f38622 0x9fc04981ec83f7 0x1a820f6c1130b8a) (w 0xcfc0bd83f3102e 0x7ec0f6808d027a 0x7a40cb81a10226 0x26cc50d864283db))))) (q (q (q (q (w 0x1e1c51141fb894a 0x7ec50d89b307c2 0x7a419f81e9094a 0x5f410f81d883f7) (w 0x5b421741d98226 0x69c37b839f0892 0x44c3528313044a 0xbc099827f1436)) (q (w 0x7ec2e281ed03b2 0x7a40f981a103d2 0xb841b541338316 0x1294347416d8bc2) (w 0x26cc09985b902da 0x1ac5b8416d8b72 0xc440b681090a4e 0x5b60d785c480d7))) (q (q (w 0x27540c4804f036d 0x44c14781d904fe 0x4cc035816d1436 0x24c04c8188834f) (w 0x6241a083108127 0x47c07088e9042a 0xbc50d81a70892 0xa3c13f81d90126)) (q (w 0x4cc035811302da 0x764049802f03c6 0x1ac0b6827f051e 0xcba035c1130266) (w 0x6da049c27f0226 0x5ec08580470546 0x11e188811302f2 0x11c03581431795)))) (q (q (q (w 0x235c379404780d6 0x44c17c89eb14c6 0x19ac5e58099827a 0x1a3402386ab0326) (w 0xa7c420404780d6 0x2f6c0e5805d02be 0x386132826b103a 0x27fc3f385cd055d)) (q (w 0x14140ff80c70f2e 0x286c3ce82cb01c2 0x1b2c07382450212 0x9ac346801b103a) (w 0x2ac1898bcb04ca 0xc4023806b0212 0x11c2dc8047017e 0x542023c9990063))) (q (q (w 0x58420c80650982 0x48419080b10172 0x44c06680df024e 0x6f4009406b861a) (w 0xcec05140bf81b2 0x594032805d00c2 0x4844ea82930866 0x33403580df0252)) (q (w 0x2d0c18682df017e 0x4ac217406b8226 0x14ec0af840301a6 0x3ec06c801300c6) (w 0x332051c113001e 0x48c50640bf839a 0x33405f81170256 0x61c1e880ba817f)))))) (q (q (q (q (q (w 0x49c217806b02ba 0x44c05f80df0252 0x1ae18682df0146 0x1ac082804b11a5) (w 0xc418682df0146 0x1ae0188919008e 0xc2051c1051239 0x11c44dd40bf9232)) (q (w 0x83c09880ad022e 0x59a056c0dd01f6 0x12c02e8131038a 0x37405180ad0376) (w 0xc405f869305be 0x11e0358265008e 0x80451781851039 0xc402389991366))) (q (q (w 0xc2023c0311362 0xd4006406b9362 0x36a01ac1050832 0x60401880fb0096) (w 0x894189404b808e 0x7dc0964035806a 0x240408c40a385ca 0x28c00980670236)) (q (w 0xd402580db01a6 0x44c0b181670092 0x1ac02381810062 0x113c08288b0806b) (w 0x113c1ae84328093 0x60401885b10226 0x19e0258035008e 0x12c03381c5025d)))) (q (q (q (w 0xd402381810062 0x12c02485b08097 0x11c0c08031006a 0x1a940c7881c806b) (w 0x12613682670bbe 0x12e006801101b5 0x124011830d05ca 0xc401a80d900d6)) (q (w 0x206a024c0470302 0x11141e9828b10c2 0x1ac01a8bcb00cf 0x63c22f40ad8062) (w 0x11c03580ad00ce 0x160a01ac031006a 0xb943d3803502aa 0x1a402483110626))) (q (q (w 0xd60188047015a 0xea400a83ab0869 0x404300811312b2 0x66c238864c802b) (w 0x10d415b83ab0de6 0x13c4ac83a9002a 0x40401388730c02 0xbc0188113006a)) (q (w 0x11e20c8310802b 0x8e402388e10141 0x13c01380151036 0x44c01a88730c02) (w 0x28c00940158062 0x24644d988d3018a 0x4044d88015027a 0xd44398601009e))))) (q (q (q (q (w 0x56c00ac0310226 0x21400a81990bee 0x19bc0d28796804f 0xe4c05840318ea6) (w 0x9c0be40358172 0x1e0a013c1110226 0x9e0138015027a 0x184006834310f9)) (q (w 0x2ca023c06500c6 0x2724089803313aa 0x5413a8027002a 0x5413a4049804e) (w 0x37c023404f804e 0xcc0e38135025e 0x12402781051392 0x540c18027002a))) (q (q (w 0x23b43cb4047804e 0x3406e81668093 0xcc05d826904de 0x27240c1811700ca) (w 0x13e00a8027008e 0x2c00482d50a71 0x27240c180650166 0x8c426b85bc8013)) (q (w 0x1b425d81cf0002 0x402c80488003 0x13c00e80090156 0x11441c68105005e) (w 0x21c00d80bb048a 0x19401980b30112 0x544e48183022e 0x5413a8027008e)))) (q (q (q (w 0x544e44001804e 0xcc13a4009804e 0x2601380150012 0x37c268839100c1) (w 0x9d40048105025e 0x5408980010306 0x37c1e8802f004e 0x9d40048105025e)) (q (w 0x5401389c90306 0x48c1c840098002 0x9d40048001022e 0xa2000c015004e) (w 0x541ac400981f6 0x2343de827a804f 0x1fd43bc40298226 0xa400488d303ae))) (q (q (w 0x2f445e5819d02b6 0x54089844b00b2 0xa2401381010002 0x3640404009802a) (w 0x41b982ed028a 0x540c182750012 0xa601782bc804f 0x3c000805b071e)) (q (w 0x2724013805d028e 0x3e00a81830012 0x103c06f83d10051 0xe417a80b303ea) (w 0x169410480510022 0x9c0a389c900ba 0x2400a82750306 0x13419d80608023)))))))) (q (q (q (q (q (q (q (w 0x57c18b802f01be 0x44007805302ca 0x24013814700ba 0x544e4818304ea) (w 0x2640bf8178801f 0x44c14a81990202 0x240078001002a 0x24c0d182908003)) (q (w 0x42fb81390f06 0x600a8009001e 0xf2a004c1f90069 0x3ac1a2400f89fa) (w 0x88c23440118226 0x19e4242401585a2 0x15fc00a801f10fe 0xda400ac1c90226))) (q (q (w 0x44013c4910952 0x44c1a28437007a 0x84417885548023 0x27410b85028053) (w 0xd1c16984790226 0x1774017c4790226 0x77c23c811305a6 0xe60848358806b)) (q (w 0xb4c233832707d1 0x1882023c4790226 0x9d414a803904fa 0x12ec3bf40398212) (w 0x13e16989d2809b 0x8d415f83330ba2 0x14616580e90b0a 0x13a029c2d30181)))) (q (q (q (w 0x2dc1b2404f8b0a 0x65c0ee86b50eb2 0x1342e840598346 0x151c25c8047014e) (w 0x180c320888f0aca 0x11e425580510dea 0x9d2023c2cb1552 0x251c200404d8196)) (q (w 0x1bc19983710e96 0x13c06086050bd6 0x11c0d182d3023a 0x3a4165804d08f2) (w 0xe42af80ab00b2 0x13e089818b0022 0x8d431086270bfd 0x3a40378929052a))) (q (q (w 0x13c3a340518346 0x13423c806f00a2 0x4402c82cb008e 0x44c01c855f0156) (w 0x105a008c1a30316 0x1bdc19183b9072e 0x1e1c1da81a90362 0x9d4310814308f2)) (q (w 0x2f2c02f806f032a 0x4600881130b0a 0x1bc23640398272 0x4600881130072) (w 0x12144c189a70051 0x3aa014c1130352 0xda42488a61002a 0x4401e80110226))))) (q (q (q (q (w 0x42412980e48023 0x20b4009804a802b 0x4e0088a73029e 0x75425181f90319) (w 0x44c1698a59081a 0x13e41a980fc8073 0x641388039008f 0x2d0c00940398022)) (q (w 0x4e14480110032 0x12e1a981c90b01 0x140c06881d50151 0x6402380350226) (w 0xd600984790022 0x11e00880ff0571 0x13dc071825d05ed 0x4400c858510ce))) (q (q (w 0x1360bb80350026 0xcdc2b287d11261 0x17443bf80410976 0x1065e883650956) (w 0x2d1c02084810095 0x134089803508f2 0x11e0098047000a 0x24c41b682fd0c39)) (q (w 0x13fc19b848109da 0x17443bf8a59040e 0x642c283650956 0x11e40898b470022) (w 0x12e02680350026 0x3fc59280e31796 0x11c00980110032 0x22c0f580c2809f)))) (q (q (q (w 0x10343e1853708be 0x2f441b285d10efe 0x151c00880190096 0x14020848101aa) (w 0x4c23c8035009a 0x11c0278113168e 0x444d880059796 0xd441680e2806b)) (q (w 0x4c002801914e6 0xa92002c0eb0022 0xd52009c0050226 0x4d4096886d0816) (w 0x21ac4d2803f02e6 0x1034102820304ae 0x14089858505de 0xbe0088019005e))) (q (q (w 0x214c324809716c9 0x4c017807104ba 0x11e400880190226 0x5241bd402f8072) (w 0x103410181e10372 0xd62c283bb0226 0xd40ea82d30bb9 0x64089802f0026)) (q (w 0xe423c80050022 0xda400f80ee8027 0x4a00fc03d004e 0xddc04a4013816a) (w 0xa8406980cf029a 0x70c0d482f11306 0x11a2013c011037e 0x2c9c0a6402f8406)))))) (q (q (q (q (q (w 0xbc04a832d16fa 0x44c2c2840d0406 0x10743b94027804e 0x6413880270422) (w 0xd600980050022 0x6ca01cc1a90d8d 0x9f451b84dd0292 0xfe0088113015e)) (q (w 0x1c0412180211115 0x2df40a4817102de 0x80c01f82ef065a 0xeec0088113081a) (w 0x1dca010c5850072 0x842c283bb011e 0x1400980350072 0x9c2010c0110032))) (q (q (w 0x140088019004e 0xeec01f801e804f 0xa42068203004e 0x44c2c28021007a) (w 0x4c00280110032 0x160c0ac83668043 0x35c015801117e6 0xbfc1f282ef0372)) (q (w 0xcb411383f7164e 0x80c2c28271005e 0x8401c8113081a 0x4400c80050026) (w 0x44c206802f003e 0x4400c80050072 0x26c3038016803f 0x54c04a81150ee6)))) (q (q (q (w 0x4c0108271003e 0x4e0088019000a 0x50c2638b490021 0x4400c80210026) (w 0x160028425000a 0x144c840118bc6 0x5e00287088027 0x15200cc1690511)) (q (w 0xb4c179899703a6 0xd6c272401f8466 0x111a010c4f71002 0xd8a013c01b000a) (w 0x10ec315862d0006 0x43c5c684068007 0x1c4411083608053 0x145b0402b9662))) (q (q (w 0xa628a8028805f 0x1a4a01ac9450465 0x26644d980399362 0xfe1d781c0807b) (w 0x10603e80bd0b45 0x11e166853712d5 0xeca025c00511c1 0x140bc404d800a)) (q (w 0x146002817a809f 0x1b7202ac0051075 0x145124059800a 0x1760028aa280b7) (w 0x1f3a02fc00515ad 0x1407c4061800a 0x1960028ae280c7 0xc12033c0051071))))) (q (q (q (q (w 0x144024069800a 0x1c6002897480d7 0xce203ec0051699 0x1b40284005800a) (w 0x216045801a8103 0x6a043c22b0c45 0x16c00d408993c2 0xae115802a80b7)) (q (w 0x6a017c02f0035 0x29cc00d408b9686 0x1ae035801a811f 0x6a049ca8b0035) (w 0x24400d40958a6e 0x5600a801a8123 0x6a014c0290035 0x42af401b808e))) (q (q (w 0x11b40478038808f 0x22c5e5845f0342 0x18642364015802a 0xe60e783650efe) (w 0x12ac3bf824f08bd 0x17440238039007a 0x4c008804b002a 0xa2400ac109136a)) (q (w 0x1b6c02d801a8073 0xf601c82a7002a 0x18bc02683b70a49 0x22e4dc86470666) (w 0x69431d8379110e 0x73c1268001008e 0x1cbc21184bb007a 0x1ce439e873f0e86)))) (q (q (q (w 0xe6c00a8019054e 0x545e8403d8a26 0x6c02d8358811f 0x6e01c82a7002a) (w 0x12ec046808b0ac9 0x93443b85d102b6 0xb1c28982a7002a 0x11c21d85790efe)) (q (w 0xf401c801b1796 0xfa00dc365011e 0xf63bd868d068a 0x56a01fc0910111) (w 0x16c01f80f700d6 0xb600a81a3005a 0x3dc027806b027d 0xcdc01e805b0de6))) (q (q (w 0x1e5c3cc876d0f72 0x11c04782c7005a 0x25400d80150002 0xd941d08039054e) (w 0x9e400385e4805b 0xe042e985ef0bea 0x11403c861f0c3a 0x28642cc885d0af2)) (q (w 0x1d1c49484bb039e 0x1d4c3a687550652 0x1e00a872f0dc2 0x1ccc55982fb0ff1) (w 0x192c19b85db0ba6 0x12ec0e783791372 0x17443bf843b058e 0xb40008047000e))))))) (q (q (q (q (q (q (w 0x10fc04f403d8036 0x3cc03a83810872 0x127c11489b901da 0x1ee412683370b36) (w 0x1e5c3cc89ff0eda 0xb1c01e86f10f26 0xa9c0008047000e 0x1e1b2802d0036)) (q (w 0x84026401b805e 0x56c28483d7011a 0x860038039002a 0x19940bb826f0edd) (w 0x17243d9819e805b 0xb1c0238023005a 0x12ac19b89b88047 0x73c0118a670972))) (q (q (w 0xb1c00a843b0ba2 0x2f2c0158481008e 0x23c003801b0042 0x19c0cc400786ca) (w 0x13545c7841a8037 0x494238800e8043 0x3ac003400f8042 0x7c404340078026)) (q (w 0xb4c28881d105e6 0x21d40f784128043 0x1e0a011c1350822 0x6e04280910036) (w 0xa2015c4c50d99 0xcc167800b0126 0x2e00380ab0206 0x149427585790005)))) (q (q (q (w 0x2a9c031800b049a 0x1b2c13a81831392 0x1afc00380ab008e 0x12c36286c10d6e) (w 0x6436b86d10976 0x640154003802a 0x2f2a001c003002a 0x2ac001806100c6)) (q (w 0x140f3400b800e 0x1c40a0806d0036 0xc415a805f00ca 0x19940cc878302ae) (w 0x2ac023804b002a 0x4c001800b000e 0xe00880eb0efe 0x52c001400585f2))) (q (q (w 0x2e0a18002800f 0xa00ac1490005 0x154001401984fa 0xa600280588037) (w 0xa015c00514c5 0x123c001402d9482 0xce0348002805f 0xa01cca570005)) (q (w 0x142c8403d89e2 0xfe0378002800b 0xa022c4930005 0x5fc001404b80fa) (w 0x1560418002809b 0xfa001c2870005 0x134015403f8002 0x13603f80508057))))) (q (q (q (q (w 0xd22001c0030ea9 0x2340cc878300ce 0x1540278051004a 0x9d40258294804b) (w 0xc01680508097 0xb601f804a8007 0x13341fa400f801e 0x28f403d8333083e)) (q (w 0xe401788cd146a 0xb4c288801700a6 0x60c0078001004e 0x5aa025c04701e2) (w 0x187c00285ad0276 0x18540d5849d021a 0x1616182c90b2e 0xf5406483fd1415))) (q (q (w 0xf1c2de87bf0b96 0x91c2e182310792 0x12ec2c584eb000a 0x3c421d8027039e) (w 0x127442b8a0a800b 0x185407a81ab07da 0xb242758597036a 0x9c0e7858b0586)) (q (w 0x11740ba404f81e2 0x1bd44078a0b06de 0x14e078862b0c66 0x8741c181e50fcd) (w 0x91c0298a950a4a 0x1403b8073009e 0x9c21d80f10976 0x13dc01d8582800b)))) (q (q (q (w 0x1240028a3c8077 0x1b843a7874d0096 0x74007838d008e 0x7a002c1830076) (w 0xb41798b570012 0x4da004c51105a6 0x76c0f780230bce 0xe4017881d0012)) (q (w 0x144400b80350042 0x4016802705a6 0x60c01d800f1392 0x14941c181068013) (w 0x173c21c862f152e 0xabc2c583df066a 0x1244ff87b90b36 0xb1c12687930012))) (q (q (w 0x29407880050322 0xe3402380ab1392 0x60c01d801d001e 0x10c0204005804e) (w 0xcdc2cf82310fce 0x26e432580f301da 0x73c25d83790b16 0x1b441cc824d0876)) (q (w 0x1adc36086cd0d96 0xe3401d801d000a 0x13ac0c18027001e 0x11c05589c9014a) (w 0x13431f40058066 0x2601b805d00ae 0x3e01289590055 0xa403683c109c5)))))) (q (q (q (w 0x13402886110dd2 0xb400d805d004e 0x5e02686f30abe 0x5a004c0090059) (w 0x934015802d00ba 0x9c02e80090006 0x6c00780010026 0x202000c005005a)) (q (w 0x199415a84e30016 0x4018885b0332 0x9c02380ab001e 0x440098005005a) (w 0x6b4022800c8003 0xae4003801505b2 0x3fc01e82bb05ba 0xb400280010032))) (w 0x7e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568178 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z1048 u53 53),(R u98 Z2148 98),Z3756⟩,⟨Z329,Z1267,Z2488,Z3924⟩,⟨Z545,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u126 Z2793 126),Z4018⟩,⟨(R u16 Z779 16),(R u34 Z1911 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),Z2200,Z3810⟩,⟨Z349,(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3945⟩,⟨Z594,(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z4038⟩,⟨(R u16 Z795 16),(R (R Z1983 u47 47) u55 55),Z3341,Z4148⟩⟩,⟨⟨(R Z191 u66 66),(R Z1180 u95 95),Z2233,Z3858⟩,⟨(R u1 Z423 1),Z1394,Z2665,Z3966⟩,⟨Z646,Z1780,(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨(R u82 Z909 82),Z2019,Z3542,(R u82 Z909 82)⟩⟩,⟨⟨Z282,Z1217,(R u61 Z2293 61),Z3903⟩,⟨(R Z509 u66 66),Z1433,(R u117 Z2733 117),Z3987⟩,⟨(R Z719 u80 80),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),(R Z4085 u112 112)⟩,⟨Z962,(R Z2061 u112 112),Z3635,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1057,(R u98 Z2157 98),Z3762⟩,⟨Z333,Z1274,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z550,Z1606,(R u127 (R u117 Z2834 117) 127),Z4023⟩,⟨(R u16 Z783 16),(R u98 Z1936 98),Z3317,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1121 82),Z2214,Z3823⟩,⟨Z382,Z1349,Z2630,(R Z3951 u109 109)⟩,⟨Z607,(R u98 Z1737 98),Z2898,Z4043⟩,⟨(R u18 (R u1 Z838 1) 18),Z2003,Z3464,Z4163⟩⟩,⟨⟨(R u65 Z225 65),Z1189,Z2252,Z3863⟩,⟨(R u65 Z441 65),Z1403,Z2681,(R Z3971 u109 109)⟩,⟨Z656,Z1790,(R Z2990 u62 62),Z4068⟩,⟨(R u82 (R Z916 u66 66) 82),Z2028,Z3560,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1224,Z2330,(R Z3908 u109 109)⟩,⟨Z522,Z1439,(R (R u117 Z2747 117) u125 125),Z3994⟩,⟨Z724,(R u98 Z1841 98),Z3113,Z4099⟩,⟨Z967,Z2068,Z3680,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z1064 117),(R u98 Z2163 98),Z3771⟩,⟨Z340,Z1285,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z556,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),Z4027⟩,⟨(R u16 Z787 16),(R u98 Z1943 98),Z3324,(R Z4131 u109 109)⟩⟩,⟨⟨Z139,(R (R Z1154 u31 31) u55 55),(R Z2220 u123 123),Z3830⟩,⟨(R Z400 u80 80),(R (R Z1367 u31 31) u59 59),(R Z2642 u123 123),Z3957⟩,⟨(R Z614 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2910 u128 128),Z4051⟩,⟨(R u82 (R u65 Z864 65) 82),Z2008,Z3491,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1202,Z2259,Z3881⟩,⟨(R u65 Z449 65),Z1424,Z2691,Z3975⟩,⟨(R Z668 u109 109),(R Z1795 u97 97),(R u126 Z2997 126),Z4072⟩,⟨Z948,Z2041,Z3578,Z948⟩⟩,⟨⟨Z310,Z1228,(R u126 Z2375 126),Z3914⟩,⟨Z531,Z1443,(R (R u117 Z2752 117) u125 125),(R Z3999 u112 112)⟩,⟨Z765,Z1867,(R (R Z3120 u123 123) u128 128),Z4108⟩,⟨(R u82 Z999 82),Z2093,Z3688,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),Z3787⟩,⟨Z344,(R u18 Z1303 18),Z2594,Z3940⟩,⟨Z564,(R u34 (R u1 Z1663 1) 34),(R u127 Z2850 127),Z4032⟩,⟨(R u16 Z791 16),(R u98 Z1950 98),Z3333,(R Z4137 u112 112)⟩⟩,⟨⟨Z184,Z1165,Z2226,Z3847⟩,⟨(R Z404 u80 80),(R (R Z1389 u95 95) u123 123),Z2647,Z3962⟩,⟨Z618,Z1766,Z2947,(R Z4056 u112 112)⟩,⟨(R u82 Z902 82),Z2013,Z3517,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1213,(R Z2271 u112 112),Z3899⟩,⟨Z486,Z1428,Z2697,Z3981⟩,⟨Z704,(R u98 Z1827 98),Z3015,Z4077⟩,⟨Z952,Z2053,Z3616,Z952⟩⟩,⟨⟨Z319,Z1247,(R u127 Z2428 127),Z3919⟩,⟨Z541,Z1447,(R u117 Z2782 117),Z4010⟩,⟨(R (R Z773 u80 80) u95 95),(R u117 Z1888 117),(R u63 (R u61 Z3140 61) 63),(R Z4114 u109 109)⟩,⟨(R u82 Z1009 82),Z2117,Z3719,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1051,(R u98 Z2151 98),Z3758⟩,⟨Z330,Z1268,(R Z2513 u53 53),Z3925⟩,⟨Z546,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u126 Z2794 126),Z4019⟩,⟨(R u16 Z780 16),(R u34 Z1917 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1109 82),Z2207,Z3813⟩,⟨Z352,(R u82 Z1328 82),Z2621,Z3946⟩,⟨Z595,(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z4039⟩,⟨(R u16 Z796 16),(R (R Z1984 u47 47) u55 55),Z3384,Z4150⟩⟩,⟨⟨(R u1 Z206 1),(R Z1181 u95 95),Z2235,Z3860⟩,⟨(R u65 Z434 65),Z1398,Z2678,Z3967⟩,⟨Z647,Z1781,(R (R Z2961 u123 123) u125 125),Z4063⟩,⟨(R u82 Z910 82),Z2020,Z3543,(R u82 Z910 82)⟩⟩,⟨⟨Z287,Z1218,(R u61 Z2295 61),Z3904⟩,⟨(R Z510 u66 66),Z1436,(R u117 Z2736 117),Z3988⟩,⟨(R (R Z720 u80 80) u94 94),(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4087⟩,⟨Z963,(R Z2062 u112 112),Z3639,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u117 Z1058 117),(R u98 Z2158 98),Z3763⟩,⟨Z334,Z1277,(R u34 (R u18 Z2557 18) 34),(R Z3930 u109 109)⟩,⟨Z551,(R (R Z1628 u31 31) u64 64),(R u127 Z2837 127),(R Z4024 u109 109)⟩,⟨(R u16 Z784 16),(R u98 Z1937 98),Z3318,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R Z2217 u123 123),Z3826⟩,⟨Z383,(R (R Z1363 u31 31) u59 59),Z2632,(R Z3952 u112 112)⟩,⟨Z611,(R u98 Z1739 98),(R Z2906 u128 128),Z4044⟩,⟨(R u18 (R u1 Z840 1) 18),Z2005,Z3465,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1190,Z2253,Z3864⟩,⟨(R u65 Z443 65),Z1404,Z2682,(R Z3972 u112 112)⟩,⟨Z658,Z1791,(R u126 Z2992 126),(R Z4069 u109 109)⟩,⟨Z917,Z2031,Z3572,Z917⟩⟩,⟨⟨(R Z298 u66 66),Z1225,Z2331,(R Z3909 u112 112)⟩,⟨Z524,Z1440,(R (R u117 Z2748 117) u125 125),Z3996⟩,⟨(R (R Z750 u31 31) u47 47),Z1850,Z3117,(R Z4104 u109 109)⟩,⟨(R u18 Z981 18),Z2076,Z3683,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z1065 117),Z2170,Z3773⟩,⟨Z341,Z1286,(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨Z557,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R u127 (R u117 Z2846 117) 127),Z4028⟩,⟨(R u16 Z788 16),(R u98 Z1944 98),Z3325,(R Z4133 u112 112)⟩⟩,⟨⟨Z172,(R (R Z1155 u31 31) u55 55),(R Z2221 u123 123),Z3831⟩,⟨(R Z401 u80 80),Z1369,Z2643,Z3958⟩,⟨Z615,Z1746,(R Z2911 u128 128),Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),Z2009,Z3493,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1210,Z2265,Z3895⟩,⟨(R u65 Z450 65),Z1425,Z2692,Z3977⟩,⟨(R Z669 u109 109),(R Z1796 u97 97),(R u126 Z2998 126),Z4073⟩,⟨Z949,Z2043,Z3579,Z949⟩⟩,⟨⟨Z314,Z1230,(R (R Z2377 u109 109) u112 112),Z3915⟩,⟨Z532,Z1444,Z2753,(R Z4000 u112 112)⟩,⟨Z768,(R Z1877 u53 53),(R (R Z3122 u123 123) u128 128),Z4110⟩,⟨(R u82 Z1000 82),Z2100,Z3691,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3789⟩,⟨Z345,(R u18 Z1306 18),(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R u127 Z2852 127),Z4034⟩,⟨(R u16 Z792 16),Z1958,Z3335,(R Z4138 u112 112)⟩⟩,⟨⟨Z185,(R Z1176 u95 95),Z2229,Z3848⟩,⟨(R Z405 u80 80),(R (R Z1390 u95 95) u123 123),Z2652,Z3963⟩,⟨Z631,Z1777,Z2948,Z4058⟩,⟨(R u82 Z903 82),Z2014,Z3536,(R u82 Z903 82)⟩⟩,⟨⟨Z244,Z1214,(R Z2275 u112 112),Z3900⟩,⟨Z489,Z1429,Z2699,Z3982⟩,⟨Z706,(R u98 Z1828 98),Z3071,Z4079⟩,⟨Z953,Z2056,Z3619,Z953⟩⟩,⟨⟨Z320,Z1260,(R (R Z2430 u109 109) u112 112),Z3921⟩,⟨Z542,(R u61 Z1454 61),(R u117 Z2783 117),Z4012⟩,⟨(R (R Z774 u80 80) u95 95),(R u117 Z1894 117),(R u126 Z3220 126),(R Z4115 u112 112)⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3721,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1052,(R u98 Z2152 98),Z3760⟩,⟨Z331,Z1271,(R u117 Z2525 117),Z3926⟩,⟨Z547,(R (R Z1498 u94 94) u125 125),Z2795,Z4020⟩,⟨(R u16 Z781 16),(R u34 Z1922 34),(R u127 Z3260 127),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1114 82),Z2209,Z3816⟩,⟨Z353,(R u82 Z1329 82),Z2623,Z3949⟩,⟨Z599,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),(R Z4040 u109 109)⟩,⟨(R u16 Z797 16),Z1999,Z3424,Z4156⟩⟩,⟨⟨(R u1 Z207 1),Z1182,Z2240,Z3861⟩,⟨(R u65 Z437 65),Z1400,Z2679,Z3969⟩,⟨Z650,Z1782,(R (R Z2964 u123 123) u125 125),Z4065⟩,⟨(R u82 Z912 82),Z2021,Z3555,(R u82 Z912 82)⟩⟩,⟨⟨Z288,Z1222,(R u61 Z2296 61),Z3906⟩,⟨Z512,Z1437,(R u117 Z2739 117),Z3989⟩,⟨(R (R Z721 u80 80) u94 94),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4091⟩,⟨Z964,Z2064,Z3665,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u117 Z1059 117),(R u98 Z2160 98),Z3764⟩,⟨Z335,Z1280,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨Z554,(R (R (R Z1653 u80 80) u94 94) u95 95),(R u127 Z2840 127),(R Z4025 u112 112)⟩,⟨(R u16 Z785 16),(R u98 Z1938 98),Z3319,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1151 u31 31) u55 55),Z2218,Z3828⟩,⟨Z391,(R (R Z1364 u31 31) u59 59),Z2633,Z3954⟩,⟨(R Z612 u80 80),(R u98 Z1740 98),(R Z2907 u128 128),Z4047⟩,⟨(R u82 (R u65 Z859 65) 82),Z2006,Z3467,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1191,Z2257,Z3866⟩,⟨(R u65 Z446 65),Z1421,Z2683,Z3973⟩,⟨(R Z666 u109 109),Z1792,Z2994,(R Z4070 u112 112)⟩,⟨Z922,Z2033,Z3575,Z922⟩⟩,⟨⟨Z300,Z1226,Z2333,Z3911⟩,⟨Z528,Z1441,(R (R u117 Z2750 117) u125 125),(R Z3997 u109 109)⟩,⟨Z761,Z1852,(R (R Z3118 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨(R u82 Z997 82),Z2077,Z3684,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u117 Z1069 117),(R (R Z2191 u47 47) u59 59),Z3774⟩,⟨Z342,(R u18 Z1290 18),(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z558,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u117 Z2847 117) 127),Z4030⟩,⟨(R u16 Z789 16),(R u98 Z1948 98),Z3327,(R Z4134 u112 112)⟩⟩,⟨⟨Z175,Z1156,(R Z2222 u123 123),Z3832⟩,⟨Z402,Z1370,(R Z2645 u123 123),Z3959⟩,⟨(R Z616 u80 80),Z1754,Z2912,Z4054⟩,⟨(R u18 (R Z900 u2 2) 18),Z2010,Z3495,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1211,Z2269,Z3896⟩,⟨(R u65 Z452 65),Z1426,Z2693,Z3978⟩,⟨(R Z670 u109 109),Z1799,(R u126 Z3003 126),Z4075⟩,⟨Z950,Z2044,Z3613,Z950⟩⟩,⟨⟨Z316,Z1231,(R u127 Z2425 127),Z3916⟩,⟨Z534,Z1445,(R (R Z2778 u53 53) u62 62),Z4004⟩,⟨(R (R Z771 u80 80) u95 95),(R u117 Z1881 117),(R u63 (R u61 Z3136 61) 63),Z4111⟩,⟨(R u82 Z1007 82),Z2106,Z3706,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1083 18),Z2197,Z3791⟩,⟨Z346,(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),Z3943⟩,⟨(R u16 Z572 16),(R u34 (R u1 Z1668 1) 34),Z2859,Z4035⟩,⟨(R u16 Z793 16),(R (R Z1979 u47 47) u55 55),Z3337,(R Z4139 u112 112)⟩⟩,⟨⟨Z186,(R Z1177 u95 95),Z2230,Z3849⟩,⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),Z2653,Z3964⟩,⟨Z633,Z1778,Z2958,Z4059⟩,⟨(R u82 Z906 82),Z2016,Z3539,(R u82 Z906 82)⟩⟩,⟨⟨Z275,Z1215,(R u61 Z2282 61),Z3901⟩,⟨Z497,Z1430,(R u117 Z2727 117),Z3984⟩,⟨Z715,(R u98 Z1829 98),Z3086,Z4081⟩,⟨Z960,(R Z2058 u112 112),Z3620,Z960⟩⟩,⟨⟨Z322,Z1262,(R u16 Z2453 16),Z3922⟩,⟨Z543,Z1490,(R u126 (R u117 Z2787 117) 126),Z4014⟩,⟨(R (R Z775 u80 80) u95 95),(R (R Z1900 u97 97) u109 109),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4117⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3722,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1053 117),(R u98 Z2154 98),Z3761⟩,⟨Z332,Z1273,(R Z2538 u97 97),Z3928⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R u126 Z2799 126),Z4022⟩,⟨(R u16 Z782 16),(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),Z2211,Z3817⟩,⟨(R u16 Z362 16),Z1341,Z2627,Z3950⟩,⟨Z605,(R u98 Z1736 98),Z2897,(R Z4041 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2002,Z3463,Z4162⟩⟩,⟨⟨(R u65 Z221 65),Z1186,Z2242,Z3862⟩,⟨(R u65 Z440 65),Z1401,Z2680,Z3970⟩,⟨Z652,Z1789,Z2965,Z4067⟩,⟨(R u82 Z914 82),Z2025,Z3559,(R u82 Z914 82)⟩⟩,⟨⟨Z293,Z1223,Z2329,Z3907⟩,⟨Z518,Z1438,(R u117 Z2745 117),Z3991⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z1840 98),Z3112,Z4095⟩,⟨Z966,Z2065,Z3670,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1063,(R u98 Z2161 98),Z3765⟩,⟨Z336,Z1282,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z555,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2841 127),Z4026⟩,⟨(R u16 Z786 16),(R u98 Z1942 98),Z3321,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1153 u31 31) u55 55),(R Z2219 u123 123),Z3829⟩,⟨Z395,(R (R Z1366 u31 31) u59 59),(R Z2641 u123 123),Z3955⟩,⟨(R Z613 u80 80),(R u98 Z1742 98),(R Z2909 u128 128),Z4050⟩,⟨(R u82 (R u65 Z862 65) 82),Z2007,Z3488,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1192,Z2258,Z3868⟩,⟨(R u65 Z447 65),Z1423,Z2690,Z3974⟩,⟨(R Z667 u109 109),(R Z1794 u97 97),Z2995,Z4071⟩,⟨Z935,Z2040,Z3577,Z935⟩⟩,⟨⟨Z308,Z1227,(R u126 Z2374 126),Z3912⟩,⟨Z529,Z1442,(R (R u117 Z2751 117) u125 125),(R Z3998 u109 109)⟩,⟨Z763,Z1854,(R (R Z3119 u123 123) u128 128),Z4107⟩,⟨(R u82 Z998 82),Z2089,Z3686,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨Z88,Z1070,(R (R Z2193 u47 47) u59 59),Z3784⟩,⟨Z343,(R u18 Z1293 18),(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z559,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u127 Z2849 127),Z4031⟩,⟨(R u16 Z790 16),(R u98 Z1949 98),Z3328,(R Z4135 u112 112)⟩⟩,⟨⟨Z176,Z1161,Z2223,Z3842⟩,⟨(R Z403 u80 80),Z1381,(R Z2646 u123 123),Z3961⟩,⟨(R Z617 u80 80),Z1763,Z2946,(R Z4055 u109 109)⟩,⟨(R u82 Z901 82),Z2011,Z3496,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1212,(R Z2270 u112 112),Z3897⟩,⟨Z455,Z1427,Z2696,Z3979⟩,⟨Z702,(R u98 Z1826 98),(R u126 Z3004 126),Z4076⟩,⟨Z951,Z2047,Z3614,Z951⟩⟩,⟨⟨Z317,Z1235,(R u127 Z2427 127),Z3918⟩,⟨Z539,Z1446,(R u126 (R u117 Z2781 117) 126),Z4006⟩,⟨(R Z772 u80 80),Z1882,(R u63 (R u61 Z3137 61) 63),Z4112⟩,⟨(R u82 Z1008 82),(R (R Z2112 u97 97) u109 109),Z3716,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1089 18),Z2198,Z3792⟩,⟨Z348,(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨Z593,(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z4036⟩,⟨(R u16 Z794 16),(R (R Z1982 u47 47) u55 55),Z3339,Z4146⟩⟩,⟨⟨(R Z190 u66 66),(R Z1179 u95 95),Z2231,Z3854⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),Z2655,Z3965⟩,⟨Z645,Z1779,(R (R Z2959 u123 123) u125 125),Z4061⟩,⟨(R u82 Z907 82),Z2017,Z3540,(R u82 Z907 82)⟩⟩,⟨⟨Z281,Z1216,(R u61 Z2284 61),Z3902⟩,⟨Z498,Z1432,(R u117 Z2732 117),Z3986⟩,⟨(R (R Z718 u80 80) u94 94),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),(R Z4083 u109 109)⟩,⟨Z961,(R Z2059 u112 112),Z3632,Z961⟩⟩,⟨⟨Z328,Z1265,(R (R Z2456 u47 47) u64 64),Z3923⟩,⟨Z544,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 (R u117 Z2788 117) 126),Z4017⟩,⟨(R u16 Z778 16),Z1905,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4118⟩,⟨Z1023,(R u98 Z2145 98),Z3724,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
