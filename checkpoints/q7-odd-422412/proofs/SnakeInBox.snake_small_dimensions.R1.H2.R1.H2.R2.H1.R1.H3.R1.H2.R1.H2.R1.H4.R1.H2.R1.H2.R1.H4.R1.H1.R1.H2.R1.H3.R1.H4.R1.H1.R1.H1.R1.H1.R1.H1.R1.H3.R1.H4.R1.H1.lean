import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 136905372803303) (lf 141838208024582)) (node (lf 10134659219) (lf 14228750536) (lf 66528238829624) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 1728595) (lf 3285391) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 136903762043093) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 13356032135) (lf 30239925518358) (lf 15772442795) (lf 13356032135)) (node (lf 1237015) (lf 14027399367) (lf 7852499005) (lf 1237015)) (node (lf 270361) (lf 133605092909203) (lf 131951865233436) (lf 270361)) (node (lf 12684992683) (lf 6241869909) (lf 12684992683) (lf 12684992683))) (node (node (lf 13624270987) (lf 136901614297269) (lf 1974385) (lf 13624270987)) (node (lf 118209782145159) (lf 120410282221707) (lf 3309861) (lf 118209782145159)) (node (lf 100617059377319) (lf 14564368533) (lf 119861129461846) (lf 100617059377319)) (node (lf 97318524477583) (lf 5973352481) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 385039) (lf 12685107379) (lf 134706483716307) (lf 385039)) (node (lf 3959644179) (lf 5436432399) (lf 3227973) (lf 3959644179)) (node (lf 11879653543) (lf 972895731106496662) (lf 11879653543) (lf 11879653543)) (node (lf 16174686377) (lf 56631426072614) (lf 16174686377) (lf 16174686377)))) (node (node (node (lf 9799024774) (lf 12416622771) (lf 136905372803273) (lf 9799024774)) (node (lf 12013723795) (lf 6912925767) (lf 136905574121656) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 63228026216531) (lf 85772107743256) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 136903762043033) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 13490135177) (lf 101167352135846) (lf 7315742797) (lf 13490135177)) (node (lf 5838675991) (lf 14564335817) (lf 7785381948) (lf 5838675991)) (node (lf 1417385) (lf 1089990970819895442) (lf 119858981978166) (lf 1417385)) (node (lf 12684992653) (lf 6241869909) (lf 12684992653) (lf 12684992653))) (node (node (lf 10537246859) (lf 136901614280857) (lf 62129386946608) (lf 10537246859)) (node (lf 119307280507029) (lf 5436448843) (lf 3309863) (lf 119307280507029)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 126458467762266) (lf 100617059360903)) (node (lf 96768768655502) (lf 5906235424) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11879440525) (lf 846779546229620890) (lf 2007157) (lf 11879440525)) (node (lf 6107389979) (lf 5369315342) (lf 3342667) (lf 6107389979)) (node (lf 12416589993) (lf 1777753) (lf 12416589993) (lf 12416589993)) (node (lf 63225878454323) (lf 127558852821158) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 1080992019110232232) (lf 4764852231)) (node (lf 14161436819) (lf 118210990497927) (lf 1990891) (lf 14161436819)) (node (lf 1812127759) (lf 12470404365078758055954) (lf 126454038577176) (lf 1812127759)) (node (lf 129205167022219) (lf 51133398212635) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 5033287691) (lf 100617260679318) (lf 7315497005) (lf 5033287691)) (node (lf 5838659591) (lf 1663051) (lf 3195139) (lf 5838659591)) (node (lf 1368103) (lf 6241820755) (lf 136351925076026) (lf 1368103)) (node (lf 1433647) (lf 761933) (lf 1433647) (lf 1433647))) (node (node (lf 13758603405) (lf 1116994424494424216) (lf 132506990543024) (lf 13758603405)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 3309867) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 48384350765126) (lf 136354072559706) (lf 819750800968704134)) (node (lf 62125695688745) (lf 194621209362531) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 936836692953890952) (lf 4094124061) (lf 8121131093) (lf 936836692953890952)) (node (lf 120407060603019) (lf 663629) (lf 3318163) (lf 120407060603019)) (node (lf 8560118009301034123400) (lf 5973401625) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100617462112403) (lf 1908841) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 16443220149) (lf 59380809351242) (lf 11208351879)) (node (lf 99516339626131) (lf 5973286983) (lf 1925307) (lf 99516339626131)) (node (lf 1745010702) (lf 118211795902611) (lf 117658213859356) (lf 1745010702)) (node (lf 4094009387) (lf 50033282596890) (lf 4094009387) (lf 4094009387))) (node (node (lf 11476770955) (lf 66524279021593) (lf 132507057627309) (lf 11476770955)) (node (lf 100615582834823) (lf 6107521035) (lf 3178789) (lf 100615582834823)) (node (lf 56628540203047) (lf 16443416787) (lf 1917034) (lf 56628540203047)) (node (lf 26391433494542) (lf 121510666338508) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 3154239499) (lf 32989308665898) (lf 63779392733266) (lf 3154239499)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3309881) (lf 7969822190145161576584)) (node (lf 7046766631) (lf 119311441748119) (lf 133056611369066) (lf 7046766631)) (node (lf 11879702697) (lf 1892455) (lf 11879702697) (lf 11879702697))) (node (node (lf 936845490254872712) (lf 178126521466952) (lf 134706416484532) (lf 936845490254872712)) (node (lf 981886983818403978) (lf 7583965257) (lf 3309929) (lf 981886983818403978)) (node (lf 32438747488267) (lf 8120901705) (lf 32438747488267) (lf 32438747488267)) (node (lf 133603213631667) (lf 66527500755017) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 132506789404873) (lf 1138823)) (node (lf 10403094675) (lf 1630279) (lf 66527433523256) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 50033618231379) (lf 3252619) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 119311441764505) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 10268778631) (lf 101717107957911) (lf 1062978719843958954) (lf 10268778631)) (node (lf 1677910035) (lf 14564270279) (lf 7315628093) (lf 1677910035)) (node (lf 10805813401) (lf 133605361344659) (lf 133051376877596) (lf 10805813401)) (node (lf 15906218155) (lf 6241869901) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476885643) (lf 101717107875993) (lf 62129655578704) (lf 11476885643)) (node (lf 963853893275631750) (lf 129206375243915) (lf 3326245) (lf 963853893275631750)) (node (lf 127005338443943) (lf 16443482325) (lf 126458199326806) (lf 127005338443943)) (node (lf 792729753094504590) (lf 6174736464) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 11745222795) (lf 12550824107) (lf 134706483585203) (lf 11745222795)) (node (lf 6107127827) (lf 5436399631) (lf 3260741) (lf 6107127827)) (node (lf 12416524455) (lf 118761685926038) (lf 12416524455) (lf 12416524455)) (node (lf 1080961229026328744) (lf 128108608643271) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 1105927) (lf 12685058227) (lf 136905372803241) (lf 1105927)) (node (lf 14161207443) (lf 5839052807) (lf 136905573990584) (lf 14161207443)) (node (lf 8117414157133615890572) (lf 50033618214931) (lf 102264782405656) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 136903762026649) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 13490266249) (lf 101167352135830) (lf 7315742765) (lf 13490266249)) (node (lf 3691175955) (lf 15638077641) (lf 7248511036) (lf 3691175955)) (node (lf 1482921) (lf 1089990970954113170) (lf 128655075131446) (lf 1482921)) (node (lf 15906349229) (lf 6241869901) (lf 15906349229) (lf 15906349229))) (node (node (lf 95118293049483) (lf 136901614182553) (lf 132506990739664) (lf 95118293049483)) (node (lf 119307280507017) (lf 6241755211) (lf 3326247) (lf 119307280507017)) (node (lf 127005875364007) (lf 1761367) (lf 128657491050586) (lf 127005875364007)) (node (lf 96218677297294) (lf 1859683) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11879587983) (lf 1548349) (lf 8121131123) (lf 11879587983)) (node (lf 102814874558611) (lf 5369282574) (lf 3162451) (lf 102814874558611)) (node (lf 11879653513) (lf 5973401685) (lf 11879653513) (lf 11879653513)) (node (lf 32439284424723) (lf 1044962122311188646) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 2617434119) (lf 12416622741) (lf 1117020816129196200) (lf 2617434119)) (node (lf 7748434236364146507923) (lf 127008023044231) (lf 1990875) (lf 7748434236364146507923)) (node (lf 2147696662) (lf 12470512451469814947858) (lf 133051108442136) (lf 2147696662)) (node (lf 1053944578930204810) (lf 50583642456138) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 2885902347) (lf 1515577) (lf 13429734148749316948012) (lf 2885902347)) (node (lf 5838921751) (lf 6107537483) (lf 3293443) (lf 5838921751)) (node (lf 30239724216359) (lf 6241853525) (lf 1753174) (lf 30239724216359)) (node (lf 26941189349415) (lf 761885) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 13758734477) (lf 1531963) (lf 132506722107568) (lf 13758734477)) (node (lf 7969714099905612644488) (lf 14832738507) (lf 3211569) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 48384350765078) (lf 128658296356966) (lf 1035923583082487942)) (node (lf 1369121227842879528) (lf 133606435250403) (lf 1369121227842879528) (lf 1369121227842879528))) (node (node (lf 936845489046913160) (lf 103916399665309) (lf 8121131061) (lf 936845489046913160)) (node (lf 120409073868947) (lf 663625) (lf 3162467) (lf 120409073868947)) (node (lf 1400875) (lf 66526426882073) (lf 1400875) (lf 1400875)) (node (lf 133602945179827) (lf 66528037642343) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 1499191) (lf 59380809351210) (lf 13355835527)) (node (lf 99516339658901) (lf 5973352521) (lf 1794235) (lf 99516339658901)) (node (lf 1318945) (lf 133604958691475) (lf 119857237147676) (lf 1318945)) (node (lf 7315234859) (lf 14698569883) (lf 7315234859) (lf 7315234859))) (node (node (lf 13624254603) (lf 11511025036863824265240) (lf 131957302051020) (lf 13624254603)) (node (lf 118207768879239) (lf 7181262859) (lf 3195173) (lf 118207768879239)) (node (lf 56628540137479) (lf 14295916693) (lf 1966192) (lf 56628540137479)) (node (lf 25841342136334) (lf 6241853521) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 122891) (lf 32989308665882) (lf 63779392733234) (lf 122891)) (node (lf 7969822190145161560200) (lf 14027432077) (lf 3350935) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 119311441649815) (lf 136355146301546) (lf 3825606697)) (node (lf 132503030849705) (lf 57181517660230) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1204243) (lf 1679561) (lf 2039929) (lf 1204243)) (node (lf 981886983751221386) (lf 16174948557) (lf 3342697) (lf 981886983751221386)) (node (lf 58827831894059) (lf 5973286937) (lf 58827831894059) (lf 58827831894059)) (node (lf 133602945163411) (lf 66527500754985) (lf 133602945163411) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 132506789404841) (lf 1204359)) (node (lf 12013707411) (lf 5839069255) (lf 136904835801273) (lf 12013707411)) (node (lf 8117414157133615939732) (lf 63227757764691) (lf 3187075) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 136903762043081) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 92919001325703) (lf 100617327796375) (lf 1941613) (lf 92919001325703)) (node (lf 1677910023) (lf 15638012103) (lf 7785513052) (lf 1677910023)) (node (lf 10805805208) (lf 1089990970954121427) (lf 1425454) (lf 10805805208)) (node (lf 12685025453) (lf 761947) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624369291) (lf 136901614297257) (lf 62129655578672) (lf 13624369291)) (node (lf 1253401) (lf 129207314768011) (lf 3162407) (lf 1253401)) (node (lf 100616656707719) (lf 14832803989) (lf 128657222615126) (lf 100616656707719)) (node (lf 96768768688294) (lf 6174736416) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11745222791) (lf 12550824091) (lf 16309313715) (lf 11745222791)) (node (lf 3959644171) (lf 5033746447) (lf 3293509) (lf 3959644171)) (node (lf 11342766217) (lf 118761685827734) (lf 11342766217) (lf 11342766217)) (node (lf 1466419) (lf 128108608413863) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 132506789159081) (lf 1543626759)) (node (lf 12013756563) (lf 6912794631) (lf 1121530463204868280) (lf 12013756563)) (node (lf 2214813711) (lf 63227757748243) (lf 1245208) (lf 2214813711)) (node (lf 129205167055019) (lf 136903761928345) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 828762948696850582) (lf 7584194637) (lf 900812294652502150)) (node (lf 5838659603) (lf 15638143177) (lf 3162371) (lf 5838659603)) (node (lf 1482925) (lf 1744981) (lf 1523770) (lf 1482925)) (node (lf 15906218125) (lf 6241869853) (lf 15906218125) (lf 15906218125))) (node (node (lf 112710479093899) (lf 833265998702641304) (lf 132506990739632) (lf 112710479093899)) (node (lf 101715094446217) (lf 6241787981) (lf 3162411) (lf 101715094446217)) (node (lf 127005338427527) (lf 48934106488855) (lf 131956025983066) (lf 127005338427527)) (node (lf 1450033) (lf 63229100089443) (lf 1450033) (lf 1450033))) (node (node (lf 14026907785) (lf 4094124085) (lf 7852679253) (lf 14026907785)) (node (lf 120407060603027) (lf 4966629390) (lf 3293523) (lf 120407060603027)) (node (lf 15637815465) (lf 5973401673) (lf 15637815465) (lf 15637815465)) (node (lf 63225878470707) (lf 127558852591782) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 1117024664621220008) (lf 13355786375)) (node (lf 86321931657363) (lf 117661167575174) (lf 1990843) (lf 86321931657363)) (node (lf 2147696654) (lf 120410953392339) (lf 100066027552796) (lf 2147696654)) (node (lf 1417261) (lf 50583642456090) (lf 1417261) (lf 1417261))) (node (node (lf 5033385995) (lf 66524279136309) (lf 132507057873101) (lf 5033385995)) (node (lf 100615582834835) (lf 7181279307) (lf 3326211) (lf 100615582834835)) (node (lf 56628003282983) (lf 14564368595) (lf 1785946) (lf 56628003282983)) (node (lf 26391433527334) (lf 121510733455517) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 112711552966797) (lf 33539064487963) (lf 1085497268139327664) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 15906480331) (lf 3211577) (lf 7969822190145161576596)) (node (lf 3288670247) (lf 48384350666774) (lf 133056342933606) (lf 3288670247)) (node (lf 11879702701) (lf 15705358563) (lf 11879702701) (lf 11879702701))) (node (node (lf 936845490254889100) (lf 103916399599773) (lf 136905641320661) (lf 936845490254889100)) (node (lf 120409073868939) (lf 925777) (lf 3228003) (lf 120409073868939)) (node (lf 32438747504683) (lf 8120901717) (lf 32438747504683) (lf 32438747504683)) (node (lf 102816485367955) (lf 62129454243913) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 11208417415) (lf 30790016974886) (lf 59380809154602) (lf 11208417415)) (node (lf 117108525703317) (lf 7047094345) (lf 7852630109) (lf 117108525703317)) (node (lf 2214830105) (lf 133605361377491) (lf 126454307012636) (lf 2214830105)) (node (lf 7315365933) (lf 990912328639266970) (lf 7315365933) (lf 7315365933))) (node (node (lf 10403045515) (lf 11511308765289616048152) (lf 131957302050988) (lf 10403045515)) (node (lf 118209782161559) (lf 58829979607051) (lf 3227941) (lf 118209782161559)) (node (lf 10847144907794660253702) (lf 14832836821) (lf 1982578) (lf 10847144907794660253702)) (node (lf 97318524510375) (lf 6241853473) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 3154239495) (lf 32989308600346) (lf 63779392602162) (lf 3154239495)) (node (lf 1269787) (lf 15906611405) (lf 3178821) (lf 1269787)) (node (lf 7046832169) (lf 118211661586583) (lf 7046832169) (lf 7046832169)) (node (lf 16174686383) (lf 57181517660198) (lf 16174686383) (lf 16174686383))) (node (node (lf 5570224147) (lf 1745097) (lf 66528238960728) (lf 5570224147)) (node (lf 121508719730843) (lf 16174948553) (lf 3244397) (lf 121508719730843)) (node (lf 58827831861259) (lf 8120901657) (lf 58827831861259) (lf 58827831861259)) (node (lf 1089971177462849682) (lf 13282196222757367775272) (lf 1089971177462849682) (lf 1089971177462849682))))) (node (node (node (node (lf 1204363) (lf 7852236853) (lf 136904835915977) (lf 1204363)) (node (lf 10403111059) (lf 56630687899719) (lf 136905574121688) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 63228026200147) (lf 3219847) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 119311441666201) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 11342651529) (lf 828762948696850582) (lf 7584194667) (lf 11342651529)) (node (lf 3691192343) (lf 13490512009) (lf 7785513020) (lf 3691192343)) (node (lf 160532187676712) (lf 981902380739747986) (lf 1490998) (lf 160532187676712)) (node (lf 15906250925) (lf 6241869853) (lf 15906250925) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 136901614297241) (lf 62129655382064) (lf 7453250302387237781643)) (node (lf 84122774184073) (lf 128657491845258) (lf 3211559) (lf 84122774184073)) (node (lf 127005875314855) (lf 16443416725) (lf 133055269191766) (lf 127005875314855)) (node (lf 96768768688270) (lf 6174670880) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 95667109314694) (lf 12550758555) (lf 1099011914909499570) (lf 95667109314694)) (node (lf 6107127819) (lf 5369315398) (lf 3342661) (lf 6107127819)) (node (lf 15637749927) (lf 118211594469526) (lf 15637749927) (lf 15637749927)) (node (lf 32439284441139) (lf 127558852821190) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 136904835670185) (lf 2617368583)) (node (lf 14161240211) (lf 127008023060679) (lf 136904768684216) (lf 14161240211)) (node (lf 2214780943) (lf 63228026183699) (lf 119856968712216) (lf 2214780943)) (node (lf 129204361715851) (lf 1117012018962530504) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 1138699) (lf 101167352037526) (lf 7584194605) (lf 1138699)) (node (lf 3691175943) (lf 8560262142083443769480) (lf 3187075) (lf 3691175943)) (node (lf 12081004712) (lf 5973385299) (lf 128655343566906) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 761941) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 11611119757) (lf 1116994424628740264) (lf 1085497268139327664) (lf 11611119757)) (node (lf 119307280490633) (lf 7315529805) (lf 3244331) (lf 119307280490633)) (node (lf 127005875298439) (lf 47834326425623) (lf 133055537627226) (lf 127005875298439)) (node (lf 62125695688749) (lf 194620672491619) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 792721504878035080) (lf 4094124077) (lf 7852679221) (lf 792721504878035080)) (node (lf 102814874558603) (lf 1712209) (lf 3211609) (lf 102814874558603)) (node (lf 15637881001) (lf 8120901719) (lf 15637881001) (lf 15637881001)) (node (lf 102816619602099) (lf 127008761233574) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10134610055) (lf 12685058197) (lf 1925227) (lf 10134610055)) (node (lf 117108257235091) (lf 126457260597382) (lf 1925339) (lf 117108257235091)) (node (lf 2147663886) (lf 133605092925651) (lf 1277980) (lf 2147663886)) (node (lf 3288703019) (lf 50583642390554) (lf 3288703019) (lf 3288703019))) (node (node (lf 10403029131) (lf 66524279136297) (lf 132507057873069) (lf 10403029131)) (node (lf 118207768879251) (lf 7181393995) (lf 3350935) (lf 118207768879251)) (node (lf 30239724199943) (lf 14832804051) (lf 1884262) (lf 30239724199943)) (node (lf 26391433527310) (lf 121510733389981) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 1171471) (lf 33539064422427) (lf 1990771) (lf 1171471)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3277113) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 47834259308566) (lf 136354877866086) (lf 3825541159)) (node (lf 132503030849709) (lf 16242262243) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 936845490254889096) (lf 103916332548268) (lf 136905641320629) (lf 936845490254889096)) (node (lf 981886983818403986) (lf 7583965261) (lf 3309923) (lf 981886983818403986)) (node (lf 58827831877675) (lf 5973385241) (lf 58827831877675) (lf 58827831877675)) (node (lf 102816619585683) (lf 62129454243881) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 13355901063) (lf 30790016974870) (lf 58830449360938) (lf 13355901063)) (node (lf 954862087519248530) (lf 7047159881) (lf 7852630077) (lf 954862087519248530)) (node (lf 270365) (lf 120410953375891) (lf 128653330300956) (lf 270365)) (node (lf 11879686315) (lf 1810525) (lf 11879686315) (lf 11879686315))) (node (node (lf 11476787339) (lf 101717107974297) (lf 130307833036972) (lf 11476787339)) (node (lf 118209782145171) (lf 12175328519691929477130) (lf 3260709) (lf 118209782145171)) (node (lf 10847144912192706764806) (lf 16443449557) (lf 2031736) (lf 10847144912192706764806)) (node (lf 97318524510351) (lf 6241787937) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 122887) (lf 32438948806682) (lf 63228495937586) (lf 122887)) (node (lf 6107144219) (lf 8707854109071898132620) (lf 3195205) (lf 6107144219)) (node (lf 7046897705) (lf 118761685926086) (lf 7046897705) (lf 7046897705)) (node (lf 16174686381) (lf 57181517430822) (lf 16174686381) (lf 16174686381))) (node (node (lf 5570256915) (lf 1745101) (lf 66528238960696) (lf 5570256915)) (node (lf 121508719730837) (lf 131955422757064) (lf 3309933) (lf 121508719730837)) (node (lf 10994520702001000833034) (lf 103972048106303450790821912) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089973376486105234) (lf 13282196226605859799080) (lf 1089973376486105234) (lf 1089973376486105234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa022aec2f505cd 0xdf4288455f8552 0x158607481128a23 0xf9a288c5110aad) (w 0xe1c140456387a6 0x159e1f9847c8acb 0x6d22b4c1670829 0x2ec1b2456b8272)) (q (w 0x15be07481148adb 0x129a2b8c17b036d 0xd922b9c47304da 0xfa22bac2a10552) (w 0xe2424745778296 0x15ee12180d08af3 0x15f607680f10011 0x15fe07580ef0011))) (q (q (w 0x130c13c84b709cd 0x15961c185648b03 0x3de07c800701ed 0x122a07cc14b0461) (w 0x141c25d45838712 0x9e22c2c12709aa 0x12dc261458789ba 0xc7c1b144b7824e)) (q (w 0xd1407f809e8987 0x52c1f6409f842e 0x85e0a581ca81ff 0x40a1a2c3f307bd) (w 0xc641b14589876e 0x104a2c6c3830b17 0x163e228844d0556 0x164615482ad08a5)))) (q (q (q (w 0xe601c803f00dd 0x12b22c9c16f055d 0x425c85958a0a 0x5ec0dd4597824e) (w 0x89e0f282268b33 0x12b625784ad0001 0x64a257c46b08b9 0x2dc1b0459b833e)) (q (w 0xfc415743618aca 0x6840d281c68b3b 0x137428284ea8b3f 0x168621384aa89d7) (w 0x168e00e802106cd 0x104a2d2c33d0501 0x169e225845102da 0x9422d4c1e50461))) (q (q (w 0x85423c45ab8252 0x14e210ac487091e 0x54a2d6c537079a 0x8c411585af82c6) (w 0x42ca84dc8b63 0x7ac2cb44dd84f2 0x1604093459583ce 0xae01582808b03)) (q (w 0x15b22d9c2a30529 0x5bc245456d8aca 0x7c411545b5890e 0x16e623584808b6f) (w 0x13722ddc3a50725 0xd222dec2b30572 0x10621aec35d06b6 0x100422945bf884e))))) (q (q (q (q (w 0x170e07483968b83 0xc0e185830309b9 0x171615b80df072d 0x110a2e3c3a5072d) (w 0x110a17cc3f505f2 0x12402343f585ea 0x51c20283e88b93 0x173617983c88b97)) (q (w 0x9e22e7c3a50789 0x8c06844e789ce 0x174e05983548ba3 0xd8a2eac29706bd) (w 0x17542ebc35f003e 0x176605981128bab 0xfa22edc169045d 0x138413c45dd828e))) (q (q (w 0x177e17a83c289c3 0x17861f480210529 0x15a41f745e387ce 0x1004243456987ce) (w 0x139627282788bcb 0xf6c1f0815907fd 0x13ae275827887ff 0x122a2f3c3810ba9)) (q (w 0x2cc10f45e98716 0xd2604e83488bd7 0x15722f6c28905cd 0x1004225455d8512) (w 0x163605b858c8bdf 0x2259c4b30001 0x12c400044b5896a 0x12c625c81268003)))) (q (q (q (w 0x49a25cc4bb024d 0x12fc09344bb897a 0x49e2608126897b 0x9e225fc4df04f1) (w 0x1414279427989c6 0x131628284c48983 0x2266c5050999 0x141c25c40018a0e)) (q (w 0x12fe28384be8973 0x12ea26fc50309e9 0x140c27044bb8a06 0x12f628084bc89c3) (w 0x13b213cc50104f1 0x13c425944e389e2 0x139627884e48967 0x12d2265c4db0995))) (q (q (w 0x44417644b589b6 0x17b226dc39906ae 0xb7422844ed856e 0xfe41fd858089e3) (w 0x13ce2d7823087f7 0x112c22981a7087d 0x140623a85e489eb 0x140e145828509b9)) (q (w 0xc9a282c3ad0b89 0x109c22343278116 0x141e1498366888f 0x222c0c30f0b79) (w 0xa142de45af8032 0x139427c45c58516 0x10cc27284fe8bdb 0x109c22144ff833a)))))) (q (q (q (q (q (w 0x178e20085e28be3 0xd9a2f9c30106c5 0x13ac18945f58036 0x17de15b839289d7) (w 0x12922fcc05f09b9 0x22c19445fb884e 0x10ca2fec36506be 0x11ac25284a9033a)) (q (w 0xf1c17884e109fa 0xa3c20183e68bff 0x180e02f84b48c03 0xf9a302c3010729) (w 0xa842254607851e 0xbec1404609854a 0xc4c27184f68c17 0x2f41b2431387a2))) (q (q (w 0xb3416582e68c1b 0xc400684b4859b 0xd9a006c2eb05ce 0xc415f460f8176) (w 0xd9215fc2eb05ce 0xb2c20c46118506 0x12dc27d42d185a2 0x17ee23585fa89f7)) (q (w 0xfa2309c02702e1 0xd4230ac3ef054a 0x10b422146178512 0x9f414785fc885b) (w 0xedc1da82808c33 0x12ec26781808c37 0x12ee17a83c68303 0x5422f6c5ed07f9)))) (q (q (q (w 0x18761f483e70042 0x8c4117820903fd 0xc3405683568c3f 0x188e20482808c43) (w 0xe061c283810501 0xf0a303c4070c0d 0xa02312c3af06d6 0x852313c38d0716)) (q (w 0x10042f286298686 0xcf416b855e8c57 0x9f420482148abf 0x89e11982268813) (w 0xffa264c4b30991 0xdb41b584e509f2 0x9f4155821487ff 0x17c25a84e889f3))) (q (q (w 0x188417582bf00b6 0xf3422c42bf8512 0x18b60fb823089d3 0x11e2317c2410915) (w 0x9c06c46318432 0x18d617a85f08c67 0x185a2c0c3070b01 0xbbc22846378612)) (q (w 0x18be23b862e8c73 0x181a31dc04f00dd 0x10d4140460787a6 0x25e04b80928c7b) (w 0x45a31fc46b0951 0xb4c2d246418166 0xb5616a844a8c87 0xe3a322c425089d))))) (q (q (q (q (w 0xb5427a438f855a 0xa7614e83da85ab 0xca20bec17d083d 0xab42b44647866a) (w 0x5840a843e787ce 0x15a6184835282a3 0x112a324c30906a1 0x18c2225c28105ba)) (q (w 0x134c0e9464b8686 0xcfc23c41d38972 0x193610c848889a7 0x22e00e808b0011) (w 0x193e07080e50969 0x542328c2050951 0x7220a8c0190382 0x166c0e541c180ca))) (q (q (w 0x2a408b459b8392 0x194e0a183e88153 0x42a193c335064d 0x71232ac1070106) (w 0x37c08a41438286 0x121e31484868caf 0x22e1af808b06c9 0x163e09481d70b1d)) (q (w 0x22314c64706c9 0x10ac25346598112 0xd8c15182968cb7 0x197e18f865d86ce) (w 0xd9a330c14b045d 0x7b410e46638c52 0x6400d83ee8ccb 0x19a620083e88ccf)))) (q (q (q (w 0x19ae0f3826d04b1 0x16a231ec5910c79 0xf3422d45a98262 0x19be14482ea8cdb) (w 0x45a338c1390375 0x173c29a467380c2 0x19de17a82e88ceb 0xd4a33cc2f50791)) (q (w 0x12cc268467b8166 0xf42d744d182fe 0x7f22d7c1c7038a 0x4ba33ec269092a) (w 0x7540e2467f8306 0x10fe16c843e8d03 0x14d2341c44d08a6 0x185414a4685856e))) (q (q (w 0x14dc14485328d0f 0x5a40b181c48d13 0x1a3614183ee8d17 0x1a3e0e581870b35) (w 0x1a462a8837d0a1d 0x1972349c2b705cd 0x52411846958642 0xe941d9851a8d2f)) (q (w 0x198e24a86628a37 0x1a6613480890cf9 0xae615c82b30605 0x62c34dc063038d) (w 0x12541eb83e88d3b 0x740e4469f8932 0xfc0c9401d802e 0x58c094868b0392))))))) (q (q (q (q (q (q (w 0xfcc222416382d2 0x1a8e01480d28d43 0xba2352c4010899 0xadc1cb46a7856e) (w 0x1aae17e82808d53 0xca42fe8005052d 0x1abe0bd841a8d5b 0xf82358c04501f5)) (q (w 0x2440ff46b3879a 0x8a2231c20f08c6 0xa942ea46b5841e 0xfc0e246b786be) (w 0x8a404481fe8d73 0x1ae40e446bb845e 0x122419f863c8d73 0x8a219fc48f0d06))) (q (q (w 0x72231ec6bb04c2 0x1a0a0b3c16d02ce 0xa142f646bd8816 0x139c02c84b48bdb) (w 0xc9e1ac83268d7f 0x1af21acc0c10d2d 0xa242f646978252 0x198e24d86628bdb)) (q (w 0x187a2fac0170be9 0xf4c2f046bd8292 0x68c0c943d38ac6 0x8aa2b1c1c50d72) (w 0xa5c1b245e18416 0x1b0e00b822e8d83 0xf5a362c0430b5d 0x185420a46c78842)))) (q (q (q (w 0xa0c07f46c987d2 0x135411d40ff87e2 0x13ec1fe44b98972 0x13ee143830287fb) (w 0xfba365c1f307ad 0xadc20f46878d0e 0x1b3e05e822a8d9b 0x11e2368c1ef025d)) (q (w 0xfcc23f46d38672 0x1b5e05284b48dab 0xd8c1b382a30b49 0x169600c86c28547) (w 0x11e2361c0630395 0x72a36cc1f903de 0x77434d46db8292 0x1b760ee81c88d37))) (q (q (w 0x8a236fc0bf0455 0x134c24746e18296 0x87a371c48909a7 0x91409746e583da) (w 0x7c411446e78482 0x1876200861c8dd3 0x170a375c17b0839 0x2841b145c3856e)) (q (w 0xa2403082ec8ddb 0x40402883b88ddf 0x109c35746f1820a 0x1c40b581e28de7) (w 0x4b42d5416b80ea 0x6b40d3807483c7 0x16ae1cf8106835b 0x12aa272c3af09c9))))) (q (q (q (q (w 0xbdc21644318862 0xec41d784e685ef 0x12ae1bc85cc885b 0x8ba272c3b109c9) (w 0x1aea2e6c14f0172 0x13dc1e846f588ae 0x1bde009813c89ef 0x59e1f481670d91)) (q (w 0x8d611b8235096d 0x71a37cc0490201 0x199c14a41c7831e 0x1ae214ac61507de) (w 0x394256461583ba 0x1bf620084888df7 0x1bfe35281a30d05 0x12b2380c4270835))) (q (q (w 0x13142584703815e 0x1c161a0810a898b 0x11442c882dd0501 0x6ec08882208b23) (w 0x1bee07086fa8223 0x4dc09987078962 0x964335811104de 0x2ac381411184be)) (q (w 0x1c261bc83c28e07 0x12ca385c17b04b1 0x1642386c05d00b2 0x13bc1bf4591867a) (w 0x10e4311437f897e 0x1aaa25fc45108a6 0x12fe25f84ef85f6 0x8a435c801d0cb1)))) (q (q (q (w 0x1772355c14b0cc2 0xa406b45dd82de 0x100c17e845281af 0x101c1c6848e8e1f) (w 0x8441144711848e 0x50435d47138416 0xcfe19f844c8e2b 0x11360d581a50d49)) (q (w 0x1b6238bc6730a49 0xe9425443438686 0x4e609c81b88e33 0xcbc164805d0d7d) (w 0xe541cb8657061e 0xe9c1e383c50536 0x156428f829b81be 0x148406f854c865f))) (q (q (w 0x14860a386ba874f 0x13722acc401091d 0xb3c27f465781c6 0xe5a167c4a50952) (w 0xa6c2a344a98592 0x1e227fc5410a32 0x144081451985de 0xb7c32a86b08a8f)) (q (w 0xed404e81028d63 0x1c6e04d80d08d7f 0x352319c2430c65 0x1b64245471d8136) (w 0x1ac635881068e3f 0x1c2212dc1ed04b5 0x16041ca470985e6 0x11dc2454581872e)))))) (q (q (q (q (q (w 0x27406a47218492 0xe8427347238716 0xe942a547258746 0x9dc0d481028e4f) (w 0x1ca623584588353 0x13722c2c5850479 0x13ec1aa472b860a 0x43c2e744fb86a6)) (q (w 0xdbc02e805909f6 0xf0c08684a880b3 0xdbc02c83a3078a 0x17608f851680b3) (w 0x43607382bd0731 0x14320cfc19f025d 0xdf429841218242 0x12a628d83c4857b))) (q (q (w 0x177a15ec2bd0a15 0x1c4c35d44fb874a 0x11e16980468a17 0x2fc060c0c10011) (w 0x148609585208e5b 0x110a397c3f30905 0xfcc2b385df093a 0x1014341473185ea)) (q (w 0x7c1ad85b28e67 0x12e60af84b886b7 0xbe22d9c0b50b6d 0x135c25e8279085e) (w 0x120c23884730476 0x12f61f982f70ace 0x9722dbc3f30891 0xfa2138c27102f6)))) (q (q (q (w 0x153239ac14702da 0xb640d647378b42 0x159a0d6c43d0876 0x8442f0443b88d6) (w 0x13e615484f88bc3 0xa6a25fc1df097d 0x6c314429b823e 0x68c09746298bea)) (q (w 0x1ce60fb80088347 0x1c5239dc14b0d91 0xda42f9412b8256 0x117c2d483e08be7) (w 0xd8c1b283010506 0x1ae22d4c3cd07c3 0x18c0e347158282 0x1cf605f84c2838f))) (q (q (w 0x49239fc2f50cdd 0x1ce03b80730092 0x14f2092c16502a5 0x1840dd41538876) (w 0x14dc0a9853a82cb 0x7dc05f85b082a7 0x10ee23587188377 0x1d0609086790a75)) (q (w 0x1d063a0837d0a19 0x89a2d4c0bd0b51 0x11ac22e847f0262 0x14dc29e83f3068a) (w 0xd8c1b282830602 0xdbc29980bd06d2 0x54e29d81530e82 0x1cbc213815b0d41))))) (q (q (q (q (w 0x124429b8539097a 0x1d040a980c50436 0xe942fb415b8a76 0xc0424885350a72) (w 0x14cc05e8363063a 0x54c0ad836906de 0x15fc28b41538e82 0xa6c289411f823e)) (q (w 0x15520adc5090a1e 0x89e28e85490536 0x14cc28680bd0985 0xa6e1b4836f06fa) (w 0xc7604a812301a1 0xda41b783630a65 0x12f60438008868b 0x2f415e85610d21))) (q (q (w 0x28408942bd8142 0x143e09181008987 0x83408d86f900b9 0x19722aac1ff0416) (w 0x17cc1ca457f8c0a 0x44c05085f3878a 0x54e0a9853e8c0b 0x1b021a3c3470211)) (q (w 0xcd6194827d066a 0xf1425a82870e49 0x15a405880ad0c92 0x14dc29e853306de) (w 0xa1e29a8495005e 0x37c0ad85a90a45 0xf14302836906fa 0x1494113832f0a36)))) (q (q (q (w 0x148c2d4851e82b7 0xdf406f85090a3a 0x146c1e2860506d2 0x19ca113c2870932) (w 0xf341f0832f8142 0x1c9c2ff43e186d2 0xde41ba844107c2 0x9d419b810887c3)) (q (w 0x18cc36883290676 0x2f409185b106c6 0x1c289833b8092 0xf8419d85108a13) (w 0x173c1b4837d0a12 0xa1c00381530a4a 0x62c34d4227844e 0x125424c822702a6))) (q (q (w 0x6ec00442278a6a 0xa1e1b785328377 0x1acc29c433b8b9e 0xa0c1f0c5370a7a) (w 0x4c42e7836906ca 0xcec00480bf0c5a 0x14d424a82270932 0x14260508716844f)) (q (w 0x1972288c36f0b9d 0x1c2848335866a 0x144e15e83348a13 0xe9415e80e90be5) (w 0x14b428885330b9e 0x76c38a4227844e 0x8bc092831c8a23 0x10de21b858e8ad3)))))))) (q (q (q (q (q (q (q (w 0x14e2113c2270a69 0x1912274c53709d2 0xb541ce458f87e2 0x116423e830107e2) (w 0xf241e6839f05de 0x14dc24b8539078a 0x125c27442d588d6 0x143405e83450602)) (q (w 0xb541b7837d0a66 0x184216ac53d08d6 0xb5411344e9817a 0x89e113849302a6) (w 0xae206802b055d 0xdbc27f84c306c5 0x146c29283c506d2 0x12a2157c0dd01de))) (q (q (w 0x6ec143800901d6 0x56c29a41bb844e 0x1c07782af0656 0x14ca0adc2270376) (w 0x6ee1b78345057a 0x6ec299808f0a25 0x89c0ad867506de 0x89c021869a82b7)) (q (w 0x14d20adc15302b6 0x23c1a241bb8676 0x56c33a8009097a 0x3d4004415b844e) (w 0xecc28b40f381e6 0x1a6c29240f5878a 0xabe07880f4850f 0xabc00480ed01e9)))) (q (q (q (w 0x14e4138851681eb 0x10c06e82870a5a 0x14cc39e800901e2 0x3cc07a836906de) (w 0x3ce113815302b6 0x10c34d85090375 0x6ea021c22702a6 0x2404780870cba)) (q (w 0x3cc24b82270086 0x14dc31b853c8087 0x3d624a804281e7 0x37415e83a50be5) (w 0x3d429a81bb044e 0x10e02184930cea 0x175207ac08f0cb9 0x3cc29a415b867a))) (q (q (w 0xcd2079c53306de 0x14d20ddc121017a 0x9ac29e82278876 0x163402e811b0de2) (w 0x17407981bb012a 0x6ea138c0430242 0x48407980bd01ea 0x8ea079c04304e2)) (q (w 0x11f41ef8205026a 0xd3c18183f90906 0x171c1e183950592 0x12cc26c836f074a) (w 0x3a408c80ad0162 0x86c296853500b2 0x4840628533005e 0xe942bf40598a6e))))) (q (q (q (q (w 0x14b429a80e901eb 0x4840048059017a 0xdbc30b41358086 0x24c18083210a66) (w 0x4d40fd80b5012a 0x48402e8537092a 0x3ce07980430a4a 0x16405e80f50a69)) (q (w 0x47c09080dd0012 0x49406840598086 0x21c04184f3045a 0x4842928059011a) (w 0x166021811b01e6 0x8ec216826d0c7d 0x16e423e815f07f2 0x425a84d508d6))) (q (q (w 0x1a241aa86210162 0x14f4017853306de 0x2f42d840838a5a 0x14dc062821b0106) (w 0x2424d85550242 0x15a2041c04300b2 0x14f414d85b90466 0x20c02e8121016a)) (q (w 0xd42041c04300b2 0x124c04140d18d12 0x16402e857d00b2 0x104c34140598086) (w 0x71c01c81850052 0x48408d85110d36 0x104c227408383ba 0x40c1dc827b05ae)))) (q (q (q (w 0x1bc413b804f0356 0x8ac18d8141047e 0x12540fd80930462 0x2405a809504e2) (w 0x48402e81dd0106 0x54c02c80430236 0x3ce36280088107 0xf0c2e382c907f5)) (q (w 0x1204241847308e2 0x14d40978195074a 0x8ac0a08233047e 0x21c04783450462) (w 0x14dc0ee80f3011a 0x10c04180dd0242 0x182a041c15300b2 0xe435f80750052))) (q (q (w 0x77434d804900c6 0x9c21b812e81e7 0x8cc1e6831d0a72 0x79423585b908b6) (w 0x25405a809303e2 0xc7c068853281eb 0xa6c29e80f50602 0x14dc08d80f30012)) (q (w 0x54c02c812100ba 0x24a068c0430106 0x254068832303f6 0x54c0798009016a) (w 0x17409080590236 0x1742be80430106 0x1caa021c0430106 0x5c2cd4059861a)))))) (q (q (q (q (q (w 0x124c24d84970c3e 0x18a2041c0050006 0x2fc32f40d1800a 0x47e152829681eb) (w 0x1a5a092c5dd0a41 0x10041f4813582c2 0x1cdc2a541858c3a 0x6c00b8364832b)) (q (w 0x71e07483948377 0x124429c85c30a69 0x81624a852d073e 0x47628b811d0a19) (w 0x107435482570b41 0xb5c278422d884e 0x8b615b822c8477 0x153212bc2470d9d))) (q (q (w 0xadc2df427185ea 0xa96148856c8537 0x34a157c1dd0e1d 0x2215ec095016e) (w 0x4a439942c980c6 0x7060a681c085ab 0xe4a181c37509d5 0xfba18dc3630602)) (q (w 0x22190c293029a 0xcdc0ad43238316 0xcae1b485de82b7 0x8aa19dc4df09f9) (w 0x56c3564327864e 0x221a7c2050baa 0xd461188359017e 0xece37e840109a5)))) (q (q (q (w 0x119a206c0170db5 0x7242924327864e 0x34600b80d08827 0x40a0d7c183035d) (w 0xdec27344378092 0x4d434f437786ee 0x149209ac4010932 0x1ad4245437b8d56)) (q (w 0x7c436f443b8482 0x119e05f858a889f 0xf1a238c06105d5 0x6ba239c2f10746) (w 0x12d20d7c275009e 0x5a409544818146 0x90435a86fc8953 0xc00380c28967))) (q (q (w 0xcc403f84dc8987 0x1014121861280ff 0x69c2e04147828e 0xdbc1e144058bde) (w 0x13562af807889a7 0x33c03c44d981a6 0x97a26ec0510206 0x10c29f44df82f6)) (q (w 0x13c60a583ee89d7 0x972279c3090729 0xc9212ec19d0336 0xc241ab43258d5a) (w 0x13fe0c3812e89fb 0xea41cc810d0cad 0x17dc14582850756 0x43618482b709b6))))) (q (q (q (q (w 0xd5a1d4c0610231 0xb961cc811905ca 0xeae032802300ed 0x9601280b90af5) (w 0x142602882fb00f1 0x1446135839f0209 0x1932289c3690789 0x109c25345558422)) (q (w 0x15b604881fc8ad3 0x4ba20ec2b70839 0xe622bdc27504e6 0x14ac184857f856e) (w 0xdb4273458b8a52 0xa241aa45a986d6 0x129623584a48b63 0x97a2dfc667042d))) (q (q (w 0x76c0a145df83da 0x17fe05385608be7 0x402305c1230d45 0x73403c461181d6) (w 0x16462af85908c27 0x104413e82ad0e3d 0xab60f781f90dc6 0x111a208c1d7025d)) (q (w 0x98c0e5461d85ea 0x2e409086728c53 0x1492316c0a10e72 0x1694112862d0c52) (w 0x13f2314c7390446 0x189c06144fd8512 0x19b42a540c38702 0x19b428f454f8a9e)))) (q (q (q (w 0x147e2a780df0a46 0x147c28e80df0a91 0x122c234805d0226 0xecc24c80a103ca) (w 0x126c11181f903de 0x30c13f84be8a3b 0xc0fb851d0187 0x18a4371840b025e)) (q (w 0x14760f7822303f2 0x30e00180c30915 0x30c1a183470db1 0x99431e851d0096) (w 0x7e4371840b025e 0x18a411181ef03ee 0x764156404b844a 0x88c11282170386))) (q (q (w 0x18c02586290316 0xce4194404b8c52 0x12e02585248187 0x40404e80c90e3d) (w 0x48402e80ef0092 0x70e11186290236 0x12e0e1832f0095 0x30e32380c30915)) (q (w 0x10da025c2610095 0x70e08d805d01de 0x9320f7c1d50a49 0x11d428086fd0716) (w 0x7de094812d097e 0x7e612084770df9 0x7cc23b83270c5d 0x12c11742238482))))))) (q (q (q (q (q (q (w 0x8961b984828097 0x14e429b866d0a79 0x9961b783c4849b 0x114a025c04b0451) (w 0x31409042ad8816 0xcbe11f85b2864f 0x51a07ac00501e9 0x9ec152414783c2)) (q (w 0x20e0a48082854b 0xaa0adc27d02b5 0x48c26e402b84fa 0x3ce09180f28673) (w 0xeca021c47b0085 0xbf40154343825a 0x3ce07880f28057 0x1a942e081f7087d))) (q (q (w 0xbf6230835e83ef 0x16aa1a3c26f0cb5 0xe2e1cc839301ba 0x42a1c9c04f0211) (w 0xde07d80f7006e 0x50a07bc1a90209 0x15fa0b6c65302da 0x5842ed41a981d2)) (q (w 0xece01e80fa82c3 0x102e08d810700b9 0xaf218ec0b70639 0x9ac38c443f8aca) (w 0x2dc049445388d2 0xde01b81048127 0x112a208c1db0821 0x14ea225c33d0abe)))) (q (q (q (w 0x76c156446185ea 0x11a60c786c2855b 0xf141e482f30859 0x137604a861088ef) (w 0x112e200844b0c55 0x91c1b283e5045d 0x84c06943e5817a 0x10416f421381b2)) (q (w 0x147e36383ee8a3b 0x812291c2470b99 0x1434a454f8926 0x102622b84088aff) (w 0x57e0af815707b9 0xb6635282d90b81 0x4ba1eec3a50729 0xe9426945ab847e))) (q (q (w 0x8c40b786d089a7 0x1435e45b3845e 0x173611f871a8b83 0x5240c181d70389) (w 0x18461e687008bb7 0x59e333814d02cd 0x5be1f4816f0d91 0x1702314c3690e61)) (q (w 0x1c3427b45c18172 0x13de0bd85710ad6 0x1304386867107a1 0x73c0e884b1024e) (w 0xf460bd86f309ee 0xa0415082fd0c01 0x1794140860709ea 0x100416c83810a02))))) (q (q (q (q (w 0x187c131823085fb 0x147c3438005003e 0xe941e342318d8e 0xe8417984e68983) (w 0x11cc1bb83c50792 0x44c03e839889eb 0x2b4172407d81c6 0xd3417540ad8616)) (q (w 0x45c171835485cb 0xbd417242e38792 0x82407c42e58cf2 0xd3624083768617) (w 0x10a1bbc4010dfd 0x12f2240c1490296 0xb2410b44bd807a 0x40408e811689ef))) (q (q (w 0x4bc389806900d6 0x13dc05a808103aa 0x7143458057097a 0x284370814b042e) (w 0x1244118406981f2 0x1a40c7814b06a2 0x1b9c112853e80d3 0xfb4286853307e2)) (q (w 0x5c05c83590d1e 0x8cc0348003003e 0x12640a580f90dc2 0x9640ce84b0802f) (w 0x14ec12f86fb088a 0xfc4241823903ba 0x10340e683ed02e6 0x804005801d003e)))) (q (q (q (w 0x52c0ff861f0012 0x126400b81e50a5a 0x15c19380a8803b 0x1aec12881610392) (w 0x12640a581f10112 0x72034c0c5002e 0x52c034861f0986 0x11ec06285330932)) (q (w 0x4bc0c38680803b 0x52c0f886bb048a 0x7429f8499002e 0x96424f845a80d3) (w 0x5cc1f883cb088a 0x7c20683ed07de 0x14ec23481cd0012 0x187c12084b30d56))) (q (q (w 0x7429f806903fe 0x5c0f2852d0296 0x14cc1b884990a7a 0x1a60ea812e803b) (w 0x1264254801703e2 0x11a4004406b8a4a 0x14342e0814b00d6 0x1ae2928499003a)) (q (w 0x714104824309fd 0x74286806b0d56 0x7629280170296 0x187c2d284690cb1) (w 0x52c09781f10412 0x75424c8491002e 0x126424884a9042e 0x7c4060861e80d7)))))) (q (q (q (q (q (w 0x12a4035818f033e 0x124400b84990296 0x4bc21085dc80d7 0x1aac0e28209030e) (w 0x5c248801d00d6 0x14d200bc5250296 0x18e4175401d8c92 0x13c4141814b02de)) (q (w 0x1aac00b83d700ae 0x1cf4342406b8a4a 0x14e40a5868705da 0x14942788283002e) (w 0x15c2bb806b090a 0x1aac00b83d70cce 0x199c2b180090a4a 0xf5c0a581bf007e))) (q (q (w 0x10ea035c525002e 0xf5c278814b06b6 0x1b22040c525002e 0x1c30f808103ba) (w 0x1ac0e4859b033e 0x5c1eb814b024a 0x72035c2630a4a 0x14fc286849b06e6)) (q (w 0xd44120823f0a66 0x78a00ec18b0cfe 0x2060c98009016a 0x177400e816f0c2a) (w 0x1ac07c86e1003e 0x5c1eb84f10506 0x76292814b0a7a 0x67c35c83510d0d)))) (q (q (q (w 0x3e400f814b0482 0x1ac37085dd09e2 0x74292801707ae 0x52c05f8686803b) (w 0x5c1eb85bf0592 0x1ae292801d042e 0x198407c820900d1 0x740e2816d00d6)) (q (w 0x5c292814b07ae 0x1ae07f8354803b 0x14d2044c1690b55 0x85c0b984930d9a) (w 0x5c29c872d00c6 0x52c0b783cb01f2 0x740f986e10482 0x7740ea81d9025e))) (q (q (w 0x1ac24140a98a4a 0x14fc054853306e6 0x8cc04482410a1a 0x7cc07c86e10142) (w 0x14940ea81d9025e 0x1254040406b803a 0x1a94380853a8103 0x14e404082410346)) (q (w 0x3e400b81730d56 0x7ec1a886870796 0x71435c801d0012 0x149403581c10296) (w 0x20424a81628103 0x5c00e806b0d56 0x3a408c40178a4a 0x206249853c80d7))))) (q (q (q (q (w 0xa6a044c46b0ad1 0xae417340a9879a 0x16c41ab836d0782 0xefc1cb40bf8512) (w 0xe8c2c340c185ce 0xbc41e140ff8742 0x5ec088411d8746 0x79c0f583d0824b)) (q (w 0x14f20b1c12503da 0x118c1b14187892a 0x64e2ca8258831f 0x1162035c06100d5) (w 0xadc20c85f7093a 0x138414e86928347 0x5fc26884cf051a 0x171a0dfc2b7083e))) (q (q (w 0xc3c18381bf0066 0x1064214842b0346 0xf342a882b7083e 0x14f424c855b0936) (w 0xce1298557092a 0x14f20dfc0650591 0x22429d41c18afe 0x18408a41e38a72)) (q (w 0x7ae184872883cf 0xba2056c0e30159 0x18c2e441f18b8a 0x7ee248853c83e7) (w 0x11e20ffc45703fd 0x115c1eb420188ae 0x896232853c842f 0xca20fec45703f9)))) (q (q (q (w 0xc5c29e423188ae 0x8fe23a853c8473 0x17f210ac4570429 0x140429e425188ae) (w 0x98e22b862a84bf 0x13e214dc4570c31 0x115c318429d88ae 0xc5e22b84868593)) (q (w 0x14f2193c4570c95 0x115c285432987a6 0xdce22b852086b7 0xf82095c4570255) (w 0x115c06843a388ae 0xcd622b833481a3 0xd0a102c2050a79 0x115c192434388ae))) (q (q (w 0xefe22b86d2864b 0x14f20fcc1f90a79 0x115c37141f783ee 0x30e22b80c287a3) (w 0x191a126c4570499 0x88c29e43d388ae 0xf5e2a7853c8447 0x17021f0c4570895)) (q (w 0x115c2b6440d88ae 0xbf617e853c8843 0x14f200ec4570039 0xe3406b44458e42) (w 0xe36091858881af 0x95c05e8389031d 0x1aa20c7c2470b06 0xc6410a4257875a))))))))) (q (q (q (q (q (q (q (q (w 0x76403443ad86c6 0x112e1d284a480d3 0x6f633481bd06ed 0x14d21bbc3650a65) (w 0xf5411144578102 0x1c2c103845c8447 0x3ec083420783d2 0x7b412643d58caa)) (q (w 0x17c08c445b8a4e 0x1196384858088c7 0x9da23ac0cf00e1 0x8441274479834a) (w 0x121630482508907 0x87610f86f70439 0x77e0ef804f00f1 0x14fa10fc0dd0201))) (q (q (w 0xcec21941e383c6 0x128422e433b879e 0x7b4184825b09e6 0xec0228102879f) (w 0x11609184368077 0xee08d803b00b9 0x812091c1ed095d 0x11c08344338462)) (q (w 0xedc2194047809a 0x7540d7443784fe 0x7560f882ea835f 0x39e02d80e70229) (w 0x180a051c0a30dad 0x28c089811701c6 0x143409084f501ce 0x61c24c821683e3)))) (q (q (q (w 0x11462778450890f 0xa8a04bc319012d 0x11f2151c3b9066e 0xcde1fc83db0532) (w 0xbcc073870301fd 0x1a4a1fcc3c9078a 0xeee1dd80ff0532 0x184a248c6e90de9)) (q (w 0x96c293449385de 0x66c26844958a5a 0x66e15b86cd0832 0x5f224ec0650db9) (w 0x26c287417d8576 0x189c06d449f80d2 0x12400440db8496 0x48408d80750756))) (q (q (w 0x6fe27781bf00ba 0x10721d5c0a10441 0xa24176441d884e 0x12a633085248943) (w 0x12be16c83810bc9 0xcfe2008343067d 0x19821a1c1dd0a49 0xb2c1e3430b8616)) (q (w 0xbb2165c2f105d2 0x14b2146c05f051a 0x3fa259c53501d2 0xba40088299095a) (w 0x39c071839105ce 0xfe41ba858681ff 0x84a14cc0e70e06 0x14fa109c0bb0046))))) (q (q (q (q (w 0x7740df42e78c7e 0xba63818118837f 0x11721c8c0bb0ba1 0x1bec174445d83da) (w 0x5d409981370962 0x5d60db81b902f2 0x1de03b82db00dd 0x48402e82a50c35)) (q (w 0x1c41cd85f482f3 0x46c02e856500a2 0x11e20dbc1210046 0xe34083809b0936) (w 0x15940288079036e 0x8c02e81790236 0xa442c941798242 0x1440278281025e))) (q (q (w 0xa460dd8070836f 0x34c06c809d036e 0x2ec01181790426 0x5e608d812100ba) (w 0x48408d80230521 0x34c04e81b68523 0x2ec011821301b2 0x17408d82910242)) (q (w 0xe44241810a836f 0x784097809b0b9a 0x1e41c480bb03be 0x1594028811b0046) (w 0x10f2148c1b700ba 0x7ec16382df034e 0x17d406884370522 0x1e40bc80050006)))) (q (q (q (w 0x14408d802300e2 0x4840db805d0aca 0x6de011812082f3 0x7240e58169033d) (w 0x8c40c383d4833f 0x14001840b0736 0x4bc0d282db0bae 0x1dc10980d902d2)) (q (w 0x2740dd82a50502 0x4840db80bb01a6 0x10dc08d817900ba 0x1415285d70502) (w 0x46c05d80d3013a 0x34e02e8121036e 0x1dc29b81cd0b6d 0xbbc08d801b0526))) (q (q (w 0x15941c4853f036e 0x34c1c184ef0a76 0x48200dc1790242 0x18a429f41bb8c1e) (w 0xe0c277853b0712 0x7260bc812101a6 0xfac1e586850831 0x1dc0948019082a)) (q (w 0x26c213847904ee 0x3ec0fd81030a72 0x1740db811b0462 0x14ec16d83890552) (w 0x14dc001838309de 0x140bc855f0392 0x34c2b2801b0376 0xf2c1f340198242)))))) (q (q (q (q (q (w 0x64040846b08b2 0x6ec18081c90a6e 0x13bc1c4853f0036 0x5e409080d30706) (w 0x141a00dc1870033 0x1cc400d853707a6 0x2ec00280190936 0x14ec1c4853f06d2)) (q (w 0x484069838309de 0xadc1c5401982f2 0xc0411881fb0a72 0x1cc429b829306ce) (w 0x2ec002849b0a6a 0x14ec1c4853f06d2 0x46c00c838309de 0x1740bc856505b6))) (q (q (w 0x14b200dc12101a6 0x53c180852708ba 0xfc414983ed0376 0x11ac398847d0a6e) (w 0x6400d83d50102 0x14fc27782db0a76 0x157c1c483830aca 0x48402e80d306d2)) (q (w 0x6608d800302f2 0x14e4083826b0111 0x46c024849701e2 0x3b41ce401b80ba) (w 0x14642f84077863e 0x8542c183f1019a 0x14ec00d853f0712 0x11e413b81ab08a2)))) (q (q (q (w 0x1afc083809b0592 0x125c0788539008a 0x20403b80090092 0x17409080190236) (w 0x100c14783ec80ef 0x7340a881390a6e 0x1c403c852500ae 0x12408d84ef037e)) (q (w 0xa402e80190012 0x167205dc21b0242 0x73417584490506 0x336038807900ae) (w 0x6e429b813107d9 0x6cc1d540d38272 0x34a076c11106ca 0x127a069c0ed00c2))) (q (q (w 0x5cc01c825904d6 0xa84069852503e6 0x14ec17a80cd0556 0x14b408d81ed0176) (w 0x17400c80090092 0x54a05dc1210052 0x4bc147824703be 0x18cc1b280d90aea)) (q (w 0x2ec29380bd0b9a 0xedc2b283b50236 0xf5c090861b0052 0x6400480f100ee) (w 0x159430540bb80ba 0x2ec05b80950c36 0x1740908077076e 0x41c04d847880ef))))) (q (q (q (q (w 0x14ea05dc049008a 0x13bc0e680d3888e 0xa4038806f05de 0xb0435f85390502) (w 0x46c02482c50082 0x10fa020c05d0242 0x1be1db861b0052 0x1bc082820b01ed)) (q (w 0x2404a831f0126 0x48400c811b0082 0x17403b857d00ba 0x124c0dc40418032) (w 0x8e41af406f85d6 0x40c047836280ef 0x182c036828105ae 0x25405b811b057a))) (q (q (w 0x1254238801680db 0x14e41d285c281db 0xa5c07680f183f6 0x14b417780190506) (w 0xe1c02084b30a6a 0xb6c2af810b04d6 0x48404a811b0aca 0x40c047836700ba)) (q (w 0x1b42b2855f05b6 0x48408d80b7012a 0x13ec29a406d80ba 0xda4277853b0082) (w 0x6040ab822081db 0x1b940cc86930406 0x12540f683a90bbe 0xd8c05080bd0a4e)))) (q (q (q (w 0x3c402084b30462 0x14b409082ef0506 0x2401780410a6a 0xbe076801900da) (w 0x10425983dd0a69 0xbc076835f0602 0x1c1a78036805f 0x1b6020805d0236)) (q (w 0x1b4004831906c1 0xa5c306849504d6 0x9f402084b30032 0x48404e838304fe) (w 0x118c2de406d80ba 0x14fc050830f06f2 0xa8c0e383970786 0x3b629a839f04c6))) (q (q (w 0xc041b180bd0929 0xe942968121038e 0x14d408d803704d6 0x3b402e80410966) (w 0x163402084b30a5a 0xe0c196827f00da 0x1b602e8121013a 0x163401b84530691)) (q (w 0xbfc03682050472 0x9f413f8383013a 0x48402e8535005e 0xbe17780410236) (w 0x1b62d3827d0909 0x2402483c10199 0x46c13d8029087e 0x33602e802f0032))))))) (q (q (q (q (q (q (w 0x183418081230a4d 0x159c06682970baa 0xbc00c806d0a76 0x112c212846b0242) (w 0x10429a853f0a6e 0x169c29d406d8a5a 0x1b41b483870ace 0xbc235844b084a)) (q (w 0x14dc29f85350242 0x2dc0e0406d8082 0x10d4398853a819b 0x3b629f82c305be) (w 0x159407681a90a71 0x3b6024853706d2 0x1e403883b30175 0xd9414b82a701e3))) (q (q (w 0x197418080ed01f7 0x14b4102802f0236 0x2402480410a6a 0x17400c8121019a) (w 0x4e429240ed80da 0x1c40e6806900ae 0x12404d80c700f2 0x14d418083dc80d3)) (q (w 0x41406585d4820b 0x3741d980710052 0x2f429380690206 0x14dc004804901da) (w 0x17401780190236 0x1b40668041040a 0x1b94293406d8242 0x123c05080bd0466)))) (q (q (q (w 0x94421f811f066a 0xd3c0ad827b0052 0xe2402e8019040a 0x15e2076c11b0242) (w 0x1b9411980c30d6e 0xcd405080bd0a4e 0xc92061c3890032 0x2542c6865d0c16)) (q (w 0x17400c80c3016e 0x151a061c1210712 0x16341b18281011e 0x14b2082c0b7012a) (w 0x30e020806d0186 0x11423c83b300e9 0x149a022c049006e 0x3ec08d80bd00d2))) (q (q (w 0x3340048049008a 0x6407680c3088a 0x14dc296805d0082 0x46c01781210712) (w 0x124078406d80da 0x108c1f183ac8187 0x3e412785f70a72 0x11e40d0807500ce)) (q (w 0x2440808211025e 0x3540138301011e 0x46c15e836306ca 0x1c036802f0032) (w 0x10429a8095016e 0x11541f8847c8123 0xcac29d81dd06d2 0x33629f846b073e))))) (q (q (q (q (w 0x18423e81750971 0x18fc0e6819d04da 0x19c03a85b9094a 0x14fc23580cd0a4a) (w 0x81404883690712 0x14b402882dd05a6 0x10400c811b0502 0x163400380c5005e)) (q (w 0xe1c3054091873e 0x1064198831281db 0xb7c21283970732 0x7ec29c82c7056e) (w 0x37403d800707b2 0x1094225407b8a6a 0xb7c15880c081e3 0xd9c141807b01e2))) (q (q (w 0x37404785350a7e 0x14408281030712 0xd2c07682810122 0x2dc01780410236) (w 0x17404a806d0b1a 0xc04376811880f7 0x14fc232839500be 0x10941f18422811f)) (q (w 0xe5c221835f0562 0x8b40b983010a72 0xf9429385df072a 0x14ec230831707e2) (w 0xa6c259808f07c2 0x14d4296839f040a 0xd8a047c06d0082 0x27411880c3018e)))) (q (q (q (w 0xdc10880448123 0xd8c118809d01aa 0xbc020811b017a 0x6403d800900ba) (w 0x9ac12d4045811e 0x244081803701ba 0x14b401780410236 0x6403d80090092)) (q (w 0x114293808f00ba 0x24606380c2808b 0xd0a03bc35d00ed 0x10940d680c38dd6) (w 0x35403b828105be 0x4bc15b82190422 0x9c01481a50a72 0xecc038807503f6))) (q (q (w 0x46c081803b006e 0x10429a852d005e 0x6403d80090092 0xde022808f00ba) (w 0x104017811b0121 0x23c00c807b0012 0x362022c05d006e 0x1de013807902d2)) (q (w 0x11e40d5851d00e9 0xa3c1408077025e 0xbc08d804506ca 0x1ec004804900da) (w 0x27404d808f0032 0x1ac2022c05d006e 0xa40978281034e 0xecc0388075004e)))))) (q (q (q (q (q (w 0x26c04e80450816 0x24024808f006e 0x10400c811b00ba 0x11d2014c07b005e) (w 0x46c205810b0766 0xbcc167403780ba 0xadc183847105ea 0x37429280c1072a)) (q (w 0xd9c08080cd0506 0xe7c08d80cb019e 0x11ac1c1828105ba 0xe2429f805d070e) (w 0x1194009806e808b 0xd9c14184b30752 0xecc29281010192 0x114038805700c6))) (q (q (w 0xdc1cf82050866 0x14d41c1802f0236 0x1241c4853f0082 0x17400c807b0012) (w 0xe7c31f40378052 0x11405d8338808b 0x15c2022c05d0236 0x7ec19c8539039a)) (q (w 0xecc2928045040a 0x14b4017805700c6 0xe0c1c382810082 0x1ec00483890a7e) (w 0x9ac014805d0032 0x30c21e406d806e 0x14e416f82b7084a 0x14d410281fb0076)))) (q (q (q (w 0xb7a037c05d0092 0xee02e80490076 0x3c401d80fd0089 0x1d406781a500de) (w 0xdc135806d00e2 0x24140853f0092 0xe2402e852d0a6a 0x1ec0148383070e)) (q (w 0xbc02080190236 0xbe0c380298242 0xde04d82730201 0xa0c02b82b705d9) (w 0xee43318539008e 0x126c05e84990a6a 0x41c080809d0cfa 0x137400480ef0312))) (q (q (w 0x46c096804f04ea 0x17409080290032 0x18cc0b084d48077 0xdc083867d017a) (w 0x106013811b0052 0x14e2022c1e10a11 0x14ec023c0890932 0xe242b2853f008a)) (q (w 0x4bc013802f0236 0xa413581210076 0x16d429f406d80ba 0x11429d802f008e) (w 0xec0978121004e 0x116014811b00ba 0x112023c0bd0c65 0x116017827f0402))))) (q (q (q (q (w 0xc9c100809d0385 0xb9a037c05d0242 0x46c0e180db073e 0x14da03cc121004e) (w 0xa84147807700d2 0x1e404e82810a4e 0x9ac0368045008e 0x1c01d812f0082)) (q (w 0x1740778037005e 0x11e08d80290242 0x14ec017801b044d 0x92c207848c8037) (w 0x11c015801b0a7e 0x1e404e809f0502 0x9ac036804500de 0x4bc003802f0082))) (q (q (w 0x48402e80ef006e 0x6e01d811b0052 0x7340f082ef01a5 0xfc01c853900e2) (w 0x4bc013801b0322 0xa408d80ef006e 0x6e01d805d0242 0x9c18e816909b1)) (q (w 0x25401b8103025e 0x6c00480eb016e 0x48401480190236 0x25a00dc03b00ba) (w 0x9c140812f03ea 0x3ac05b80950c16 0x1440048565087e 0x17401d801b0092)))) (q (q (q (w 0xa400c811b0242 0x158423982988033 0x9bc21882788037 0x9e11e858509ae) (w 0x9e01382030ca1 0xa6182836b06a5 0x882015c05f0c9d 0x7b4110402f8166)) (q (w 0xe60eb8524806f 0x149201dc1830a49 0x13cc29a403f8bb6 0x59c29240418966) (w 0x97c19e8704808b 0x11e02784bf089a 0x16c08a80350941 0xb34179861700b2))) (q (q (w 0x16c41e283c90162 0x39408c40698512 0x4f4263800100b6 0x7b43728221046e) (w 0x1b6124871c8003 0xafa01bc0b3006d 0x12ec17a8289059a 0x1c605884b480df)) (q (w 0x188415d85f90cdd 0x157417a806f059a 0x14a2037c4bb0512 0x162a03bc52b021a) (w 0x67c33040798bb2 0x23e12386aa80f7 0x1ee0a5830b00f5 0x2461e382e1072d)))))))) (q (q (q (q (q (q (q (w 0x454050805700f5 0xe94048407b8226 0x14d42598097822a 0x7ac12e833a813b) (w 0x6a41cc82b30896 0x14b429f830901d2 0x27400c85330a6a 0x79a04fc44107b2)) (q (w 0x27c0fd40b78966 0x1c2418185f68177 0x173c298852f04ca 0x3a40718473074a) (w 0x25e04f80bb012e 0x4642e382e109a5 0x14fc07485270166 0x6c400b80190a66))) (q (q (w 0xe5438482b8813f 0x6429983a50b8e 0x27c292806b0162 0x14cc296853f01d2) (w 0x25e29a80970032 0x1ee0f3807b0a49 0x6e00d837907f1 0x149a04fc1310921)) (q (w 0x14d42b0807b0036 0x6e29f852d0966 0x43c02d850306a9 0x4741e183a103aa) (w 0x14cc05682f506de 0x25c29d85350032 0xf1a00dc01b0a7e 0x11da04bc2f10762)))) (q (q (q (w 0x125c00d40b1869a 0x193c04b85a88177 0x45c171811300be 0x13c429240bd8166) (w 0x4c264813e8183 0x3842b8859902aa 0x1ec030867301ca 0x4e1ec821b003a)) (q (w 0x12ac273837508ed 0x56410e407b812e 0x132c11a847f0cca 0x11ac1a3812500f6) (w 0x14e4009852703da 0xf6405d852d0a7e 0x18ec2e6812e80f7 0x1a1c14a80b9002a))) (q (q (w 0x16640e6813107de 0x742e580610ae2 0x5629c852d042e 0xc3414581250001) (w 0x7b4059867b0ba6 0x1312000c0190a66 0xa2c02c813f040e 0x73c15a82bb050a)) (q (w 0x19dc2cc847103a2 0x18429d84610ae2 0x4293801d002a 0x14cc090805d06de) (w 0x14e403d811b0032 0x2ec1ec852d0a7e 0x4040801a8003 0x5605781168003))))) (q (q (q (q (w 0x6e08b802b0225 0x6c05780ab0969 0xdd41bc82ce803b 0xae1d284c10b9e) (w 0x1ee0bb842b0835 0x55c29384e907bd 0x10b42868127046a 0xde41be853309ca)) (q (w 0x11fc23e836906de 0xec41d7826f07f6 0x14b425284a70ae6 0x125c29a40ab88d6) (w 0x14fc235802b015f 0x149a015c441082e 0x10bc273823502a6 0x2ac17b837506f2))) (q (q (w 0x14ec2b386d507e6 0x14fc23580010a6e 0x1fc31f402b8056 0xfea03fc0e504aa) (w 0xd141e2847d075e 0x2c03f81130142 0x14dc05580430852 0x14b40f4846b068e)) (q (w 0xcdc29c845b0602 0x9342d684590a6e 0x14b429f846b0056 0x194292400b8002) (w 0x1961d286048057 0x15ba005c00b0101 0x27203fc3a50122 0xe3c0b8400b8016)))) (q (q (q (w 0x90c0a286330682 0x1734097802503c2 0xbbc230802303be 0x43c293866f09d6) (w 0x46c2d885d30142 0x14fc1b781210a6e 0x17400c86890a66 0x52000c00b0002)) (q (w 0x904227400b80be 0xab425f812e802b 0x9632780b08047 0x12bc1c083bf06c5) (w 0xc542f3409185b2 0x2c61c284088157 0x1ce27781dd00e5 0x4aa05dc5a900d1))) (q (q (w 0xb9408b40c3848a 0xdfc051801a818f 0xabc19481f68037 0x17a2051c40103ba) (w 0x15c429c40c9847e 0x33603285488197 0x16c08a80350ced 0x33e0a08524806b)) (q (w 0x1492069c18d0a49 0x53429240d58292 0x36e0e2852481b3 0x1492071c1db0a49) (w 0x62c29240ed8396 0x3e60a5852481e3 0x1492033c1b100cd 0x764292406380c6)))))) (q (q (q (q (q (w 0x3f62cf852481f7 0x1492081c1430a49 0xd6429241058b5e 0x4460d8816a820f) (w 0x149208bc73b0a49 0x3cc29240838106 0x4660d8818481e7 0x149208ec3210a49)) (q (w 0x17cc292411f86a2 0x49637085248247 0x1492094c69d0a49 0x1044292412b88d2) (w 0x4f60b685248273 0x149209fc40d0a49 0x1204292414183e6 0x51619185248287))) (q (q (w 0x14920a4c1bd0a49 0x1274292414b835e 0x23e0478524829b 0x1492039c0730a49) (w 0x30c29240238046 0x28e05185248187 0x1c1a0a7c0190a65 0x190401b85d9001e)) (q (w 0x14d407483ce801f 0x130429a40e9829e 0x12cc032415188c2 0x188c24741558a6a) (w 0xa020adc6270192 0x2ae1c084090156 0xef41b68157004d 0x174c01b85eb0052)))) (q (q (q (w 0x484062814f0166 0x12cc03f402783da 0x125c04e40298a6a 0x1fc074852c80ff) (w 0x102062c1fb092e 0x4ec2cb4041874a 0x1acc1ed830d02b2 0x1ec0be845f08de)) (q (w 0x14e42d6845b0d12 0x3a60f6821b0a6e 0xd400e829f0859 0x14ec1fa86790976) (w 0x14b429d8539084e 0x1a34013401d818a 0x401b847b0262 0x9e062814f042e))) (q (q (w 0x74a01bc08102a9 0x16841fb826d04de 0xf041de85f1088e 0x4ec34485d28277) (w 0x53c29c853b0a5a 0x14dc062801d0032 0x9b413783fc8277 0x53c1de836d0b42)) (q (w 0xf0c1d885ec82ab 0x18940ae81550ba6 0x14b4230861d0c6a 0x14e429d800108f6) (w 0xf64062801d029e 0x14ec29c81630276 0xd8a00ec0c50a5a 0x29c299850d0712))))) (q (q (q (q (w 0x7b437285eb0142 0x44c07083108277 0x49c05385ff09c6 0x4ec0af8585001e) (w 0x11bc03d845f0602 0x93429b85ad08da 0x14b40f6847b0a72 0x3a2007c001018a)) (q (w 0x314007814f0032 0x2f4299400f8a5a 0x14b40078037014f 0xef42e18456806f) (w 0x14e40a780b30b62 0x14b401b80c50a6e 0xd0c19f400f801e 0x19a409886650466))) (q (q (w 0xd0c17e4037842e 0x3c000852d006e 0x14b405380c5003a 0x14b4013800e806f) (w 0xdc00c80a3006e 0x4007801d0436 0xf0c2d4814e804f 0x12dc0c984a3078e)) (q (w 0x6d40188133026e 0x1a9417781cd0ae2 0x107c21284290bde 0xf2c335807b0d5e) (w 0x14e4013811902f6 0x31400e821b0a5a 0xa02007c001001e 0x76058838108ce)))) (q (q (q (w 0xdda013c00f0a4d 0x31c05083690506 0x184339867908e2 0x1bc00d842c8063) (w 0xd421384c105f2 0xf241e382d10666 0x14ec00b85370b5a 0x423d84610a72)) (q (w 0x9c29d84610062 0x27200dc07f0a5a 0x14e200dc01b0102 0x16415a8027892e) (w 0x20402f805b029e 0x16c41ab853506da 0x1574087805f017e 0x53c29b82890e7e))) (q (q (w 0x2e406a822e8063 0xc6018801a806f 0x24097812b0d95 0x1a1c0f780fb016a) (w 0x23c2548125006e 0x14ec018801901f2 0x6c2938121048e 0x44201bc001001e)) (q (w 0x404085855f007a 0x4b42f0809b00da 0x91c08d822b03fe 0x4007801b0a4e) (w 0x1ac057403d8092 0x2401e80a10a5a 0x149c090852300ba 0x429d8031001e))))))) (q (q (q (q (q (q (w 0x1d201ec01b006e 0x143c07b82d708f2 0x4bc0468281009e 0x19c391822b01ae) (w 0x1c05a8095065e 0xdc02e811b007a 0x14ec01883730a46 0x6c2938121048e)) (q (w 0x137a003c001001e 0x240f28049043e 0x1bd411484910136 0x5ec0b2813106b6) (w 0x46c29180070a72 0x91c296805d0062 0xdc00785270242 0x1e000801b0a76))) (q (q (w 0x894343403d83f6 0x148c12380190452 0x48429d8031000e 0x6c000800f0a4e) (w 0x1c0988164800f 0x14b401e853902f6 0x50c0a64007806e 0x10ec37a401b8086)) (q (w 0x123c1f883df0262 0xa2018c06906d2 0x14cc34480310102 0x149c29b8247031e) (w 0xa6000800f0a5a 0x9fc016806300e5 0x3d405580b10012 0x14d404080c30106)))) (q (q (q (w 0x149c003802903e2 0x1a2016c001001e 0x204016853306e2 0xa428681f10a6a) (w 0x394012402d8a6e 0x19cc0f382cb014a 0xa428680610a5a 0x5c2934025805a)) (q (w 0x9c04e4029801e 0x14b400785270026 0x20405b4013804a 0x4e01280130052) (w 0x960a780410a69 0x3cc1d1809f0011 0x17409f8025092e 0x14dc0a780070512))) (q (q (w 0x4840078527048e 0xf6a013c0130002 0xf3435781cd0b1e 0x14b400385390196) (w 0xa424b80248053 0x14dc144866f05de 0x9c0098061029e 0x26c028810a804b)) (q (w 0xf441f086270aaa 0x17412387110ab2 0x4c293811b0242 0x1c0128401001e) (w 0x88c01140258002 0x115a011c1fb0102 0x1bbc0fd8539056e 0x3240a785370046))))) (q (q (q (q (w 0x484123815b05f6 0x1c012800f0a4e 0x4ba011c0010026 0x8c0fc8047028e) (w 0x149c012805d0242 0x3c00080130236 0x1e1298001800e 0x2007c4990001)) (q (w 0x7d400040138936 0x9613980008047 0x2013c0d30001 0x99c000402981de) (w 0xc60758000805b 0x5fa01bc2690001 0x61c000403d800e 0xee01d80008083))) (q (q (w 0x2021c0f10001 0x9d4000404784c2 0x13e34c80008093 0x2028c67d0001) (w 0x4d400040598da2 0x17e2bd800080b7 0x2025c04b0001 0x16cc00040618252)) (q (w 0xfe01f800080c7 0x2019c0330001 0x52c0004067828a 0x6243800080d7) (w 0x12a003c0070335 0x168a025c245019e 0x104c010808b07a6 0x12ea002c00501a2)))) (q (q (q (w 0x8617a867901fe 0x65c2c384cd0079 0x109c30e83af05f2 0x25c25d80350c22) (w 0xd62a685490a96 0x2c0d1830f000d 0x1042d6853901ce 0x3c00985270a6a)) (q (w 0xa241e085d28017 0x14e429b853509da 0x3c005814f0a4e 0x1c9c25d400b8026) (w 0x140718058807b 0xe01f8003020e 0x1601480310011 0x2c0a9801b0065))) (q (q (w 0x2ec056800c8037 0xbd4239828909fa 0x362a9854b0a8a 0xa601e80a90069) (w 0xd401480210199 0x1f400884ac8053 0x39c25d86a70776 0xbd433c82b70d26)) (q (w 0x14ec014800d006a 0xb7a006c00f0026 0xbec21c80530476 0x2400a801d025e) (w 0x12c1a18061058e 0xa3400340038006 0xa003c2b7079a 0xffc0344003801e)))))) (q (q (q (w 0x15041e680970512 0x2ea008c5490a96 0x151427e80ad00e2 0x150a00ac0e70aa6) (w 0xadc03e8007021a 0x440738473002a 0x1104007847b0006 0x2c00d8013001a)) (q (w 0xc2415b84da8007 0x14e429b85350512 0x4c0078003029e 0x95c28b40038082) (w 0x19a003c5390a6a 0xc0078217008a 0x3600981508017 0x4629c841d0a69))) (q (q (w 0x14ec04485110bf5 0x48402e853f012a 0x3408d800f0a72 0x78a005c0410016) (w 0x2c01b804104d6 0x37c29a4015801e 0x7607d81028037 0x85c3648131005d)) (w 0x540f28003001e 0x740068527029e 0x2e020800b0006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,227),(1,1884206),(2,10537361542),(3,128657491460122),(5,1117024661198290990),(7,235),(8,128657491107882),(9,219),(11,15503646766),(12,1761313),(13,14629969947),(16,62128514138139),(17,12148170899),(18,12685058205),(19,15771983918),(21,9597673518),(22,1400987),(23,47832447205414),(24,10537361555),(27,103366039781530),(28,132503030833198),(29,11611234350),(32,114),(33,11476754478),(34,9150666051479267237934),(35,1548467),(36,12684992669),(39,6936795525814429106327),(40,6936795525814429106322),(44,100617327837352),(45,136905372786857),(46,1277985),(47,12684951709),(49,1049439330035351702),(50,118203607154714),(51,94018043166766),(53,129753983197230),(59,8634058111278113284150),(60,70730204047590304023576602),(72,616566985868115293249096302707),(73,64987511238522682488291475),(96,1040455772025577518),(108,127004801294382),(109,96768433111086),(113,132503030800430),(118,93469629595694),(124,127005875298350),(126,103915459821614),(130,792727003308638254),(134,63229099991127),(139,74962256293718160435380270),(142,1040455773166034990),(143,7932924208294592069678),(145,1085494515199189038),(156,132503232192558),(158,1040455770146414638),(160,7453250304037310521390),(164,75264524655623515695046702),(166,132502292324398),(167,704545),(183,9150666051479267647654),(202,8855491117546331652156),(248,1245275),(254,819754100241612915),(267,15705333875),(275,119854888542268),(312,131956025802833),(323,132502560792622),(334,136903225057395),(362,1085496168560328873),(397,7969961796231957798986),(417,16174686254),(445,1040432681274703918),(448,136903762043084),(457,8117414164280441520276),(467,1080983767806246939),(514,1121528813870252205),(528,950359589014364275),(550,1121528813870096557),(642,7181393949),(649,14563377184),(653,14631010397),(712,132505983983792),(733,6107578442),(741,1085494518957400233),(748,47832447057946),(753,9187564043226314358984),(801,121510599155912),(825,3154378774),(826,14630453280),(833,1085496168627437740),(835,1040455773099180166),(922,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x24a006c0e305a9 0xadc0f885bb0602 0x4bc04c85390a6a 0x2c009803b001a) (w 0x85c001811d00ce 0x6c0034015804e 0x4c00a801b8a2e 0x141428a4015804e)) (q (w 0x14d200ec52b0a52 0xce29c8029821a 0x4c00a80358a66 0x3640a64015804e) (w 0x34097802300ce 0x5401d80030016 0x4c014400d804e 0x9ac11340158a72))) (q (q (w 0x3401b80130a7e 0xd8c2c883928053 0x4bc09c804f010a 0xc09181fd0842) (w 0x8c1438008807b 0x3408e8047007a 0x3c10b80290006 0x3c009801b0016)) (q (w 0x1040078013006a 0x3b2006c02d0017 0x1a014c0d90056 0x1e4299811d000a) (w 0x85c00580dd0006 0x36a003c00f0026 0x114002402b8686 0x1c10b805d0006)))) (q (q (q (w 0x412016c00b001e 0xb402e83430062 0x104006800b000e 0x5bc39a837a800f) (w 0x1c00080f9022e 0x47c343400b8006 0x30402c8063003e 0x10c10b85cb07d2)) (q (w 0x2c07c80270076 0x3e40158003000e 0x10400180070016 0x14ec0098010800f) (w 0x142005c02702e6 0xb74035400d80be 0xd8c1c080550212 0x1da008c049000e))) (q (q (w 0x1a1c098801f805e 0x21400880278a66 0xdc02781e50842 0x4f4006812f0092) (w 0x2c001800f042e 0x841d3400d8026 0x3f402b8115032a 0x4628d826b025e)) (q (w 0x13c210851306c5 0x3428d8011006e 0x2c0018217027a 0xda010c013001e) (w 0x4f4009800d0022 0x2c001800f042e 0x460f2801e801b 0x14cc3438131001a))))) (q (q (q (q (w 0xc00782170042 0x190c0a0400d8026 0x241c0804d0212 0x1c2458489080e) (w 0x83c10480270006 0xdc0f28023041a 0x40098003004a 0x6005800d001e)) (q (w 0x4c000800f0035 0xf1c03282708003 0x176429980dd0a36 0x1400780dd003a) (w 0xda000c0010026 0x53c098805f0022 0x4f4009868700ba 0x400c800f042e))) (q (q (w 0x26001800b0052 0x4004800500b9 0x104001800b0052 0x13c04381048003) (w 0xe414e85e30122 0x16c0978405089a 0x3c02082170292 0xd0c34140058006)) (q (w 0x10040078005025a 0x5c00180070002 0xda418d40018006 0x14d433a82b7074a) (w 0x14e433980a10026 0xc00a85328007 0x53a000c001001e 0x4c000800f0066)))) (w 0x82 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,Z2678,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z434 65)⟩,⟨Z718,Z2064,Z3823,Z718⟩,⟨(R Z1046 u17 17),Z2252,(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u125 Z2744 125),(R u65 Z130 65)⟩,⟨Z512,(R u98 Z1826 98),(R u62 Z3196 62),Z512⟩,⟨(R u48 (R u15 Z784 15) 48),Z2106,Z3957,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2330 48),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1424,Z2859,(R u65 Z233 65)⟩,⟨Z558,Z1887,Z3495,Z558⟩,⟨Z948,(R u98 Z2158 98),Z4114,Z948⟩,⟨Z1161,(R u48 Z2453 48),Z1161,Z1161⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u125 Z1480 125),Z2946,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z630 15),(R u39 Z1962 39),Z3635,(R u15 Z630 15)⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u72 Z1227 72),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1316 82),Z2690,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u39 Z1763 39),(R (R Z3119 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z722,Z2076,Z3918,Z722⟩,⟨Z1057,Z2259,Z1057,Z1057⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z1389 u95 95) u123 123),(R u62 Z2761 62),(R u72 Z185 72)⟩,⟨(R u15 Z519 15),(R u98 Z1836 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R Z2115 u97 97),Z4040,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R u62 Z2335 62),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1436,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u72 Z275 72)⟩,⟨Z595,(R u34 Z1906 34),Z3505,Z595⟩,⟨Z960,Z2166,Z4127,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u72 Z382 72),(R Z1494 u95 95),Z2965,(R u72 Z382 72)⟩,⟨(R u15 Z634 15),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3670,(R u15 Z634 15)⟩,⟨(R u82 Z1007 82),Z2223,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1242,(R (R Z2642 u119 119) u123 123),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),(R Z2696 u114 114),(R u1 Z101 1)⟩,⟨(R u65 Z452 65),Z1781,(R u127 (R u125 Z3161 125) 127),(R u65 Z452 65)⟩,⟨(R u15 Z735 15),(R Z2086 u33 33),Z3934,(R u15 Z735 15)⟩,⟨Z1069,Z2285,Z1069,Z1069⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R u62 Z2773 62),(R u1 Z207 1)⟩,⟨(R u15 Z530 15),Z1852,Z3319,(R u15 Z530 15)⟩,⟨Z917,(R u34 Z2122 34),Z4063,Z917⟩,⟨Z1129,(R u62 (R u48 Z2343 48) 62),Z1129,Z1129⟩⟩,⟨⟨(R u72 Z288 72),(R Z1446 u96 96),(R (R Z2909 u119 119) u128 128),(R u72 Z288 72)⟩,⟨Z612,(R u34 Z1922 34),Z3524,Z612⟩,⟨(R Z964 u81 81),(R (R (R Z2191 u47 47) u59 59) u171 171),Z4131,(R Z964 u81 81)⟩,⟨Z1189,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1189,Z1189⟩⟩,⟨⟨(R u72 Z401 72),(R u62 Z1510 62),(R u62 Z2977 62),(R u72 Z401 72)⟩,⟨Z653,(R u48 (R u39 Z2013 39) 48),Z3756,Z653⟩,⟨Z1021,(R u48 Z2230 48),Z1021,Z1021⟩,⟨Z1264,Z2647,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u65 Z126 65)⟩,⟨Z491,(R u34 Z1801 34),(R u127 (R u125 Z3165 125) 127),Z491⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2094,Z3950,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),(R (R (R Z2302 u47 47) u61 61) u173 173),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1414,Z2795,(R u65 Z226 65)⟩,⟨Z546,(R u39 Z1867 39),Z3488,Z546⟩,⟨Z935,(R u98 Z2151 98),(R (R Z4074 u32 32) u96 96),Z935⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2376 u112 112) u126 126),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u15 Z314 15)⟩,⟨Z616,(R u98 Z1943 98),Z3586,Z616⟩,⟨(R u18 Z974 18),Z2200,Z4159,(R u18 Z974 18)⟩,⟨(R u72 Z1214 72),Z2594,(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u72 Z405 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3016 u114 114) u126 126),(R u72 Z405 72)⟩,⟨(R Z668 u79 79),(R u48 Z2028 48),Z3799,(R Z668 u79 79)⟩,⟨Z1037,(R u48 Z2240 48),Z1037,Z1037⟩,⟨Z1274,Z2655,Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z2679,(R u65 Z24 65)⟩,⟨(R u65 Z437 65),Z1746,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z437 65)⟩,⟨Z719,Z2065,Z3854,Z719⟩,⟨Z1051,Z2253,Z1051,Z1051⟩⟩,⟨⟨(R u72 Z172 72),Z1370,(R Z2749 u119 119),(R u72 Z172 72)⟩,⟨(R u15 Z513 15),(R u98 Z1827 98),(R u62 Z3197 62),(R u15 Z513 15)⟩,⟨(R u72 Z814 72),Z2109,Z3958,(R u72 Z814 72)⟩,⟨(R u82 Z1109 82),(R u48 Z2331 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1428,(R (R (R Z2880 u55 55) u64 64) u184 184),(R u65 Z237 65)⟩,⟨(R Z560 u79 79),Z1888,Z3496,(R Z560 u79 79)⟩,⟨Z950,(R u98 Z2160 98),Z4118,Z950⟩,⟨(R Z1176 u95 95),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u72 Z329 72),(R u125 Z1491 125),Z2948,(R u72 Z329 72)⟩,⟨(R u15 Z631 15),(R u39 Z1965 39),Z3637,(R u15 Z631 15)⟩,⟨(R u82 Z998 82),(R (R Z2219 u111 111) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1230 u96 96),Z2623,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1319 82),Z2691,Z88⟩,⟨(R u65 Z447 65),(R u39 Z1764 39),(R (R Z3120 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z723,Z2077,Z3924,Z723⟩,⟨Z1063,Z2265,Z1063,Z1063⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z1390 u95 95) u123 123),(R u62 Z2762 62),(R u72 Z186 72)⟩,⟨(R u15 Z524 15),(R u98 Z1837 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R Z2116 u97 97),Z4045,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u62 Z2337 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z281,Z1440,(R (R Z2906 u119 119) u128 128),Z281⟩,⟨Z600,(R u34 Z1910 34),Z3506,Z600⟩,⟨Z961,Z2170,Z4128,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),Z2488,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u72 Z387 72),Z1500,(R u62 Z2966 62),(R u72 Z387 72)⟩,⟨Z650,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3697,Z650⟩,⟨(R u82 Z1008 82),(R u48 Z2224 48),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1247,(R Z2644 u123 123),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1328 82),(R Z2697 u114 114),(R u1 Z102 1)⟩,⟨Z455,Z1792,(R u127 (R u125 Z3162 125) 127),Z455⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R Z2088 u33 33),Z3937,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1074 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R Z2776 u50 50),(R u1 Z211 1)⟩,⟨(R u15 Z531 15),(R u39 Z1854 39),Z3325,(R u15 Z531 15)⟩,⟨Z922,(R u34 Z2128 34),(R (R Z4068 u32 32) u96 96),Z922⟩,⟨Z1130,(R u62 (R u48 Z2345 48) 62),Z1130,Z1130⟩⟩,⟨⟨(R u72 Z289 72),Z1447,(R (R Z2910 u119 119) u128 128),(R u72 Z289 72)⟩,⟨Z613,(R u98 Z1936 98),Z3546,Z613⟩,⟨(R Z966 u81 81),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4153,(R Z966 u81 81)⟩,⟨(R (R Z1203 u8 8) u32 32),Z2525,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩⟩,⟨⟨(R u72 Z402 72),Z1532,(R u62 Z2978 62),(R u72 Z402 72)⟩,⟨Z663,(R u48 (R u39 Z2016 39) 48),Z3765,Z663⟩,⟨Z1023,Z2233,Z1023,Z1023⟩,⟨Z1265,Z2652,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1341,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u65 Z127 65)⟩,⟨Z497,(R u34 Z1810 34),(R u127 (R u125 Z3166 125) 127),Z497⟩,⟨Z777,Z2100,Z3951,Z777⟩,⟨(R u18 Z1083 18),(R u125 Z2321 125),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1415 u32 32),(R (R Z2800 u114 114) u126 126),(R u65 Z227 65)⟩,⟨Z547,(R u39 Z1868 39),Z3489,Z547⟩,⟨Z937,(R u98 Z2152 98),(R (R Z4075 u32 32) u96 96),Z937⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 Z2446 48),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u39 (R u15 Z315 15) 39)⟩,⟨Z617,(R u98 Z1944 98),Z3613,Z617⟩,⟨(R u18 Z981 18),Z2205,Z4160,(R u18 Z981 18)⟩,⟨Z1215,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1215,Z1215⟩⟩,⟨⟨Z406,(R u98 Z1735 98),Z3071,Z406⟩,⟨(R Z670 u79 79),(R u72 Z2053 72),Z3800,(R Z670 u79 79)⟩,⟨Z1038,(R u48 Z2241 48),Z1038,Z1038⟩,⟨Z1277,Z2656,Z1277,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),Z2680,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u39 Z1751 39),Z3117,(R u65 Z440 65)⟩,⟨Z720,Z2067,Z3866,Z720⟩,⟨Z1052,Z2257,Z1052,Z1052⟩⟩,⟨⟨Z175,Z1381,Z2753,Z175⟩,⟨(R u15 Z517 15),(R u98 Z1828 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u15 Z517 15)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R Z2111 u97 97),(R (R Z4019 u32 32) u96 96),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1429,(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z238 65)⟩,⟨Z565,Z1898,Z3498,Z565⟩,⟨Z951,(R u98 Z2161 98),Z4119,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u72 Z332 72),(R u125 Z1492 125),(R u125 Z2956 125),(R u72 Z332 72)⟩,⟨(R u15 Z632 15),(R u39 Z1971 39),Z3639,(R u15 Z632 15)⟩,⟨(R u82 Z999 82),(R (R Z2221 u111 111) u123 123),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1235,Z2630,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),Z2692,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R u39 Z1765 39),(R Z3121 u123 123),(R u65 Z449 65)⟩,⟨(R u15 Z726 15),Z2080,(R (R Z3925 u32 32) u96 96),(R u15 Z726 15)⟩,⟨Z1064,Z2269,Z1064,Z1064⟩⟩,⟨⟨(R Z191 u66 66),(R Z1391 u123 123),(R u62 Z2767 62),(R Z191 u66 66)⟩,⟨(R u15 Z525 15),(R u98 Z1839 98),Z3317,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),Z2117,(R (R Z4050 u32 32) u96 96),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u62 Z2339 62),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z282,(R Z1441 u96 96),(R (R Z2907 u119 119) u128 128),Z282⟩,⟨Z605,(R u34 Z1916 34),Z3517,Z605⟩,⟨Z962,Z2179,Z4129,Z962⟩,⟨Z1182,Z2499,Z1182,Z1182⟩⟩,⟨⟨(R u72 Z392 72),(R u62 Z1507 62),(R u62 Z2971 62),(R u72 Z392 72)⟩,⟨Z651,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3704,Z651⟩,⟨(R u82 Z1009 82),(R u48 Z2228 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1248,(R (R Z2645 u119 119) u123 123),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),(R Z2699 u114 114),(R u65 Z118 65)⟩,⟨Z486,(R (R Z1794 u97 97) u103 103),(R u127 (R u125 Z3163 125) 127),Z486⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2091,Z3944,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1076,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1076,Z1076⟩⟩,⟨⟨(R u1 Z212 1),Z1398,Z2782,(R u1 Z212 1)⟩,⟨Z541,(R u39 Z1855 39),Z3327,Z541⟩,⟨Z924,(R u98 Z2145 98),(R (R Z4069 u32 32) u96 96),Z924⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2362,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z293,Z1453,(R Z2911 u128 128),Z293⟩,⟨Z614,(R u98 Z1937 98),Z3582,Z614⟩,⟨(R u18 Z971 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4155,(R u18 Z971 18)⟩,⟨(R u72 Z1211 72),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u72 Z1211 72),(R u72 Z1211 72)⟩⟩,⟨⟨(R u72 Z403 72),Z1534,Z2994,(R u72 Z403 72)⟩,⟨Z664,(R u48 (R u39 Z2019 39) 48),Z3769,Z664⟩,⟨Z1025,(R u48 Z2235 48),Z1025,Z1025⟩,⟨Z1267,Z2653,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z128 65)⟩,⟨Z498,(R u34 Z1811 34),(R u62 Z3194 62),Z498⟩,⟨(R u15 Z778 15),Z2102,Z3955,(R u15 Z778 15)⟩,⟨(R u18 Z1094 18),(R Z2324 u111 111),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1420 u32 32),(R (R Z2801 u114 114) u126 126),(R u65 Z231 65)⟩,⟨Z548,Z1872,Z3491,Z548⟩,⟨(R Z940 u17 17),(R u98 Z2154 98),(R (R Z4076 u32 32) u96 96),(R Z940 u17 17)⟩,⟨Z1156,(R u48 Z2448 48),Z1156,Z1156⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z317 15)⟩,⟨Z618,(R u98 Z1948 98),Z3632,Z618⟩,⟨(R u18 Z983 18),Z2211,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u72 Z1218 72),(R (R (R Z2616 u55 55) u59 59) u179 179),(R u72 Z1218 72),(R u72 Z1218 72)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u1 Z421 1)⟩,⟨Z707,(R u72 Z2056 72),Z3813,Z707⟩,⟨Z1043,(R u48 Z2242 48),Z1043,Z1043⟩,⟨(R Z1285 u81 81),(R Z2671 u50 50),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1306 18),Z2681,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),Z1754,(R (R Z3118 u123 123) u128 128),(R u65 Z443 65)⟩,⟨Z721,Z2070,Z3868,Z721⟩,⟨Z1053,Z2258,Z1053,Z1053⟩⟩,⟨⟨(R u72 Z184 72),(R Z1388 u95 95),(R u62 Z2755 62),(R u72 Z184 72)⟩,⟨(R u15 Z518 15),(R u98 Z1829 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2112 u97 97),(R (R Z4035 u32 32) u96 96),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u48 Z2333 48),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z244,Z1430,(R (R (R Z2883 u55 55) u64 64) u184 184),Z244⟩,⟨Z593,(R (R Z1904 u97 97) u103 103),Z3500,Z593⟩,⟨Z952,(R u98 Z2163 98),Z4121,Z952⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u125 Z1493 125),(R Z2962 u123 123),(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z633 15),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3641,(R u15 Z633 15)⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1236,(R (R Z2641 u119 119) u123 123),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),Z2693,(R u1 Z100 1)⟩,⟨(R u65 Z450 65),Z1780,(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u15 Z729 15),Z2083,Z3930,(R u15 Z729 15)⟩,⟨Z1065,(R Z2270 u112 112),Z1065,Z1065⟩⟩,⟨⟨Z194,(R (R Z1392 u95 95) u123 123),(R u62 Z2768 62),Z194⟩,⟨(R u15 Z529 15),Z1850,Z3318,(R u15 Z529 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),Z4060,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,(R u62 (R u48 Z2341 48) 62),Z1126,Z1126⟩⟩,⟨⟨(R u72 Z287 72),(R Z1442 u96 96),(R Z2908 u119 119),(R u72 Z287 72)⟩,⟨Z606,(R u34 Z1917 34),Z3521,Z606⟩,⟨Z963,Z2185,Z4130,Z963⟩,⟨Z1186,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1186,Z1186⟩⟩,⟨⟨(R u72 Z400 72),(R u62 Z1509 62),(R u62 Z2972 62),(R u72 Z400 72)⟩,⟨Z652,Z2011,Z3726,Z652⟩,⟨(R u82 Z1011 82),(R u48 Z2229 48),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1262,(R (R Z2646 u119 119) u123 123),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1331 82),Z2700,(R u65 Z125 65)⟩,⟨Z489,(R (R Z1795 u97 97) u103 103),(R u127 (R u125 Z3164 125) 127),Z489⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2093,(R (R Z3946 u32 32) u96 96),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1403,Z2783,(R u65 Z225 65)⟩,⟨Z542,(R u39 Z1866 39),Z3328,Z542⟩,⟨Z934,(R u98 Z2148 98),(R (R Z4073 u32 32) u96 96),Z934⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2364,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z300,Z1455,Z2912,Z300⟩,⟨Z615,(R u98 Z1942 98),Z3585,Z615⟩,⟨(R u18 Z972 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4156,(R u18 Z972 18)⟩,⟨Z1212,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1212,Z1212⟩⟩,⟨⟨(R u72 Z404 72),(R (R Z1548 u96 96) u126 126),Z2995,(R u72 Z404 72)⟩,⟨(R Z667 u79 79),(R u48 Z2025 48),Z3773,(R Z667 u79 79)⟩,⟨Z1032,(R u48 Z2236 48),Z1032,Z1032⟩,⟨Z1273,Z2654,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z129 65)⟩,⟨(R Z510 u66 66),(R u34 Z1813 34),(R u62 Z3195 62),(R Z510 u66 66)⟩,⟨(R u48 (R u15 Z781 15) 48),Z2103,Z3956,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1103 82),Z2329,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1423,(R (R Z2804 u114 114) u126 126),(R u65 Z232 65)⟩,⟨Z554,(R Z1877 u33 33),Z3493,Z554⟩,⟨(R Z941 u17 17),(R u98 Z2157 98),(R (R Z4077 u32 32) u96 96),(R Z941 u17 17)⟩,⟨Z1158,(R u48 Z2450 48),Z1158,Z1158⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z622 15),Z1955,Z3633,(R u15 Z622 15)⟩,⟨(R u18 Z985 18),(R (R Z2217 u111 111) u123 123),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u72 Z1224 72),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u72 Z1224 72),(R u72 Z1224 72)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1739 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u1 Z424 1)⟩,⟨Z716,(R (R Z2058 u103 103) u112 112),Z3816,Z716⟩,⟨(R Z1044 u17 17),Z2247,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1286 u81 81),(R Z2673 u50 50),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
