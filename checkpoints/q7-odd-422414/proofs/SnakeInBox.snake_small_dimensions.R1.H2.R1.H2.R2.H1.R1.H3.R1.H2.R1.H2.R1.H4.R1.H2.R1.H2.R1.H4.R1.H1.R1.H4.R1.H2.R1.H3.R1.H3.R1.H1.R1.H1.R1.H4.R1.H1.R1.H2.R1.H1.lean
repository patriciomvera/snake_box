import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469687324) (lf 155655) (lf 155655)) (lf 7046766631) (lf 16174932113) (lf 139104933028053)) (node (node (lf 96217938911371) (lf 15704899690) (lf 96217938911371) (lf 96217938911371)) (lf 1080961229026328744) (lf 66526963769429) (lf 3457297)) (node (node (lf 720660063086346376) (lf 128657491050586) (lf 720660063086346376) (lf 720660063086346376)) (lf 1414162721943142426) (lf 893029) (lf 3408207)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 11208302727) (lf 113260301500446) (lf 11208302727) (lf 11208302727)) (lf 10994736873683535806474) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 1812127763) (lf 133053121708086) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 120410617757850) (lf 3260709)) (node (node (lf 32437673615371) (lf 16107044965) (lf 32437673615371) (lf 32437673615371)) (lf 68723570860061) (lf 128108608413863) (lf 3359067)) (node (lf 6509830161) (lf 1663051) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 6241820755) (lf 139104597409980)) (node (node (lf 117108525703317) (lf 704579) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 68725987057693) (lf 3408183)) (node (node (lf 120407194820755) (lf 133057014022256) (lf 120407194820755) (lf 120407194820755)) (lf 1499311) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 811043) (lf 129206509461643) (lf 64329148555347) (lf 9664380944))) (node (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 11745452175) (lf 52232641470487) (lf 3195139)) (node (node (lf 100615582834835) (lf 136353267253326) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 12987084341976450695256) (lf 3506497)) (node (lf 846764701413228684) (lf 11953940565911115726914) (lf 59930564976683) (lf 3244397)) (node (lf 1026919682631073954) (lf 1504253957890457670) (lf 2007157) (lf 113259898847256)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 16175079625) (lf 9298276040563618513076)) (node (node (lf 113811198697607) (lf 16912859260) (lf 113811198697607) (lf 113811198697607)) (lf 63225610018867) (lf 66526426767385) (lf 3244315)) (node (node (lf 828750302635262088) (lf 138553095848026) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824107) (lf 1941733) (lf 3539279)) (node (lf 2214846493) (lf 127007486173319) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 13355835527) (lf 10604027934) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 8929061901273685835922) (lf 120410617757850) (lf 3211559)) (node (node (lf 50031738707979) (lf 16643981413) (lf 50031738707979) (lf 50031738707979)) (lf 8389107741) (lf 1044962122311188646) (lf 3178845)) (node (lf 88521357598865) (lf 50033081278475) (lf 9298226494919463764140) (lf 3441023))) (node (node (node (lf 9597722763) (lf 704547) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 7852499029) (lf 8658067577)) (node (node (lf 30238650343447) (lf 16241279043) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 6510338139) (lf 3522871)) (node (node (lf 120409073868939) (lf 138554706460786) (lf 120409073868939) (lf 120409073868939)) (lf 4094042145) (lf 132506789404841) (lf 3359079)) (node (lf 1859747) (lf 1053962173263995018) (lf 1666395641519816786) (lf 126453501706256))) (node (node (node (lf 43432789794827) (lf 16912449571) (lf 43432789794827) (lf 43432789794827)) (lf 7583703085) (lf 12617996333166656897046) (lf 3293443)) (node (node (lf 819742003801809042) (lf 827478) (lf 819742003801809042) (lf 819742003801809042)) (lf 136901614297241) (lf 1843360) (lf 3195205)) (node (lf 18144022454295) (lf 1745101) (lf 1630361895557480490) (lf 3375473)) (node (lf 10846928731713944436742) (lf 12322848423038629232654) (lf 68727329415221) (lf 128653061865496)))) (node (node (node (node (lf 89070240874630) (lf 136349911810076) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 1080987069697327304) (lf 2039929)) (node (node (lf 26939175854089) (lf 12214517814) (lf 26939175854089) (lf 26939175854089)) (lf 63225878437907) (lf 51133398278171) (lf 3408159)) (node (node (lf 32437673631771) (lf 128657893703776) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 57731273482279) (lf 3342675)) (node (lf 2214846481) (lf 5973286983) (lf 110016824868412175078228012) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633913991695816810658) (lf 120410819158163) (lf 14020102025498824900700)) (node (node (lf 14161191059) (lf 12483076154) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 53332555816989) (lf 3309867)) (node (node (lf 87421711769747) (lf 128658296356966) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 66528037642343) (lf 3318163)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 13577380161132188991536) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 15033172003) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 134154714497172) (lf 8658034801)) (node (node (lf 47830836371475) (lf 119860592590926) (lf 47830836371475) (lf 47830836371475)) (lf 170427993702422) (lf 6376087639) (lf 3506491)) (node (lf 33537319477275) (lf 1441222253529661472) (lf 136905372803241) (lf 3211625)) (node (lf 1417379) (lf 7315628109) (lf 134706483716307) (lf 136349106503696))) (node (node (node (lf 96216999387275) (lf 1425475) (lf 96216999387275) (lf 96216999387275)) (lf 11216124826914660876304) (lf 66526426882133) (lf 3449251)) (node (node (lf 10330320810210796666888) (lf 16107044950) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116994424628740264) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 17044242358287) (lf 47834058006599) (lf 129207851638955) (lf 3482023)) (node (lf 127004935774343) (lf 15101190349) (lf 112434676543674628493180980) (lf 138548666662936)))) (node (node (node (node (lf 2617368583) (lf 11678236702) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 1728595) (lf 1693423836756607064)) (node (node (lf 11879587985) (lf 15369420854) (lf 11879587985) (lf 11879587985)) (lf 133603213615283) (lf 12765570287955624935450) (lf 3522847)) (node (node (lf 32437539397643) (lf 138553498501216) (lf 32437539397643) (lf 32437539397643)) (lf 4094124061) (lf 1612345848116068390) (lf 3490135)) (node (lf 2214830097) (lf 15638012103) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 1425443) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 133055135768722) (lf 16980541676)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 68725987057749) (lf 3277107)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913260) (lf 66527500754985) (lf 3473761)) (node (lf 1008894837821505680) (lf 129207314784459) (lf 16175177905) (lf 11678122000))) (node (node (node (lf 9887797121271134789642) (lf 15704342563) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879702699) (lf 52232775721031) (lf 1056881)) (node (node (lf 47832447049751) (lf 126457662455886) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 6376054815) (lf 3375425)) (node (lf 86322065875085) (lf 680003) (lf 9150666052578913616040) (lf 3391851)) (node (lf 1876137) (lf 1941709) (lf 134156727894226) (lf 11678187544))) (node (node (node (lf 113809185431687) (lf 15033811040) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 53332287348761) (lf 3383707)) (node (node (lf 101715094462613) (lf 123159932829786) (lf 101715094462613) (lf 101715094462613)) (lf 1414163272303001642) (lf 1089997568963535010) (lf 3162443)) (node (lf 10551960966121102983182) (lf 56630687948871) (lf 129758144315562) (lf 3391859)) (node (lf 6715398561535624495238) (lf 16174932169) (lf 136905641320629) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670217) (lf 16175079629) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 16107552880) (lf 113810124955787) (lf 113810124955787)) (lf 1080961228892078224) (lf 66526426865689) (lf 3162391)) (node (node (lf 828750302635278484) (lf 131956025983066) (lf 828750302635278484) (lf 828750302635278484)) (lf 12685107379) (lf 958565) (lf 3440975)) (node (lf 720663361889681550) (lf 98531217821732469624815622) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 13355786375) (lf 10603905054) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 50033618214931) (lf 16712106168)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 14698561690) (lf 3309861)) (node (node (lf 50029859659787) (lf 16108003440) (lf 50029859659787) (lf 50029859659787)) (lf 4094074909) (lf 127008828350631) (lf 3391835)) (node (lf 88521357631641) (lf 50033081294923) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 7852433491) (lf 139104597409980)) (node (node (lf 1237015) (lf 14630469699) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 105180088500219139439820828) (lf 3424567)) (node (node (lf 120407194820747) (lf 136355548954736) (lf 120407194820747) (lf 120407194820747)) (lf 1499295) (lf 108807751488355205353373736) (lf 3228003)) (node (lf 1368227) (lf 129207314768011) (lf 64329148555315) (lf 119856431841296))) (node (node (node (lf 17043571204107) (lf 16241680498) (lf 17043571204107) (lf 17043571204107)) (lf 792729753094504590) (lf 47834326425623) (lf 3227907)) (node (node (lf 87421443301511) (lf 138552290541646) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297269) (lf 106390194929471084095537184) (lf 3522881)) (node (lf 846763051944411276) (lf 1679561) (lf 1630362445917470794) (lf 3309933)) (node (lf 1368103) (lf 12322848423038629232654) (lf 68727597867123) (lf 10201251864)))) (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15101141137) (lf 9150688575524852891828)) (node (node (lf 113811198828687) (lf 102266795671606) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 103972048137830297449857048) (lf 3277083)) (node (node (lf 1269787) (lf 15033213024) (lf 1269787) (lf 1269787)) (lf 12550824091) (lf 2007269) (lf 3162451)) (node (lf 53328528793629) (lf 113263121064070) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 11208417415) (lf 15369224222) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 102158438002440724053245970) (lf 2072701)) (node (node (lf 5570453523) (lf 12482953274) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 53332555817045) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 16644874360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3244381)) (node (lf 123705863954585) (lf 58829174300683) (lf 9298240007367613317292) (lf 3473791))) (node (node (node (lf 11476770955) (lf 1335382) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 16443416787) (lf 8658067569)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 6510338135) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 138555109113976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 175925887369248) (lf 136904835915977) (lf 3408231)) (node (lf 368681) (lf 1679437) (lf 1666395641519816754) (lf 128652524994576))) (node (node (node (lf 43432789794823) (lf 16912769148) (lf 43432789794823) (lf 43432789794823)) (lf 3288670225) (lf 12617996333166656798742) (lf 3326211)) (node (node (lf 819742003801809030) (lf 1876054) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614280857) (lf 1859683) (lf 3227973)) (node (lf 18144022454287) (lf 1876181) (lf 130307900334283) (lf 3408241)) (node (lf 10847144904496058220550) (lf 13893198023) (lf 68727597867093) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 1008919579920498832) (lf 66528306077785)) (node (node (lf 10035244966473436872716) (lf 119858981978166) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 92487031301390908245950482) (lf 51133398212635) (lf 3440927)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 57731273252903) (lf 3359063)) (node (lf 53328528793617) (lf 7047028807) (lf 110016824881924623227781164) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 133051511095326) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 133604958691475) (lf 14020102025498824900668)) (node (node (lf 10403111059) (lf 15369453626) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 68725718605909) (lf 3326251)) (node (node (lf 87421711769739) (lf 131956831289446) (lf 87421711769739) (lf 87421711769739)) (lf 139100905971869) (lf 62129454243913) (lf 3375457)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 1657395039200706608) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 52232775721043) (lf 8658034785)) (node (node (lf 47832446984211) (lf 123159127523406) (lf 47832446984211) (lf 47832446984211)) (lf 170427993604118) (lf 6376087631) (lf 3522875)) (node (lf 51131384569883) (lf 175930450772000) (lf 136904835670185) (lf 3309929)) (node (lf 1482915) (lf 1679563) (lf 134706483716275) (lf 138548129792016))) (node (node (node (lf 113809185431691) (lf 13825851470) (lf 113809185431691) (lf 113809185431691)) (lf 97318524526737) (lf 48934106603545) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 16241279062) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3162439)) (node (lf 52228882915351) (lf 56630151028807) (lf 129758144512202) (lf 3506545)) (node (lf 127005875364007) (lf 16174932173) (lf 112434676557187076642734132) (lf 86871887822876)))) (node (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (lf 58827831877675) (lf 50033618231379) (lf 1693423836756508760)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602810945683) (lf 12765570287405265141786) (lf 3178789)) (node (node (lf 50031738724379) (lf 15436914790) (lf 50031738724379) (lf 50031738724379)) (lf 8389107771) (lf 1612345298024710182) (lf 3539287)) (node (lf 6509830173) (lf 13490512009) (lf 139104127639757) (lf 3416479))) (node (node (node (lf 1138699) (lf 1425571) (lf 1138699) (lf 1138699)) (lf 3020251149) (lf 133055538421906) (lf 139104597409980)) (node (node (lf 14161436819) (lf 133053390143546) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 53332555767837) (lf 3309875)) (node (node (lf 102814874558603) (lf 133056611369066) (lf 102814874558603) (lf 102814874558603)) (lf 1532087) (lf 66528037642313) (lf 3490145)) (node (lf 319523) (lf 120410282221707) (lf 16175145137) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 11879702695) (lf 52232775720983) (lf 1056865)) (node (node (lf 47832446984199) (lf 128656685744206) (lf 47832446984199) (lf 47832446984199)) (lf 12416639143) (lf 6375989279) (lf 3408193)) (node (lf 6936696433977169445004) (lf 811075) (lf 1925227) (lf 3457387)) (node (lf 1482925) (lf 15906480269) (lf 134156727894194) (lf 100065759117336))) (node (node (node (lf 96217938927759) (lf 1425509) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 66526426882121) (lf 3178765)) (node (node (lf 101715631349911) (lf 14630559834) (lf 101715631349911) (lf 101715631349911)) (lf 1414163272303001626) (lf 1089999767986790562) (lf 3244363)) (node (lf 10551960966121102950414) (lf 47834057990151) (lf 1062978719843958954) (lf 3424627)) (node (lf 8486322021408760414342) (lf 13893181585) (lf 139104664576213) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 15101173905) (lf 136905641074869)) (node (node (lf 113811198697611) (lf 16241770610) (lf 113811198697611) (lf 113811198697611)) (lf 1466419) (lf 66526963769417) (lf 3490073)) (node (node (lf 828746454143238280) (lf 133055537627226) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685107355) (lf 1876195) (lf 3457359)) (node (lf 1318945) (lf 127007486189767) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 10134610055) (lf 119857371365406) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 63227757748243) (lf 136905574121656)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 14698496154) (lf 3326245)) (node (node (lf 50031738740763) (lf 16241279077) (lf 50031738740763) (lf 50031738740763)) (lf 8389107765) (lf 127558852821190) (lf 3440987)) (node (lf 88521357631633) (lf 58829979623499) (lf 139104127393965) (lf 3383707))) (node (node (node (lf 5033385995) (lf 13825064995) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 6241853525) (lf 1056863)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (lf 16443220149) (lf 105181121517887267174711324) (lf 3473719)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 1433759) (lf 136905372803303) (lf 3309923)) (node (lf 1400995) (lf 981897982156300426) (lf 64329148424243) (lf 123154966773776))) (node (node (node (lf 17043571204103) (lf 16643981347) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 12617996333166656897094) (lf 3260675)) (node (node (lf 100615985504407) (lf 14630469718) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 12987084341976450695200) (lf 3547567)) (node (lf 846764701413179532) (lf 1745097) (lf 1630362445917470762) (lf 3342701)) (node (lf 56628540153895) (lf 1504253957890457614) (lf 66528306159669) (lf 119856968712216)))) (node (node (node (node (lf 1335435) (lf 131951865233436) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 16174882961) (lf 9298262528114529304756)) (node (node (lf 7600770206283894702214) (lf 12214362166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878470707) (lf 1794139) (lf 3293467)) (node (node (lf 17044376608787) (lf 15369764960) (lf 17044376608787) (lf 17044376608787)) (lf 12550758555) (lf 1892455) (lf 3277139)) (node (lf 18144022437905) (lf 126457260597382) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 102158438020455122562727954) (lf 68727329366109)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 53332555817037) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 16912449637) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139100906021045) (lf 127008761233574) (lf 3277149)) (node (lf 123705863954577) (lf 58829979607051) (lf 1974385) (lf 3506559))) (node (node (node (lf 13624254603) (lf 14630469667) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 14295916693) (lf 8658067553)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 6510338127) (lf 3391803)) (node (lf 8043618172539877081226) (lf 175930450870320) (lf 136904835915945) (lf 3424615)) (node (lf 434217) (lf 6241755211) (lf 1666395641519685682) (lf 131951059927056))) (node (node (node (lf 9961593089371192508422) (lf 12215238710) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7583703081) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 819742003734659206) (lf 15435874390) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614182553) (lf 63229100089443) (lf 3260741)) (node (lf 18144022421519) (lf 125358554317000) (lf 130307900334251) (lf 3441009)) (node (lf 127005338443943) (lf 13893165199) (lf 68727597867061) (lf 133051108442136)))) (node (node (node (node (lf 1006706695) (lf 10603487262) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 1080977173958426768) (lf 13872528070710125199448)) (node (node (lf 9731956877) (lf 123157516910646) (lf 9731956877) (lf 9731956877)) (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3473695)) (node (node (lf 32437539397651) (lf 133055940280416) (lf 32437539397651) (lf 32437539397651)) (lf 4094124085) (lf 1612345848116297798) (lf 3424599)) (node (lf 6509830175) (lf 7047159881) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 136350046027806) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 133605361344659) (lf 14020102025498824769596)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 7852171285) (lf 68725718605901) (lf 3211569)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 62129454243881) (lf 3408225)) (node (lf 123705863905425) (lf 120410416455883) (lf 1657395039200673840) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 15435874339) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 48934106587207) (lf 1056889)) (node (node (lf 30238650327047) (lf 13825253454) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 6376087583) (lf 3277117)) (node (lf 88521223397525) (lf 581699) (lf 8855486620552901755048) (lf 3342697)) (node (lf 1417385) (lf 15906480331) (lf 134706483585203) (lf 85772107743256))) (node (node (node (lf 87420906365063) (lf 1425494) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849709) (lf 53332287348809) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 16643981398) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 33539064487963) (lf 133606435250403) (lf 3211591)) (node (lf 10551681742394114621454) (lf 43435608825863) (lf 129758144512170) (lf 3539313)) (node (lf 127005338427527) (lf 13893214353) (lf 139104933028083) (lf 10469269532)))) (node (node (node (node (lf 2617434119) (lf 102265185058846) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 63227757764691) (lf 136905641238713)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 120410684874907) (lf 3195173)) (node (node (lf 32437673615379) (lf 15704342629) (lf 32437673615379) (lf 32437673615379)) (lf 68723570860085) (lf 128108608643271) (lf 3211609)) (node (lf 2214797329) (lf 1908937) (lf 139104127639725) (lf 3441021))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 1744981) (lf 16980541628)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 68725987057741) (lf 3326259)) (node (node (lf 120407060603019) (lf 136355146301546) (lf 120407060603019) (lf 120407060603019)) (lf 1532079) (lf 66528037642281) (lf 3514795)) (node (lf 352291) (lf 129207314800843) (lf 132506990739632) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 16107044899) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 48934106488855) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 131955220676686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388647) (lf 1843297) (lf 3440961)) (node (lf 720662262378037388) (lf 630857) (lf 59930565173323) (lf 3539307)) (node (lf 1876141) (lf 1695823) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 113810124972175) (lf 1876142) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 48934106505241) (lf 3211535)) (node (node (lf 101715631349909) (lf 15369715802) (lf 101715631349909) (lf 101715631349909)) (lf 1414163272302936090) (lf 827491) (lf 3342667)) (node (lf 10551960965571011592206) (lf 56630151012359) (lf 129207784521898) (lf 3506547)) (node (lf 1384489) (lf 16175079631) (lf 139104664576181) (lf 10469531676))))) (node (node (node (node (node (lf 1204359) (lf 10469810204) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 16174915729) (lf 139104664330421)) (node (node (lf 113810124955783) (lf 16644423800) (lf 113810124955783) (lf 113810124955783)) (lf 32439284441139) (lf 66526963769369) (lf 3522841)) (node (node (lf 828750302635278472) (lf 136354072559706) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916399648939) (lf 1908965) (lf 3490127)) (node (lf 18144022470681) (lf 127007083520135) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 129204227498123) (lf 63228026183699) (lf 16712007864)) (node (node (lf 3422773267) (lf 12482797626) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 120410617757850) (lf 3162407)) (node (node (lf 50031738707987) (lf 16242221170) (lf 50031738707987) (lf 50031738707987)) (lf 8389107757) (lf 127558852821158) (lf 3490139)) (node (lf 123705863954589) (lf 58829979639883) (lf 8855504637150434525356) (lf 3408255))) (node (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 7852466261) (lf 25636634718)) (node (node (lf 17044108140551) (lf 16107044931) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 105181121531399715324264476) (lf 3506487)) (node (node (lf 120409073868947) (lf 136355683172466) (lf 120409073868947) (lf 120409073868947)) (lf 102266796621982) (lf 132506789404873) (lf 3342691)) (node (lf 1466531) (lf 1053955576194228362) (lf 63228563054643) (lf 9664503824))) (node (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (lf 3288702993) (lf 103366625961301253300994070) (lf 3285391)) (node (node (lf 100615582834823) (lf 15033172054) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297257) (lf 12987084341976450662432) (lf 3178821)) (node (lf 1302559) (lf 1876169) (lf 1630362445917274154) (lf 3285391)) (node (lf 56628540137479) (lf 1504253957890424846) (lf 68727329415253) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 133051376877596) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 16175079569) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 51133398278219) (lf 3359007)) (node (node (lf 17044376608779) (lf 126458870415456) (lf 17044376608779) (lf 17044376608779)) (lf 102816351084699) (lf 57731273482311) (lf 3293523)) (node (lf 2214846489) (lf 1646665) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 13356032135) (lf 128653464518686) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 68725987057755) (lf 3244331)) (node (node (lf 85232590957988797898440714) (lf 16913309820) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139100906021037) (lf 1908841) (lf 3342685)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 1657395039200706664) (lf 3539327))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 16443416725) (lf 1056893)) (node (node (lf 30238650327059) (lf 13825130574) (lf 30238650327059) (lf 30238650327059)) (lf 170427993702438) (lf 6510338079) (lf 3440955)) (node (lf 1286173) (lf 175930450870304) (lf 136905372803273) (lf 3457383)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 1666395090623021106) (lf 133050571571216))) (node (node (node (lf 87420906365067) (lf 12483674170) (lf 87420906365067) (lf 87420906365067)) (lf 7583703057) (lf 53332287348821) (lf 3416479)) (node (node (lf 1253401) (lf 15704342614) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 52229017165847) (lf 1630279) (lf 130307900137643) (lf 3457393)) (node (lf 127005875314855) (lf 113813011087502) (lf 112434528969722038816768052) (lf 136349643374616)))) (node (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 1080987069563076752) (lf 1693423836756607080)) (node (node (lf 9731940489) (lf 12214640694) (lf 9731940489) (lf 9731940489)) (lf 133602945179827) (lf 12765570287955625000986) (lf 3490079)) (node (node (lf 50029725442067) (lf 136354475212896) (lf 50029725442067) (lf 50029725442067)) (lf 4094124077) (lf 1612345848116297766) (lf 3473751)) (node (lf 2214830105) (lf 1646791) (lf 132507057873101) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 138549069316126) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 119860996235410) (lf 14020102025498287898684)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 68725718605853) (lf 3162419)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 851282596235411612) (lf 66527500755017) (lf 3440993)) (node (lf 725166411895472272) (lf 129206509478091) (lf 16175177961) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 48934106587159) (lf 8657969249)) (node (node (lf 47830836371463) (lf 15369617486) (lf 47830836371463) (lf 47830836371463)) (lf 12416639155) (lf 6376054863) (lf 3350935)) (node (lf 103914654638235) (lf 614467) (lf 9150634525732254580904) (lf 3359083)) (node (lf 1482921) (lf 13758980237) (lf 133605898215603) (lf 86871619387416))) (node (node (node (lf 96216999387271) (lf 14631157850) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 66526963769431) (lf 3547567)) (node (node (lf 84122774184073) (lf 16912449622) (lf 84122774184073) (lf 84122774184073)) (lf 32439015923739) (lf 1053968771944571042) (lf 3342663)) (node (lf 10551960966121102983190) (lf 56630687899719) (lf 1062978719843958954) (lf 3359091)) (node (lf 127005875298439) (lf 15101190345) (lf 136905641320661) (lf 11678220316)))) (node (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 10994520700901422022666) (lf 63228026200147) (lf 16712106216)) (node (node (lf 1812111379) (lf 131953610063926) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 14698561738) (lf 3227941)) (node (node (lf 50029859659795) (lf 15705350250) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860077) (lf 128108608643239) (lf 3342681)) (node (lf 6509830169) (lf 15638012041) (lf 130307900154029) (lf 3506557))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 5973385299) (lf 16980476092)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 53332555702301) (lf 3359031)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 1532063) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 417827) (lf 120410416439435) (lf 1990771) (lf 113259361976336))) (node (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745452199) (lf 52232641470535) (lf 3187075)) (node (node (lf 87421443301523) (lf 133054732320846) (lf 87421443301523) (lf 87421443301523)) (lf 828762948696850582) (lf 53332555800609) (lf 3473729)) (node (lf 846764701413228692) (lf 696393) (lf 59930565173291) (lf 3178861)) (node (lf 1876149) (lf 43435743043599) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 113811198713999) (lf 15436464230) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 66526426882073) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 126458467762266) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584825526706189451290) (lf 860261) (lf 3359055)) (node (lf 10805829787) (lf 56630687883271) (lf 1941613) (lf 3539315)) (node (lf 3288670247) (lf 15101190289) (lf 134706483601589) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf824a6c26f0f71 0xd6c28a494f899a 0x70428b495186aa 0xe5c1f749538376) (w 0x255e4a685b492ab 0x1a3a4acc7a50e91 0x256e36c868f8f4a 0x25764878531122d)) (q (w 0x5da4afc7a50db1 0x13240ca8961824a 0x258e4838835117a 0x1b82371c6770dc5) (w 0x259634b83530cea 0x1b744b3c78f0f19 0x1db24b5c61712d3 0xd4a4b6c78d0f1e))) (q (q (w 0x494457496f84de 0x25ce27a852492e3 0x25d63c6878f0e6d 0x25e630c897789ce) (w 0x25ee0ca84cf09cd 0x1cca4bec5310c29 0x1eb4323497f8d1e 0x1a5c4c1c6751303)) (q (w 0x191a4c3c17b130b 0x1e244c4c6790f46 0x26363d287889317 0x1ccc4c7c7a50f45) (w 0x264e27389918c8e 0x14544cac9590f11 0x1b2a4cbc53112fa 0x1cc435149998f4a)))) (q (q (q (w 0x266e1b081cf0dde 0x1d3a4cec98b0c31 0x268628d899f8ce6 0x1e224d1c29f0021) (w 0x262c4be498f931e 0x26364c686be934b 0x15624d3c3bd093d 0x1e943b449a98416)) (q (w 0x26b62da87a31357 0xfd44d7c3fb06d9 0x1a6633b86989363 0x164437587870ec1) (w 0x19dc3d7459186c2 0xdbc1f749b38c8e 0x65406c8960936b 0xc6440649b78996))) (q (q (w 0xd3c18c88029373 0x2064114881c9377 0x26fe0928178937b 0x1f124abc53112ad) (w 0x264a4e0c1950322 0x22ac45788bd08ee 0x271636c83529387 0x271e0e382a10021)) (q (w 0xd3235bc7930d6d 0xb0c30749c98636 0x17b418e86329397 0x26ac3a449cd8c92) (w 0xadc15147498b5e 0x91c125863a939f 0x274e4cc86d893a3 0x65418d834f05f2))))) (q (q (q (q (w 0x1e1c37549d58c9a 0x130e26183610e56 0x1cd24ebc5950ae5 0x209a39ac7990f36) (w 0x212c00849d98362 0x277633c879693b7 0x1b844efc73d0e75 0x278e3b8870493c3)) (q (w 0x209a4f2c64f106d 0x196c3f349e78cb6 0x27ae39e870693d3 0x1392338c6710d85) (w 0x1e6c36d46c392fe 0x134441249ed8f32 0x4e409e801093df 0x27ce3d2872093e3))) (q (q (w 0x19d436849f58e66 0x27e63cd86cc93ef 0x27dc39349fb8d22 0x27f632d88ae93ef) (w 0x27fe32d864f1231 0x22b2500c65b11f1 0x424f8c84313e2 0x4dc09d884f909e)) (q (w 0x1e5a09bc9f1027e 0x214c008413b93e6 0x210e421801090a7 0x1b224f8c7a90c8d) (w 0xed425249b39366 0x280e1f8836c93e7 0x281641b84d911ed 0x281e41084d9119d)))) (q (q (q (w 0x281c26d84d71045 0x1afe3d286be940f 0x1b62504c9690c31 0x28361698a0b8d7e) (w 0xd8438e87950dd1 0x283e14282fa8e3b 0x2846284850b0c71 0x1a4c509c78f0e29)) (q (w 0x1c4a50bc46b142b 0x286e3c48a198f4a 0x4250ec6710d25 0x11dc451483f907e) (w 0x1cca50fc8951122 0x1e6c3cc4a219432 0x19d633a86969447 0x1ae234bc95f0e25))) (q (q (w 0x199e35082950cce 0x1ae6475884b03c1 0x782425c6e706c1 0x1a92435c92f10d6) (w 0x188a336c1cf0cda 0x132c41346a58bea 0x132c4554a2589b2 0x2044394a27915e)) (q (w 0x2dc00840818106 0xbec4fc86c09453 0x17d42ed4a2b85aa 0x28be27a8574945b) (w 0x1bfa518c4cb09c9 0x28d63998a338f4a 0x20d251bc79b0e45 0x100c1b64a398caa)))))) (q (q (q (q (q (w 0x188c31386010a9e 0x28f632a88f49477 0x1a5251fc5f50c3d 0x290e1f38a4193c6) (w 0x29163288657122d 0x291e32d8655122d 0x29260f685490a55 0x20644398a4302f5)) (q (w 0x206426c88749497 0x20ac26c88ea949b 0x29463c78702949f 0x294e43984db1031) (w 0x23924f7c9ef1045 0x27be4f784d909aa 0x204a52ac3bf093d 0x1e8a52bc31b0632))) (q (q (w 0x257e323835112be 0x29663fb83291111 0x23d252dc5310a31 0x5ea52ec83509b2) (w 0x20ec008496592ca 0x211e423801094bf 0x289447384cf1045 0x2986276882e944b)) (q (w 0x13b44884a639066 0x201408988f894cb 0x88c2cf857694cf 0xe742ab4a69876e) (w 0x1cf43d645578b7a 0x244c32989428f5b 0x142c3104a45948a 0x19cc3b74a6b8a0e)))) (q (q (q (w 0x191c4d6883094db 0x11dc44349ad930e 0x94c2bc4a6f90ea 0xf642d54a71848e) (w 0xda420b4a738a12 0x1e943ab4a7586ca 0x29e620c84a894ef 0x1b3c3bdc78f0ef5)) (q (w 0x29f61e983c894f7 0x1dda3abc9ab0ead 0x76c17849ab8f4a 0x27b41a742f183aa) (w 0x29dc3cb49ed8c6a 0x2a064d5876894ff 0x2a0e3bc879b0d81 0x186a4eec9dd0eed))) (q (q (w 0x14242d44a858f12 0x2a1e511878a8b53 0x2a261a789d305f5 0x1a6c545c7930cb9) (w 0x1862546c1cf0006 0x178c41a4a8f890e 0x2a4e3cd87789523 0x1b0430c845b05a1)) (q (w 0x1de433c866f0f12 0x186222dc6450eee 0x118422982d1131a 0x116e322845b0b9a) (w 0x11863bc879b0e95 0xa337ca91106d 0xe3232ec65f0cba 0x288c3b5465f872e))))) (q (q (q (q (w 0x1dae2f185cc8e97 0x1de6169898d0c35 0xd3a32fc65f07dd 0xfe41b6498d8626) (w 0x19de33b86d29523 0x13e254ac5e30c69 0x1e5a27cc1c90a0a 0x1542be4a979332)) (q (w 0xef41f74a9980a6 0x16f41ce84129537 0xa342f1845a953b 0x2a162988a84953f) (w 0x15d2550c5310c35 0x19cc36f4aa38b2a 0x2a962f086388ce7 0x18f2339c6730edd))) (q (q (w 0x18e2553c5e10626 0x282c1684aa98b2a 0x2a92556c34f1557 0x18f2552c5c90afe) (w 0x1dc43ad4aaf8bc2 0x18fc16286388eb7 0x2ace14682fa9563 0x10e23acc79b0eb1)) (q (w 0x16e42d34ab58896 0x2ae62bf863e956f 0x158a55dc67705f1 0x1e4c3854abd8afe) (w 0x1be63c986f88e17 0x2afe1b083af0dce 0x297a560c5e311c5 0x25ba043c0870116)))) (q (q (q (w 0x180431e408b8c8a 0x2b0e4a6888292df 0x187a562c5810c6d 0x28643b44ac78a5e) (w 0x2b2e2c085b29593 0xa0a566c78f0e99 0x93419b428383b6 0x19e43bb85c8959f)) (q (w 0xb0c306477789da 0x158a568c61f0c4e 0x178430f4aa5954a 0x2b5615b82ee95a7) (w 0x187c31182130aa9 0x2b663ad856695af 0x280a56dc1f90a4d 0x1e5c31b4a0387ee))) (q (q (w 0x1da42d94add8cf2 0x2a2c37346798cf2 0x2a32373c3610006 0xdb2545c2870516) (w 0x142c5684adf8812 0xc4c31f4ae18c3e 0x21cc26b887495c7 0x2b9e33b82fa95cb)) (q (w 0x2ba643a84d110ed 0x21e227bc50509ed 0x1dca575c873099a 0xee425247738e7a) (w 0x2bbe21784a295db 0x21fc1bc8a0310e5 0x188a578c87d09ea 0xd4a579c61f0426))))))) (q (q (q (q (q (q (w 0x222257ac2d11416 0x199c0e74af78c7a 0x2be636c834e8ccf 0xf54129856b0b4d) (w 0x2bee31e86390bb2 0x2bf626c80cb02ed 0x1a42291c52309f1 0x27ec0bc4aff8f36)) (q (w 0x2c0618d819105f6 0x138a581c5e31339 0x28dc3d34b059322 0x2c263238495160f) (w 0x2c2e264864d095e 0x2c361d183a90dcd 0x62457cc32915f1 0xe5c2954b0f8caa))) (q (q (w 0x13d42ec4b11873a 0x2c564fd82fc9627 0x128c24f8055078d 0xb4450e817a962f) (w 0xafc12981e09633 0x2c6e3118af30c72 0x2c763278329069d 0x282632a8a09069d)) (q (w 0xd9427481b30829 0x19643234b1f86d2 0x2c8e56e87209643 0x178430a4b25892a) (w 0x2c9e29285d90a5e 0x139a594c5810ac5 0x1c8a595c46b1442 0x106c3734aff95fe)))) (q (q (q (w 0x14d40f44b2d8846 0x191a597c51b0a2a 0x2cce3b88b318f56 0x1aac597874f8e9e) (w 0x35c00186690e62 0x3441d4837909b6 0x642998b2d08da 0x1c1428d851507ce)) (q (w 0x1e3c3b887150e9a 0xde426d87a90f56 0x2b7a597c3a30752 0x44c24c4adf8806) (w 0x260c3934b35874e 0x25fe4bf84e69307 0x126259bc11102ed 0x1e9c3234b39895e))) (q (q (w 0x2cf64a683529677 0xec433586d70df9 0x166c2b94b3f8006 0x1cea5a1c3b71683) (w 0x68427389570ee6 0x14cc2d747738f72 0x7842cc8558968b 0xd3a5a3c5ff0bee)) (q (w 0x26cc1684b49830a 0x139c51a83e09367 0x2d2e0d087b8946b 0xfa45a6cb330e09) (w 0x2d4606087f6969f 0xb425a9c98502ed 0x2d5e0bb8b55943a 0x261a5acc5951111))))) (q (q (q (q (w 0x16640f04b5b80ce 0x2bcc56b82b716bb 0x2d644414b5f8c46 0x5ea5acc6510c92) (w 0x5da5b0c469142a 0x285c0bb497f92fe 0x2d8e0cd87f6942f 0x139a5b2c5490a4d)) (q (w 0x62c3fb4b678e66 0xc4c0b187f696d3 0x2dae3188633096e 0x1eb632387ad0e31) (w 0x26144b04b6d88d6 0x2dc619887f696df 0x2dce25784b11112 0x2cea57bc4af15ee))) (q (q (w 0x2dde3cc8b758f36 0x22242578b798c62 0x2c125bdc5e10bf6 0x65440c4b7d895e) (w 0x1e643cd87a696ff 0x1bc637883609703 0x1e643cd878b0c31 0x17ec44484af0c62)) (q (w 0x2da40bb478b8bc2 0x18ca3ccc10b027e 0x2d925b4c7a50f2e 0x2d960f085ab03e2) (w 0x14945c1c02f0a4d 0x17ec5b281d5168e 0xda427a85d90bfe 0x1d3e3a78514970b)))) (q (q (q (w 0x2b5a5c3c8830a62 0x2d7614c8af316ba 0x2d745c4c9cf0c45 0x2e2e3c4861696bb) (w 0x14c428a89950c35 0x14524cac87f1106 0xb423a4c5310e92 0x261a362c7710d8a)) (q (w 0x16dc30f4b8d832a 0x206406c8b8c971f 0x1845c7841700fa 0x17dc43a836909ba) (w 0xff456b4b8d90da 0x16dc16b86209723 0xa7c0088073082e 0x17745c88879171a))) (q (q (w 0xda443e883b0bee 0x18c25c6c38d07de 0x222425784e10e6a 0x1b1239ac5e10bf6) (w 0x16bc40c876f01b2 0x220c20b853100fa 0x64c58246c590fe 0xcfc18d886e9723)) (q (w 0x18dc5c88b939032 0x138439d873d0f3e 0x100444487b9095e 0x13742bf86c50b2a) (w 0x64c4c946c5850a 0x1b144364b918f72 0x1b16537888710ea 0x2040398b911031)))))) (q (q (q (q (q (w 0x1774362829f0022 0x1cd41ee83691076 0xe341f7857f14de 0x2ccc3b74081971a) (w 0x14c4362c5af071b 0x21e41fe8b339106 0x2ba45c688870102 0x20643b887f0afe)) (q (w 0x1d34563cac70a29 0x2e3632387a90f1e 0x17725c8c87d15ad 0x21f441d85f716be) (w 0x2e5e39e8718972b 0x2b725b6c0d916d9 0x191c43787a30636 0x2e6640c833f15bb))) (q (q (w 0x12bc269886d16da 0x1d2444185951112 0x18da5cdc57f06f2 0x2b725c0c6471702) (w 0x22242578b9b053a 0x13ac3a488830b2a 0xde43c585d90bba 0x271a56ec57f09a6)) (q (w 0x29bc56e422d845a 0x1fda56ec88710ea 0x13a45cc81a7096e 0x17ec4448b6d1032) (w 0x21cc1bc84d30afe 0xc6c57387ae9737 0x21bc3238b990922 0x222438c833f08ca)))) (q (q (q (w 0x26544c085950e7a 0x13ac1428b6d1032 0x21b45cd85d90bba 0x21cc1bc84d30afe) (w 0xc6c5b4449190fe 0x1c6643786470f46 0x17842fd88890676 0x21dc43984d30afe)) (q (w 0x2da65c3887e932b 0x1ebc092831b15cd 0x2e1e1a186471032 0x21bc5b485951112) (w 0x17742758285053a 0x134c24889950bb2 0x2b7443c888706f2 0x2044398875172a))) (q (q (w 0x1d3a4cac87f10ee 0x14c4125857d09d6 0xda443e88830b56 0x1e945874b9d8bf6) (w 0x191c40c87f70f46 0x222427481ab0362 0x2c3e43984d30bf6 0x12dc5a8cb5108a1)) (q (w 0x14543098631173f 0x1e943c787970e9a 0x222432387a30f52 0x13ac3a488830b2a) (w 0x11fc3ec8b0f0bb2 0xde4269857f132a 0x2e5456e8879110e 0x21dc040887310ea))))) (q (q (q (q (w 0x364525408190fe 0x6ac3dc881900ce 0x21cc2748185036a 0xc0433b87ae8e93) (w 0x127c04049958c8e 0x221c2bf878a8103 0x292e2b585d90bee 0xff44d2c9a51105)) (q (w 0x20625cac87f15bb 0x5c5964ba1867e 0x11941f48537096a 0x1c1430a863108d6) (w 0x1dc43c487970e2a 0x1ea43d587a50f1e 0xec32383790f46 0x21e45ca8873078a))) (q (q (w 0x21ec41c88711496 0x17841d083690afe 0x21dc43f85f7110e 0x15ac2ec85fb1112) (w 0x1e943cb86308077 0x191c3fb87a3096e 0x2dc129825502c6 0xf041fe80110b56)) (q (w 0x22242bf887d1076 0x1545bb8b6a9497 0x21e452583c5009a 0x21dc574803b14de) (w 0x17842ef83690afe 0x17dc2fd8889089e 0xee43a856b0bb2 0xec1e18a290945)))) (q (q (q (w 0x2042b5883b0bbe 0x25f44b685ae8077 0x20643f88830a62 0x1b224b6c6e31639) (w 0x3344d946c98dca 0x1cd62bf87349497 0x17842bf83fd0101 0xf9a040c5f7110e)) (q (w 0x1ee439e80670e0e 0xd0c20789811032 0x2044398379173a 0x17dc443873510f2) (w 0x2e1c437470790fe 0x1774142829d0e6b 0x21d4574870716d7 0x2644270470790ee))) (q (q (w 0x2e6a5d1c4af172b 0x1e8a040c87f0102 0x220c3238ac30cf2 0x19e62bf83fd07fe) (w 0x19e42488b5f110d 0x2e8c43c80810bba 0x21f441d870710da 0x20643b887515d2)) (q (w 0x17dc43e883b16b9 0x124417486228923 0x11e42fb87d90bba 0xec43a800714de) (w 0x18456189ac8923 0x13a41f781850356 0x2e74298836f08ba 0x1f641fe83ff1106)))))))) (q (q (q (q (q (q (q (w 0x2c3c2fb888708fe 0x17dc443847f0fb2 0x11fc3a487d88e0f 0x21cc1bc8b5d110e) (w 0x21b438385dd0cf2 0x21d4003887d1076 0x124443c887f0076 0x1dc43c886168cf3)) (q (w 0x220c29885af0ede 0x221c2f0857f07fa 0x11fc3ec8b0f0bee 0x19e45b585f7110e) (w 0x2ba4040849110f2 0x20643b887f10ea 0x20643d7812515cd 0x21bc15183430c8e))) (q (q (w 0x18f418983030572 0x1c248c2851076 0x2ba401d85fb0bba 0x20643b80811112) (w 0x21fc5bd8add10f1 0x19e62fb88870bc2 0x14c4590898f0c2d 0x29bc43c83fd1106)) (q (w 0x17dc4438ae90cf2 0x15ac1e285d90bc2 0xda42bf88770102 0xee01d800510fe) (w 0xea040c32105f5 0xc2c38c4679893e 0x17842fd888915ca 0xef42ec85df15de)))) (q (q (q (w 0x15fc01d86790ad6 0x19e6187822e8077 0xe2c0fc83c11345 0x2d1c2be85250a4e) (w 0x1c1e27a81d50496 0xff443c8a6f0f15 0x7842a485250716 0x15fc43b87070b56)) (q (w 0x20ec43e8b8506d2 0x17dc44385df0bfe 0xec27a85d90bf6 0x127c02a8a288e0f) (w 0x2e142ef870715de 0x21f441d803b09ea 0x177427a8b5e8077 0x2d6444385f70bb2))) (q (q (w 0xee43e883b0076 0x1f63dc807d1031 0x2062383c2e70c4d 0xdb238cc7f7034e) (w 0x1dbe43e874987b2 0x14c33c403b8076 0x1e2e0d588188cf3 0x65424b89f509c9)) (q (w 0xd0c4378819024a 0x1f623c8c4c90676 0x112c56b498f85d2 0x21f41ec89a386da) (w 0x15fc36249ad8076 0x221c29886570992 0x220c43c89ad10fe 0x16bc564846493eb))))) (q (q (q (q (w 0x11a406c8b929453 0x1e943cf87130c6e 0x1cec399886d0e7a 0x13242bf84e10f22) (w 0x1fda389c4af0c9a 0xc4c085815102be 0x29bc3894791830a 0x112c43a8b8f0e27)) (q (w 0x16542cb888906da 0xec20c887d13ea 0x3640bb479f90f2 0x21dc217874893eb) (w 0x1e7e01d887d0f3e 0x165c1b6844b171d 0x26b601d887d135a 0x2c92564c1b50fb1))) (q (q (w 0x29642be84b70742 0x15fc5994add8fee 0xf641b6842f15d2 0x221c5ac803b10fa) (w 0x1f62573c87f135a 0xf9c23f80670f16 0x1dc438a870508ca 0x191c3d487ab0f1e)) (q (w 0x21cc20783790f72 0x2ba443a83fd09d2 0x2b9c2cb836d085e 0x1e7c4d6888716b2) (w 0x21fc01d841910fa 0x1e7e29885148f17 0x2c341f481710935 0x1c1423680d701a2)))) (q (q (q (w 0x1e3c3b887230e2a 0x1e9c3d487ab0f36 0x2b9e16b8622935b 0x153429382090c4d) (w 0xdb42cf81e0961f 0x188c599c44b0bf2 0x15f25a3c4f5161e 0xb5c2ed4b5d845e)) (q (w 0x15340f7852696bf 0x17d458d863c96d7 0xf14002838a9637 0x263e4c7886c96f7) (w 0x12925c2c73309c1 0xf542cf857d0cf2 0x19e627a842f06da 0x2b72375c6eb06c1))) (q (q (w 0xc24181825502c6 0xa8c0f0844d0616 0x2ec16b82b7086e 0x2d1c5748b330bb6) (w 0x10642bf848d161e 0x2c6c444878b09ea 0x2b7641d887d0076 0x14c29381f10021)) (q (w 0x2ccc2be84a50a9a 0x19e41b685db07aa 0x2b7443b842f086a 0x13d401d887d1076) (w 0x1d2c31841f18f16 0xf041c5474b8b5e 0x1494293802f0022 0x75412585590afa)))))) (q (q (q (q (q (w 0x149c017838a95bb 0x14bc5a3c5251667 0x2e761c4852c9737 0x26a629289a90a59) (w 0xbf4366cb750d99 0x176c24885aa96eb 0xda4219844b15ba 0x2ba401d883b0ede)) (q (w 0x1e2c43e84f5091a 0x15645c1476f83e2 0x183c02981d70022 0x166c2ed857d094a) (w 0x10d41b6867907aa 0x26a43b78877085e 0xec43e883b03e2 0x187a0f8c78b09ea))) (q (q (w 0xf145ae46798a8a 0xe2c0fc852c8edf 0xa5c14c876f000a 0x13d45a3854903c2) (w 0xff438988788edf 0x1dbc43a85951112 0x112c43b85db0cf2 0x16642cb836d085e)) (q (w 0x106443e883b03e2 0x7c63c584f50076 0x15141b6844b0c3d 0x192c44185970e27) (w 0x2d644438b1b1112 0x21f441d878b03e2 0x29641a7403b8076 0x1dbe0928b9283e3)))) (q (q (q (w 0x18e23c5c31b05f1 0x17d456b4add8bea 0xee424f4b1b9112 0x13925aec87716b3) (w 0x2b744444b83832a 0x28c25d2c64b1747 0x1e940d08ba78e66 0x191c1fa87a30f72)) (q (w 0x11b25d4c8750996 0x79c5968b0d01a6 0x1cc43a284f30a36 0x11bc1d483610dde) (w 0x1c14270894f08ea 0x1dc439987150e9a 0x1ea43d587a50f1e 0x2c841bc84cb0f46))) (q (q (w 0x20e44388ba910e6 0xdb41e5855b10f6 0x21b443f888310fa 0x2d7425788750996) (w 0x21ba590c87d06da 0x20643c58ba9867e 0x2cb423680d9059a 0x145428d853303ce)) (q (w 0x15cc2bc84eb0432 0x1c141f083a10752 0x1dc436987150e9a 0x1ea43d586e50f1e) (w 0x20e443886470f5e 0x21b41b683cb10f6 0x280c439837915ca 0x21f42df8b2110f2))))) (q (q (q (q (w 0xec4418ba510ea 0x21f41b68b5d10fe 0x146a590c03b1746 0x1e945d34ba38032) (w 0x191c40c87a3032a 0x220c5d284af0686 0x2d7443a84cb0076 0x2e9e590887d06da)) (q (w 0x177c1f084eb165d 0x2e1c3b882850e0a 0x191c40c886f0f56 0x20e443883430676) (w 0x2b9459082cb10f6 0x21e4501887306f2 0x2e9443a887d174e 0x2d7443f803b1106))) (q (q (w 0x21f458d887d06da 0x2c8627585149637 0x1762597c6ef06c1 0x25f428a85e109d6) (w 0x1e943c787890e9a 0x14c432887a30f52 0x177c15e860e970f 0xde43a74ba78bb2)) (q (w 0x2e1c323474f90e6 0x220c264887f0ca2 0x2eae0cb834e970f 0x21fc32883f50ee5) (w 0x21cc1bc8b868ee7 0x220c43f8a6f0ee6 0x2ba443a8877110e 0xe344ab477396b2)))) (q (q (q (w 0x19445d6c405170f 0x2ba43b98879110e 0x21f41b6887f16b2 0x16423b9c8831636) (w 0x134c2704b1b8482 0x1e9439984af0c9a 0x8042a14baf8f46 0x13cc100c5150a36)) (q (w 0x1bbc39887450ea6 0x2ebc23a846f06c2 0x191c3d4878f0e9a 0x21c4326887506f2) (w 0x156c2df887b1072 0x21fc30885ad0796 0x1dcc1f9887309a6 0x21e2377c87d06da))) (q (q (w 0xdb43778baf8806 0x1f2377c77310fa 0x2e5203ec1950342 0x13242578bb194de) (w 0x1bbc443864910f2 0x1dcc43e836d0806 0x1b640d0834e8ddf 0xc4c32387a30f4a)) (q (w 0x2bac31f87b90ca6 0xfcc56f840710f2 0x1bbc4448add110e 0x1dcc43e836d0076) (w 0x44c5b8886e8ddf 0x1bbc5ae4773824a 0x2e42377c87d06da 0x1e2c4374aeb8bee))))))) (q (q (q (q (q (q (w 0x1e2e14282190612 0x188c16b82d110d9 0xe8424a8b7d08ae 0x1b44390878b0af2) (w 0x1ccc39e87a50d8e 0x1ee40d084e50e76 0x2bac14285f70802 0xec2468ae910ea)) (q (w 0xe841f04721895e 0x1b4c382878b0af2 0x1ebc3d586e50ee2 0x1c8443983790c8e) (w 0x1234574887f10ea 0x1cf439347218076 0x222432687208e77 0x1c8643c803b15ba))) (q (q (w 0x222432783fd0e9d 0x187c56b852f15ba 0x123443a8ae90e42 0x13ac43f803b10fa) (w 0x1bbc2fb85dd0bb2 0x2dc5738b888e43 0x1d3e2bc84a90612 0x2e32575cba110dd)) (q (w 0x21cc1bc8ae50c9e 0x20ec43a874f077a 0x2654437474f90fe 0x12a410c810b061e) (w 0x2222254c2850af2 0x1c8443b8add0e9e 0x176427585dd0076 0x21e2390c6ef0bee)))) (q (q (q (w 0x364168474f8cb6 0x12bc3908bb096bb 0x2dc637785fb1112 0x18624d2c9a510fd) (w 0xf8437f87a50f12 0x21cc43a8a6f06f2 0x21dc24f83a1077a 0x21fc390888716e2)) (q (w 0x2e1c43f4b718bc2 0xff45bec3ff1106 0x11fc52c8a08970f 0x10540da8b898fb2) (w 0x13a40c28369163e 0x69c58e87f6971b 0x1c141f380671032 0x1eac3d287710db2))) (q (q (w 0x1ee432381850f46 0x21cc1bc8b8d081e 0x21e42748875170e 0x21fc390888716e2) (w 0x1bbc2fd88890bc2 0x2ba44d38ae48e0b 0xd3a382c7050f57 0xcec39a4b719726)) (q (w 0x2baa39aca4b10da 0x1142525c1130236 0x292c5a84b918182 0x15e41d08b9f0932) (w 0x1e6c36987230f16 0x1f643d787a70dca 0x177414287350c8e 0x21d401d87050dde))))) (q (q (q (q (w 0x1b3636682fa8e47 0x1c8c39ac6391111 0x52a391c7050076 0xf0c0aa817f0616) (w 0x127c27484a3015e 0x13045a8415588a2 0x1f643d2873309c2 0x28d41f0819f0dfe)) (q (w 0x21fc1bc84a90742 0x55443c8a6f10ea 0x21dc4d388730e6a 0x1c84377803b0e46) (w 0x5563d587050bba 0x15d42b980570789 0x2ce43c886348953 0x1cdc392879d09c6))) (q (q (w 0x1e7c44146ff895e 0x29443a6470590fe 0x1e462fd86388e47 0x1cd23cdc6491112) (w 0x2644272479d895e 0x221c3cd81548f4f 0x55601d86ef0e42 0x125a377cb4d07c1)) (q (w 0xf82390c647160e 0xde44a7479b86f2 0x7542ac8b468f57 0xf14251830f045e) (w 0x156456d4a3580ae 0x44117829f03aa 0x26a451a8389138e 0x177c2ec83690bee)))) (q (q (q (w 0x91c1174a3580ae 0x19c5804a51860e 0x21bc3dc881914a6 0x42c187840f02fe) (w 0x21cc1e284a309d2 0x22241fe828500ae 0x20ec1b485fb146a 0x28d62ec85df10fa)) (q (w 0x28d4529c3d306d9 0x13d42b98a3590fa 0x2b6e01d8155145e 0x2d1c537852f0c29) (w 0xc6c17f4b07910e 0x2c1c3c6878f0d9e 0x2bbc085830f10de 0x177c14285e10432))) (q (q (w 0x17642fd88890bee 0x21e41b48057078a 0x18d43b78b3885ff 0x1e9439e87970e4e) (w 0x1e2c43786cb0da2 0x1b2e25784c90612 0x1bfc3c7878d0c31 0x221c2ec85e114de)) (q (w 0xbfc1de88770992 0x17ec22785f71112 0x15cc1d085d9145e 0x21e40aa803b09ea) (w 0x1b2c44442ff95b6 0xdb41dc88770c7e 0x21f456d887905fe 0x29441d085d90bc2)))))) (q (q (q (q (q (w 0x13d42ef857300ae 0x20ec01d8155145e 0x221c2fa888885ff 0x28d443c86530c9a) (w 0x28bc2ec857305fe 0x55601d815509ea 0x2eb217fc06702f1 0x290c0bc46cb89a6)) (q (w 0x194444346ff80ce 0x19c3dc4727974a 0x1e3620783e70edf 0x1ebc37286d30f15) (w 0x294432088890c8e 0x175c2ba857300ae 0xdb4225803b1076 0x2d22320c15510fa))) (q (q (w 0xe544d684e91726 0x1c543a684650a2a 0x1ea43d2878f0db2 0x21c41bc86470f46) (w 0x1b4e43f887b1072 0xff44d18b87110d 0x21d420c86d310e6 0x21f41b6843d15d2)) (q (w 0x18e4444887709d6 0xdb422586410bb6 0x2ba40aa803b10fa 0x13de0e484f68c83) (w 0x7e2153c1c7054d 0x142c30541f98386 0x1836285860c8c17 0x8ba27dc1c909f5)))) (q (q (q (w 0x714118422f838a 0x8ce0e282328463 0xaa20fdc1c303f5 0x142c30442a9838e) (w 0xa960e382a48c13 0x272a151c1c70545 0x142c30746d38a16 0x169e28485a68c1f)) (q (w 0x15622aac5070aa9 0x14242d545598a0e 0x1c560e389ce8b57 0x882041c083010d) (w 0x19444be4087837a 0x14fe27f853e8443 0x25ea2f8c5030be1 0xd541c1474d8cb6))) (q (q (w 0xece1ab83b28707 0xeba1d8c3570761 0x13fc2a043af86ae 0x150e27f85428a83) (w 0x17ba2f9c5030be5 0x6fc14a45ef8a06 0xa4e0df8292852b 0x164a0f4c1bb03d1)) (q (w 0x14042c745938a02 0x10b61ac842c8b1f 0x10aa214c3590851 0x6f410f442b86b2) (w 0x7ae0dd81ea843f 0x13c21c0c3550701 0x70427744f18382 0x13ce0e084f289df))))) (q (q (q (q (w 0x2ada3c5c653151d 0x13544b0478f8a12 0x1e962648b388f47 0x139a3d4c651132d) (w 0xd5c59f483b8cae 0x25ee2658b2a92c3 0x2cb24bec3571619 0x133c4bf499786b2)) (q (w 0x1bfe26d86fe92ff 0x1e624d6ca6b1475 0x245b24799899e 0x19a633480029397) (w 0xa335c66b0005 0x198c00146618cc2 0xe33280028cc7 0x73a332c69b039d))) (q (q (w 0x1a7c0e7469b8d3a 0x1a7e35081ce8d3b 0xd820e7c6a3039d 0x1bb41b046a18dd2) (w 0x191e3d7864686c3 0x1a12340c7710d01 0x1b9434346858e7a 0x1a8e3c987408d0f)) (q (w 0x1a0a372c7930de5 0x1e4c35346838f26 0x1ab63c986ac8d4f 0x1a6a330c7950cc1) (w 0x1e54350469b8f2a 0x1ba63c387428d43 0x1a72331c7870cc5 0x1e1c375469d8f0e)))) (q (q (q (w 0xe3b380028dd7 0xd8234fc7670d3d 0x1cc434643618ece 0x1bb6398870e8d1b) (w 0x2cba334c7310cd1 0x1b5c35946f38e62 0x1af636b86bc8d67 0x42335c6d70cd5)) (q (w 0x74c00841c38386 0x7260e4801083a7 0x420e2c1c50021 0x74400841c7838e) (w 0x1b5e40b801083a3 0x42387c8570021 0x217c008473190c6 0x1d0643380108e7b))) (q (q (w 0x782008c85b0021 0x340f040098012 0x3e00781e0801b 0x13ba0f0c35b09e1) (w 0xd6c27944ef86b6 0x78627e81e089e3 0x13c2277c4fd09dd 0x141427d44f189fa)) (q (w 0x13ee1ec878e89e7 0x27d23a1c64f1391 0x19444ab476789b2 0x1e1e26c8b6c8ee3) (w 0x270a3c7c5091395 0x193c3204793944e 0x112c31c8889085e 0x21f401d815506da))))))))) (q (q (q (q (q (q (q (q (w 0x221c20187048c83 0x2b3428a852f0c3e 0x19042ed84eb13e2 0xf4c2b9470590fe) (w 0x190401d87050ba2 0x11c4379470582aa 0x193c444479588f6 0x220a40bc6390f5f)) (q (w 0x1c14393c7270806 0x280c05d887306f2 0x21f45748875086e 0xda443f81550076) (w 0xb7c43647058c82 0x134c1f8887285bf 0x1ee40338b9290af 0x278c20282fd07ce))) (q (q (w 0x21bc59d8b3113f2 0x129410c810b061a 0x222432783b90af2 0x2b9443985d10c72) (w 0x21d4501857315e2 0xec43e87050772 0x1906320836902aa 0x188c0fb83090e29)) (q (w 0xff41c489a90a5a 0x112c1e281c50bb6 0x15c1b6842f0866 0x216e0fb82a28e0b) (w 0x55451783d30e09 0xec27a857310fa 0x2ec21b46418c82 0x217e32a88868e0b)))) (q (q (q (w 0x21cc3cdc3a70f35 0x15fc2c0873490c7 0x190444085310b5e 0x220c4d1888710cf) (w 0x270e4fc82fa92af 0x202431c3fd10c5 0x13dc2ec40818236 0x2df45c649c98c82)) (q (w 0x2ba459889e310c6 0x192443f887710ea 0x259c30b49cb9112 0x17dc4e58886939f) (w 0xdb44e485e10bf6 0x2726320888110fa 0x255a4e5c9891715 0x2cc44f18a6d10c6))) (q (q (w 0x21d422586411102 0x218e43f887d06da 0x221c4d18b8f102d 0x112c43b88630caa) (w 0x21f41b689c915d2 0xbec54b8632902f 0x51409a886f14ae 0x192429889cb149a)) (q (w 0x222444388830b02 0x17842fd85f707fa 0x17640858b17050a 0x205c2178aef0bbe) (w 0x21fc27b887d06da 0x71a0a2c6411102 0x220a40bc00d0012 0x2cc4536840310ce))))) (q (q (q (q (w 0xc641a7485790ae 0x21dc42b814490c7 0x2b5a42bc88710fe 0x514433c87d0806) (w 0x10dc05d85da92af 0x215e4ab88569347 0x222444185a10c71 0x221a4abc6490ca2)) (q (w 0x51442b895710ce 0x220c365887290af 0x266a365c40307e2 0x1b62433c5370a72) (w 0x1b2c44349579312 0x1b2e0a2887710fe 0x25341c6c38d0b65 0x21cc2c084d31393))) (q (q (w 0x101420183f11106 0x51436585f51112 0x215c320888110ee 0x272e1a188188d97) (w 0x27d640c834310d9 0x289e23480cb019a 0x28d642f85f50f5d 0x1b2a35dc6690d75)) (q (w 0xbea365c857146a 0x286c23448578636 0x44417d4a358c32 0x2062521c3191477) (w 0x42c1bc817f0dfe 0xfc43dc84a510e6 0x13a40c2840507a6 0x514365887510fe)))) (q (q (q (w 0x1b2e1ec8726828b 0x1d9a393c9c30d21 0x112c2ef49c38226 0x19244434a518bb6) (w 0x29ae2fd85f71112 0xfa61f48a4102f1 0x1da4547c26f0b65 0x220c3dc85811312)) (q (w 0x5e440c4a9787fe 0x2b6e093821e956f 0x265c358865d0936 0x161c01f86f31096) (w 0x15a41bd83710b12 0x1cec1f083e50ac6 0x2cc44c089e30eb6 0x13ac41c887110f6))) (q (q (w 0x2af431c4af1874e 0x2bc459888890eb6 0xe9c275843d10ea 0x1ee40338b70957b) (w 0x1b644f1840f07ca 0xf744c48b31171a 0x21d427481851112 0x17ec2fb888715e3)) (q (w 0x21dc1d38abd0bc2 0xdb444083dd162e 0x2a3a55ec64110fa 0x1da44448b0d8b02) (w 0x220c3dc89890922 0x11441fe83ff015e 0xdb432088810bba 0x124655e887310fa)))))) (q (q (q (q (q (w 0x220c594875b1661 0x2cb61fe8b2b9102 0x2cb444483fd15f5 0x124443b849f0742) (w 0x21cc275864110fa 0x2a5c4444491957a 0x21cc24885fb07fa 0x21f41b68881157a)) (q (w 0xe9c57844918c82 0x17844398b1710ee 0x17642fd85f7110e 0x220443e836d0922) (w 0xff454b4abd8c82 0x17642fd8889157a 0x21f41b688810922 0x2b6c32e44918c82))) (q (q (w 0xf44379884b0d62 0xfc1bd8371047a 0x158c2b484950936 0x1d6c39d83e507c2) (w 0x21ec598898113c6 0x2a5e1d3883910e2 0x26243b48b0d1105 0x94c2d34abd9102)) (q (w 0x2bc631c863d15b7 0x1ee45788abd1111 0x1c6255ec3fd07fe 0xf43348117023e) (w 0xf8424d874506f6 0x278c39d81e107ca 0x21c45988981152e 0x16fc43983a71072)))) (q (q (q (w 0x21d421e850d1102 0x112c43b8abd09d2 0xdb42488419085e 0x45e320814510fa) (w 0x2ba4526817f0945 0x1c662178ae88923 0x1c64248c49109d1 0x45e43e836d022e)) (q (w 0x1c661ff894d0b65 0xd4255ec3270cd9 0x126257dc94d14b2 0x12dc08d86370276) (w 0x17dc33c413b8642 0xdec1b886e6961b 0x2cbe29786c4965b 0x1dbe207876f07c9))) (q (q (w 0x2cd259cc4eb0ac5 0x1fdc52c84b71646 0x255c1a94b238c56 0x2cfe2758b9a966b) (w 0x1c42591cb231031 0x2452f4b4d8cd6 0x2cd25a8c00d001e 0x44c57e4b659586)) (q (w 0x220c2c08b8096db 0x1d642b14b7d9102 0x18fc189834c9703 0x1da42d985811112) (w 0x22044a689890db2 0x16041c64b878c82 0x100c5c38882871b 0x2e1e08b840507b2))))) (q (q (q (q (w 0x21ba561cac312bd 0xd3c3fb831b027e 0x10642514b1d963a 0x2bf25c6c10b1717) (w 0xfc45724b9b930a 0x221a08bc117170e 0x192c3248883161a 0x2bc4586885e970f)) (q (w 0x2e1c4448a6b0c82 0x51408b887d06da 0xf8208bc1170d96 0x2ddc31a414586de) (w 0x7c637181f08c83 0xd3a365c0cd1469 0x171424b4a3592ae 0x27e451b86350102))) (q (q (w 0xc844c48b3b0f2e 0x256c1a74a6b8236 0x2c8e0d68b22970f 0x32c234869706a5) (w 0x25343ec881908fe 0x6140d981b1034e 0x1f640898b9a8d2f 0x10540d681b51032)) (q (w 0x11ec2324b9f830a 0x34406b83df12fa 0x2e5c33a8b5302f2 0x2cec51b849b1302) (w 0x2e962bf85729743 0x2d5a5d6c44b0c79 0x92c2d54b57851a 0x2ed62b98bb38afa)))) (q (q (q (w 0xca431a896d0f41 0x25b60c285e3096e 0x2b0c2bf8ae31111 0x2e7c1ff871912da) (w 0x220c21086970fee 0x22144c48769030a 0x221c2748875022e 0x25b606684688d2f)) (q (w 0x2e7e31c857f0b5d 0x2ede1f2803d0935 0x2ee631e83131469 0x17225ddc37112f9) (w 0x2efe2758bbd8bc2 0x18525e0c6f30ea5 0x222259fc5c9167e 0x16542544bb99772))) (q (q (w 0x1fdc0898ba09787 0x2e860d581b11032 0x20e443d847f0fb2 0x21ec5d04bc5830a) (w 0x18625d0c1851072 0x1b8c3c4834f154e 0x289c553c71b1432 0x2e843ec8b031112)) (q (w 0x21cc0c28421178a 0x1bcc3b14a2787fa 0x1d4429f47638b1e 0x3244364ba18d36) (w 0x289c43a4bc58676 0x221443e836d087a 0x2c0c5dc4a27822e 0x1a5c51384e89773))))))) (q (q (q (q (q (q (w 0x6d45b24697910e 0x289e0c2847f0fb2 0x11a438d8aa703e1 0x2e6c08584a30832) (w 0x6d440c87d90196 0xdb420a8b1f035a 0x21d4513818510fa 0x6145b241f189d2)) (q (w 0x13a40f88a2787fe 0x7c634b8877110e 0x5e434a89e30edd 0x11fc5044aa780ce) (w 0x6ac5c44b658fb2 0x261417f8819034e 0x42c0c2862b0bc6 0x1ee40c28aa69713))) (q (q (w 0x6ac5b24aa7881e 0xc4c2f08aa71032 0x22242ca863f0c72 0x2c5c1d0810b1712) (w 0x45c442849f0946 0x13a40c283fd10e6 0xbfa553c40f0f72 0x6ac40c8985930a)) (q (w 0x11fc5dc4b65830a 0x42c5b28b898fb2 0x27ac3b74b65830a 0x2e6e40c876f9302) (w 0xe845c488730356 0x2a9c2258b65094a 0x45c442887d06da 0x13a40c283fd10e6)))) (q (q (q (w 0x7c443a840f0f72 0x7c634b8877110e 0x1cd234bc18d15f9 0x186438c85e30afe) (w 0x1b7436f896714da 0x1ee4441847f0116 0x6ac0d683fd0fb2 0x112c43a8a4d15ca)) (q (w 0x221427481850922 0x21f41b6811703e2 0x162c4cd41f1910e 0x50452f44918b1a) (w 0x47c0be499b8286 0xdec1b8845d12fa 0x1dbc34c89eb0f1a 0x20e443d86471302))) (q (q (w 0x1e3620787b900ce 0x119400f80d11775 0x1dbc3c689871426 0x19c41c887b13e2) (w 0x16ba3c6c40f0f72 0x2f144374aa78b02 0x44c25b8a6b16a6 0x6d43fb88190fb2)) (q (w 0x61420a8b1f035a 0xdb408b888509d2 0x10843c64a6b90fa 0x13a40c2843d10ea) (w 0x29ac4398117110a 0x206443e836d10ee 0x1b644cc80808f1b 0x21bc436834f051a))))) (q (q (q (q (w 0xcfc1a18b930fee 0x29ae0c28167034e 0x13a408b88850f1a 0xafc5a8478d90ee) (w 0x188c31c863d0b3a 0x2d9643e860115e6 0x7c45b2878d1111 0x2c8a3c6c87d06da)) (q (w 0x220c20a8b1f0b02 0x2c8e43e836d10e6 0x13a45918a6b1735 0x21cc1d38117110a) (w 0x18f45c78ada94d7 0x29ac44486010c72 0x220443e836d03e2 0xe023c6c8770f1a))) (q (q (w 0x13a2535c66b0dee 0x1e363c683fd144e 0x128a513c60115e1 0x262457c4b238216) (w 0x13a40c28b1f0fee 0x129257cc87d06da 0xbfc1d08b898216 0x1a6420787b90ede)) (q (w 0x262436c8b710c8e 0x1dbe4448af9030a 0x1e340f884e916ca 0x2be6439887d06da) (w 0xd3c189863d0edd 0x2c5c22589890db2 0x13a40c2887315f2 0x1dbe43e836d0f1a)))) (q (q (q (w 0x1a5c4c7c767131d 0x206458e86d90d1e 0x2224311810b02fe 0xef45b2844b094a) (w 0x1ee443a8185134e 0x180431c469787fe 0x15fc2c0888915f3 0x22044c487690e32)) (q (w 0x1dbc1fe88830d2e 0x21f41b6878d09d2 0xe8424f469783e2 0xf843b7c4190e33) (w 0x260450989eb08da 0xef45da478d93e2 0x2dc62a28b46963b 0x16d25cdc31b12bd))) (q (q (w 0x22a5dac3530ce6 0x3341468bb99556 0xd0c3ec886f10da 0x21d452681ab067e) (w 0x13a40c28117110a 0xffc3dc83fd1106 0x125a34bc69715ca 0x1cd25ddc113096e)) (q (w 0x2cf239ac5e10bc6 0xb1431f4b3d830a 0x182e162860a978b 0x1c925e3c1b31679) (w 0x259c59f4bc98ef6 0x2cfe4d289f10ef6 0x18fa584c3a71611 0x2b6a305c6390c16)))))) (q (q (q (q (q (w 0x17ec3ce863d0076 0x22145ca887d06da 0xdec01f899695b7 0x2a5c2b4894f07ca) (w 0x1d6441c887b074e 0x2a5e4c089eb1676 0x2a5c44084f5160d 0x12ac379874503c2)) (q (w 0x277c30a84e10a76 0x21d44f8898112ce 0x2214443887110f6 0x221c4d2850d10e6) (w 0x21dc56d83cb1106 0x13841ec879c934b 0x26942f0898113be 0x221a4d2c87715b6))) (q (q (w 0x49c5964adb933a 0xa1420c82fb08ca 0x8742758a510bb2 0xc4c2b3856306da) (w 0x18f42bf85a110de 0x12b4224879d15ee 0x20e4438887b10fa 0x164a3cec3a70bc2)) (q (w 0x1382583c563047a 0x284c3ac89df0f3a 0x27c459d89810cee 0x22023cec8890c8e) (w 0x2b6c2f0879d1552 0x222443b887310ea 0x15fc59c479d910a 0x2ce643e8b5095b7)))) (q (q (q (w 0x1e76444879d1349 0x2cfa4d2cb730c7d 0x2843354b3f8e6a 0x159c24d804316a3) (w 0x2edc3354b73874e 0x13bc2e780a312fa 0x1d1459f857f16e6 0x12b425586f30de2)) (q (w 0x13841bc837106f6 0x27ac4ef846508d2 0x284c3bd8a370eb2 0x21ec4f88b3b1302) (w 0x1084439883910e2 0x2dcc3784b3f90ea 0x12541b8837b095a 0x28dc3ac846508d2))) (q (q (w 0xe9c4f88b3b1426 0x16541b68881087a 0x21ec43e857f0b42 0x26725dbc83910e2) (w 0x221c2108bb70e6a 0x21d459f887910e6 0xe0a59fc88710f2 0xf944a78bb78036)) (q (w 0xc4c11b82fc9797 0x2bdc31e81cf10de 0x20e443d85e10bca 0x2bdc24785c895ef) (w 0x2f2c1d3849309de 0x1a8437986f50e8a 0x16cc298853d0a76 0x12b4438887b0b5e))))) (q (q (q (q (w 0x1dec32386770956 0x1da44c089eb13e2 0x5142924af79312 0x21bc146886c828b) (w 0x2cfc4444bcd8686 0xe9c2768562967f 0x2f3e2bf85951102 0x21dc43c8b3f0f39)) (q (w 0x2cfe4c6863e8f3b 0xf941f084ed176d 0x165444083a70ac6 0x2cfc2bf8af71106) (w 0x2604371875913d6 0x1bd444386471676 0x21ec25684df0d42 0x120423b848510e2))) (q (q (w 0x19ac37b4af7910e 0x2f2c213803d0036 0x125424c894f07ca 0x15cc1d0849497a3) (w 0x55427a841917a7 0x253c28785ae97ab 0x27ac3b485631796 0x2cec4c089890eb2)) (q (w 0x21e4537879c8a1f 0x2f5e13e8b388f3b 0x1bd45db4bd984fe 0x121435083e507c2) (w 0x2f760cf87d897b7 0x185a5efc19f069d 0x14c42774be18a7a 0x73c15685cb0c2e)))) (q (q (q (w 0x162c379874517c2 0x120431886350b1a 0x1dec4b38a23090a 0x178c4f88b3b172a) (w 0x2f842c0863097c3 0x2cec51184af0bc6 0x10842478bda97c3 0x13bc2f285c9133a)) (q (w 0x9a43798745039e 0x16cc298853d0a76 0x1dec4c089eb0b5e 0x12b45988a6d13e2) (w 0xf743ce4be38956 0x221c5f0848d09ba 0x2f9643d88711072 0x20e45f08af71111))) (q (q (w 0x2ec4443887b10e2 0x182c2bf8be295ef 0x2ec45f283650b7e 0x20e44438be11112) (w 0x73a5f0c87b10e2 0x145c2da85e503fe 0x161429884ed0442 0x259c566850f1796)) (q (w 0x143e5988a6d13e2 0x11a424d803d16a1 0xf9400d850f0842 0x2bdc5f083a7129e) (w 0x1a8437986f10dea 0xe3c5d884ad0956 0x27ac5cb873b17ca 0x20e4438887b1302)))))))) (q (q (q (q (q (q (q (w 0x6545c9450f910e 0x2d463b0858e95ef 0x29625e5c5470a49 0xe9c5ed4be18346) (w 0x21ec2ca8bcf1102 0x222425584ad10e2 0x22225e7c477095e 0x2f3c26f84af167e)) (q (w 0x2cec4f586e30eb2 0x2ec444389810c8e 0x182a5e7c50f1106 0x67c2734bdb86ca) (w 0x16545b9888097c7 0x2dce41c88710afe 0x1bc45b98bdb0f39 0x11a4232837b06e2))) (q (q (w 0x1cec3ac88750842 0x21ec4c08b3b172e 0x123426e83dd10e2 0x222425584ad0b7e) (w 0x143c4418bb1095e 0xd8c254450f979e 0x2dce1ce85bc8f3b 0xf825e7c26506a5)) (q (w 0x2f525dbc3e5176e 0x1e7624684f50f3a 0x272a5eac4f5174d 0x25cc44049cb832a) (w 0x2f9627a857297b7 0x2f9e232848f129d 0x21fc0f08a9717b5 0x21ec3798745110a)))) (q (q (q (w 0x186c297837910e2 0x27ac5f3836f06e2 0x27c44c08a1312ce 0x29bc43a84ab095a) (w 0x143e443850f1762 0x2c5a54bc5fd0bb5 0xf745edc5950b42 0xd8429b861a97d3)) (q (w 0x2fae4b3887110f6 0x2fac3868b030859 0x21dc5f48889097a 0x11ac05284410832) (w 0xde44f88a1308ca 0x2fbe1e683e097db 0xda42de8bd90825 0x1854297860b06ca))) (q (q (w 0x18fc31c85e1058a 0x5c3354bd9910e 0x2fc61f383e10082 0x29bc2358465014a) (w 0x21c441c887506f2 0x178c30a85370de2 0x10b42df8bd91112 0x2fb45f78beb0e1a)) (q (w 0x11942358441014a 0x2604509896713d6 0x21c443d837913e2 0x143c26e888707ba) (w 0x267229bca6f10ea 0x186c29f81cd0be2 0x1a8437987510f06 0x14920e6c9f112ce))))) (q (q (q (q (w 0xdb4232854706de 0x10b2350c43d0882 0x1d46232846b014a 0xe3c1b6842f17d1) (w 0x21c443d887d039a 0x22142d0862b0b5a 0x34c06889f497d3 0x2fae224899c93eb)) (q (w 0x10945f84be997d2 0x1bac1b8846508d6 0x2fb6262872b0e5e 0x2fa42df84f30d42) (w 0x20e4438887b10fa 0x27c4509887f10ee 0x16842ca862b13d6 0x26044ef84e70336))) (q (q (w 0x1494297861a8d43 0x2fce275887f17d3 0x5b440c81350305 0x158c1b78bf297eb) (w 0x220435083cd17de 0x1d644f889670b2a 0x26042bf89eb1676 0x10b45f887108d43)) (q (w 0x2fde232846b014a 0x13d444087190ac5 0x27c44b38419164e 0x221443b8b3b0eb2) (w 0x151c4b9471986de 0xeac2b14b278076 0x27d43358b271102 0x1d140f0871908d2)))) (q (q (q (w 0xdc41bd86f30de2 0x21ec4428bf706de 0x284c43f883910e2 0x27ac59d875913e2) (w 0x12e4581857f1302 0x221c3508889097a 0x14dc53788750a1e 0x2c9e1b88bf68d43)) (q (w 0x30c0c2806117e9 0xeac4fa866a97eb 0xf941d08be51102 0x18b438c846917ea) (w 0x1fdc1bd84e7133a 0x1c2c26081e10ea2 0x1bc442581cd0e8a 0x21fc2d6887b0de6))) (q (q (w 0x2c9c43b888513be 0x27c4509898113d6 0x11a20e6c8711072 0xdbc5fa8bf30e32) (w 0x2fbc3fb84e707ca 0x73425f83d1079a 0x259c509887f10ee 0x26044ef89eb13e2)) (q (w 0x2f645818888839b 0x221c1ee81cd0b7e 0x29bc43a850f09ba 0x1a844f889670a6e) (w 0x14ac1038b38839b 0x14bc2de83350666 0x119430a863f06de 0x110422487f71112)))))) (q (q (q (q (q (w 0x1a840e684bb0972 0x221c4f88a1312ce 0x14dc43f8a6f10ea 0x5541c78360839b) (w 0x11943a884190e1a 0x14de442887110f6 0x21f41b6842f02a9 0x1c6609a84a28d43)) (q (w 0x1d46251813516fd 0x18524fac0b514bd 0x25ca5ecc5af0c5a 0x2c0c442853706de) (w 0x2fce43f89f11426 0x8dc0e789cd043d 0x78459585650756 0x22042c085b31606))) (q (q (w 0x1d6441c887b17e6 0x2cc45368b3b1446 0x1abc29887451106 0x14f429d86eb0de6) (w 0x12f425c8bd90a5e 0x27c44b3887110f6 0x2f664418b3114da 0x21c443d819b17d9)) (q (w 0xccc59c4bed9072 0x1cd431e859d17e7 0x21b429581ef0bc2 0x2fd423485c505a2) (w 0x2fbc3fb83e506de 0x14bc5f684bf079a 0x1b2443b899d0c36 0x27c44b38a130c8e)))) (q (q (q (w 0x26044ef84e713d6 0xdbc5f447359112 0x1cd44428bf709ea 0x259c509883910e2) (w 0x2f644c089eb13e2 0x221c43a8a6f039a 0x170423447358a1e 0x1fdc1f2856317ea)) (q (w 0x2fb425f83d1079a 0x27c45098877133a 0x139c4f58b3b0eb2 0x13125f4c98113be) (w 0x66c5f6c6eb0e56 0x17625fcc87110f6 0x2fd427584690832 0xf343fb83e50ac6))) (q (q (w 0x17845fc84bf07a2 0x2fa44428b27133a 0x21c443f87351102 0x1d644f88a131072) (w 0x277c27389eb1676 0x29bc0e68bd91302 0x143c43b888710ea 0x11942e08bf68e6b)) (q (w 0x14341bc822116d2 0x221c41c88710e6a 0x284c53788750a1e 0x26044f589f112ce) (w 0x29bc5f581cd1106 0x2ac21441cd910e 0x15ca287c5cb0b92 0xeca39ac5970772))))) (q (q (q (q (w 0xece1f383e10082 0x16bc2da83d11635 0x18f2593c5311637 0x158a4c6c5e1131a) (w 0x2e525b4c3d1079a 0x19b43aa41cd839a 0x2fa61dc86a097b3 0x21f45ea836502a9)) (q (w 0x73653781cc97ab 0x2fae0a483c30949 0x16aa10bc035042d 0x15f401d824b06c6) (w 0x60a5fac4f517ca 0x1ee4071813500ea 0x66c0d087d90fee 0x2fe640c8185033e))) (q (q (w 0x2fee25280530af9 0x2ff629683990a4d 0x10e2361c6c302ed 0x2d645ffc4a50172) (w 0x2b7a600c3690772 0xd940e6887910fa 0x2ebe0e68bae9807 0x21e45d78c0303e1)) (q (w 0x42c50741f1839a 0xbe2507c4a30bba 0x2c21b4baf8abe 0x35c4be4c03878a) (w 0x301e1bc8464980b 0x11b424a811f1809 0x29645d54c09892e 0x66457d4a598fee)))) (q (q (q (w 0x2b2257dc7b90fee 0x21fa52ccafb14b2 0x2f1c52c4ac992e6 0x2bee2c585ae94b3) (w 0x2eae20484030d2d 0x2eac4418a5909d1 0x73443c86470dc6 0x2f1e20c85cc94b3)) (q (w 0xe842524c0b8946 0x7342748878981b 0x29641ec860a981f 0x73443c869706d2) (w 0x220c20589c89823 0x2964305857f1756 0x30441b281cd10f2 0x2e41e384a49823))) (q (q (w 0xf1e58b84390016 0x2672609c32f1671 0xc4c5614c15931a 0x102c4e4857f0c7e) (w 0x614608811714b2 0x21e40f88883181e 0x19b43c241cd839a 0x12941dc871283e3)) (q (w 0x277c51847138946 0xbec3fb86d10982 0xa34389810b026a 0x1c4e43e834310da) (w 0x13040c181350fed 0x30c1f384e500c2 0x26043c689e313be 0x1c4a52cc3791662))))))) (q (q (q (q (w 0x206452c887f1726 0x106438c4713839a 0x284c26084650fee 0x1c661bc89f1160a) (w 0x2b0e1b2887d15a1 0x222438981cd0a9e 0x1c4e40c8ba9110a 0x15ac20980990b79)) (q (w 0x2d1c0bf84a50772 0x13043fb4ba98a8a 0x277c3ec84e50346 0x21fc38c898108f2) (w 0x21e40e683dd1752 0x73238cc8891032 0x1c4c38c854f1586 0x1502389c879039a))) (q (q (w 0x18b42d785b3040a 0x128c27784190b92 0x4d4351875314b2 0x1fdc42586f30346) (w 0x11d426084bd0fb2 0x139c272847908de 0x26043bd8a6d13be 0x1c4c44189f11662)) (q (w 0x734308887110f6 0x22242ad881910f2 0x38c4fa4713910a 0xf0c1f280610306) (w 0x4d425184a50742 0x66c0cf87f70fb2 0x1c6659889e3030a 0x1c4e40c88790e26)))) (q (q (q (w 0xa342ba821905f1 0x2e64437886d0afe 0x20645c9833f0686 0x27d627c8b3b13f2) (w 0x21a561c54b15a1 0x21d2357c69d0d5e 0x83431347138e26 0x180c1268b391733)) (q (w 0x2aa42a2863f0b7a 0x152c5694ba98b2a 0x2bb420c836d0b9a 0xc643fb4ad38946) (w 0x2b4c085813505f6 0x2cec3bd89f916ca 0x21bc436828d13e2 0x206443e833f0686))) (w 0x1be44254ad3839a 0xde41e68aed8766 0x303e22287ab08ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(29,1094505017351143598),(62,932340789974671393),(64,11585118278274758623261),(65,113810124980367),(67,1342130966025822218),(69,1441214009541132305),(139,133605763907758),(155,707150362641645626),(157,316950432973840415854866948125),(162,100953866267527502365319242),(170,1094503916161794222),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,1116988373690204239),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(248,13761721467540317995042),(252,819750800968704134),(253,1035927981128999046),(256,7302553858654636807934968194465862),(267,70124486732194071539032209),(271,1342104577746755594),(272,13872496542763753201752),(278,8966176068551625236614),(279,837765199746654346),(280,1053944579064430763),(281,1053944578930204810),(321,1080963428250878096),(329,11289920813158069854226),(330,11289920815357093109778),(337,837769598330101906),(338,1089973376620331187),(339,1089973376486105234),(340,1089973376620322962),(367,6789203555527439859766),(376,136351858475181),(383,86441664446133808216096785),(432,14794739153262386675778),(448,12027736546106405347334),(449,12027736550504451858438),(454,4722929494952654913584),(471,12175256455500821782538),(472,12175328513094859710474),(473,827043686533885362014251483206),(483,8929278094398979686604),(500,232756606401022273084432007182),(532,12470404365078758055954),(533,12470512451469814947858),(534,12470512453668838203410),(557,36574286205933822939684914),(560,3039591),(584,20771479616325677961960456857401491490),(596,8707921672962785788108),(609,2028478672963555933725056765018140),(631,194620672491619),(632,194621209395299),(633,16242262243),(635,15705358563),(636,16242229475),(637,130307832815788),(647,916177787583101432530488442964),(657,133056142303399),(667,465545327549641549699088304010208299548742),(671,13282160193960348811304),(672,13282196222757367775272),(673,13282196226605859799080),(682,1080992019110232232),(683,74962293209726508034556072),(684,1117024664621220008),(711,13429734148749316948012),(712,2515288693821595292415957181939756),(713,13429788193594314162220),(723,1080994218401956012),(724,1135037413930401964),(725,1135039063399170220),(759,13724918087124272185396),(760,13724936101522781667380),(761,13724936103172250435636),(772,1135043461982863540),(773,1139547061408858324),(774,1135041812513849524),(775,1135043461982617780),(800,4722929496601049923644),(803,28992077918),(814,14351864145614343323654),(815,1035941727305842822),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,2312442300355490579888528234397714),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,9298275992726473170974),(824,3449143),(825,3023169),(826,3514655),(827,3547451),(828,136905574195431),(832,3481873),(833,3186967),(834,3514649),(835,3547417),(838,3318043),(839,3383583),(843,1013422079767593088),(844,3547423),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,8966176086145489240238),(849,3187043),(850,139104933011640),(851,3186983),(854,3186987),(855,262473513392650549699564290058),(857,3350827),(859,3186995),(860,98967590600790),(861,11326598117525976858630),(862,3350835),(863,3383607),(865,316941969976585239749042847766),(866,576522881959002206),(868,3547447),(869,2596448045819238029366478682644505),(870,4722789854223926706202),(873,1135043461982617785),(875,711649014735487006),(881,3547457),(882,3187015),(883,2028448957264014187361744988487686),(884,3252579),(885,14647165200672710262850),(886,3318099),(887,576512434652135494),(888,15052993570294320398402),(889,14942313105852063088706),(892,3187019),(895,2914900833214291722257),(898,119860996235443),(899,136904768413865),(901,3187027),(903,1035908187906162790),(905,41875590792248460091197267065013133342),(906,837771247731761298),(908,4766908527189489340553903532007457),(910,12728703817006916894786),(912,4722789871818260496410),(913,2941263),(915,1292566082363998234),(920,1089951383434608754),(922,1085496717980950733),(925,3514715),(926,1080944184179867760),(928,1116972981198831736),(929,175930249535536),(932,130307430449352),(933,38690238436166247409057884),(934,193520556769311),(935,15033811073),(936,8080619755874579914785),(939,3023211),(940,3416427),(941,3481963),(945,2271899778577775247328590166507564),(947,10551929453568162258970),(949,13651153631026661179442),(951,14697521227),(952,13577587343758350753895),(953,9334903777290224918555),(955,15237533085669964701778),(956,38690090808156714751541270),(957,3449203),(963,4722762847470307696671),(965,1693419988130209817),(966,66193411413770015991185430),(967,623993417178057513059625566343),(968,139104530301141),(969,9150593969139640385568),(970,122408203798455938494070850),(972,708167898059727413310809956374),(973,100949254004975754705297487),(974,57494040027610030316928122996459798619),(975,13208413754460270772294),(977,10551947470165694996502),(978,12765709902292852490266),(979,576514084926357536),(980,36574286196931022469922886),(981,12322888965331752706122),(982,23019389022),(983,16912859265),(1035,8412526043962317013138),(1053,12987016787982040104992),(1055,819735405792378934),(1057,837749804301860922),(1059,927821796849270862),(1061,14315123807345938333762),(1063,981864992377716826),(1065,1008886590141939808),(1067,1414199006430904346),(1069,69822329082286605218234503),(1071,16644423809),(1073,1441222253462421533),(1075,20106703344301110340738612848971055138),(1077,1135006073687965820),(1190,95667176218673),(1191,1504255607157899334),(1192,196819561537603),(1193,196819561537571),(1194,113813011112078),(1195,21542994014),(1196,3383655),(1197,2629919),(1198,9150621011627119288416),(1199,576512433376854048),(1200,262466865186225991416331452422),(1201,708176663915671796788658708502),(1202,38689094431744367366684686),(1203,3449209),(1204,3088705),(1205,1445725857251229800),(1206,103366625961301253300871193),(1207,139104932765884),(1208,8264979067335235330075),(1209,1094503917638443206),(1210,3088737),(1211,13909421545661928243232),(1212,38690090862204860699967520),(1213,38689205292383033905905686),(1214,2028466290842674116885172300431366),(1215,38689205292352794718846998),(1216,28723642462),(1217,23287824478),(1218,38689094571355955815202833),(1219,4722789838828884639758),(1220,27717009502),(1221,25301090398),(1222,1441290977570365472),(1223,5801385696703180876570825733652504),(1224,23690477662),(1225,576514084926324768),(1226,4722789853673566847002),(1227,2028466291749516060052333485178886),(1228,3383611),(1229,986383986577334406),(1230,576527280542302296),(1231,3481959),(1232,1914086473058533414),(1233,9003105606939157627091),(1234,76473265796096880548749403),(1235,129207314825423),(1236,74962256293719262832951494),(1237,3383667),(1238,1139547611097473208),(1239,1026937277166223505),(1240,125358554341521),(1241,576512433041326102),(1242,113813010628679),(1243,86441775180671684450902047),(1244,1080949679992578107),(1245,96722109052218387995254816),(1246,1058439931279917086),(1247,86441664500191847218667534),(1248,123154966257695),(1249,86441553801710807428620317),(1250,226507985649696),(1251,1094477525801844870),(1252,6420115526373593677918),(1253,100616991678497),(1254,14020088512500382261301),(1255,1896085819988279400),(1256,139104596893867),(1257,2629947),(1258,4612122900030191648799),(1259,1139543212648317130),(1260,5940563246797531381790),(1261,80273610948694),(1262,3121523),(1263,3514721),(1264,2892097),(1265,3481935),(1266,138549069357086),(1267,123155906568222),(1268,123155503915032),(1269,3514703),(1270,4722929496600915443744),(1271,14631026783),(1272,28186771550),(1273,120410416455834),(1274,40213913808255574365247450051523608606),(1275,2842939),(1276,3416379),(1277,2580767),(1278,123157785616442),(1279,16913268865),(1280,123159933100122),(1281,125359426797775),(1282,138549069316191),(1283,13825720415),(1284,544999332492312608),(1285,2629943),(1286,176475307556886),(1287,94909679945351480543248443),(1288,2072805),(1289,3449175),(1290,2810143),(1291,232759326963731751916523438102),(1292,3383639),(1293,3088727),(1294,2547999),(1295,1117015865104736310),(1296,2892119),(1297,3416445),(1298,15033679967),(1299,9335174029561348923596),(1300,2596428236361126785956443994079302),(1301,18136064257745605194104854),(1302,1139547611231699122),(1303,1094504467595583658),(1304,12987084341976316436512),(1305,3383631),(1306,70375052902432),(1307,3416411),(1308,136350046101534),(1309,11584825526706189361181),(1310,16644055126),(1311,139104933011688),(1312,2744607),(1313,1414162721943052317),(1314,136355549806721),(1315,16644833409),(1316,1085494517078286505),(1317,95663618760731),(1318,11678236767),(1319,15369224287),(1320,133605831123122),(1321,125358554308808),(1322,120410617798795),(1323,138548934582331),(1324,2442168462354265342944462522641804480934961184),(1325,13208413754460270542886),(1326,136350046027871),(1327,95667310641286),(1328,8633787858466026315806),(1329,8929278060856559296542),(1330,8634085096041432768608),(1331,8265123215508995563547),(1332,8670987641972487217325),(1333,2068998919981883390543564107759622),(1334,3481969),(1335,136351119581273),(1336,129206173802669),(1337,138554573168812),(1338,131956429463696),(1339,3383659),(1340,120410080493651),(1341,3039547),(1342,128657491845258),(1343,3121515),(1344,3039601),(1345,3039543),(1346,15200693644017011581016),(1347,3121529),(1348,4722636731286236168218),(1349,16616688732438838669006218255830958086),(1350,2028404384168011861222355525255174),(1351,1657395039200706577),(1352,1085492868750631116),(1353,3416435),(1354,114852675792889122835365948),(1355,1139544311555596466),(1356,129207784136843),(1357,1058466322848465038),(1358,72846488503903778604712080),(1359,37783396492989189209940023),(1360,13872528070709923864664),(1361,1139543212648317098),(1362,916185046192427001450292985930),(1363,13577380167729594327144),(1364,139104597450987),(1365,176475307655190),(1366,4722636729087212912662),(1367,16980082805),(1368,16980476085),(1369,11585073225236054728730),(1370,134706416476306),(1371,86444616281004057234194446),(1372,16980082797),(1373,1950091627960090666),(1374,123617277192007761833295906),(1375,2028463814962558657141726528421898),(1376,9298086821201158496334),(1377,76171514204268464082419913),(1378,114852675792884724251983932),(1379,13208990287230585815110),(1380,8966176093291911954534),(1381,13577380167729594327088),(1382,3449191),(1383,851282596235452572),(1384,9298280542513307353300),(1385,42041602304949315881645575467583528990),(1386,833265998635532440),(1387,9187577558973267345608),(1388,1914089222441615402),(1389,1630433372470599754),(1390,139104933011692),(1391,132506453811412),(1392,1135044011537268948),(1393,16980475965),(1394,13825851487),(1395,136905573720243),(1396,14631157855),(1397,11677417502),(1398,454634856505791657618867495018493681123394),(1399,133605361361050),(1400,1139544862251368652),(1401,16712106153),(1402,4722614208340162773014),(1403,783695061149261857),(1404,139104932954325),(1405,13577380167729594302541),(1406,10551929440923711389721),(1407,2842911),(1408,309513421755047010233657466894),(1409,4722929499351238295640),(1410,4722803383716721393696),(1411,7383693401798483610300883088785451),(1412,38689574254288856049926223),(1413,563003285842837578),(1414,1121529914053157077),(1415,136904701657257),(1416,15503794342),(1417,1099011915513651410),(1418,1292566082363932698),(1419,1053962723422486732),(1420,28411786127989469291397134),(1421,500916914270852574214111104530214036242498),(1422,76171182131347190535807180),(1423,1080987619922919581),(1424,1612413468148555846),(1425,14698561563),(1426,2596457946921700691196017059119164),(1427,4103511361706986564570592505292030714340507714),(1428,13356005721448725102666),(1429,594281947437473454887581499466),(1430,16617114724944771795730637837180223498),(1431,1049409089505689694),(1432,28455207006),(1433,8560329705973794537671),(1434,70375052804128),(1435,86441664356061815668711446),(1436,98967724851368),(1437,27918336094),(1438,11806699922029626261617),(1439,1441290984818212896),(1440,1139539913509281994),(1441,1139539913509298381),(1442,13577380161132188983369),(1443,1044962122311254216),(1444,175932666019900),(1445,95667176087585),(1446,12507189738243388162054),(1447,4722789864670293966862),(1448,14610325769466728251436),(1449,4722789838828884672534),(1450,157783609982998),(1451,284754620969361923283903266838),(1452,129207314825421),(1453,38689094571355955815170065),(1454,1396163716932059167),(1455,1099011914909294775),(1456,232759326963785795112051851278),(1457,95667981393953),(1458,1139547610694721710),(1459,15200693630821596856352),(1460,1630361895557636173),(1461,1121523315976364201),(1462,86441553801698162977775641),(1463,38689094625413994817773590),(1464,9187564043226314293448),(1465,132506990485680),(1466,4722789854223926640666),(1467,25569525854),(1468,4722929496601989464156),(1469,8043708269824413597895),(1470,594281947437473454887313047612),(1471,95668115611681),(1472,1878060425422848074),(1473,12987084341976450695199),(1474,15200693630821596889176),(1475,157788509012000),(1476,14698496027),(1477,14698102867),(1478,14697521179),(1479,136905574195437),(1480,1098995421160906905),(1481,95665900724254),(1482,576514084926357592),(1483,3514711),(1484,136904768364713),(1485,4722929484504072847392),(1486,1040455772629418119),(1487,13577943183104964173928),(1488,2271889873848535090615370251567138),(1489,13208332681418425622535),(1490,129207784521837),(1491,76171477315282266889027794),(1492,9335174030111171993774),(1493,132506252066944),(1494,139102516830396),(1495,94904698711896048877920306),(1496,9150368757270354575452),(1497,76171182140359338062610634),(1498,576522881690107936),(1499,827042477460491792596377092168),(1500,34155659533212748443992081),(1501,104576695506072249255059485),(1502,1666466560019808338),(1503,1666466567536140370),(1504,13318999627365622546498),(1505,76473450479738995181469900),(1506,139104664518837),(1507,1666447868389384242),(1508,3039579),(1509,1085494518957547718),(1510,837765198873780275),(1511,175933739761696),(1512,258938448185555096604047474140956459503756805520506914),(1513,856725842479827993193997885522),(1514,76171477315286115515252910),(1515,8892141388779387945105),(1516,13318999609771288756258),(1517,9335137999114055860430),(1518,95667712958497),(1519,1441222256012787737),(1520,9297942728006134079549),(1521,12987084341976450662425),(1522,1094504467595583690),(1523,56831271384801554034188340985368010822),(1524,8966176086145422131374),(1525,129207314636939),(1526,2515266406971510306941989988876316),(1527,12322848430735546228806),(1528,8296332500252447499213750187253778),(1529,9334903777295661858973),(1530,76171292834334579537559726),(1531,3813882065134348640283395988509286263723409442),(1532,8080457604843490779166),(1533,1058470171944501387),(1534,127008761258150),(1535,1089991520575709386),(1536,133056679338189),(1537,8043735295270669877451),(1538,136128068501605072126751667825461470355474),(1539,103366958029716727928602703),(1540,258939178769107283199957075415124566424732811810586655),(1541,13651576987533643243570),(1542,14698102859),(1543,3724368744994027469424911262669225794040619074),(1545,9334903784443024359592),(1546,96723400198198910075469856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b4146831905f5 0x304619f834310de 0x13942738c0f10e9 0x2cc44c089e313be) (w 0x21c443d8ad310fe 0x1c642ad8877110a 0x21e438988771032 0x16a42de471390ee)) (q (w 0x12940ea820707a6 0xd0c017899b03f2 0x1c662a285250a4e 0x12f44cdcbc10a81) (w 0x139c10283950972 0x277c2d785b309ca 0x2b4e598898114da 0x2f0638c88830b02))) (q (q (w 0xa3417d8b8d0b9d 0xcfc1a1886f10da 0x158a60bc8191726 0x10641d085c90c5a) (w 0x1fdc09a84a3094a 0x27e460b4c198982 0x13b44f88b3b0ef6 0x78c1674c1b90fe)) (q (w 0x18cc43685c3183b 0x2e4c1a18c170a4e 0x16bc2978b939032 0x1dec4fc8a2314da) (w 0x27c459d8b310ce2 0x1c6444088830b02 0x306c4448819039a 0x21dc44288891102)))) (q (q (q (w 0x7e260bc71309e6 0xcfc5e64c1b805e 0x10641d08aa4979b 0x1492552c4a3094a) (w 0x172a60dc5271836 0x18fc2f08313175e 0x220c2d7857f0c72 0x21bc60d852f0a8a)) (q (w 0xcfc1a18bcd161e 0x2cc43bd89f914da 0x73444289f11676 0x4d460887f6975f) (w 0x27e43ac8aa50216 0x13b44f88b3b0ef6 0x13cc4428baf10fe 0x206460b88771102))) (q (q (w 0x112c56847138e26 0x306a5d7c5450cf2 0x149c587862705b6 0x8345eb8412982f) (w 0x127c2b58bd78b7a 0x2ebc1b283690c0a 0x305c33c8ad10c4e 0x7341ee887d0a8a)) (q (w 0x7dc147886c983f 0x2742128a5f0b9e 0x212c351865d09de 0x10f4296887506e2) (w 0xdb41b7801b00d2 0xee41e1894f07ca 0x2bec2bf85730742 0x305c297854b0b5e))))) (q (q (q (q (w 0x20e4438887b10fa 0x21ba610c50d0ab6 0x3442e787990522 0x10f4425865d084a) (w 0xdb41b8801b00d2 0xee443a894f07ca 0x21f424f84a30742 0x1e6641c887110f6)) (q (w 0x10642e4862d1705 0x152c2d78afb0f32 0x27c43bd81cd0a5e 0x19d45988a6d13c6) (w 0x2e0e275898113be 0x11543cc84bd1729 0x172424f83a1129e 0xd942f0844b10ea))) (q (q (w 0x13ac5c18ad10c3e 0x22140e6887d1842 0x278c4f8877b1112 0x260433a8b3114da) (w 0x1e6643c8c1f1106 0x2e0e21280d108d9 0x139260fc5970ae5 0xf9c0b684e7181e)) (q (w 0x278c2ad83790f1a 0x21d44c089df1662 0x21ec3cc887f0f1b 0x21dc389887910e2) (w 0x3086029822e8f33 0x1382611c54b0a49 0x3082612c4b908de 0x153c568430d861a)))) (q (q (q (w 0xc6c1a74c2186ca 0x2efe5df861e984f 0xdb422a854b182e 0x30a61d083b907c2) (w 0x1d325ffcbff093d 0x21f443a8bff1852 0xafc59c4c29910a 0x30a65b28c289857)) (q (w 0x30b62ce8a710c7d 0x189c30182ed1671 0x1f6458d852f0c3e 0x139c222847908ea) (w 0x18ac438887b09ca 0x278c4ef8c28985f 0x27c459889810ef6 0x2ef430f4c29839a))) (q (q (w 0x30b4186857c9863 0x21c443d878c861b 0x21e4614887f10ee 0x1e363cc88770e26) (w 0x2d1a3cccbcf16e5 0x2b4a614c5451842 0x1844438887b032a 0x8144cd4c338a1a)) (q (w 0x16bc2d983951337 0x30de09c84a2986b 0x30a444185811865 0x73444483dd10fa) (w 0x30e618d83509853 0x30a644084f31851 0x187c1b4844b162d 0x21d261dc87d15a2)))))) (q (q (q (q (q (w 0x30fe28a8c3d86f2 0x7341ee8c3b0a5e 0x21fc4f88acd09da 0x220444288791852) (w 0x30a63c6871310ee 0xf8261dc545182d 0x263a620c37913d6 0xe84253810b15fa)) (q (w 0x17842e484191882 0x145429786270c3e 0x73443a867506f2 0x27c43bd8acd1302) (w 0x263e43f819509da 0x2cda620c1cd1876 0xcbc4a7886f08ba 0x180c5ff8b390742))) (q (q (w 0x18e431f8bed0c02 0x15342d7857f0b06 0x18ac438887b0a5e 0x21d423a844510ee) (w 0xf1c2d28b3e9887 0xb0c17686011672 0xf7462186270c3e 0x73443b88810e26)) (q (w 0x21e443a84790fb2 0x27ac33a87690db2 0x220c27384e51302 0x1c4c2798c291882) (w 0x2624399888510ee 0x65443c878d1102 0x22144c788790e26 0x1e34440871310f2)))) (q (q (q (w 0xb8c31045a590ee 0x19a435547138c06 0xee45a041e983d2 0x1674197863e8f1b) (w 0x180c196863c931f 0x2d0635481ea967f 0x2b42186c30d0949 0x1a5a614c365073a)) (q (w 0x21dc43e8c291802 0x2ffa620c1cd0b4a 0x1a5c1f083650742 0x310e43a8c0106f2) (w 0x1a5c1b48b2f15a1 0x16040e6887d1852 0x220c4448c411102 0x87a597c5a51756))) (q (q (w 0x310633286ad8d5a 0xbba622cc0110ed 0x189c1a181ab0412 0x19c3018b111032) (w 0x310c1f2863910fe 0x26044e489eb0afe 0x220c2748bff0742 0x1ee41ce83651756)) (q (w 0x2cbc62286970816 0x27262d28877039a 0xda4597c3d317fd 0x1dec2e44c4390ee) (w 0xd941e34c4593e2 0xf744e48c430d2e 0x25922d2c8770b4a 0x14bc29249c980ce))))) (q (q (q (q (w 0x13bc5e685ce9887 0x1d144fa855b0a1a 0x2c2c3bd83a30de6 0x1084438887b13e2) (w 0x12bc5ca846f08ea 0x27d640c88850b4a 0x125c1bd811f12f9 0x27d45cb873b1812)) (q (w 0x20e443d89811616 0x2e5423784750842 0x22142d28889095e 0x11b24fac87510f2) (w 0x29c4be837b17e2 0x20e428684ef0b9e 0x1bcc3a286f10842 0x3026438887b0746))) (q (q (w 0x18fa623cb0f1671 0x2ef2624c59d066a 0x14bc3a2861f09de 0x2f9c1b88b1b0de6) (w 0x1fdc6248c2f09be 0x21ec25684ab0962 0x1434315855b10e2 0x2c6e5d488830842)) (q (w 0x125423a846f1811 0x1dec58d8b95092e 0x1da44f58b970e76 0x26244c089f10e66) (w 0x22142d281cd0842 0x2c6e4fa88790ab6 0x172459c84eb161d 0x2fca5dec5e10c06)))) (q (q (q (w 0x21d25f3c63d15e6 0x17845f34b1b9636 0x1bc45f880a30b9a 0xde4232846d08ea) (w 0x20e4438887b0842 0x12c43fb84ab095a 0x15445cc85bc97cf 0xd40834b998b2a)) (q (w 0x2f9c43a4bf385da 0x21e425887f71892 0x2e5c4f589f5039a 0x16944f8877b1302) (w 0x27d658d887f110a 0x2841d18bf10de1 0x1254236847508de 0x10841bc8b95092e))) (q (q (w 0x27ac41c887110f6 0x16944c0873b172e 0x180c59c40a1910a 0x15cc1e984a897cf) (w 0x2f72625c5951813 0x180c626cb3905da 0x16bc297861f0c4e 0x1fda627c57f0b3a)) (q (w 0x28443a4c519892 0x21e458d887f13ea 0x1a5a4facbab0143 0x2fc258dc36506d2) (w 0x1bcc1b8846d0146 0x7a2629c7450e8e 0x7fc00e82cd0752 0x11b428c83e10146))))))) (q (q (q (q (q (q (w 0x173462984ef06f2 0x16d42d7862d0b92 0x20e4438887b0966 0xf9a0f4cafb0842) (w 0x19741b8846d002e 0x9b413486650922 0x17a405385b50b5e 0x13ac2e485cf0bce)) (q (w 0x20e4438887b0ae6 0x12541d08497008a 0x2b0c34b83d90842 0x2b343bd81e90e76) (w 0x26044f58b9713e2 0x2b4429789890ed2 0x27d44418b1b10fa 0x156c05081cd1112))) (q (q (w 0x16ba2f3c8850b4a 0xe842f384f9174a 0x2b343bd81e9092a 0x1da44f58b970e76) (w 0x14bc4c4898113e2 0x21f44fa8ad11106 0x28458d81cd0ab6 0x169444284211112)) (q (w 0x179e27c857283d3 0x15d20f4c1e910e9 0x2ef42e4824709d6 0x166c31f86390bc2) (w 0x13ac25449f58d2e 0x17845de85c90b3a 0x27d41b1854b0c3e 0x12341ee89f10ef6)))) (q (q (q (w 0x10840f481cd0142 0x21b24fac5a5110a 0xb8c561c7d9019a 0x2e96301862305d6) (w 0x167434b85531671 0xb3416f4bbd8b36 0x178430e85cd050a 0x15ea166c1e30186)) (q (w 0xb3431c42df8742 0x14642108ba5177a 0xbb456142cd8a5e 0xe8424d461d85ce) (w 0x1fdc437857b0236 0x18fc624898f048e 0x189c30e8b390b3a 0x11b41668421174a))) (q (q (w 0x2e5c39d8acd0ef6 0x13e41bc898113e2 0x169421089f510fe 0x7a40e680a1110a) (w 0x17043a540a190ea 0xe9c4418b2b0b02 0x22142d284af1612 0x161c37341e99102)) (q (w 0x158c1be83730086 0x21fc27685150ad2 0x1d643d281e90a8a 0x107c213873b159a) (w 0x2c244c089f11676 0x73441c887110f6 0x12bc44083a7110a 0x220a0f4c52f0b4a))))) (q (q (q (q (w 0x18c42bf858117ae 0xd941b485e10c0a 0x1e5c568861f0c4e 0x7341ee887d1312) (w 0x7a42d284af1102 0x7a605088791112 0xb3619983351671 0xdce25887f70c7e)) (q (w 0x2e54210839117a1 0x16bc2bf83731612 0x15142a68883129e 0x73441c88710a1a) (w 0x14bc0f48879074e 0x1cec4f589890ed2 0x169405088811302 0x13b461f441f910a))) (q (q (w 0x27c4566841f10fe 0x14bc0508881110a 0x15ee2d18c46883f 0x16cc2d783931335) (w 0x15fc2bd8883129e 0x1434308887110f6 0xdcc10485288af7 0x180c2bd894f06de)) (q (w 0x12ac256861f0c4e 0xba45ef87d886e7 0x172c179828d10da 0x21bc30f86270bc2) (w 0x158c2b4857f134a 0x1d641b9887f09da 0x1b643b489eb0ef6 0x26244c089f11676)))) (q (q (q (w 0x22041d384f3110a 0x7a443c85a50142 0x5121b9c41f039a 0xe9c279898113d6) (w 0x107c2d280a11102 0x1dcc525812a828b 0x87c35883110d1a 0x172c14282f710de)) (q (w 0x8f4021861f0bc2 0x158c2b4810b0432 0x1dec3ac84270932 0x27c459d8b090e76) (w 0x51443f84ed1302 0x7340f4841f06e6 0x28444083a7110a 0x1604362412b8b4a))) (q (q (w 0x16d4202894c828b 0x26243b4812b0d2e 0x14bc2a2854b1106 0x2842798c17039a) (w 0x30f4377412b839a 0x22041d3812b10fe 0x3142050c5a50142 0x2a4c59d412b8962)) (q (w 0x1eb42108c0683d3 0xc465878c1a85ef 0xdce2a58be917e9 0x1fda20fc4350bbd) (w 0x14a6258863d059a 0x18ea2bdc2530c79 0xb345b145878afe 0x17bc1af85408b4b)))))) (q (q (q (q (q (w 0xb5c18582a286bf 0xb5e2ee82b7016e 0x127a30ec0c902ed 0x11e45f1468d87aa) (w 0x2fda362c2e90fb2 0x2e544f58b970972 0x2fda377c3791302 0x12bc5c2474b984a)) (q (w 0x22042bf879c8ee7 0x1da439d8aa70b5e 0x15144c489811106 0x2840e683dd0a5e) (w 0x2f723d2c879095e 0x13923d6cb3905d6 0x2f4a4cdc5b50692 0x27d60aa84190ba2))) (q (q (w 0x12bc4fa8af70f31 0xe8c37947998142 0x119424a847508de 0x13c42ec87450832) (w 0x292e27585bf0ab6 0x2b0e4c089eb0f35 0x220a4fac54f13e9 0x18d42bf89f51336)) (q (w 0x220452585e10c62 0x2b341bc85151586 0x1da43cb8b970e76 0x26044f8887f0e66) (w 0x21ec29787a51312 0x12bc0e680a110e2 0x187c0e647a590f2 0xc9429a84909337)))) (q (q (q (w 0x1bcc3a284f10a2a 0x2e542c58c2508ea 0x21c443d87991106 0x1ccc36c85bf1072) (w 0x156c31a89f1159a 0x2843ce887f06f2 0x266c2f086310afe 0x12bc4c487970f4a)) (q (w 0xf744c0873b10f2 0x1dcc22a83e08f33 0x1e6444083a71612 0x12bc4c4898113d6) (w 0x1dce444887510f2 0x1a841bc8b210e69 0x14bc2a2854f10fe 0xde41b9887e8f33))) (q (q (w 0x11d437586fb0766 0x220c5ca8afb184a 0x21c443d855b0f32 0x21dc4448879039a) (w 0x1da439980a10ee6 0x2b344c089eb1312 0x1e76297887513e2 0xba443680d317e1)) (q (w 0x11e41e586f10fb2 0x11b41b6847508de 0x176420c842f08ca 0x21c443d887d0c46) (w 0x21dc43c81cd1072 0x1e961bc80a10ee6 0x1784318855d07c1 0x13dc1bc85150f4a))))) (q (q (q (q (w 0x220c2a2854f10fe 0x14bc3ce8881154e 0x1e5c3b48889039a 0x26045cb89eb1312) (w 0x1e7643a89f1159a 0x266e1b783791591 0x18d44448af709c9 0x1e5c3ce861f0bc2)) (q (w 0x21e40e689890e66 0x303c377479d9112 0x2a9c440837310fe 0x20e4438887b0b5a) (w 0x1da444488790b7e 0x21d44c089eb1312 0x1dcc43b81cd0f3a 0x29621b9c52f0142))) (q (q (w 0x1ee4033881917c2 0x15743ec8633080e 0xf841f3847909be 0x16fc41c887117ee) (w 0x145444084b90f2e 0xdb443c88890bc2 0x14bc1bc87a50bee 0x27c4566879909ee)) (q (w 0x1e7443a854510fe 0x26244c089eb172e 0x153c050877310ee 0x21f40e683731106) (w 0x1bec23a86ea86e7 0x156c4cd83b30a6e 0xece2df887110f6 0x174424f83d3162d)))) (q (q (q (w 0x313443f81d51836 0x21c43a584e706f2 0x21dc2df83dd1072 0xa5229bc6c50bf2) (w 0x7fc16782d301a6 0xd3c18d83250cda 0xbb459c823506a6 0x137c37887d90d7a)) (q (w 0x21b429b847508f2 0x20e4438887b0d8a 0x262439986d90b7e 0x187c2fc89f10ce2) (w 0x21d41b983b30c4e 0x2e5c44484b9097a 0x7343ce898113d6 0xdce05088790ee6))) (q (q (w 0x161a1d9c05d0135 0x1da427285af0b4a 0x168c31d45378e66 0x169615f8c128b0f) (w 0x2b7431e82531855 0xdcc2fa8af30c46 0x17620e6c1cd0142 0x102c59e43739346)) (q (w 0x45c4c486d909d2 0x2eac44180a1039a 0xda45ff40a1839a 0x11c55f4117963a) (w 0x1840418ab6839b 0x17461da8bfe8107 0x1ad2377c24b045d 0x2b5a138c2710d36)))))))) (q (q (q (q (q (q (q (w 0x297a35ac3650c02 0xcda37dc07900e6 0x1be41d8474b857e 0x1743dc46f99096) (w 0x1eb4060815b0342 0x5443118af30fee 0x18dc1b685e10626 0x21f44448c290c62)) (q (w 0x2efa0a8c1850216 0x313c2d785730a5e 0x2ea42ca85e68ee7 0x13940a887731106) (w 0x156c37c83cb079e 0x2214210887110f6 0x220a0a8c0450742 0x179e2978545154e))) (q (q (w 0x179c31386c50621 0x14bc1bf85148bcf 0x1784053861f0cba 0x1dce27685c90b9e) (w 0x17242e782af0be5 0xfe4300836c855f 0x30d444183f30cf2 0x179c44482af0aba)) (q (w 0xd843c0877310fe 0x220427983a51096 0x21c443d887d02a2 0x184405088731072) (w 0x1da4399846f08ea 0x1dec56689890f2e 0x2e5423c87d913e2 0x1cec24a8497008a)))) (q (q (q (w 0x54644284211302 0x21b4146819515d5 0x178431186c50abb 0x21d23b9c5c90b9e) (w 0x2ffa0a8c87902a2 0x112c4d3479996ca 0x1e9623c896c8f3b 0x187c37d851d07dd)) (q (w 0x112c2188a75163a 0x269c5ff8baf06d2 0x21cc43e83bd0f32 0x1e660a888770142) (w 0x1eb631382e90621 0x179a4b6c26d0cd9 0x22044c487330ed2 0x266e513836c8bcf))) (q (q (w 0x266c2e8c3690ba1 0x13cc60b854b0a8a 0x268c2f388889347 0x21f443a879909e6) (w 0x21dc43c80a110e6 0x1e745c745e782a2 0xf646148a7306da 0x15cc2be824b061a)) (q (w 0xc3627c887d077a 0x14da3cccaf906d9 0x15742e545379312 0x187c31385e10d8a) (w 0x1dcc22a85150a5e 0x2b343bd84e509c2 0x13b44c489f10e66 0x21fc43a830d1102))))) (q (q (q (q (w 0x21cc0a888770bce 0x54644288790142 0xe0208bc3bd022d 0x7e2348465003e) (w 0x5460a88bb110f1 0x26d2186c3b7183d 0x42c05c84650106 0xef44d384a50832)) (q (w 0x15764ba84e28107 0x145a2f3c26912d9 0x5ea362c53903ca 0x10cc1b6477381b2) (w 0xe1452f815512db 0x21e24bac87d0712 0x1e141af49b5972a 0x81411f866d0eaa))) (q (q (w 0xd7e15985af0b66 0x27d637987830bdd 0x2fd2525c33f16fd 0xd7c3184a59877a) (w 0x55420c8b0a86bf 0x21dc4ba89730a96 0x29641d083b70782 0xd7a4bac88917ea)) (q (w 0x2df44c487690f2e 0x21ec4ba88810b02 0x143444185bf1072 0x28443988871112) (w 0x25d62fb85d886bf 0x55421b85f715ad 0x284439887d07f6 0x37c0804a59891a)))) (q (q (q (w 0x6543fb8819017a 0x1ee40c280370336 0xfd41b640378342 0x296401b81550866) (w 0x21cc0d087b910fa 0xfd435040378142 0x1ee401b887707f6 0x21cc44384e50342)) (q (w 0x21d423c87d90142 0x5444da835f1322 0x8fc34f403790f2 0x16bc2d987810a6a) (w 0x18c422382b30bde 0x26245be87690f2e 0x21fc01b88810b02 0x20e443d888906be))) (q (q (w 0x220c0a885bf10f2 0x14bc29b4037936a 0x220c43c8af30c3e 0x221c0a880370bea) (w 0xdc3088a6e806f 0x2a4201bc879136a 0x29c32e415187e6 0x1ee40d087a682ab)) (q (w 0x28443988790802 0x2e3c56e4037806e 0x3643d1435f8bea 0x14de0ff8b408a6b) (w 0x1a860d084010f71 0x17723c0c2b90545 0xae431e49918bc2 0x262e4c5861a936b)))))) (q (q (q (q (q (w 0x29b42b28b450399 0x2cec5988b2b0eb2 0x284438887b09da 0x73644088830b02) (w 0xfba4bbc9770c29 0x297c37d8a598712 0x13e405c813d14ea 0xef408b84a517fe)) (q (w 0x139c43c46fb934e 0x29ba539c9890e66 0x160443f8a731866 0x220c37d8881039a) (w 0x12f425c80a110e6 0x13043fb84af10ee 0x22244428879006e 0x1a6450c8082954f))) (q (q (w 0x21e4273873f0e66 0x8ba041c0a110e6 0x13e42b9857d0b32 0x21d40418a6f0cf2) (w 0xdb409f813d0f3a 0xef41f983f9094a 0x21dc26087f710fa 0x21cc43c8037095e)) (q (w 0xf40aa4ab78142 0xdfc2e7898716a6 0x2b34100845508ba 0x13b459d89f11526) (w 0x1bcc3a98c3b10fe 0x11dc53784751096 0x2204279887514e6 0x21ec55385ad156e)))) (q (q (q (w 0x12f425c883910e2 0x22244428879006e 0x20ec23b8ad282ab 0x7342c089890e66) (w 0x2204438887b1106 0xdfe10e85688403 0x2d9c4d58bcd0b99 0x13cc38c88870bc6)) (q (w 0x128c20c88750402 0x21dc09a84a5077a 0x55440c80a110e6 0x12f426087f7110a) (w 0x222401b84af0972 0x2a4c60c420190f2 0x22042768b3b0eb2 0x1fdc09a84a5077a))) (q (q (w 0xdc25788770982 0x1c66050887310f2 0x80423b8bc114dd 0x13cc43a871910fe) (w 0x4d425283bd1102 0x21ec44281551032 0x21dc26087f710e2 0x21e401b8889095e)) (q (w 0x30da0aac0a110e6 0xfec4a64201886a 0x26242c087690b66 0x2204548836d1106) (w 0x128c1de83b5085e 0x21cc444887d094a 0xc7414943b58142 0x19ac01f830105fa))))) (q (q (q (q (w 0x27e406c80d102f2 0x260459d8b530cea 0x297c40c80130d7a 0x4fc09e813510de) (w 0x11d437883b50216 0x16fc43a820114e6 0x12f443b87f702aa 0x222425784c10972)) (q (w 0x21e441c887110f6 0xf04117413f806e 0x4ac4d285730aea 0x1b9400f41558b2a) (w 0x1684305401f9096 0xbb4313429386d2 0x14a235ec54d076b 0x16ba294c12b17ce))) (q (q (w 0x220c4c487691572 0x13cc3d685450a5e 0x1fdc35e82cd0a52 0x14a643c80370962) (w 0x26243998769185d 0x156c09581551106 0x21e409f80a110e6 0x2a4c157412b806e)) (q (w 0x4ac44084ed1676 0x1e0c294887f09f2 0x11d423c86f30fb2 0x1084539847714de) (w 0x21dc25684ab10ea 0xdc43c887110f6 0x4ae442813f0c56 0x20c5ff8b6514dd)))) (q (q (q (w 0x2844398879077a 0x20e43a813f0256 0x29ba0aac3851845 0x21f40418a731346) (w 0x21cc095813f10f2 0x115c5a945298142 0x1e0c60882af1032 0x11dc23a86f317da)) (q (w 0x21e4438887b10ea 0x29cc222848d0c56 0x2a940858b6913f2 0x2a4c09f84ed0eb2) (w 0x20c44080371676 0x4ac442852910fe 0x94c1ec85a68107 0xcda095c6390c7a))) (q (q (w 0xb3417585a504a6 0x2bcc31187d90c7a 0x29bc23c85f515ba 0x4fc0418a7310ea) (w 0x1e1c43a408390f2 0x14bc2928b9306de 0x1da43cb89f90b5e 0x262459d86710ef6)) (q (w 0x2204279858113e2 0x137c4e5886d0df6 0x21dc26087f70106 0x21cc43c8037095e) (w 0x220c44488850142 0x21fc37d81cc827f 0x6843dc8401027e 0x12e404180a110e6))))))) (q (q (q (q (q (q (w 0x1fdc2578877097a 0x21e401b88890982 0x304080413f910a 0xdb42178750839b) (w 0x21f43dc83f507f6 0x13043fb813f0106 0x12bc43b80a110e6 0x68401b88791112)) (q (w 0x11a209fc8790106 0x17845cf42cd8842 0x119400f85cd0726 0x26245cb877b0ed2) (w 0x21d4210898113e2 0x292c436886f051a 0x137c438887b1396 0x221444184ab095a))) (q (q (w 0x4fc01b88770a1a 0x7e05088790106 0x221a294c42108c9 0x220c43e86b51542) (w 0x259c04184df10fe 0xfd41fd836d13e2 0xdc09f8879003e 0x2d2c43e80a110e6)) (q (w 0x169a00fc8790106 0x18e431e803b066a 0xfd41fd836d0bf6 0xdc25887f710fa) (w 0x4fc050887310f2 0x21dc041801f1696 0x28443986a110f2 0x297a00fc8790106)))) (q (q (q (w 0x2fe425280df077e 0xd1c0ca81350306 0x1f6452589cb030a 0x7c0508873033e) (w 0x20c03e88790106 0x1fdc050887310f2 0x7e43c80830336 0x2d8201bc5e31411)) (q (w 0x2a1203ec0cb0842 0x2c6c50140839312 0x7c050887310fa 0x2c62050c7af003f) (w 0x1964441413f8192 0x17f431e45a5803e 0x18042db86388b4f 0x180430f887d15be))) (q (q (w 0x169442f887d15be 0x7e00f874f0142 0x10243008b8f0f31 0x1242050cadf0806) (w 0x17a2d2c5ed0bd6 0x46c24b43d787ae 0x1b9627a89a88d43 0x1bee01580b50385)) (q (w 0x2272098c131107d 0x13d42be47198b02 0x1d464ab87428e9f 0x124629d853d0921) (w 0x1fe2098c1330261 0x19cc56547ad8332 0x474090866a8f5f 0x1f66192834e8f73))))) (q (q (q (q (w 0x20e608f81230cd1 0x20fa41dc315069d 0x2444c800f001a 0x21be12d852a90bf) (w 0x1d3243bc08507dd 0x1044b0487b9442 0x148e2df852290fb 0x21fe25280b9093d)) (q (w 0xda440c1ed0a4d 0x226442f48838636 0x222632d898090bf 0x2536126824f0c7d) (w 0x2eca0fdc20b03f5 0x176a4b0cbe509ea 0x17a4d1c2990bf2 0x26960ae815f04a2))) (q (q (w 0x272e08984d502f1 0x14b2504c3210fe5 0xa342e54a4b83c6 0x29be54085ae94bf) (w 0x22a230c4610b91 0x78c3bc408b8dc6 0x1de6292852d0a5e 0x155e0ea82750aad)) (q (w 0x104a539cb291231 0x19145564a8187a6 0xd4a548c319150b 0xaf41514aa1941a) (w 0x18ca553c5df0bb2 0x28341a74aad8b12 0x2bd2506c6450632 0x1ebc61c4ab78c8a)))) (q (q (q (w 0xd1451247af84de 0x14b410581f8944b 0x65c50641f98a4a 0xc640cc8350941b) (w 0x21e651288789573 0x15ca55fc39d0c4d 0x21d2377c57d0dde 0x21e643c84cb144a)) (q (w 0x1732512c4ed0b91 0x15fc2bc4ac3851a 0x2a4c2e64ac98742 0x2b4e14682ce95a3) (w 0xd6e1ad84fd1519 0x188c57982bf05dd 0x9c014852c95d7 0x2a1e5438632804f))) (q (q (w 0x128a57acaef06d9 0x15142934af7975a 0xa1c18e82f895f7 0x2c862748878863b) (w 0x2ba64f7834515d1 0x205c2ce832f0c75 0x187c38a82b70a0e 0x176405d862315e6)) (q (w 0x15f2595c5f50bb6 0xf9a1eac57507aa 0x3642344b3986f2 0x208408887fe967b) (w 0x4444064b419152 0x15d25a5c8b91062 0xe2c0fc4b618b32 0xea5b1c3c5000a)))))) (q (q (q (q (q (w 0x1c541128575067a 0x2bcc31182b7102e 0x176405d861f0a0e 0x36458c403b8bb6) (w 0x193c32c8944844b 0x187c1ce803a96cb 0x2d9e32b85ae8077 0x2aee18d8abb0c8d)) (q (w 0x87c5bec6690d61 0x340048730843f 0x244214731924e 0x2dfe00788b3001a) (w 0x20ac004800d0dad 0x185a5c2c82b001e 0xf642d44a87950e 0x18625c9c5bd0b53))) (q (q (w 0x2ff41c5455d8aba 0x2e9627a852c973f 0x18e25d4c4f50a4d 0x18fc304457b8af6) (w 0x12bc25888128c13 0x2eb62ca85bc9757 0x237a5d7c3a707c1 0x17d431d4ac19582)) (q (w 0x2ece276889a9763 0xea61d483a3132d 0xdb25dec581105d 0x2e12205c4050816) (w 0x9d45c24bbf8496 0x88c5b04bc184f2 0xf0c09e84a4979b 0x2f4e1b4841297a3)))) (q (q (q (w 0x2aa25ebc3970a49 0x16f25e2c595178a 0x9d440c4bdd8a8a 0x128a5f0c5a316e6) (w 0x2341e280070296 0x29c428f826300a2 0xcd4197824716c2 0x100c31f824d0b7a)) (q (w 0x2b7c30085570896 0x20ac2d188190c72 0x126c210882280a3 0x46c1d389810e76) (w 0x20bc58b882509a6 0x18044198a3900a2 0x100c31c85fb0896 0x207419a87f315be))) (q (q (w 0x168c31f8821065e 0x196c51a40519056 0xc4c0288879104e 0xcd43f987b50332) (w 0x25da028c5a30c7e 0x1784538c82308ee 0xfcc3cc8639106a 0xff441388791056)) (q (w 0x209c32d85bd0a5e 0x1ed40cc805107fa 0x18fc19a87f3049a 0x52a028c5a317c2) (w 0x2f8e24f84a300aa 0x20d42de852f14e1 0x196c3cc86390bc2 0x101c43c88270336))))) (q (q (q (q (w 0x9343f98051081e 0x20ac5f0863f066a 0xcb431d40518b46 0x180c30f432d8c06) (w 0xbb419881b694e3 0x172a5f0c6290c7a 0x208a0f4ca6303d2 0x196c0cf899308f2)) (q (w 0x1f5c56f8879104e 0x2bcc313860105da 0x20ac59f8b850aa2 0x20b414681e897cf) (w 0x82417385271036 0x15445cc862709e6 0x20742fa88330bc2 0x137443c865b17ce))) (q (q (w 0x180457941e995e6 0x7a4413882b15be 0x180c15f863c83d3 0x18ee2ca863a97cf) (w 0x2fa63018be70c45 0x12620f4c1e9170a 0x10341b64bf5874e 0x1c8e391851497f3)) (q (w 0x512230c4610a29 0xccc31e41458c96 0xec57385da980f 0x2d7c01d4c0f8ad6) (w 0x12bc4124b5f89ea 0xa8c00586ee9823 0x2e14609c1ef03da 0x17642ef85f9045a)))) (q (q (q (w 0x2c3c5c24c1789ea 0x307e27a85f91833 0xf04611c3d917c9 0xa5c5b58b849857) (w 0xf0461589611656 0x176c33c80bb0dae 0x307e1c484f5183e 0x2f9436b83b712d9)) (q (w 0x20ac60f824b044e 0x1b5a4b6c3850712 0xf541e0836d0866 0x13d4415896d0afa) (w 0x149a4b6c3850712 0x305c5c28c1f8a9a 0xf541db8be50b3e 0x17642fb85f906da))) (q (q (w 0xe2427a882b12da 0xedc611459f870a 0x1fcc0c2815c876f 0x19dc399808109c6) (w 0x11dc232871b1432 0x19241fe8827095e 0x58a4b6c83712c2 0x46c17c87f30626)) (q (w 0x194459d899513f2 0x20744b685951062 0x86411680530096 0x1b5c1e08be50afa) (w 0x1134219882513de 0xa144118419085e 0x149a4b6c4f514a2 0x8b45c285491826))))))))) (q (q (q (q (q (q (q (q (w 0x2f942be89610496 0x58c3f94c1389ea 0x16ac09d825504a6 0x304a611c8370afe) (w 0x17642ff85fb07d6 0xedc1b68a5112da 0xe241c2859f106a 0xede1b784f51056)) (q (w 0x2e1411781ed173d 0x167e02b83b709ea 0x88c60d83990715 0xa6c14f859f03aa) (w 0xe661db84f5000e 0x167e0ea8341045d 0x15c4b6c3d30789 0x58c5044c13876e))) (q (q (w 0x27e408582f91413 0x9241238b3b132a 0x20dc324859f170a 0x17fc22785fb0546) (w 0xee41b6842f0bb2 0x1b5c1c38a071826 0x13d4415881d0732 0x15c10c8835076e)) (q (w 0xee457a4249850a 0x18fc5d343999056 0xe641e283690e0a 0xc1c4e3830f070e) (w 0xedc27a882b0492 0x10da124c0570ade 0xee4183c38b000e 0x10d436b430f86da)))) (q (q (q (w 0xc3c1b183870952 0x15c12485df14a2 0xedc27a882b0ade 0x10d41e186d68493) (w 0x20622cfcc030733 0xaf42ce8b8503da 0x167c2ec85df174e 0x20ac1b2838717fa)) (q (w 0x9241ea8575076e 0x1c1c5470589ea 0x7545b085589807 0x300c36b878f168e) (w 0x10bc2ec85ff0bf6 0xdb42ba83b70786 0x20ac12483d50e0a 0xf543828b7b09ea))) (q (q (w 0x9261db84f50492 0x9242be822b1031 0x166c5d343c389ea 0xc1e27a836d060e) (w 0xda45f285b712c1 0x1f5c23f8a288e0b 0x84c20c844d020a 0x20c42ac85d90ca2)) (q (w 0xc1c38285950bf6 0xe2c2978023005a 0x20942698823168e 0x20841b784f51056) (w 0x2f942bf8835076e 0x17ec3c740238492 0xda421785d90bfe 0xedc415838b0e92))))) (q (q (q (q (w 0x9242be8be50496 0x129a011c02309ea 0xc1e21a85df016e 0x1f5c1c5c47f0d95) (w 0x106437d80b1020a 0x206c37782a10bbe 0x194410481ef03da 0x16542fe8831170a)) (q (w 0x13d42be8be50496 0xcec37742a18bc2 0x11fc365881b03e6 0x1bec05881050fae) (w 0x2e9c36986490832 0xdcc2f082a1106e 0x281c1e186d7060e 0xe1c1cd8bfd1046))) (q (q (w 0x20d4124802306ca 0x8e1db84f51056 0x2f942be824b1831 0x13d41b183870b3e) (w 0x8c2fc85f7076e 0x2f942a68bbe8163 0xdb41878b4707aa 0xedc27a882b0162)) (q (w 0x2c601185f90bee 0x1534293802f182d 0x13d45f2824b170a 0xa7c36b42498046) (w 0xa862938c1b005e 0xdb41ea83d30491 0x8c2fc85f71056 0x2824319424989ea)))) (q (q (q (w 0x15fc12a82530f2e 0x20c42ba864b1312 0x7541508bcd0446 0x2bc40e8c1909ea) (w 0x281c36b89c7016e 0x177c124854b070e 0x13d42f085f90162 0x2c641b8023076e)) (q (w 0x9262ed82970075 0x2b9c15142a189ea 0x13d42ec85db0176 0xc1c14e803a860f) (w 0x13d405885db0542 0x274451740b18046 0xa5c5b58b850b3a 0x13d42fa8b2b0bb6))) (q (q (w 0x15d4607857c8543 0x8c15080b1044e 0xb64313430789ea 0x17dc1b6854b17fa) (w 0x2e1411383d5060e 0x2c4415829716d6 0xb6627a80230542 0xdb42a5833d0621)) (q (w 0x17e4151822d07aa 0x1427a882b0bee 0x8c15080b10016 0x13d416c803b05b2) (w 0xf542cf422d8046 0x2c400283b70afa 0x29442ef80230542 0x306216cc4f5045a)))))) (q (q (q (q (q (w 0x176c2fc82d9044e 0x8c15080b1045a 0x151c1b6402389ea 0xd8c4b040b18b2e) (w 0x8b62fe80b10ab2 0xa5c2ed8a510bf2 0x89c5f281f9170a 0x20ac00280570456)) (q (w 0x25cc27a852d0416 0x7d436b42278046 0x17642ed822f0176 0x8ba16cc5f91346) (w 0x2ec14c86d703ea 0x8b2183c5d90bb6 0x2e1416c83070bfe 0x82c415824b0ade))) (q (q (w 0x8c4b984f50a5a 0xcec117422d844e 0x27640af430f83e6 0x125408d84af0fe6) (w 0x273c39243118936 0x27bc1c587d70622 0xe6405c88251046 0x20640fa89bd0dae)) (q (w 0x1064324830f1036 0xb1c2fe8ba7106e 0x20d42f085ff058a 0x20ac0ed82d9060e) (w 0x25cc29784f50a5a 0x2f941d082270046 0x216c36b4227845a 0x1c14f81f8845b)))) (q (q (q (w 0x2062116c52d045a 0x82c1138b850446 0x8c4b984f50a5a 0xb161ce8558844f) (w 0x14b410582a10b2a 0x89c2ba802312e6 0xcf415142a189ea 0x2064163c1db03e6)) (q (w 0x15641b2860f0bb6 0x8c4b9852d0416 0xa841ea85ab03b6 0xb6627a82270aea) (w 0x152c1b685f70075 0x89c1ea802312e6 0x308a183c82b09ea 0xa7440e822d00aa))) (q (q (w 0x11345748825060e 0x29442ec82c7085e 0xb642a5836d0bee 0x20c42d5864b03b6) (w 0x8c29689731056 0x15f41d083d50aea 0xa8441b84f5044e 0x11dc0668778845b)) (q (w 0xff408288270fae 0x7e45b1802b0042 0x86411881b0a5a 0x1b5c026805502c5) (w 0x4ec3f9802103ea 0x2074217882513de 0xae415b82bb0bb2 0x17fc32482970532))))) (q (q (q (q (w 0x2c441a8b8514a2 0x8b42a2854716c2 0x82c41582a1106e 0xf5401189730a5a) (w 0x15d42bf857d0742 0x2942010c4f5044e 0x2d840588b850536 0x25cc296820b1056)) (q (w 0x13d411385750046 0x17dc37240b18042 0x152c1b6413b86ca 0x2e142ce813b174e) (w 0x20ac05d829b0bb2 0x8c4b9852d0416 0x13d411383d50aea 0x183a010c0b10042))) (q (q (w 0x16aa09dcb850b3a 0x152c09d81db0bfa 0x842ed8a5106da 0x89c2ba83d50162) (w 0x8c4b9852d0416 0x2cd2010c82b09ea 0x268459840238cb6 0x11fc3ee40b189da)) (q (w 0x11fc3f3413b917a 0x11e448b422788ee 0x1f8a113c2270fde 0xa9a116c8e7090e) (w 0xa5e15e85d50176 0x8b6113822d11e9 0x245214cc9dd0c65 0x17a14ec7ed08f2)))) (q (q (q (w 0x84419405f87b6 0xa9e0c3861c8543 0xb1e28585070c3d 0x209a16cc6b30df9) (w 0xc1e4e087b50342 0xdb2187c0bf0211 0xbac18743118c0e 0xafc0c0815a870f)) (q (w 0x60605f830f0202 0x37e06f80e3107d 0xf5a1ccc24f09f5 0x39406f404d809a) (w 0x3963278c3881bf 0x205a1cdc64b1595 0x192454a43b7801e 0xf5e3258ac48787))) (q (q (w 0xb3227dc4d91679 0x134c3cd42cd89a2 0x167e26a8bba8a0f 0x309217fc4db05fd) (w 0x13544df45ff8996 0x18761b38c208c0f 0x2db2359c4d91705 0x19243ec4187830e)) (q (w 0x1b4e26c87728d97 0xd6a37dc4cf1111 0x195c272435b8382 0x1c9632d8bde8e0b) (w 0x27d235ac36b0d69 0xd5c37c47738a06 0xbde26982f68df3 0x87a3bcc6590f5d))))))) (q (q (q (q (q (q (w 0x65c548421f837a 0x6060d181808f1f 0x2e520d1c6491605 0x193c4f6479b8cae) (w 0x124627f84908f5f 0x16923ecc64f0fb1 0x135403e45a58a02 0x1fb627f886680fb)) (q (w 0x1e4a40bc65312ed 0x1c0754793948a 0x195c5a240e981d2 0x17fe32685fe81d7) (w 0x14a2265c4cb0f49 0x1334382452989a2 0x155e0ee85568e0b 0x2c223cdc4cd0f35))) (q (q (w 0x193c5cd47a589a6 0x216e3278aba9033 0x1b2433c651164d 0x2dfa33fc6630cfe) (w 0x183c2ed48899166 0x1c0a5460f94a2 0x13d45994977800a 0x13b428b49a192e6)) (q (w 0x26f61de84a49347 0x7ee017852103f5 0x15bc02b824b0465 0x26fe02b865e8a43) (w 0x27062938bfd0ab1 0x271e49b85311295 0x15d42b98057045d 0x15065ec8540939f)))) (q (q (q (w 0x27462ba83d50b55 0x1d024ecc3370c79 0x24ac004800d001e 0x27765cf852c9257) (w 0x27b600283c10cbd 0x245447c82cd11cd 0x23cc2f188f693eb 0x28a61d385689413)) (q (w 0x1722548c56d0b79 0x18242c34a958842 0x3c0e446098b46 0x14162828009001a) (w 0x183255dc00f0385 0x8e4620460d8896 0x1a7e34f86d4958b 0x185a36ac5e31145))) (q (q (w 0x22452c4acb8a62 0x43c086866a94b3 0x43e0f789dc821b 0x2b9e3248b770785) (w 0x20ba574c37917ed 0xb42010c8330042 0xa642e54b03851a 0xa66327831b051a)) (q (w 0x42584c6451541 0x247c007800d0012 0x3c00481c48023 0x340048846923f) (w 0x200a423c8d7001e 0x5e43038b278222 0x18862fa86209667 0x2cf646983a711f1))))) (q (q (q (q (w 0x1f8a593c125164d 0x1e9a5a2c0d90192 0x244294b638ca6 0x264a5b5c00d001e) (w 0x4943f94b6d8ca6 0x44c3fd4b778236 0x1f6c065889096ff 0x24345b54b83968a)) (q (w 0x3c004870e96d7 0x1cc2387c91b001a 0x136c1f44731801e 0x246e3258b3087d3) (w 0xa9a5cac0d905a5 0x63c1a74b9b8222 0xbec0218086973f 0xf6c2d54ba785f2))) (q (q (w 0x27fc3018a4687b7 0x27d65cb89f49777 0x1b32561c4211585 0x2efe4118a070222) (w 0xf941bc83a71261 0x193c3a8493187ce 0x2f6610682808ea3 0x2f7e32c86551285)) (q (w 0x2fde17582ed108d 0x2d5e4488b8316ad 0x1bca601c64f0c6d 0xc9455e4c0f8972) (w 0x12f425c86f0957b 0x305e24284e69827 0x2e72607c4bd181d 0x72c0f54b9d83ea)))) (q (q (q (w 0xa34569801d174e 0x30664cc86bf1606 0x25aa60dc01d03d5 0x86418e496b8bc2) (w 0xe442d285ae9843 0x259c3cf86170c36 0x246c4f88a6d133e 0x16422d2c53104da)) (q (w 0x1d6c2b2459187a2 0x309625784e49847 0x183a615c3bd10fd 0x48432e4c2f83b6) (w 0x30d62178a029867 0x28d261bca0713de 0x654267831b0c9e 0x13d40f68c1e9873))) (q (q (w 0x1a7634e8b50983f 0x23925a8c8eb186d 0x30ee0858125094a 0x2d44323867705fa) (w 0x193c2ed85dd0ae2 0x23bc10c88230636 0x4440d88800987b 0x2e7c17e87e309d2)) (q (w 0x262432386d90cee 0x30fe10c831b0c9e 0x281c4f7879d1405 0x239c61e8c3f11d6) (w 0x30f647788231872 0x13a261fc52f0a4d 0x311e3278b499692 0x311a626c2eb0c45)))))) (q (q (q (q (q (w 0xa3417c89990db2 0x30f4448831b11e6 0x8644118c3911ce 0x2f741258b92987b) (w 0x1604611891a988f 0x314620787c0989f 0x262436c834f0322 0x193c62788f118a7)) (q (w 0x315627582190636 0x208c61c88e716a2 0x22ac61e85db0bba 0x14c252843698af) (w 0x76c119800b00ae 0x18ac52885df0c1e 0x159453f863280af 0x281c1fe88f10b02))) (q (q (w 0x193c02b84eb18aa 0x17842ad82190636 0x30f462b8c3911ce 0x2b7a02bc8ab1046) (w 0x280c5034a7f91d6 0x1e5c62cc98918ab 0x29fc47885810c66 0x17dc18d864f11d6)) (q (w 0x208c61c88e700ae 0x315c2f088ab187a 0x133c0ca8a3480af 0xd3c0b7864694ff) (w 0x23cc18d864f1606 0x19dc33886d91122 0xa3417c86cf1332 0x224410c805711e6)))) (q (q (q (w 0x15e41188ab0636 0x2d220b7c18509d1 0x281c367c9890db2 0x208c53f88e707fa) (w 0x274261ec64f0636 0x16943a84c2f985e 0x2d444c845a58c9e 0xef42bc857f150e)) (q (w 0x239c2d28a0713de 0x13d4476853114fe 0x30f44788c2f09d6 0x18ac42488c111ea) (w 0x1696411831b0c9e 0x239c2ee8b5118a5 0x193c18d882314fe 0x26442fb8ade9323))) (q (q (w 0x193c4758a7f11ce 0x187a4c8c8230636 0x2d464758ad7073a 0x1f02617c8eb1405) (w 0x281c3a8826f0816 0x239c5a885f7185e 0xc6c32788eb14fe 0x1d464c888f11046)) (q (w 0x5543cb8a071311 0x29442f0836d0c66 0x13d42bf803b07aa 0x23ac2d28751145e) (w 0x1696477831b0c9e 0x30623a8c6c915a5 0x10c33486ab0d62 0xbe417d801d019e))))) (q (q (q (q (w 0x1afc4cc82cf1606 0x1d443d04991851a 0x2a1c31982990a22 0x193c31588f51412) (w 0xa6644888f30636 0x2624581817305f5 0xc6c32786bf1332 0x15520b9c8f3051a)) (q (w 0x187c5798c29171e 0x5cc3cb86330bc2 0xc6c327862b11d6 0xef44f745558afe) (w 0x155414c4751940e 0x23b427c85750afe 0x26ca14cc8231122 0xffc50386cd02d2))) (q (q (w 0x1b641a781910f82 0x230453f899111ce 0x208c18d864f1092 0x143444888f3051a) (w 0xa662d288ef0532 0x1f022aac3ff0f81 0x29fc47345a584de 0x193c36749918c9e)) (q (w 0x30d42ee46cf8636 0x6442aa4a8791d6 0x18cc3d086e3069e 0x16043278a870bc2) (w 0x27bc18d83fd11e2 0x264441186cf140e 0xa6614c88230636 0x29fc36c8b4911cd)))) (q (q (q (w 0x208c18d864f02e6 0x5a41a741739122 0x262436689b30db2 0x15c14c81728aab) (w 0x13a447340579156 0xa660c2819502e7 0x23944f781250d99 0x294421b46cf9046)) (q (w 0xd1402b47a18bbe 0x26463258c2480af 0x1f8c5c18aab173d 0x35432e4a879122) (w 0x6c461c88e69557 0x8641314b499156 0x2a1a60cc1e316a3 0x2a22543c31b0c9e))) (q (q (w 0x2d24544c8010222 0x15c1428185150e 0x22ac411831b0c9e 0x22ac61c882280af) (w 0x15e1a2805702e6 0x5ce19983350d71 0x18fa543c5491759 0x9940114b498b46)) (q (w 0x309617f88ce8047 0x28d22d3c5a70d71 0x30be473865b10f2 0x8e47388790045) (w 0x17842fa878b11e9 0x23d4116899c8f17 0x8b643c85e10bea 0x30e65a982f51365)))))))) (q (q (q (q (q (q (w 0x239c5cd895b0e49 0x23ba392c31910f2 0x13ac1d0856b0ac6 0xc4c6174c3d8afe) (w 0x315e0d884e898a7 0x315c6174c5398a6 0x1e24102861698b7 0x197459a89890cca)) (q (w 0x33c18a83170242 0x317632a8c3901aa 0xf2c3e089af119d 0x1974379806300d2) (w 0x5e41028665039e 0x1a6424284810c2e 0x2624323899d0f12 0x23ac47488c1166a))) (q (q (w 0x35462e86551092 0x21e44738c39019e 0x195442488e91182 0x316c62b8315062e) (w 0x17842fa85fb11ea 0x314c41188910c7a 0xf2e02b88f71156 0x128a2d3c1730b4d)) (q (w 0x13c24d7c8eb186a 0x1e7c17e85b10abe 0x1d1447683170a62 0x19a41b783890cca) (w 0x18c03280310cba 0x42c09e817513b6 0x26241008a07135e 0xb4447282870516)))) (q (q (q (w 0x26644ac8a6d0f46 0x1b6436f868f0d7e 0x1f0432c88f506a6 0x9dc10788f10c42) (w 0x7f413c8211041a 0x974011894d0b4e 0x23a4460826504b6 0x16fc41188f71092)) (q (w 0x30f431c40319122 0x30ec3c581fd8bb6 0x1a3c53b896702ee 0x239c43c86d90dba) (w 0xc4c116863c841f 0x239c32d820f173e 0x13a2107c7e31706 0x1e8c47284a502ae))) (q (q (w 0x17ec62c425b9046 0x1a3c53b825b03fa 0x2e0c4758b9f0db2 0xc4c411820f0fc6) (w 0x96e2fa8af283fb 0x5cc0fe865511ea 0x30e44ab8b9e83fb 0x157e44887e31706)) (q (w 0x17ec47a865518aa 0x83c0fe863d0bea 0x15c41188f711d6 0x30ba0fec3cb1156) (w 0x83e45588010632 0xd3c36c8c371311 0x22ac400831911d6 0x23d432a81fd0bba))))) (q (q (q (q (w 0x94c19b82bf0c46 0x15c47b863d0c72 0x1f021e5c1fd041e 0x1a3c0da8a03184a) (w 0x19541a786d909d2 0xf2c2fa85fb11ea 0x15c47b88eb041e 0x7f440081110632)) (q (w 0x13a2107c8ab1046 0x19f4036808f036e 0xbf4145803f0cc2 0x136c3c78b090032) (w 0x1a3c4cc82a702ea 0x2124460834b0db2 0x1f8c39281110632 0xbf2036c8231002))) (q (q (w 0x5d450680611832 0xc643478999054e 0x19e427b43cb8222 0x23c42fa8a2d1552) (w 0x2e7c32a865911ea 0x1b413283cb0db2 0x208c40087e30632 0x22ac0fe820f1706)) (q (w 0x208c02b88f71122 0x83e22185f280db 0x8a1e5c6a70cc9 0x315c43c402398ae) (w 0x196c62b88e68b63 0x23cc14685548c43 0x2bcc47a467d9122 0x18f40b9867d0caa)))) (q (q (q (w 0x2a4c0858c0a82e7 0x18843678b3b0d9a 0xa3441181730bc2 0x16c4455889111e6) (w 0x98a0b9c05711ee 0x26540308219183a 0x260433a81250c0e 0x2b4a33ec6470d92)) (q (w 0x864030826303c6 0x128c085899502f2 0x173420c867d11ca 0x191c54986750d92) (w 0x23cc1468b3b1302 0xc4c31e85e10c42 0x22ac2d8802302e6 0x208c02b88f71122))) (q (q (w 0x1694478402380da 0x21e427483fd036a 0x27e459d8bbf06a2 0x44417d89990db2) (w 0x2244479828d1046 0xbfc62845a58632 0x23c41fe88cf0c43 0x169432d865911ce)) (q (w 0x44417d86d10cea 0x208c01188010632 0x224403688f3051a 0x155445540239156) (w 0x208c2d882851122 0xa144118a890046 0x5ca2aac8ab0046 0x23c402b88f706be)))))) (q (q (q (w 0x155432a88f50cb2 0x1b4433a862082e7 0x5cc400811105f6 0x239c47883fd119e) (w 0x22ac2aa865b0cb2 0x5ce01182851046 0x58c32181af00bd 0x2bc0ed82bd02be)) (q (w 0xaa4152800b016e 0x17e12a805e854b 0x2bc0af8163035e 0xa5c553800b016e) (w 0xa9431e863f0ba6 0x5cc18983191002 0x15c47b88ab0046 0xa3403688f28047))) (q (q (w 0x1b644888ab050a 0x22445c18a850abd 0x168c57985a682e7 0xa9647a85f515ba) (w 0x1941ad82b501e1 0x173c3e0826b0122 0x13a420c81b30b9a 0x239411b84a311e6)) (q (w 0xa94085811d0242 0x5dc3d182f90696 0x19d44fc8a930db2 0x1b1c36086bf0d0a) (w 0xb4458c88e711e2 0x5cc32d86550cb2 0x208c5c18a8511ee 0x48c7e31122)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053941280395296874),(15,1425502),(16,1040418382992457758),(17,56221766015139893377417248),(19,127008760782983),(24,2709788296597308374556402124343665040761815062),(27,4612231017210124402720),(29,9187577560622870315190),(38,111611974123661),(40,1139543208487010334),(43,837769597994115158),(47,130301792723082),(54,56221766015139888880836640),(62,284753715345052483775252078606),(64,11585118278274758623261),(65,4722911480553876996184),(67,1342130966025822218),(69,1950120767433998353),(72,30243141913583329164423229351276199968),(80,1139547611097497825),(88,38689869460746878073749542),(111,716156463526002742),(114,1441220604195110944),(116,100066162573463),(117,13577312604388663763017),(134,123615100178952994481725446),(135,8523413688831578546310),(139,76171255940846431783051471),(149,139104597442794),(152,6715331001493094449206),(155,707150362641645626),(157,9150422813659485626426),(159,28411786127989469291421710),(162,563012083009781854),(168,132506453704911),(170,1121523315976560841),(183,1843233),(192,6678437513345541177480),(195,10551947485558790660121),(209,563016481593081944),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,7859033637662579933320),(231,14905419600110310195234),(232,95117554827398),(233,99515601338502),(240,194621209362531),(244,9335174030106943537182),(245,1324114368224616454),(248,13761721467540317995042),(252,8523413684433464967302),(253,128106460790951),(254,4929086102394662696054119331446816),(256,133605360902291),(263,13724936103172250427444),(267,70124486732194071539032209),(271,19949416044135956002979846),(272,13872496542763753201752),(274,28412966742138080511385614),(275,1117015863091470423),(278,76473598089719277935394902),(279,837765199746654346),(280,1053944579064430763),(281,1053944578930204810),(292,9187577560622870315189),(301,139104933011625),(312,277328793864097631546246447120),(321,1080963428250878096),(329,1139547061408899277),(330,11289920815357093109778),(331,134704335896755),(332,5771632671),(334,8929233021562488823895),(336,1058472916629209118),(337,837769598330101906),(339,86441664338046867269173273),(343,921139219441970303187357958226),(354,136355549880488),(355,2040037),(358,12618090910408166268950),(363,1099011913835552923),(364,2711851),(367,1062978719843696715),(376,136351858475181),(379,38689869442725882091987023),(383,10551893412126692425745),(387,123155906691105),(390,1085496717980852429),(391,6789217058629136621704),(392,9335156008563756302517),(398,11585118260682304167978),(406,1139547610761617589),(432,14794739153262386675778),(441,1099011914909565140),(447,13355924648406880313355),(448,12027736546106405347334),(449,12027736550504451858438),(451,9187293788211378331784),(453,316949224343168704206558650393),(454,4722929494952654913584),(460,15906717873),(461,1657393389933256752),(468,2028466291749516073564784185065478),(471,12175256455500821782538),(472,12175328513094859710474),(473,53199119357155448965939336),(474,136904768299161),(475,1026919683100868776),(481,14020088512500852293692),(483,8929278094398979686604),(485,10884029392041627942946),(490,129207784546474),(491,14020088508102268911676),(493,1135039063398908045),(500,23879015370781403396653070),(517,125359426797713),(527,1094498968963268755),(532,12470404365078758055954),(533,12470512451469814947858),(534,12470512453668838203410),(557,36574286205933822939684914),(560,35063091988392191936053318),(584,2535600816102142132265419658395682),(596,8707921672962785788108),(609,2028478672963555933725056765018140),(613,12618009843415447429145),(631,194620672491619),(632,194621209395299),(633,16242262243),(635,15705358563),(636,16242229475),(637,12617969311018801094687),(642,124806650757288),(643,12322906983029065572431),(647,916177787583101432530488442964),(656,130305752514731),(657,124807925784691),(660,12618090910408166268998),(666,86441553801713007995387935),(667,1765467132310904838),(671,13282160193960348811304),(672,2434149150677748454006948261855266),(673,13282196226605859799080),(683,9150670557827942441133),(684,1117024664621220008),(686,316949224343182218854402818080),(701,16980541613),(707,1139544862318100653),(711,13429734148749316948012),(712,2515288693821595332952751874785324),(713,13429788193594314162220),(719,12765709898993713274909),(724,138554371817644),(725,1135039063399170220),(744,133055605498061),(755,15089945614031377539106),(759,13724918087124272185396),(760,13724936101522781667380),(761,13724936103172250435636),(767,1585335794821423189),(771,10551947470165694996494),(772,76473708765689468830515373),(773,1139547061408858324),(774,1135041812513841332),(775,9298276039463032750258),(782,1135044011537342665),(797,1139544862318485692),(800,4722929496601049923644),(803,28992077918),(814,14351864145614343323654),(815,1035941727305842822),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,2312442300355490579888528234397714),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,9298275992726473170974),(824,3449143),(825,3023169),(826,3514655),(827,3547451),(828,136905574195431),(831,193138594659002634868287946758),(832,3481873),(833,3186967),(835,3547417),(838,130306826453197),(839,3383583),(843,1013422079767593088),(844,3547423),(845,14499591230488700059682),(846,2271899778577775211286597128749090),(847,11695686131284848214050),(848,104575551798932480008347677),(849,3187043),(850,139104933011640),(851,3186983),(854,1751932143837470730),(855,262473513392650549699564290058),(857,12618090908207934595091),(858,1139547611030405333),(859,3186995),(860,98967590600790),(861,11326598117525976858630),(862,136904701190297),(863,3383607),(865,316941969976585239749042847766),(866,13208413748962376736809),(868,3547447),(869,1441220608355901472),(870,4722789854223926706202),(873,10551929453568162258958),(874,9150404784419448447030),(875,711649014735487006),(881,3547457),(882,614091710584585833374241325254),(883,2028448957264014187361744988487686),(884,3252579),(885,14647165200672710262850),(886,3318099),(887,8670987639222433071242),(888,15052993570294320398402),(889,14942313105852063088706),(892,262473514573395310948597170186),(893,28723388447),(895,2914900833214291722257),(898,12987016787981905813536),(899,136904768413865),(901,3187027),(903,1035926881885814886),(905,1139547610493149365),(906,837771247731761298),(908,8633895950355312517174),(910,12728703817006916894786),(912,4722789871818260496410),(913,1508763056686776390),(915,1292566082363998234),(920,8929251051358054056050),(922,1085496717980950733),(925,3514715),(926,1080944184179867760),(928,1116972981198831736),(929,175930249535536),(932,130307430449352),(933,851282596570955932),(934,193520556769311),(935,1094503917571096746),(936,129206240657503),(939,3023211),(940,3416427),(941,3481963),(945,2271899778577775247328590166507564),(947,10551929453568162258970),(949,13651153631026661179442),(951,14697521227),(952,13577587343758350753895),(953,297140974714950986839901093940),(955,15237533085669964701778),(956,4612194984013112541201),(957,3449203),(960,851282596369686674),(963,4722762847470307696671),(966,1139539913509396685),(968,139104530301141),(969,9150666047628291555360),(970,122408203798455938494070850),(972,9335174027361922941128),(973,508960090381549647),(974,1103511116020621519),(975,13208413754460270772294),(976,1094498968896159890),(977,10551947470165694996502),(978,4722848418613416312911),(979,576514084926357536),(980,36574286196931022469922886),(981,12322888965331752706122),(982,819740897712545809),(983,563013731270230048),(988,123615100291544634567647238),(1004,175930249486368),(1014,2454431560583041301546289728946210),(1035,36574286156395327020269600),(1036,563001634427633696),(1052,122407096840658888262115334),(1053,1441222253462593568),(1055,819735405792378934),(1057,837749804301860922),(1059,927840490828922958),(1061,14315123807345938333762),(1063,981864992377716826),(1065,1008886590141939808),(1067,1414199006430904346),(1069,563001634427650090),(1071,819754099772031030),(1073,1441222253462421533),(1075,500916249596007452945182747866694723108930),(1077,1135006073687965820),(1079,1044962120431968431),(1083,932356186829086859),(1084,1835103),(1085,188572754444319),(1086,262466865186225991416331493382),(1087,14698496147),(1088,1044962122311000233),(1089,4612231017210124394528),(1092,837768498281513018),(1165,233104854622302),(1167,8412526040113959207050),(1173,1116991675178483832),(1176,827014676889007141744320045070),(1190,16979992749),(1191,1504255607157899334),(1192,196819561537603),(1193,196819561537571),(1194,113813011112078),(1197,2629919),(1198,9150621011627119288416),(1199,576512433376854048),(1200,76171292834334579537576138),(1201,708176663915671796788658708502),(1202,38689094431744367366684686),(1203,3449209),(1204,3088705),(1205,1445790179151257704),(1206,119860593516682),(1207,139104932765884),(1208,8264979067335235330075),(1209,1094503917638443206),(1210,1121529913046376658),(1211,837756402579759239),(1212,38690090862204860699967520),(1213,38689205292383033905905686),(1214,2028466290842674116885172300431366),(1215,38689205292352794718846998),(1216,28723642462),(1217,23287824478),(1218,38689094571355955815202833),(1219,4722789838828884639758),(1220,27717009502),(1221,576527279736995928),(1222,1441290977570365472),(1223,139103993028781),(1224,106390084321065885277839392),(1225,576514084926324768),(1226,4722789853673566847002),(1227,2028466291749516060052333485178886),(1228,3383611),(1229,76473745650166571388731592),(1230,576527280542302296),(1231,3481959),(1232,8966176093294126809288),(1233,13208386729564038815782),(1234,61661120465599488792330378),(1235,129207314825423),(1236,74962256293719262832951494),(1237,3383667),(1238,1139547611097473208),(1240,125358554341521),(1241,576512433041326102),(1242,139104596959411),(1243,86441775180671684450902047),(1244,1080949679992578107),(1245,96722109052218387995254816),(1246,129207314800794),(1247,8486434613047034208390),(1248,9150666051479267508390),(1249,86441553801710807428620317),(1250,226507985649696),(1251,9298276032309361516649),(1252,316941062728620048182270935057),(1253,10551947455322220896270),(1254,14020088512500382261301),(1255,8707921672960638042284),(1256,9298240006267967209642),(1257,2629947),(1258,4612122900030191648799),(1259,1139543212648317130),(1260,9335151481872773906588),(1261,80273610948694),(1262,1040455772562309254),(1263,3514721),(1264,2892097),(1265,3481935),(1266,138549069357086),(1267,123155906568222),(1268,123155503915032),(1269,3514703),(1270,1058472370161959051),(1271,14631026783),(1272,28186771550),(1273,120410416455834),(1274,129666223386726824151810070),(1275,2842939),(1276,3416379),(1277,2580767),(1278,123157785616442),(1279,16913268865),(1280,123159933100122),(1281,125359426797775),(1282,138549069316191),(1283,13825720415),(1284,1135040155125456982),(1285,2629943),(1287,94909679945351480543248443),(1288,2072805),(1289,3449175),(1290,2810143),(1291,232759326963731751916523438102),(1292,3383639),(1293,3088727),(1294,2547999),(1295,1117015865104736310),(1296,2892119),(1297,3416445),(1298,13651113095330943262802),(1299,9335174029561348923596),(1300,13355924648408021327914),(1301,18136064257745605194104854),(1302,1139547611231699122),(1303,1094504467595583658),(1304,12987084341976316436512),(1305,3383631),(1306,70375052902432),(1307,3416411),(1308,136350046101534),(1309,11584825526706189361181),(1310,16644055126),(1311,139104933011688),(1312,2744607),(1313,1414162721943052317),(1314,136355549806721),(1315,16644833409),(1316,1085494517078286505),(1317,127008761233447),(1318,11678236767),(1319,15369224287),(1320,133605831123122),(1321,125358554308808),(1322,120410617798795),(1323,138548934582331),(1324,1040445326933483655),(1325,13208413754460270542886),(1326,136350046027871),(1327,13651113095330338922551),(1328,8633787858466026315806),(1329,8929278060856559296542),(1330,8634085096041432768608),(1331,8265123215508995563547),(1332,8670987641972487217325),(1333,2068998919981883390543564107759622),(1334,3481969),(1335,1670905838082818152),(1336,139104932921525),(1337,896344759033901351275193958474),(1338,131956429463696),(1340,120410080493651),(1341,3039547),(1342,128657491845258),(1343,70375254229023),(1344,1008919579853389968),(1345,3039543),(1346,3505151620222382506006),(1347,9335137998015349260457),(1349,16616688732438838669006218255830958086),(1350,2028404384168011861222355525255174),(1351,1657395039200706577),(1352,8892389116999019921579),(1353,3416435),(1354,13651113095330339184727),(1355,1139544311555596466),(1356,129207784136843),(1357,1058466322848465038),(1358,72846488503903778604712080),(1359,37783396492989189209940023),(1360,4722614207239980056598),(1361,1139543212648317098),(1362,916185046192895401651203825762),(1363,8966135548799832473746),(1364,139104597450987),(1365,963137299869344482792256454666),(1366,114852675792886373519163437),(1367,16980082805),(1368,16980476085),(1369,11585073225236054728730),(1370,134706416476306),(1371,3505129099475332366358),(1372,11806492700365230940177),(1373,68915413320611904489603206),(1374,15089999657227509891106),(1375,16711753912),(1376,9298248997517256466510),(1377,111829918476942290041921591),(1378,247606446115881701447854997514),(1379,13208990287230585815110),(1380,129204025663563),(1381,13872528070710125273191),(1382,3449191),(1383,851282596235452572),(1384,1878064824006098994),(1385,1396179110363324454),(1386,833265998635532440),(1387,9187577558973267345608),(1388,1914089222441615402),(1389,1630433372470599754),(1390,139104933011692),(1391,132506453811412),(1392,1135044011537268948),(1393,16980475965),(1394,13825851487),(1395,4612231017210527318076),(1396,3813882065134531191873953667642952998449594402),(1397,1121530460318908568),(1398,454634856505791657618867495018493681123394),(1399,133605361361050),(1400,1139544862251368652),(1401,16712106153),(1402,8966144560948097646746),(1403,1139531116543705242),(1404,139104932954325),(1405,1121528813870399654),(1406,10551929440923711389721),(1407,2842911),(1408,309513421755047010233657466894),(1409,1396179110363324438),(1410,4722803383716721393696),(1411,7383693401798483610300883088785451),(1413,563003285842837578),(1414,1121529914053157077),(1415,136904701657257),(1416,15503794342),(1417,1099011915513651410),(1418,1292566082363932698),(1419,1053962723422486732),(1421,123709353738368),(1422,76171182131347190535807180),(1423,1080987619922919581),(1424,1310815),(1425,14698561563),(1426,2596457946921700691196017059119164),(1427,981870484633411611),(1428,13356005721448725102666),(1429,9335174031210683580598),(1430,16617114724944771795730637837180223498),(1431,133055605539021),(1432,28455207006),(1433,708167594684214036332414230542),(1434,70375052804128),(1435,86441664356061815668711446),(1436,12322888963682485264398),(1437,27918336094),(1438,8265123242997524987979),(1439,139104932552885),(1440,7600896314770914394139),(1441,1139539913509298381),(1442,83566574952471),(1443,1044962122311254216),(1444,139104395690157),(1445,8855274911783164182555),(1446,12507189738243388162054),(1447,4722789864670293966862),(1448,792729752825872427),(1449,4722789838828884672534),(1450,157783609982998),(1451,3691774916396632461910420930945050),(1452,129207314825421),(1453,38689094571355955815170065),(1454,1396163716932059167),(1455,9187577560622870356153),(1456,1085496717980573866),(1457,544988887534764064),(1458,16913399937),(1459,1657386792527921249),(1460,1630361895557636173),(1461,1008905284121591904),(1462,544988887534731296),(1463,38689094625413994817773590),(1464,9187564043226314293448),(1465,132506990485680),(1466,4722789854223926640666),(1467,711654509138894875),(1468,4722929496601989464156),(1469,8043708269824413597895),(1470,11031450212346624032774),(1471,6862891406993494630427),(1472,1878060425422848074),(1473,100065758928919),(1474,810742502202261534),(1475,157788509012000),(1476,14698496027),(1477,14698102867),(1478,14697521179),(1479,136905574195437),(1480,1098995421160906905),(1481,9298244509318241452204),(1482,1396163716931960863),(1483,3514711),(1484,1139547611097555113),(1485,86441664356074460052430873),(1486,1040455772629491847),(1487,1441222253529522201),(1488,2271889873848535090615370251567138),(1489,13208332681418425622535),(1490,1094503917571063974),(1491,94911671576630870917136428),(1492,1094503917638443174),(1493,1134992874514653275),(1494,1139543212648366256),(1495,12322906978081263181894),(1496,1139547611231781052),(1497,8486321992267675230262),(1498,576522881690107936),(1499,827042477460491792596377092168),(1500,34155659533212748443992081),(1501,134705208270977),(1502,8633787863964255625246),(1504,8892141388779454971934),(1505,76473450479738995181469900),(1506,139104396075189),(1507,1666447868389384242),(1508,3039579),(1509,1085494518957547718),(1510,1085496717980590253),(1511,175933739761696),(1512,129207314391179),(1513,1008923428345413776),(1514,76171477315286115515252910),(1515,127558852821193),(1516,1080965627274182828),(1517,9335137999114055860430),(1518,1121528814205984944),(1519,16644964481),(1520,5132066197616471864644185084903568),(1521,8080619762471717273746),(1522,1094504467595583690),(1523,139104932536501),(1524,16980582581),(1525,129207314636939),(1526,2515266406971510306941989988876316),(1527,12322848430735546228806),(1528,8296332500252447499213750187253778),(1529,9187239745015581425809),(1530,104576031423286146071388186),(1531,9187406391946964574286),(1532,1085492868750606481),(1533,1058470171944501387),(1534,127008761258150),(1535,133055605539018),(1536,133056679338189),(1537,1711436585126035516),(1538,136128068501605072126751667825461470355474),(1539,139104596959389),(1540,1062978719844090062),(1542,14698102859),(1543,122408351372412926619615298),(1544,8043492053604476100638),(1545,123315045737123898500644930),(1546,96723400198198910075469856),(1547,106390195037559124553965600),(1549,1324114368224616471),(1551,9187573052624927580329),(1552,11585325462549315379253),(1553,1914089222441812010),(1555,1441222257891827744),(1556,1135044011537236169),(1557,129207314800787),(1558,139103993151661),(1560,13651712138403350593618),(1561,963137300016918435382201303046),(1562,8966144564247639253199),(1567,127008760971369),(1568,247605539200120032794440384522),(1569,127008761233513),(1570,4722888963654916227154),(1571,623997044324487282614945054891),(1572,139103992914077),(1573,9335137998015014060238),(1574,136905573703833),(1575,4612194984015730294826),(1579,15100780697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200408887271735 0x208c5c18a850122 0x2f1a048c8910fc6 0x239431e84a30bc2) (w 0x1b0408581251526 0x2adc4798b0316ae 0x3a447b82650062 0xc4c44888231706)) (q (w 0xc604883191002 0x58c11681b300bd 0x2dc057865502be 0xa5c55388f50016) (w 0x18f431f85d30bea 0x200418988f703fa 0x1b401180910632 0x98a02fc8ab00ae))) (q (q (w 0x18410c88ed03ea 0x5d418089db09da 0xef4085813911de 0x281c251849f077e) (w 0x2be41187a311ca 0x10640578b2316ad 0x18f42f085cb0b9a 0x27e454987a311ca)) (q (w 0x2c0c36386c10cea 0x2004018805f11e6 0x2e0c04883130632 0x23dc44888ab0046) (w 0xa64036882300ae 0x178455440239046 0x15e2fa863c8063 0x8a02fc28d0d99)))) (q (q (q (w 0x26645594023868a 0x1944565406d8db2 0x146c1c985428123 0x8c43a40af8a2e) (w 0x3c608e8c328047 0x33c55541738cca 0x7f6376842882eb 0x173a116c60102a1)) (q (w 0x13bc107c5cb041e 0x199433686a30f0a 0xa9627a8b2a852f 0x73c27785e50b95) (w 0x2ec15142a98e8a 0xd2e2fd863c856b 0xd6e11f82430b65 0x208a1afc1a709d1))) (q (q (w 0x196c53f45179706 0x155627a89dc8a87 0x93e122824f0af1 0x21d22afc40717f1) (w 0x173a2d2c0230682 0x1cd43cc45a789da 0x186c22385f08b63 0xf3c2c945d38c2e)) (q (w 0x17c6301863c879f 0x2b7a310c3eb1351 0x13a233ec6390c02 0xb841874685836a) (w 0xc3e35d829485c3 0x1a8e4a584af120d 0x14aa35dc0670da5 0x1a2409746cf86de))))) (q (q (q (q (w 0xd64236412f8cc6 0x29c187466386aa 0x9ac1a9430f837e 0x3645aa87668d13) (w 0xcae34f832a8e4b 0x1a7e034806b025d 0x17562ea85d70075 0x2f722a9c5530c4d)) (q (w 0x25ea2ebc253049a 0xe2393c37108ea 0x10842cf478b873e 0x1c7638e848a8f1f) (w 0x19023f1c54d0a55 0x3343eb4641895e 0x3448f48019706 0x23ae3018c4c9093))) (q (q (w 0x23d639d8457092d 0xeda48fc6f50701 0x2d4a4abc27d04fe 0x23d6582898111ea) (w 0x1f0a398c9270e61 0x20da4acc7d3095e 0x44c48149af9822 0x19743af4a0d901a)) (q (w 0x12fc25d86f094ef 0x12fe32d88e68977 0x189a473c12511e9 0x36444948f58a8a) (w 0x47c37348e591ca 0x2a16175850494ff 0x582544c4ad0f4d 0x2af46094aab80ba)))) (q (q (q (w 0x2c2615e83b6956f 0x2aaa58cc1251115 0x3040ae4aab866a 0x2fc199815e9657) (w 0x167419a8bb096ab 0x2e6e05f810296af 0xd561aa835707d1 0x2ec60cd81a10f65)) (q (w 0x2efe17585f90c45 0x2f1e32d84770c35 0x4225fcc3790a35 0x3c39e4c0b8182) (w 0x173a608c00d0012 0x95a60cc28d0842 0x9440ae425780ba 0x2ec38a42518672))) (q (q (w 0x19a260ec5d90bb6 0x2b6c2de4c258252 0x30960938c2495b7 0x30be1b78c4316cd) (w 0x1b9a619c2ed0a09 0xeb424d4c37883a 0x9144244c398246 0xedc00787a0848b)) (q (w 0x22e456588bc9877 0xedc3d04c3d916a 0x22fc30388369887 0x6540cf87d6989b) (w 0x3c2828c4298a3 0x34004884e9887 0x248c608484f801e 0x213e47e884e9823)))))) (q (q (q (q (q (w 0x314e3f8847911ed 0x31560bc8aff17e9 0x28b262cc3bd0ddd 0x313448443b7876e) (w 0x22fc0928908989b 0x340048aba98b7 0x317608988ac9577 0x16045bc4c5f8ff6)) (q (w 0x318e0e2857c98c3 0x31963ee84791155 0x200212ac25507b5 0x135c59c43db8596) (w 0x2ce62698bae9003 0x305a26ac4d51871 0x13244c844cd899a 0xd9e1b38c289323))) (q (q (w 0x18222a0c4ff0a81 0x6f4620460983b6 0x2b160de8ac4975f 0x8923b1c5010ec5) (w 0x140434e422589b2 0x164628085908d3b 0x25e260bc1af09d1 0x133c36149798ca6)) (q (w 0x13462688930899f 0x157a361c1bf1515 0x1934320493183ba 0x2a2e2698b4e8c83) (w 0x133226dc4db1309 0x134c5fa44cd8ca6 0x26162fd8af089a7 0xe3259ac6551669)))) (q (q (q (w 0x1324320438d8c96 0x190619a8b488993 0x2f4a26bc4d715d1 0x92c4244ae986ca) (w 0x2d262c089108497 0x20025a7c23d05f1 0x4ec4554bd393c6 0x30a633188c097eb)) (q (w 0x22ba61cc25313a1 0x23da620c8ab08ee 0x28ea633c91908ee 0x44437f4a3b8642) (w 0x23c423b891298d3 0x310445e4c6b9286 0x31b60e289d09883 0x7a637c19f0fb9))) (q (q (w 0x1b2c2f34c718682 0x1ce03989ec98e7 0x2aac0af8333001d 0x2aaa4f6c0bd006a) (w 0x6bc0ad4c75835e 0x66c0ca87f282b7 0x31e60ca882098ef 0x1b5a63dc1951059)) (q (w 0xaec0b14c7d832a 0x107e14f841e8577 0x173a63fc06b12f9 0x169a640c1bf0382) (w 0x2a8c30745a78842 0x7240e281d3038e 0x262436c8c14838f 0xaf615e89b483a7))))) (q (q (q (q (w 0x177a4dac345003d 0x28a205bc0b70172 0x65441540b989da 0x10962128c369057) (w 0x30561a083431499 0x23ba4ecc57b13b1 0x1182477c82f09b2 0x1f82229c45308b2)) (q (w 0x136436b4459831e 0x1364416446193b6 0x136441846d791da 0x117c3bb49db91e2) (w 0x114c11087a90f12 0x14c44198a630cde 0x2bc2229ca5d09b2 0x281c2e88a55156a))) (q (q (w 0x129222fc00b13de 0x114c47747778292 0xeee1dd849e88a7 0x1ed23d4c44d0201) (w 0x169426c881d0ef2 0x158c3ab85ae986f 0x29bc51247578c8a 0x2c5a512c6450b02)) (q (w 0x136440e43bb8776 0x263430b48ab9156 0x1dd43b686e312ce 0x2a7c40d476d8c8a) (w 0x22423bacc1509b2 0x224660a881b09b2 0x20ca4c6c4d91065 0x8c45584d90eea)))) (q (q (q (w 0x13b43ab4775982a 0x178c4c647578b02 0x127a4c6ca051412 0x13cc52783f70c42) (w 0x1886503887907fa 0xe241f5877708c1 0x188421889a908c3 0x13cc5278a0307ee)) (q (w 0x10c6503887907fa 0x23cc3ab876f1449 0xff44ed84530a62 0x26345028a0710f2) (w 0x20ca229c8ef14ba 0x8c45584d9153e 0x305422986d70862 0x10c652e8a051122))) (q (q (w 0x72454d80891499 0x21fc3ba8beb08c2 0x45c27c8a070ea2 0x21e41fe8a5d0862) (w 0x2932218ca05140e 0x6141ff8c37067a 0x21e41fe89db1642 0x1f0426c87b488a7)) (q (w 0x14bc1378bb488c3 0x114c50247578c3e 0x1d5a229ca0711de 0x2c840c284530f3a) (w 0xff44ed86450862 0xffc2308a4f1406 0x2ee2218ca0710f2 0x61443c81b107b6))))))) (q (q (q (q (q (q (w 0x11442f0845a88a7 0xa34229814b015a 0x8c45584d91066 0x280c4ed8891182a) (w 0x13a452e83ff08c2 0x281c43c8a4f07fa 0x1db43b840ad8946 0x188436b8531067a)) (q (w 0x117c578844b015a 0x280c4ed83f107fe 0xff4274818514ba 0x281c43c8a4f0862) (w 0x2acc53d85ce815b 0x2a6441984eb051a 0x8c455814b09b2 0xc140858891182a))) (q (q (w 0x106431e831302ae 0x1e740a5c87f094a 0x13a40568751134e 0x10c45038a4f1406) (w 0x52c4d340ad90f2 0x2c844cd86010ea2 0x293c5018431015a 0x281c1fe83f707e2)) (q (w 0x1d72056c9ef10f2 0x22e23089db0116 0x13ac61b830b14a1 0xe844ed808b1652) (w 0x61421784a3093e 0x2b427483ff1406 0x21e450383fd149e 0x145a045c8ef140a)))) (q (q (q (w 0x2614501414b87b6 0x284450383fd07e2 0x22e05688790116 0x281c5278c35134d) (w 0x27bc05688790116 0x1eec3bc888a8117 0x2b644f88a5113a 0xc161b4842f162d)) (q (w 0xc2e0e481d118d9 0x188c5798ad50bb5 0x114e0d584e88863 0x1a5a22dc3c907dd) (w 0x248c1b6445f868a 0x1366339834c88c3 0x15ca28bc42f134d 0xd14572462187b2))) (q (q (w 0x191422f46738116 0x19cc1fb83f10116 0x117e4c4808b90f2 0x1eca322c08b1469) (w 0x192c4a1467380ce 0x6243d946978c92 0x49424b46d78322 0x19c3e947518116)) (q (w 0x9bc06489c88eaf 0x6c40d987dd0f7a 0x234a3aec08b030a 0x654488476d98f2) (w 0x234c0d087be8edf 0x1dd60ca88248ee3 0x20623b7c76f105d 0x22c4c147778116))))) (q (q (q (q (w 0x62440147c189a6 0x63c3ea4819904a 0x22460458b0490f3 0x31c2455c08b1369) (w 0x1dd447c48ef8116 0x26262a887069307 0xb4a3e5c26f0f95 0xb1c56b498d83ca)) (q (w 0x187c28e85d8936b 0x276e5de88309393 0x244a43cc18910f1 0x195447049ef9692) (w 0x281e32a8906940b 0x31dc4028189104d 0x28962ca8b729413 0x257a51ac07118f9))) (q (q (w 0x19544a5495f8116 0x65c3f94a4d8c9e 0x242243cc8790fae 0x22c62a4a4f8c9e) (w 0x9f413f888894bb 0x7e045801e84fb 0x7b43f14a6f867a 0x27be4f789188fc7)) (q (w 0x27c253dc0670f79 0x9bc4b249f18116 0x2cd254cc08b00ce 0x6643da4a9f8116) (w 0x1ba43b04ad58fe6 0x1d8619e88728dd3 0x2b5e48b81951069 0x2b9644a81951035)))) (q (q (q (w 0x18fa390c08b0e41 0x14141db4b058b2a 0x1b5e36b8ad4876f 0x98a560cac111c1) (w 0xb4c132806103c6 0x1a64364835302f6 0x157256ac08b0dc6 0x22c0bb455d8116)) (q (w 0x5ee045817a82ef 0x139a232c08b08c9 0x22c27144e78116 0x5e6045817889c7) (w 0x12620bec08b02f9 0x22c24b44998116 0x12560458494892f 0x1382272c08b09c9))) (q (q (w 0x22c23544e18116 0x11b6045846c88d7 0x126a234c08b08d1 0x22c233449b8116) (w 0xf9604583e488cf 0xf8a1f3c08b07cd 0x22c1f043e38116 0x261e045898687c3)) (q (w 0x2c924b2c08b12c9 0x22c5804b218116 0x68e04581a29603 0x26ca592c08b166d) (w 0x22c4ce49b38116 0x191e0458646933b 0x260259ac08b1675 0x22c59849818116)))))) (q (q (q (q (q (w 0x2cde0458bb69663 0x2fc21c5c08b0715 0x22c4ca4b3b8116 0x2d260458b52932b) (w 0x2bb25a9c08b17dd 0x22c4c94aed8116 0x216e045885a9327 0x512350c08b0d41)) (q (w 0x22c05841458116 0x2ed60458c448163 0x25e240bc08b102d 0x22c3d349798116) (w 0xa9e04582a68f4f 0x2cca5bcc08b16f1 0x22c5734b338116 0x1b3604586cc95cf))) (q (q (w 0x2d8a5b6c08b16d9 0x22c48d4b638116 0x2ede0458c4e9237 0x239a1c6c08b0719) (w 0x22c54448e78116 0x2dd60458b749513 0x2d6a331c08b0cc5 0x22c09f4b5b8116)) (q (w 0x17e045805e827f 0x3182041c08b0105 0x22c4c54bb98116 0x2ef60458c289317) (w 0x2dba50bc08b142d 0x22c0e94b6f8116 0x74e32789488117 0x18045f5cb8f0c71)))) (q (q (q (w 0x74c49380a097df 0x2fc65cb846a83a7 0x52e5c1814b1035 0x279247bc64f11ed) (w 0x193c4524c1582ee 0x30d632787f09853 0x30ea61bc64f126d 0x2b7a1b9c3730bf2)) (q (w 0x1c8c1f14c3b858e 0x193c471472386f2 0x30a41748c34988b 0x19ca627c0d90196) (w 0x1c6c34c817b1386 0x3f4228841908da 0xc3a07ec185036e 0x2d744a8806900d6))) (q (q (w 0x267c0bd87a302ee 0x1c6c38b86990d92 0xb04228841908da 0x3f40d882ef0556) (w 0x27940c283791852 0x5ec3d18a7a81fb 0x13f400c897c88a3 0x20041f0842308fa)) (q (w 0x11ac4a985150a32 0x284c56689e308da 0x30d422886930d2a 0x313c07e82e90676) (w 0x188c579843d13ca 0xde42fb861f0a5e 0x103c45584e9030a 0x23dc6228b0d186e))))) (q (q (q (q (w 0xff42fb8b8f15ba 0x128a07ec1d31876 0x3f4527842f05ae 0x17dc5c78add0c46) (w 0x11b207ec1d31876 0x193c3e942d7942a 0x100c2db84a888a3 0x19ce4fb86a08a33)) (q (w 0x1a860bb87a316fd 0x7a38bc06702f5 0xb0c306495184c6 0x572306c67911ea) (w 0xb0c17749c380b6 0x2ae44ad817893ef 0xf442d94a158222 0x29ee399876909ca))) (q (q (w 0x104255cc4ad09c9 0x29041f3441187a6 0x30ee088817896ff 0x1b9a62ac27b0f9d) (w 0x85a630c4410152 0x7be0f7854905ca 0x2f7210bc6010cf1 0x27c0bb4c6d8b32)) (q (w 0x1cca04fc0c501e6 0x2212270c4e108be 0x31c60ca8833068a 0x31e6329847709c1) (w 0x1b62641c6990c8d 0xd361a68c8588be 0x2452643ca231669 0x572638cc7102de)))) (q (q (q (w 0x22a644c05b0266 0x19c45ca408b8caa 0x29f41f74c8b8d26 0x173c5e4849a94fb) (w 0x323621087209793 0x323e20684070f31 0x126a648c28d0e49 0x7a441a4c938842)) (q (w 0x325e13c801e992b 0x1ae62d28b3f0d71 0x24e257fcaff0935 0x126c1d083a7185a) (w 0x164e53b85929933 0x29de4ff83fd16c9 0x36461a81ab13c9 0x5e261ac9ff019a))) (q (q (w 0x305264dc7090d32 0x293c251810b02fe 0x3f423684190842 0x13a40c28a4d16ca) (w 0x284c384869913fe 0x23bc614417f8e06 0x13a447b817f186a 0x29dc62283e713fe)) (q (w 0x1c5c6458c2882ff 0x14ac62781e305b6 0x23dc526854511ea 0x5fc1b784e9030a) (w 0x2d94207845100ce 0x30dc53b8c4513fe 0x23dc033817f06f2 0x103c2288a77188a)))))))) (q (q (q (q (q (q (q (w 0x27920bfc9ff16ca 0x1c5a0bfc17f1156 0x6da228c06716fe 0x23de17487098686) (w 0x291a4f2c65b16d5 0x196448949ff87fa 0x2bac31e4a4d8cb6 0x7640ee89e4949f)) (q (w 0x19544a34a7783be 0x27fe4ff8bde96cb 0x21225bfc65908c1 0x188c15f8af3048e) (w 0x1404289be982b 0x243a118c2310466 0x19644a049bf8cb6 0xbb417588489853))) (q (q (w 0x30de1fe8a76986b 0x5fa622c65b1221 0xfe41f9836d15f2 0x18045c789ff186e) (w 0x30dc1fc83f306da 0x187a1f9c17f13fe 0x196c48a4af99776 0x313e32d8894986f)) (q (w 0x188a645c6591821 0x13a44ff860111ee 0xfdc1f88b7f02fe 0x293a47bc3f3149a) (w 0x13a44ff86010356 0xfdc1f88b7f02fe 0x3042527c3f3149a 0x18e457988eb0b3a)))) (q (q (q (w 0xa3445c4c1195e2 0x5fc3008c10993b 0x27fc47b8a4f036e 0xfdc1f88b7f09d2) (w 0x23de1f98659149a 0x6c43008aeb12dd 0x266a527c17f149a 0x293c1718c8b1892)) (q (w 0x180447b8af30c46 0xdac0bf84e913fe 0x29341fb83f116fe 0x2c4c4c242e387e6) (w 0x5fc20c84211852 0x18f415f8c8a86d7 0x18a21f9c17f185a 0x24f21fbcbbb05d6))) (q (q (w 0x195449546298caa 0x27fe32a87ee91ef 0x22e2527c6551021 0x19644064aeb8cb2) (w 0x304632c890296ff 0x1faa64fc6591061 0x19644784ca18cb2 0x10041ff8a4c9947)) (q (w 0x196c46942e385c6 0xa445e44ca585c6 0x86c2c94bc9884e 0x49c5e44593843a) (w 0x27941738714824f 0x28b42ec82b70176 0x1f1215bca4702fe 0x74c5b242e78cb6))))) (q (q (q (q (w 0x90c11e82fc83a7 0x7640ee88f68487 0x195449a48f783be 0x2f2632c893296cb) (w 0x329e171865911b9 0xf92654c1b309d1 0x284c4f184690752 0x1a4c34a837b06e2)) (q (w 0x32ae033817b08a2 0x47c39584c7092d 0xf941d1897d0dd6 0x322a656ca3713c6) (w 0x2f241d486bd1932 0x328c1bc837b06e2 0x1a5451b89e307ca 0x19c4e586ff0d22))) (q (q (w 0x327c3e68b7f141a 0x6ac34281b111d6 0x248442e8bdf02fe 0x293427481850cb2) (w 0x11cc65643a99822 0x32ac348869508aa 0x32c033814f0e2e 0x5fc3158c9f036e)) (q (w 0x2484463885d0cb6 0x304452684e9030a 0xdc41bd83a91942 0xdc645586590f9a) (w 0xe841d383f31271 0x2bcc3488a370936 0x18041b581870c46 0x102c64f8b7f141a)))) (q (q (q (w 0xdc40d68ca9080a 0x2f7c0bf83791792 0x293427486591246 0xdc61d48ca11822) (w 0xdac06582d7030d 0x327c5bf86010d6a 0x6b465484050816 0x29342748bdf02fe)) (q (w 0xdae0658450830f 0xdac1f9c8ab193d 0x248c1b881870f9a 0x293427481850cb2) (w 0x61e1d48ca11822 0x2cfc31e832f1915 0x23c21b5cbdf02fe 0x227a0c3c659030e))) (q (q (w 0xba464f8b4b1922 0x6145268bdf0356 0x1c24177437195d6 0xf1c624898f06e2) (w 0x30a46518bff07a6 0x2f9c645857b0bea 0x61c2748bdf05c6 0x2934491840b02fe)) (q (w 0x2cbc20a42ef8cb2 0xbbc3528371957e 0x5fc0c38bdf05c6 0x196452689230816) (w 0xb8c176837085df 0x2f7c0bf8af30bea 0xde422883f286e3 0x227c29580cd1792)))))) (q (q (q (q (q (w 0xe7455f87070412 0x2ffc1e98461072e 0x17d41b88ca11946 0x102c3e682ef15e6) (w 0x61432c892317be 0x5fc0c38a4d09d2 0x2bcc1b5874a830f 0x180431e857b0c46)) (q (w 0xb8c0bf8187163e 0xf120c3ca4d17be 0xadc35242ef8016 0x2f0a15bca4702fe) (w 0xb8c0bf857307a6 0xdc62848ade86d7 0xbfa1d4c50b15bd 0x1f421f9c3e51482))) (q (q (w 0x326c1f244058caa 0x127c25183a10216 0x11865a38b6488a3 0xb8c08586ff06f2) (w 0x13cc2078405147a 0x18e42db8aa9085e 0x61420484510896 0x13a456f88ab1472)) (q (w 0x61c0bf8a4711ee 0x2a94276846088e7 0xf9438087591526 0x16dc23984a50742) (w 0x18e40e984f30c52 0x1144225842f1552 0x6144558a3905c6 0x2b7c0bf84e90812)))) (q (q (q (w 0x102652388f7030e 0x32c4ff81b1149d 0x614523817b1396 0x13ac54a81d28197) (w 0x2aa45e187910bc2 0xf941d386290b2a 0x1a4434a8a9313c6 0x2b7c2048a070196)) (q (w 0x22ac51c82e30806 0x61c52388f709d2 0x1012065ca3d02fe 0x28e40658067081e) (w 0x32e4558187148e 0x2820e9cbef0abd 0x29dc0e944039422 0x100c4f3806705ce))) (q (q (w 0x5fc0c388ab0196 0x19e42fa8ab483a7 0xe844df887f093e 0x1a544f183e51002) (w 0x61c4778c4f0da6 0x279c0bf81d30196 0x16542d842e79156 0xb9e17384be8807)) (q (w 0x10164f3818f13d1 0x301a1dac5510769 0x10141da89e51776 0x61c1738a090c82) (w 0x2840bf80cb1156 0x32c0c3817f1422 0x2aa44f184d08143 0x2b7c36986010d2a))))) (q (q (q (q (w 0x26fc47f88ed1136 0x26240ec80a103a6 0x5fc45581d503d2 0x1fe2173c0cb030e) (w 0x313c08984e90362 0x1b4c0bc88e50296 0x262405081d302f6 0x5fc45581d503d2)) (q (w 0x1a52204c0cb030e 0x74c204845197a6 0x18042078be08813 0x12fc2d28adf09d2) (w 0x15440ec88ab02fe 0x13ca230c0cb030e 0x154451f8b0f1732 0x118420482e688e7))) (q (q (w 0x5fc0c380cb08e6 0x61c1da840485cf 0x13a417380cb1156 0x2792173c2e7030a) (w 0x23ac4f244098c82 0x5bc50484050c82 0x32c455818702fe 0x13b45c0440585ce)) (q (w 0x181c61b857f0d22 0x27f402b8643074e 0x2f1459f8333188a 0x19044df89e51776) (w 0x32c0c3817f0a8a 0x279c20282e703a6 0x11860508a011156 0x5fc2308af90811)))) (q (q (q (w 0x102617380cb030e 0x15a45b489530b25 0x2b341be81270ac6 0x29741f484ed0eb2) (w 0x30dc348869306aa 0xe9c15b8b33024a 0x2cfc62284f713fa 0x18ac0ed8bbb178a)) (q (w 0x10140e985ad02fe 0x28450088ab13ce 0x15144df852f0812 0x12fa093c0cb030e) (w 0x31141d384ed0e46 0x2b7461b84f906d6 0x26fc09389e50b46 0x61c0bf852f0a8a))) (q (q (w 0x280417381d30196 0x196c53341278142 0x126c21084be856f 0x49c51f8c371402) (w 0x1a4451b817f0196 0x28420482b702f2 0x22ac4f3840503a6 0xe9c6168c44856f)) (q (w 0x28040bf82b70742 0xa3409f42b78142 0x2cfc4f48c4f13fa 0xadc4f283f70e26) (w 0x5fc0938a3f186e 0x101417381d30196 0x19f2093c8ab13ce 0x5fc0ee813f8b46))))))) (q (q (q (q (q (q (w 0xade0c380cb024e 0x16542db8a710021 0x44508867c8023 0x32c3008b8e8023) (w 0x49c1b8817f030e 0x2a4c6184355830e 0x1c8c1f1852f0e02 0x10841d384ed06f2)) (q (w 0x49457f860686d7 0x1c3c19688b486e3 0x19e410b83a8865b 0xdc421086b88753) (w 0x441d383a9065a 0xadc45581e901fa 0xd540e982e7080a 0x5fc0c380cb024e))) (q (q (w 0xcb41b586b8865b 0x3f417382b70022 0x32c0e98187024e 0xafc4d6401182fe) (w 0x49c06586030c7a 0x213a07ec17f030e 0x4447e80fd027e 0x32c05082e7024e)) (q (w 0x19f2008c17f030e 0x2814652817f11ae 0x2e3c0088ca705c6 0x235c5028adf0c02) (w 0x446538ca505c6 0x9d4439401182fe 0x11cc42385a317ba 0x142c0a886790c06)))) (q (q (q (w 0x2712050c679042e 0x444c340cb88be 0x49e210846c81fb 0xc1c09fc0110c89) (w 0x4422f417f8626 0x74e285822c830f 0x5fa116c313027d 0x74c31e840107fa)) (q (w 0xade00887a682ff 0x116a0e9c1d317d5 0xd0443942e3800a 0x118c46742e783a6) (w 0x187c29785151366 0x18e2196c9f1159a 0x1784196435597b6 0x236414685cb0b9e))) (q (q (w 0xb9c44789f10ef6 0xcb600881d30142 0x237c19687611151 0xcbc151432d83a6) (w 0x23ac5fb80bb0b0e 0x17d421885d90bb6 0x2ee0e982e70d4a 0x2ec46f84ed0659)) (q (w 0x74c46c855b09ee 0x2aa446d40bb8142 0x257a173c1d30176 0x2b7c2af82650ee2) (w 0x91c4238551175a 0x180c300863f0626 0x4446b8aa305ce 0x74c05d88db0b2a))))) (q (q (q (q (w 0xb9c56e84f885cf 0x74c05d88db0b2a 0x63c55040a18142 0x117c3b440bb8192) (w 0xb9e5eb8b4683a7 0x21a196c26f153d 0x11c1e683b105b2 0xbec3a8849b0472)) (q (w 0x1df433b873b0602 0xb6609285cf0efe 0x2cd21b5c0111329 0xea654983718022) (w 0x444c043b18b9e 0xfde00889b287d3 0x63c57e4405851a 0x10c65cb846c8813))) (q (q (w 0x2ed222dcc870c65 0x2e5c1f444618022 0x11ce0c487fe88c7 0x15a225fcad11669) (w 0x11b2268c1bd0382 0xf7e24d817d07be 0x2cc22a8c01112bd 0xcfc411458793c6)) (q (w 0x2cc214cc2990b4a 0x12bc271459395b2 0x16de33a83e88b63 0x2f40ae462982ee) (w 0x196e008889082bb 0x19f630f89f70c4d 0x116a34ac75b1661 0x199a22dc5810c96)))) (q (q (q (w 0xb3c16982ad0146 0x9a437186c9069e 0x1ae6065864704da 0xe6a37fc2ad0ccd) (w 0x1784048439b84de 0x1c1e1028ba08e03 0x191a2c9c3a70b25 0xcf443a47098022)) (q (w 0xe9c24d40238046 0x223c44e84210e1f 0x321c31b47139126 0x1c8e00889ba8c6f) (w 0x1d2e23784750de1 0x141a1f9c06707e5 0x13043d345078b0e 0x444c944c18c9a))) (q (q (w 0x44137895e8ea3 0xde45f889808ec3 0x1df600889f08ee3 0x5411f82b11519) (w 0xd4c04f80f30406 0x18da00ac17b01ea 0x178c5bc409f8636 0x3d60ca891281e7)) (q (w 0x32a101c18910c5 0x541a742b184ca 0x18de1d485ca802b 0x20922b4c6950ad1) (w 0x14a6294846b11ca 0x1c8a34ac0110195 0x1b4a391c8ad1032 0x1dfe450883318e2)))))) (q (q (q (q (q (w 0x211e48181251171 0x15a234ec3d10d39 0x178c2e5484f8022 0x21d6146899490e7) (w 0x2602448c9fb1475 0x282c61348c78c96 0x10044a048d79606 0x11b421f842c91ef)) (q (w 0x321461348fd88d6 0x18cc22485ee9247 0x117c3cb831b013e 0x18fc123857492a7) (w 0x18fc2bf85b29313 0x257c4a487690626 0x22ec638877708be 0xe1c398498f8022))) (q (q (w 0x112c04b805d15e6 0x128c0d78b2b128e 0x203c3a6829d08ee 0x2414592810b122a) (w 0x3643b389b107fe 0x31c449388f30a6a 0xd0445088ab1066 0x1ac3618b5c812f)) (q (w 0x2494464877f00d2 0xa7645088ab1066 0xbd433281751365 0x2324090834f062a) (w 0x20cc6388861124a 0x4422f86d91156 0x1cc618a81ce870f 0x1a4361866905f6)))) (q (q (q (w 0x2d240bc80cf01aa 0x4432386770d32 0x1a6404b88df070e 0x232422f86470e66) (w 0x20cc6388861124a 0xd0445080111156 0x9bc13488850f9e 0x25e45d898f04da)) (q (w 0x23da1c3cc830c0d 0x3644794607812e 0x22ac4198c71130e 0xc54332477f8022) (w 0x26cc0b8817505f6 0x4432386770d86 0x99c18b895e901f 0x117c36c8689101e))) (q (q (w 0x1dfc03180650022 0x31c443089251192 0xd0445088ab1066 0x181c3e788bb003e) (w 0xf04115857c8c0f 0x31c449189488eff 0x2aa2430c0110f9f 0x23261a7894712d6)) (q (w 0x2c1427c831317ba 0x16545d68aa30a5e 0x31c412e826110c2 0xbfc62a425d8022) (w 0x128c297810b175a 0x2aa42f0844b0c2e 0x1a3c455883318e2 0x98636e89670db2))))) (q (q (q (q (w 0x984482853511e5 0x20cc6388217128e 0xd0445080111156 0x1b643478aa309f2) (w 0x16542bc892714a6 0x28942a3886e842f 0x2f3c5d64261872e 0x98a430c01118e2)) (q (w 0x85c430851f179e 0x31c455184f904c2 0x100c60442178022 0x16544938bdd09f2) (w 0x2c1418988c9144a 0x85c12c8bad0a5e 0x97446f801118e2 0x7c4a080110f9e))) (q (q (w 0x237c14e88f2842f 0x4432386c90d32 0x42c606890484b3 0x90417e85930ace) (w 0x191c33b823f046e 0x23ca12ecb350eb2 0x97412c81ff172a 0x24ec46f88ab1066)) (q (w 0x228400886470d92 0x22141a08c710d2a 0x22ec3038097042e 0x5443ce8aa8812f) (w 0x9661de8bfa842f 0x255212ec0c916dd 0x3244b24261877a 0x1dd427488f8853b)))) (q (q (q (w 0x169c4674403830a 0x234446f88db11b2 0x1f9c0c788268a3f 0x443b8459398a2) (w 0x1dc6532890e8c0f 0x27c45098b8b08d1 0x2186335874a8f9f 0x49a0e9c01103a5)) (q (w 0x26bc413412786f2 0x20ae415890c90df 0x1e9a208c39d0821 0x298c31b48a190de) (w 0x15d231bc833105a 0x259c4f842298452 0x22ee25788e69067 0x11aa464cb0d1261))) (q (q (w 0xf4c1f748cf819a 0x22464488b2491b3 0xd3246fc41908c9 0x1164410434d8022) (w 0x23ce0088b8688b3 0x138a47bc1f517f9 0x11dc27344e388ee 0x92e284824a920b)) (q (w 0x24362fd842f0bb9 0x26122fac5f50bb1 0x193c613491586d2 0x7be13f81ee924f) (w 0x139249dc1a51911 0x19342d849418cae 0xeee52a83ba8b63 0xa72326c65714f5))))))))) (q (q (q (q (q (q (q (q (w 0x1954344429d831e 0x1576329855c8cab 0x1aba32cc6591531 0x62450a46af837a) (w 0x1c1e27f8706928f 0x2ee246bc64f11ad 0x168431f464b8c96 0x25ae1ac8c6092cb)) (q (w 0x10920d2c1a509d1 0x441a8435986b2 0x5ec34786d906a3 0x20e3288082884b) (w 0x305232cc1910cb1 0x19240794985858e 0x27e327809e81e7 0x1462324c6571325))) (q (q (w 0xf4369451987fa 0x23242d4412f825e 0x11dc2ae45a997ba 0x195e4aa87488abb) (w 0x317218fc31f1559 0x1d5c41b4749964e 0x2cf409283f28eaf 0xfce3e283dd11f2)) (q (w 0x11e462984af0fc9 0x22ba464c4e709ca 0x17dc4e4498798de 0x265663d890e931f) (w 0x224a2cbc5971811 0x57a4d6c7e50192 0x494454425184a2 0x1c3a4ddc82111a2)))) (q (q (q (w 0x974457470f824a 0x209c47c88950fce 0x2ccc62f8178937f 0x13e027814c938b) (w 0x234c48883f3115d 0x2c046414d904e 0x64c3d3408d800e 0x3d607a88308327)) (q (w 0xfce0c281611411 0x2b72065c26f0195 0x1f82129c05704a6 0x234444788a904ba) (w 0x9bc3da425d9042 0x228441347a79062 0x27260dc81069143 0x295c3fd8329117d))) (q (q (w 0x17f62fe8c069397 0x126024804f02c5 0x15f2027c37908c9 0x21d2125c5730496) (w 0xd0c18349e58022 0xc6c146894893cf 0x1f124a4c2fd0602 0x27a65d888050332)) (q (w 0xc1a124c5f90491 0x6a408045f984e6 0xd5c57641a98066 0x92a1abc3e1079a) (w 0x25941b649f78492 0x9cc13b8b8492cb 0x9de1e884c284e7 0x27f603b80330765))))) (q (q (q (q (w 0x257a4ffc4630599 0x288c1b8495f8f4e 0x28161ff86d69403 0x32323d2c0110f49) (w 0x445984a078022 0x136a4cfc99f1417 0xb0408044db8022 0x2ddc3fd42c1820e)) (q (w 0x44e59388ad0226 0x1eea506c3190ffd 0x36433a888f05fe 0x1eea50acb491302) (w 0x6443e14a398322 0x290658c8892947b 0x2a1a523c25b076d 0x444af4a4d84f2))) (q (q (w 0xdee1bd88fc92bf 0x293e41881891019 0x1f5a26cc4d90b65 0xada529c83508fe) (w 0x11d425d4a558962 0x187252bc4e50e9a 0x16744c4461d8b7e 0x29761ec8bdc9313)) (q (w 0x96c16382bf076d 0x2da12dc0570d4a 0x1cd42cb40b789ea 0xede60e8622858f) (w 0x165e3ea819b0fcd 0x165c0cf81971009 0x22dc27688b48b2f 0x298e5d9889c8d4b)))) (q (q (q (w 0x1142532c4771325 0x161a228c71700ce 0x16dc0be4a678022 0x94e129825a8b6f) (w 0x20c212dc2150f15 0x206a3c5c7cd0322 0x315c3d84a399472 0x31e253bc18f0322)) (q (w 0x445324a7b895e 0x1d4071818294cb 0x1084092849a81c7 0x24443b88a72951b) (w 0x2a544744a739226 0x140c27e88fb124a 0x249651e882491d3 0x20b441285a7105d))) (q (q (w 0x26044c989f4947b 0x24d4482890e9327 0xd0c2c948ed91da 0x249c4ad87a2920b) (w 0x20ac0e689b093eb 0x279c01983431412 0x39e48280e7030a 0x28220e6c16f1411)) (q (w 0x1a1443c4343940a 0x272c32248798dae 0xa0e0eb8282920b 0x8561cf82150ab1) (w 0x20421cfc4770105 0x2af422d49e78346 0x27c43bd850f09de 0x1e2430b8acb0a7a)))))) (q (q (q (q (q (w 0x212c3a2870b08be 0x11dc2428c13181e 0x2eac25c84bd13ce 0x19443fe87f5100e) (w 0x201440885e30c56 0x124415682a88e17 0x194430b8acb0a7a 0x162c379858d0bc6)) (q (w 0x27c457380f30ef6 0x19443fe87f5100e 0x1e24248c5e30c96 0x1944240848508be) (w 0x138438588051022 0x204432888050e16 0x178c328861889c3 0x163640886511066))) (q (q (w 0x1c2e328853b0c2d 0x13ac4e582290fed 0x1c2c248843f176a 0x2b9c07987890afe) (w 0x192c405858d08be 0x20442f1862b0ca2 0x6d419687b28453 0x204427084e9030a)) (q (w 0xf3459b87fe865b 0x1ecc37b86f107fe 0xd4c06586cb0bce 0x1b643fe87f5100e) (w 0x1224241898113d6 0x194422f87891596 0x11fc27481850bc6 0xcb40d182290faa)))) (q (q (q (w 0x15d2114c4e11022 0xd0c482432d9872 0x1246327892288bf 0x1386099806f0305) (w 0x163655d850515f5 0xaee15187810575 0x6f40e08a2910b1 0x24443e088d28c9f)) (q (w 0x1c2e3c289528ca3 0x159442d85e70b86 0x246c3ad8581063a 0xc6c22d86470cee) (w 0x170e2f3870a863b 0x249c366816905a1 0x191c36486e3050e 0x11942d2470b8636))) (q (q (w 0x11aa2e0cb970b82 0x10a433483e7002e 0x2ca424780a9075e 0xe4c1ca85c10b9e) (w 0x24a446588650de2 0x1d6c4c08b9713d6 0x1a5c59a8a931236 0xc6c22d84490b5a)) (q (w 0x22f410e8581013e 0x15021c9c7110dfa 0xe4c1ae8b6909da 0x179c04f891b0eb6) (w 0x16b434b85810b86 0x219413481cf117a 0x20d21c9c92904da 0xe4c0a243af868a))))) (q (q (q (q (w 0xc742e1828d1566 0x19dc4948865071a 0xc6c2d686970c8e 0xc7645e893d0b02) (w 0xc7438583af110d 0xc7645e85ad0d2e 0x5ec0bb806501e1 0x440c880ca8727)) (q (w 0x10a63b48866875f 0x25a0b9c83b02e5 0x96462c4097867a 0x2d24052849a8a83) (w 0x17064c0873b023e 0xb4204bc0971109 0x1b240648b4905ea 0x27ec61d46478c8e))) (q (q (w 0x11fc46746979476 0x21c0518b7c88ff 0x28e17e82fb0486 0x2dd2164c2eb0591) (w 0x3441ef46fd8022 0x11741f343df8846 0x151417343e78c92 0x1e062a28c468e17)) (q (w 0xb9a3e0ca671671 0x26ca3fbc54507fa 0x445a4864505ea 0x20ce38888fc8c8b) (w 0xce241dc0111315 0x4bc0bb45d78bae 0x22162f1845a825f 0x1dda2c3c5871671)))) (q (q (q (w 0x2bc2443c26f0322 0x2e9404b48cb8896 0x137c22b8496919f 0x12ac256884a892f) (w 0x21d45c684be920b 0x19c4474875851a 0x19c47049238f76 0x28c448b49538fa2)) (q (w 0x194c2734981948a 0x262e2858b088ca7 0x25a2efc5df012d 0x171c2ef4305860a) (w 0x1c222e3c41909d6 0xdf42c349b38d92 0x441d38569043e 0xdf63d38694843f))) (q (q (w 0x15642b4c2130211 0x1c9c25d4215842a 0x440358171021a 0xdee000837a821b) (w 0x20722c3c19504e5 0x2d6a393c8370e86 0x63c3d849e78022 0x6443eb47b18f6a)) (q (w 0x22b23d8c7b1033a 0x14644d047b5910e 0x178c5da488789ea 0x215a4f8c0110842) (w 0x47c1ef4857824a 0x2816517809687bf 0x25a517c4f50491 0x176c04b429b8536))))))) (q (q (q (q (q (q (w 0x17662ec80968bb7 0x25a2eec5dd012d 0x16fc27944f589ea 0xd4e008835289e7) (w 0x25a273c01109cd 0x4430c45fb8bf6 0x186e008861a8c33 0x185a30ac0110c29)) (q (w 0x10bc04b46178022 0x10ce2198096885f 0x10ea21cc5bf0871 0x10d404b443b8b7e) (w 0x16ce00885b2886b 0x18c22d7c0110b5d 0x4431946318022 0x139600884e48c67))) (q (q (w 0x25a31ac0110c69 0xa7c04b45f78bee 0xd3e008834e853f 0x2ad22dac0110b69) (w 0x16fc27c4a318b7e 0x25ee008897a89f3 0x2c8251dc5bf15c1 0x2bbc04b4a458022)) (q (w 0x2a6656e8096952b 0x25a4bfc01112fd 0x443c347918f22 0x245648a80968f0f) (w 0x25a305c5bf0c15 0x25cc04b4aa1961a 0x2676008899c92e7 0x25a1c5c0110715)))) (q (q (q (w 0x294404b4aa597aa 0x2ab60088b1a94a3 0xf1a55acbe5012d 0x283c04b43c78b7e) (w 0x2b2e2df8bfe941f 0x30021b3c5bf06cd 0x4417b4ad18b7e 0xa4e2df829285ef)) (q (w 0x45a372c6e5012d 0x80404b41178b7e 0xee01d80968403 0x25a4b0c961012d) (w 0x440584ad995ea 0x2b765af80968163 0x25a516ca2d012d 0x268404b460f8c1e))) (q (q (w 0x133e00884ce9343 0x25a304c5bf0c11 0x2a9c04b4a97952e 0x1b3600886cc954f) (w 0x2a2a570c011173d 0x15c04b4a8b8022 0x1e863d0809680af 0x174a152c2a5012d)) (q (w 0x441ad45d38022 0x1d3e3a7809686b7 0x239a575cc1f012d 0x4454448e78022) (w 0x1a2600886889513 0x17a577c0111879 0x2c4c04b405f8022 0x107e20f809695eb))))) (q (q (q (q (w 0x25a57cc01116dd 0x4456a41c7838e 0x2bf65ab809695ab 0x25a390c0110e41) (w 0x16fc56045d58baa 0x1d76008875c9583 0x2ae2306c5bf0c19 0x310c04b4ab98022)) (q (w 0x2ee00880ba9613 0x25a1b9c373012d 0x28fc04b45f58bea 0x80e0088202947f) (w 0x1ae24a3c011128d 0x4414e46b98022 0x218e0088862853b 0x25a00ac0110029))) (q (q (w 0x442834b0d9752 0x138e00884e28a0f 0x22ea3e7c0110f9d 0x4446448bb8022) (w 0x16a62d480969193 0x174228fc5bf0a3d 0x16fc31b45d18b7e 0x12fe00884be8c6f)) (q (w 0xc7a486c90d012d 0x263c04b431f8022 0x25d64ba8096931f 0x25a50ac0111429) (w 0x17f404b4a47948e 0x92612480968bfb 0x2a3a065c0110195 0x16fc4a44a8f8022)))) (q (q (q (w 0xe1e00883869293 0x295a12ec01104b9 0x444504a578022 0x26fe00889be9143) (w 0x25a26cc01109b1 0x4415849f793ee 0xd2e1a580968563 0x194205bc0b7012d)) (q (w 0x4447646518022 0x64e008819291db 0x117a474c5bf11d1 0x94c04b445f8022) (w 0x5ce008817284a7 0x170a1dbc3b7012d 0x145c04b45c38022 0x442df89928a2f))) (q (q (w 0x191e00886468b7f 0x25a2e0c0110b81 0x4443a45558aaa 0x21d65df80968023) (w 0x25a443c887012d 0x26e445c4097945e 0x26e618c813e9327 0x202517c2b71231)) (q (w 0x272c09f40818ce6 0x1b6435f8b028ce7 0x18f42d083109627 0x308a188c1df0c7e) (w 0x18ca2d0ca0b09da 0x19244574b198636 0x1ac0be4b1b9172 0x2c9e324889e9643)))))) (q (q (q (q (q (w 0x18ca595c6850f75 0x9de2f183c304ee 0x1fe2020c0411925 0x2cac44a4b2f832e) (w 0x2b920ccc19b0332 0x57441f4b2b8d0a 0x25403780750262 0x226c367846a812b)) (q (w 0x287c1f48607172e 0x84410386270046 0x60c1408bd90186 0x25434283451556) (w 0x3044d8888f0abe 0x2f64083415d9132 0x4cc06f8345129a 0x2264060855f02ba))) (q (q (w 0x217c10680fe82bb 0x24ec199833501be 0x25404d815d02ca 0x4c40ac81a882bb) (w 0x57402d80df0306 0x2d5442f4095812a 0xcc01a81311556 0x2560c28b2b012a)) (q (w 0x25604a81990ff1 0x57604a8b2f0fb5 0x1f6c0cf8ca91129 0x28e404ac15d012a) (w 0x6841af889482bb 0x1eb404a87bb02ba 0x21b204ac0950f76 0x66640d815d868a)))) (q (q (q (w 0x2b920d4c7f90312 0x2b92103c0ff01be 0x56405e883f01c6 0x81c0d4805b030a) (w 0x81e0d4805b030a 0x22641038c0b0815 0x422103c1a9030a 0xcfc19c4211830a)) (q (w 0x6140b04281849a 0x37c08341618352 0x2b9414081610266 0x26c60b8211017e) (w 0x6a404a8185040e 0x1bc03a883e817f 0x41e60b8ae480eb 0x6a410880bd00ea))) (q (q (w 0x38c41f40bf817e 0x37c08080bd02b2 0x41c0d4805b030a 0x93419c405b8352) (w 0x26c19f818102b6 0x2b9406f806f0266 0x6a404a818502de 0x1be05f80f900b6)) (q (w 0x1c62071c4e915c9 0xc6c4b684d9049e 0x13840c1888b026a 0x217c44f8ae5067e) (w 0x8344d8855f0816 0x229444c809b04ca 0xb0402d80bf012a 0x61403781010182))))) (q (q (q (q (w 0x1d4071405b8352 0x1bc08080bd00b6 0x21b202dc1a9030a 0x6a460b8ae500f6) (w 0x1d660b81a880df 0x60c07b893b01bd 0x6a40c28ae50262 0x1d4037805b0066)) (q (w 0x16c0ae8a3880b7 0x1be0ce87ba80b7 0x1d602d818f0fb5 0x1d440d81a500dd) (w 0x1be02d87db0352 0x1f6c037819f1129 0x1244452405b80b6 0x1eea037c88b00b6))) (q (q (w 0x16c44f8ca90196 0x248c0a580fc80eb 0x6c440d805b07fa 0x13a403a8ca902ba) (w 0x1b6c511863280eb 0x25625782b680f7 0x42c3b388ab00a1 0x8c32089e9094a)) (q (w 0x2b7c0a8855f1502 0x9345b981dd0596 0x1a642d187910c7e 0x42c53c409b8e12) (w 0x24c44f4813e817f 0x18fc1898adf0c82 0x15ec0ee86010b46 0x66c27488ae81bf)))) (q (q (q (w 0x38e3fd813f030a 0x2c0c0b4834500a1 0x1824189805f027e 0x26c38486c901be) (w 0xcbc18980e3003e 0x26c06f8609066a 0x19044558a0880a3 0xe5c5e5409b82de)) (q (w 0x38e21084be81bf 0x207207bc25b0209 0x1b2080cb9515a6 0x22dc08d88630632) (w 0x4fa082c9011016 0x26e04d85a315c6 0x41e30b8969069d 0xb3a08dc2650aa1))) (q (q (w 0x206a098c2d11836 0x4ce4458893070e 0xfba09ac27b003d 0x22604482630a42) (w 0x1a143fc8c690f75 0x2bb20acc05b00ea 0xfa415b89eb16a6 0x225c3a8846f08ea)) (q (w 0x8c246805b111a 0x37c1b6415b8ab6 0x13d439a85950f22 0x5762758ac681bf) (w 0x22520b0c5951531 0x52c445815b02b2 0x28c2d7415982ce 0x4441908c3b00d2)))))))) (q (q (q (q (q (q (q (w 0x225434c80750ff2 0x19243848a6d13f2 0x20f4452891b06e2 0x28e445805b111a) (w 0x28c152839d0dc9 0x35c2ad8899113e 0x226c4b9852f08ba 0x5641b7802306f2)) (q (w 0x1c5e681f88147 0x294457a8aa71316 0x1cd42a3836d085e 0x233c4b9820b0146) (w 0xdbc1bc889b09ea 0x28e011889902b2 0x56620e844908c1 0x56e45186d50c31))) (q (q (w 0x22520c0c5e30715 0x2c2a0c1c05b164e 0x2a0c60c419d8742 0x11d44be41a595a6) (w 0x81e51086528353 0x8364578c651635 0x23d433c82c30b19 0x832108c27904ea)) (q (w 0x11e40c1420d930e 0x245a126c8950fb6 0x10c41f4425b8d46 0x13bc374858e84eb) (w 0xb0630e8b708503 0x17c503862f097d 0xf5a190c28d0842 0x2784271432f9402)))) (q (q (q (w 0x16042d0438b869e 0xc6c321892e87af 0x4fc284850b0626 0x10760b78a6f1166) (w 0x20aa218c9e106a5 0x249c00f841d068a 0x61c36c8a1110d6 0x77c0ec81dd1166)) (q (w 0x214a0ecc01f067a 0x118c23441dd98fa 0x77e411883508ee 0x10762348a1b0c35) (w 0x2bfa23cc1d902a1 0xdb225fc7a3024a 0x23642798b11085e 0x764012852d1536))) (q (q (w 0x23e425f88ae89b3 0x13860d789c2897f 0x2bc400f833d08bd 0x112c27483fd0362) (w 0x2a6c07488d91406 0x2d40768025005a 0x19ca22fc1d911de 0x1c5416480fb04a2)) (q (w 0x98c19e89850c46 0xc1c00f861f0b76 0x3b4012802b01d2 0xfbc24e83dd0142) (w 0xd9420b844d1462 0x9446c845f0872 0x23bc05a80ed005a 0x94420089b484a3))))) (q (q (q (q (w 0x2d421c8a3106ca 0x1ddc19e88b684a3 0xb2649f89390f96 0x15443448ab7056d) (w 0xe3449087cd1226 0x2d2a271c7090dc6 0x3ec07c8581134a 0xcf410c8abf0ace)) (q (w 0x9943d382630c52 0x1d645de84d109c6 0x30c1f48371172e 0x94015800501d2) (w 0x2fb207cc307071e 0x193422280fb82a6 0x28bc31485510f9e 0x24b4466848d030e))) (q (q (w 0x1f4c4a2826f1232 0x7c16480f9106e 0x26c40a8838f060e 0x944217825306da) (w 0x117c54d80230186 0xfbc24e83a111b2 0x2d40768025005a 0x252a07cc1d911de)) (q (w 0x19fc3bc815398ce 0x134401e811d18d6 0x18a407e8469177a 0x1e4c1be8b970eb2) (w 0xc1c01183e906e2 0x1064061801f067a 0x94605a80ed0026 0xb2623b80cb0f89)))) (q (q (q (w 0x11bc32680fb0aa1 0x24a448b898104de 0x2ef463582c90fa2 0x2e5c4ef862908d2) (w 0x8c1f4818706fa 0xe3c128862b060e 0xf74217836d02a2 0x236424684190186)) (q (w 0x9401683ef0742 0x3e447780b501da 0x22207dc1d908be 0x18e41cc801f067a) (w 0x46e08d826282a3 0x222118c5570462 0x58c4e540898732 0x8c42ab8313009a))) (q (q (w 0xfbc015833d0112 0x54400f8025005a 0x10e4518844d14ea 0x127454d802b01f6) (w 0x3b4012802d07de 0xc1c07c88ef016a 0x81c234404d88be 0x24f4488808988ee)) (q (w 0x30c183804d01f7 0xb454d80230832 0x2d4076845f004a 0x29ca026c0f911de) (w 0x2b5c0af833108ee 0x6145818c411412 0x54a0a8ca1f0046 0x23b42768b2915e2)))))) (q (q (q (q (q (w 0x11a4635815101f6 0x1ccc5cb86c90eb2 0x61c1f4870906e2 0x26c4226844b085e) (w 0x30c07c804d0802 0x117c54d80230832 0xfbc24e83a111b2 0x2d40768025005a)) (q (w 0xac26c81d911de 0x23bc05a80ed005a 0x14c4299871c809b 0x16d4234849507a2) (w 0x1da45cb873b0b66 0x20943d3818707d2 0x20a440f882d1062 0x1a8207cc4dd0832))) (q (q (w 0x13a40c281b114de 0x240a07dc6990186 0x3ec0c287c30196 0x233c07c870909d2) (w 0xe841b483c90056 0xb4012800507de 0x10ec21b843d01da 0x3a4077804d016a)) (q (w 0x105c06188ef0046 0x13421b836906ca 0x11dc35140e9816a 0x284c399846909ca) (w 0x258a07cc6930d1e 0x98a044c0f90112 0x187c1db85bb0ae2 0xc1c1d084bf0112)))) (q (q (q (w 0xac061833d07de 0x106400f8025005a 0x3a455483fd0046 0x13421d84370896) (w 0x22647780b501da 0x3e6012802d05c5 0x209441b819d07dd 0x3e45548089104e)) (q (w 0xb420c80e907fa 0xda447780ed004a 0x2d402684370896 0x20dc12981de8113) (w 0x30c41388251616 0x11dc43d846881d3 0x2194494886081f3 0x11dc2568123023e))) (q (q (w 0x11a45de84950936 0x30c1f48b970e76 0xfbc1d080e90026 0x2241ff8025005a) (w 0x106447780ed0046 0x2d4026843b04a6 0x241c07c88f881f7 0x61c214849481f3)) (q (w 0x107423d83e90e76 0x2314485891312ba 0x3e407d8917121e 0x10f4061862b04a6) (w 0xac46780e90ab6 0x1421b83690792 0x9401683ef0742 0x10ec04483ff0802))))) (q (q (q (q (w 0x2d40768023009a 0x29fa07dc41911de 0x126c23d84b50246 0x2e5c39d8469092a) (w 0x242c4898919118e 0x23e448b8851118a 0x252c0a9841c82a3 0x30c07c8b0b138e)) (q (w 0x29ec4a240f98046 0x54407c89031286 0x3ec4da80230186 0xe841e488cf01d2) (w 0x4c002841907de 0x10ec012802d0056 0x112c21e836906ca 0x2241ff8401086e))) (q (q (w 0x23bc05a80ed009a 0x22b41c9884a804b 0x12f4461884d11f6 0x256433a8c5b095e) (w 0xfa43148751088a 0x7644d8402b856e 0x139c5108466805b 0x964558024809b)) (q (w 0xb1a044c2bd0545 0x7641b640b5861a 0x3e60ec8a0281d3 0x2b7a07dc1d91351) (w 0x764007415183b2 0x360ec800c801f 0x1e62004c1d90011 0x7644cd416383b2)))) (q (q (q (w 0x77e0ec86e4833b 0x102a103c1d915b1 0x764424423183b2 0xa8e0ec895684a3) (w 0x30d2163c1d9191d 0x7642af42c983b2 0xc360ec8b0885c7 0x912198c1d906e5)) (q (w 0x76410b424583b2 0xdb60ec8aba842f 0x291a1b9c1d90cad 0x7644b243b783b2) (w 0x102e0ec858c8793 0x37a20ec1d913d9 0x76410840df83b2 0x84606682d283b3))) (q (q (w 0x10b2214c9ef0ac5 0x9d421f80a9169a 0xf403583790c0e 0x2c92054c0fd0c52) (w 0x62406c820312b6 0x14bc295882c885b 0x20ec0f1836f0a26 0x1b243eb821108fe)) (q (w 0x294c1f48b970e12 0x2ef2108c6111046 0x2e5c40f88c101b2 0x2d7219fc33f07d2) (w 0x1026570840905ea 0x6543b382f5069d 0x2d743fe8c57118a 0x1b2420487df085a))))))) (q (q (q (q (q (q (w 0x198c38d86e30d32 0x229c455881f01b2 0x57a19fc8c1067e 0xc4c582415f8272) (w 0x41a21cc34f0813 0x2c1429783130062 0xb8a21dc5950b7a 0x299c1f1445f952a)) (q (w 0xcfc1a0888c88cf 0x14640ef433f90e2 0x13d41b28a510baa 0x7d400f41df92e6) (w 0x25d223fc8cf03eb 0x1464162849d8866 0x82c0e183c501f2 0x2a9c0ef8436897f))) (q (q (w 0x1d3c1ea84bf0016 0x25cc467833d04be 0x77e23f84f503f2 0x233c27a82dd0bbd) (w 0x13d416e8a5083f3 0x7e421b81df119e 0x183a0fcc00b03be 0x15bc0ed82470c7e)) (q (w 0x70c377822f053e 0x7cc23f84f50676 0x76e0fc88cf03be 0x152c4fb83d301d1) (w 0x233c0ed820b09ea 0xa7c0e141db92e6 0x3e41e241f394a2 0x7cc0ed874f07aa)))) (q (q (q (w 0x233c23f81df03f2 0xe5c07441db89ea 0x76c27a83d503bf 0x17dc56e862283e7) (w 0xf044d041f983e6 0x27042ac802f0386 0xbe27a85ab03aa 0x10cc01783fd16f5)) (q (w 0x76c1ea874f140a 0x7e427a81f306ca 0x15244408aa48387 0x7cc5288b611316) (w 0x7e40e184f50bb2 0xf543a78a05005e 0x13d40f9836503b6 0xfac1e241c383f2))) (q (q (w 0x1d3c0e1800b03f3 0x70e27a81db07aa 0xc0c1f58b1f066d 0x16742fd863d057a) (w 0x7cc52881c31546 0x76c27a8a050e9e 0x32a42fd89d88387 0xaf41cb841501d2)) (q (w 0x7141158aac83e7 0x3a42fd8af50866 0xc240f98389070a 0x76c2cd85950386) (w 0x71452881de838b 0x7160ed84f50b36 0x1e440f9c0f91811 0x7ca0e2c4f5038a))))) (q (q (q (q (w 0xfac25441f389ea 0x13d455a81f306d2 0xff444341db83b6 0x7141b2836912c2) (w 0x7ce0e181db0ade 0x7cc0ed83d901d1 0xd8c0a889608417 0x70c0ed856f038a)) (q (w 0x5e20e1c20b03e6 0x5da091c0690246 0xef431041c591e6 0x2c540bb41db963a) (w 0x1d4423a802a83e7 0x7ce09281f28057 0x82e0d084311281 0xcac2588349056d))) (q (q (w 0x183a115c26904da 0x65c431422f89ea 0x251449388b8832f 0xab415980e2848f) (w 0x47c00d8a6a81c7 0x18a413a8475007a 0xcfc21089ff01fa 0xf45a986e6853f)) (q (w 0x25f454584950936 0xcfc210847b08e2 0x95e19a8256857b 0x6ec0e08bf910a9) (w 0xc0e23b865285bb 0x1f02184cae91475 0xcee19f89050722 0x5da1a4c33f1659)))) (q (q (q (w 0x4fa1b1c2d1143a 0xe5e52783859326 0x4e452781470709 0x50621a84a30282) (w 0x235a0a3c1951061 0x227a1c2c0c9031e 0x13b449c43c191de 0xde45a982b687a7)) (q (w 0x19ac355874b03d6 0x48403587510cd2 0xfa44f5862901fa 0x101445c4431867e) (w 0x23c406c814114de 0x50645583c11062 0x13a1e0cb1310c5 0xa341b14437891e))) (q (q (w 0x5223fc8b9108e 0x18c37186990d0e 0xcfc166807d0e36 0xe9c5838a28802b) (w 0xb3606c897e80fb 0xa258c33f0f29 0xcfc3344003867e 0x134619f866a897f)) (q (w 0x2fb226cc33f10cd 0xcfc37544e3867e 0xd8619f83608a13 0x212a285c33f0de5) (w 0xcfc3784513867e 0x148619f865c8a33 0x2cea295c33f0cc1 0xcfc3b94547867e)))))) (q (q (q (q (q (w 0x156619f8aec8aaf 0x20e2261c33f0985 0xcfc3dc455f867e 0x15be19f87ec8acf) (w 0x303a2b8c33f0ec5 0xcfc26b458d867e 0x163e19f8c1289af 0x1b0a0bac33f02e9)) (q (w 0xcfc07845a1867e 0x164619f859081e3 0xc3a25dc33f0975 0xcfc34f430f867e) (w 0x16ce19f8c248b47 0x1d2a2dac33f101d 0xcfc33f45bb867e 0x182619f8a568bab))) (q (q (w 0xe4a0b9c33f02e5 0xcfc0974393867e 0x87e19f821e825f 0x2412307c33f156d) (w 0xcfc086461d867e 0x9de19f8276821b 0x20c2054c33f0151 0x53c3a4433f868a)) (q (w 0x44e0b38112868b 0x1220c5c18b14a9 0x63400a40498016 0xc1c53b86d6802b) (w 0x188608886fc831b 0x27245c18227142d 0x28c457886728c5f 0x3e41f8849f085e)))) (q (q (q (w 0x5241df800b07fa 0xfc609e81430686 0x28c430f81fb0235 0x272c029800b0776) (w 0x263a08dc149027a 0x46e08d81fb885e 0x2b406c82d70ecd 0xb424f841912be)) (q (w 0x8c43b836f0236 0x14042865f11de 0x50c1a1810b077e 0x2b60a4813d1396) (w 0x7ec08dc60d093d 0x197c43b80ad08f2 0x2b61df8005010a 0x6741ec85d11531))) (q (q (w 0x2144aa80ad02fe 0x18ba056c143077e 0xcdc0ea82f10072 0xb4558863f06fa) (w 0x8c076895506e6 0xe41b488ca8073 0x7ee50b88268073 0x40c0a58227009a)) (q (w 0x113431e89d9057e 0x100423c81b90896 0xdbc24f84190072 0x42c1df808510ee) (w 0x1400580ed0292 0xfc409e81430686 0xe64778023015a 0x19ca056c97b03f5))))) (q (q (q (q (w 0x50c1a181490072 0x89c0564039827a 0xffc04c81030296 0x276422682bf0506) (w 0x187c2d5849f0c7a 0x98c3ce85b9049e 0x147429183d906e6 0xe412c85790e9e)) (q (w 0x8c43b836f0686 0x42c1df80850cbe 0x3b40a4813d00a6 0x23bc002800b0286) (w 0x1600f83bf094a 0x7240028c2b18c5 0x138a01cc87f000a 0x1d345a9847508de))) (q (q (w 0x1ccc50589e3056e 0x6545324085830e 0x2b60ca88368133 0x148428940ed9232) (w 0x50e4cf89a28207 0x151c0a4cb530b75 0xb420dcc0d308ba 0x1ef20e4c6190b8a)) (q (w 0x1acc2d141fb875e 0xdfa113c12706f2 0x5d419f424f8756 0x248445c83150cca) (w 0x10c17d425990ba 0x305c3f5428385f2 0x1e2c0ca818f1226 0xd4215fc831149e)))) (w 0x1c942d2406d80da 0x211c45c828d05af 0x5f7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,14698537099),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8080196385067437056042),(10,19109680905700217567891961347043409937),(15,174),(16,1040418382992457758),(17,1491030),(18,14161666199),(19,127008760782983),(21,5111707018197713083905043075424278),(22,14228775057),(23,2810231495004491473314439260366349970583994482),(24,139104396075125),(27,4612231017210124402720),(28,1058466322848497798),(29,9187577556224219463794),(32,104576326557677773400432651),(36,539798683504848137909903155339),(38,29319698144469982623563798),(39,12618036865563303231567),(40,1139543211574140983),(43,139104932561010),(45,12214255649),(47,517946946456313882),(54,34758831188952051725107226),(55,138550948839478),(57,1058472370161983627),(58,123707273224246),(61,1445724207648178236),(62,7383693401798483610300884095459404),(64,37782326473739374294351901),(65,66528037625944),(66,20605062415814132859445798327413891100),(67,1342130966025822218),(68,1139512972521398418),(69,139096341807136),(70,927828394523099279),(72,1693419988130340967),(74,68725987041312),(75,1121525515335147634),(76,66526963752991),(77,16980517037),(79,68726725247035),(80,139104932995150),(81,4766908530817115286564888622915607),(84,2312449737668424247267662166745110),(86,1134993975838253089),(87,891425031574052344718489354278),(88,517972787932479526),(90,132506923581645),(91,1058472916428152946),(92,109412029908202684592807978),(93,247724370334834713),(95,120410079911963),(101,7583563793),(111,9335137998015349612658),(113,517963990765641781),(114,1441220604195110944),(115,1008920128266493985),(116,14228750536),(117,13577312604388663763017),(118,1135030262003892257),(120,14351832620417824284678),(121,563016481593196636),(122,1080987066475348001),(123,70426718083504490834690182),(124,15101231311),(125,9150666051479267770566),(126,17594266599438),(128,93698613920561149874987046),(129,247613398103517339262421909510),(130,579421831705618386133667209248),(131,544999333566054432),(134,136129065544303796074289267346410903396367),(135,8523413688831578546310),(137,981886983817388059),(139,76171182131347190535807091),(141,76171514199764863850987635),(145,10551947481160811274251),(147,103367400792108542871592982),(149,139104597442794),(151,3189129079498501617188107814150684140422447110),(152,11438305440069153341480),(153,65893320177534707198853134),(154,16174686353),(155,707150362641645626),(157,9150422813659485626426),(159,491552),(160,131956093378672),(161,517972787999858726),(162,68727060914280),(163,1080950779504500769),(164,8276050092462848744593839612354630),(165,100066162573335),(166,4746638510286148794878871739301920),(168,16175079636),(169,1135043460572610649),(170,1121523315976560841),(172,517967839459205205),(173,113648177448559561736388662),(174,13208990287238907355206),(175,8080520668986196787347),(176,1139547611097555058),(177,1139547610761756872),(183,1843233),(185,53171148218447224378777976373722177542),(186,14351814606019314769930),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,1288046537603203086),(191,1139547611097325726),(192,37783396492984790827851801),(193,1080987068085764150),(195,413),(197,53332421107741),(198,86871082541087),(201,53332488216593),(203,175925820104729),(204,12214255646),(206,9335174029561348849864),(209,68727597850712),(210,34760233285634434651316262),(212,136129065503743931046839593349617379590150),(220,55497297305169081291358454672856989719),(225,1058472921126355058),(226,270233571908861974),(227,74962293205176722878677106),(228,931024605758256128664122351638),(230,10604478497),(231,14905419600110310195234),(232,95117554827398),(233,369),(236,1121528813869998255),(237,9298240006267967594703),(238,8264852994036614610977),(239,14228750535),(240,194621209362531),(244,9335174030106943537182),(245,1324114368224616454),(247,8892371075658583056529),(248,13761721467540317995042),(249,27505276271257128777539606),(250,15503515783),(252,981896882577531018),(253,837748703111888927),(254,14942268070955837972498),(256,120407060537458),(257,175925820121117),(259,986400482003206258),(261,508960090381221905),(262,1080987068354723898),(263,921139219441970303187357696050),(264,711652312128872478),(266,74962256302711064495333524),(267,1139543212648259791),(271,2170472872860861767495074378301450),(272,13872496542763753201752),(274,3209981194294905790478),(275,3813583975953095399874167421898407295639011343),(276,9150287690829002579996),(277,20605326094568736334550798092787392546),(278,1548320),(279,76171477279255116050219122),(280,15101231249),(281,1053944578930204810),(289,1414190210337841178),(290,98967926169768),(291,11807051246234088898592),(292,1121525514999603314),(293,1058470170803470504),(294,8855446061762875154486),(295,13355924648407215857675),(296,98967590625448),(297,16980582514),(298,138554573168781),(299,76473265746556739791331473),(300,39880612835046621321395870992745816074),(301,9298276029017134923869),(302,539804123671144490682269941792),(304,1058466322848489614),(312,277328793864097631546246447120),(313,6641625099887354978334),(314,47834259308566),(315,517249969361716922252418954640481151582236),(318,8892168412026620747834),(320,33853944816855327812714540),(321,1414163272303001611),(329,1139547061341495411),(330,11289920815357093109778),(331,4125806661722910743014263376384913609589063714),(332,704545),(333,99517816004722),(334,247724369865023502),(335,19109721485375612037220243545558081558),(336,1058472916629209118),(337,1085466478256726161),(338,9335174026812368273522),(339,10551785325185745502233),(340,549957784193497929607120731413282958934050),(343,921139219441970303187357958226),(344,1450016),(346,950361788171845811),(347,6510313504),(349,56221766033153742198685836),(350,31608697296444705490859237808514012121835503763462),(351,131951999451169),(352,76171514199764864320782451),(354,136355549880488),(355,1139547611097563281),(356,1121498023584948377),(358,29319698144455136666443802),(363,6862436520889397010458),(364,2332739577330310856690096788619295),(366,1612415116274950179),(367,1062978719843696715),(368,6752323570481717518472),(369,16174973073),(371,127558852821198),(375,981897982156300435),(376,136351858475181),(379,4243215057748501389391),(381,594277112176858300195044327455),(383,10551893412126692425745),(385,1585333595798167584),(386,1053962723623813234),(387,123155906691105),(388,76171514159228618041065587),(389,9298240006262598221958),(390,981883686357368946),(391,34456525915544701768908806),(392,1139543210299195573),(398,74962034730071763123576887),(399,14020088509751536082989),(400,37783175023969513712836634),(405,2515266397298923014271456770277404),(406,9298240006267967348906),(407,563012083009683516),(408,75263971181233261386203250),(413,960673812940915499691307376719),(418,981886975428763675),(420,2028456387322359838346022978994186),(421,139102516641906),(422,491568),(423,21475328032),(425,21475229728),(426,9335151512111961227470),(427,6774587281134563412350251142021190),(428,2332724718724998253256490438705158),(429,202317723312173),(431,15100797085),(432,1805998431794724936),(433,2029367045683685834774),(435,138555176853619),(437,32438948806682),(438,98967590600871),(440,416),(445,846853145309220564802562342919),(446,1080950781651451934),(448,12027736546106405347334),(449,12027736550504451858438),(450,4612203964823819771929),(451,409860003831472142),(453,4464548965584940269600),(454,68727060914224),(457,963203790936997240536834424849),(459,1080966175754780784),(460,15906717873),(461,1657393389933256721),(463,544997684231807063),(468,371),(471,7583555601),(472,63228495937586),(473,53199119357155448965939336),(474,136905372278937),(475,1139547607003398258),(480,4243016879569929216022),(481,14020088512500852293692),(483,8634062631376522936435),(484,1139543211104600252),(485,10884029392041627942946),(487,13429788193594314154028),(489,8855491060922825105507),(490,129207784546474),(491,4612203994514123972650),(493,711652309847171095),(495,856757880895007686586643243027),(496,183623744045126),(497,1504245711217672206),(498,183623744045070),(499,826978101976098343806891646990),(500,428),(505,8264988108623579283489),(507,3691397142),(513,119857371365409),(514,63225878470678),(516,139104396075069),(517,9187564043223227007144),(520,1080992018707628235),(526,626446022704158281875865084041),(527,1017933924591100018),(530,2213825479221526577166),(532,7342856270845887787096847657205834),(533,12470512451469814947858),(534,391845606865494045),(535,120410819158130),(536,1115169303941853391809273635642691675551350802),(537,117112149532786),(538,120410684416114),(539,846782120142559458392667709515),(540,1441290985154633760),(541,9335137998011657822240),(552,31133049944347491539533841),(553,15100797081),(556,927828394858102817),(557,563013732679901244),(559,1085487917055484018),(560,63779392733266),(561,343),(562,1540279456911474758),(563,43435675926542),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(569,927827290380050463),(572,16174973135),(575,4868318102952823195197803130511382),(584,8389091360),(586,1558296054712647754),(587,856683826994317094600625569815),(588,1558296054712582170),(589,1558295504352788506),(590,1121520566324584562),(596,8707921672962785788108),(600,14942407690241203429452),(605,15052993577442286829597),(607,1823976541990764550),(608,68725986557981),(609,247617025508246573941046968348),(612,563013731606028348),(613,12618009843415447429145),(614,12987052816778052313120),(615,3579082699059637731350),(616,1841990940500246534),(617,12765628834750780792858),(618,12765628834200420605963),(619,56831271426894235342291427456484761634),(620,61147003124512628533347503401696133192),(621,355801964828901393),(624,5792971277609987088523),(625,307039356319764441765379637276),(626,193520556802080),(627,193520556769312),(631,194620672491619),(632,194621209395299),(633,15705333875),(634,129208120270962),(635,15705358563),(636,15436898419),(637,12617969311018801094687),(642,124806650757288),(643,481941791085092943),(644,1787984033285242952),(645,1824012830304206920),(647,916177787583101432530488442964),(649,1747451636638908488),(651,1058466323251191922),(652,1837523629186318408),(655,916146359718113031114648567858),(656,1751918947952836614),(660,846816880043695580120248672326),(661,1769933346462318598),(666,86441553801713007995387935),(667,1765467132310904838),(671,13282160193960348811304),(672,8670987648569691291822),(673,6510051359),(675,123624987836459926845317138),(680,4026925088),(681,136902688047273),(682,8671010159418250674290),(683,36272091640008665385730100),(684,6774587281134452704861462140092486),(686,4464634536726975143968),(687,14942272545964605792262),(691,15089702383366206349318),(692,8596943934656875757704),(695,299613227610234533879222730786),(696,33853944816845430664527916),(701,16980541613),(707,54408192818277211983061025),(710,14942425704640249831496),(711,15053106169082507141192),(712,37480722275694266527842348),(713,123155906756641),(715,123155772538913),(719,12765709898993713274909),(720,247605841542286926641138581510),(721,1825612476385536330874805383479311),(722,1523798),(723,111829881547431942942285874),(724,623997044324487282061497999474),(725,1135039063399170220),(727,202317723697256),(728,12987070831177367224352),(729,14942272559708702466054),(730,16616546745664767841152857628687286278),(731,17044175241230),(733,15052993577442018517068),(735,8265123192968470331414),(736,409868250168680467),(737,20771621605576233810990787261303758882),(739,97863179329587),(744,120410416455795),(745,113652751979878864227467316),(746,23575307942155871548686342),(747,76171514199764861837590708),(748,134155586912370),(749,134155586650226),(750,134154512908402),(751,124258908258418),(755,15089945614031377539106),(759,13724918087124272185396),(760,139104932561077),(761,13724936103172250435636),(762,1139547610090717298),(763,136905641074802),(764,8264938578374802260001),(765,139104664330354),(766,139100368904306),(767,1585335794821423189),(771,463919145969901590),(772,1010265461218782103421728317469),(773,1139547061006008435),(774,9298280541963484291187),(775,309515236545922659105659748386),(778,1693419988130267224),(779,206716307144808),(780,206716307144792),(781,206716307046488),(782,14315123814493904920648),(784,270248416054075421),(788,17594266632214),(792,1711436585663037532),(793,1711436585663037500),(794,1711436585662906428),(795,70730646661362233630933022),(797,1139544862318485692),(800,139104395567261),(802,265742616732360726),(803,2250768519609297657881),(804,62128917250080),(805,563013732679901276),(806,15200626076826045120544),(807,1630431714076123171),(808,70730425516595134570651674),(810,1441218403963764753),(812,508950190682718225),(813,53332488683552),(815,1035941727305842822),(818,14315123789751604543522),(819,2312442300355490579888528234397714),(822,15089887040847405711394),(823,9298275992726473170974),(824,3449143),(825,138550948626464),(826,3514655),(827,3547451),(828,136905574195431),(830,1121523862779265176),(832,3481873),(833,3186967),(834,15100747921),(836,175924612169745),(838,130306826453197),(839,3383583),(842,393248),(843,37781108803955435071840270),(844,3547423),(845,14499591230488700059682),(846,277331515939638287204440408098),(848,86445058993852977741291542),(850,8634112156672665083962),(851,3186983),(854,1751932143837470730),(855,32040223802813787805122570),(857,12618090908207934595091),(858,1139547611030405333),(859,3186995),(860,282284484801080869710603763744),(861,86441406191729420733243409),(862,136904701190297),(863,3383607),(866,13208413748962376736809),(868,3547447),(869,1441220608355901472),(870,32989308665882),(873,10551929453568162258958),(875,86871888756769),(881,3547457),(886,3318099),(887,8670987639222433071242),(892,262473514573395310948597170186),(893,28723388447),(894,32989308600346),(895,2312442301262406305528384630046738),(896,1693488158186807399),(898,12987016787981905813536),(899,277330306866150144393750085666),(900,432),(901,1121528813870399694),(903,104576031409769848825667615),(905,7018293144695921571928420030791706),(907,10551893412126692392977),(912,50583642456090),(913,11806898094158065664090),(915,11807051216545395376158),(920,122105197404644304371384354),(922,1085496717980950733),(925,3514715),(926,1080944184179867760),(928,1116972981198831736),(929,175930249535536),(935,1058472919582457970),(936,6510280736),(939,9297870661063897899023),(940,3416427),(941,3481963),(942,4564002723181297032928555589623839),(944,62126433763345),(947,10551929453568162258970),(949,13651153631026661179442),(950,1008919576832491553),(951,1053965468711075873),(952,8634112177563386011744),(954,981871586695659553),(955,68723436552224),(957,3449203),(958,420),(959,1058470171138973835),(960,76171514199766513923522731),(963,396364600662482975),(966,1139539913509396685),(967,104576695600647841765384221),(973,508960090381549647),(975,13208413754460270772294),(976,1017933374499733618),(978,481935743771099215),(979,1080950781651591198),(980,7859263322892843270280),(981,12322888965331752706122),(983,563013731270230048),(984,86871620321313),(986,65893319920804791843020817),(992,58829979639878),(997,1053921485226065969),(999,986372986695770134),(1004,175930249486368),(1009,1121523314097250473),(1019,1121528813870399713),(1024,1504258906229694478),(1035,4464634540575601393696),(1036,981871590655082529),(1049,1010262439420710375717817466898),(1053,8121024600),(1057,837749804301860922),(1059,8855419042361449373723),(1063,58830449360938),(1065,1008886590141939808),(1067,11585118278274758623263),(1069,68723436568618),(1071,819754099772031030),(1073,175925820129309),(1079,9298167939323516395550),(1081,13651153631026661310514),(1082,136901345615986),(1084,123705662603297),(1086,262466865186225991416331493382),(1088,1044962122311000233),(1089,4612231017210124394528),(1090,4612231017211802509372),(1092,837768498281513018),(1096,37781108803955435071840278),(1104,9298167939323515895838),(1109,159),(1117,37782510941182860168790047),(1123,28723617905),(1124,106394770266968805148909600),(1127,1058472919313989746),(1131,4612203964823819780118),(1135,1540347076943732806),(1138,981884780364947479),(1139,29319845736439718850330655),(1140,203424281813093),(1141,139104932503705),(1143,183),(1146,136905372786872),(1147,1040455772226838663),(1150,846853145309220564801958363154),(1158,1139531116543623282),(1162,1139542662825287794),(1165,28455182449),(1167,14462706763836066160646),(1169,7600878292668978028559),(1170,981871589849776161),(1171,175930249535520),(1173,1116991675178483832),(1176,132505379643537),(1184,1585329197751697440),(1187,2176931990524217401358),(1188,94909974516707936260407322),(1191,1504255607157899334),(1192,96768433111182),(1193,9150512881256066441231),(1203,3449209),(1205,2028471242300489109506482273075206),(1207,139104932765884),(1208,8264979067335235330075),(1209,1058473471284658290),(1210,1121520566325100658),(1211,837756402579759239),(1212,544999333096521760),(1217,1008926173902356513),(1220,139103993348269),(1222,1396172513025007638),(1224,12987070839973862924320),(1225,1080966175620202557),(1226,1035951070201561121),(1227,2028466291749516060052333485178886),(1228,3383611),(1230,8121122904),(1232,8671014676764458287218),(1235,129207314825423),(1237,3383667),(1238,8043600154838469697559),(1239,9298140884736309698590),(1241,311),(1242,1121530463741853896),(1243,86441775180671684450902047),(1244,3959685149),(1245,8043708259925788049435),(1246,129207314800794),(1247,554663030920027897868583698464),(1248,9150666051479267508390),(1250,86446239720617418101612558),(1253,138550948626493),(1254,14020088512500382261301),(1255,8707921672960638042284),(1256,9298240006267967209642),(1257,2629947),(1258,4612122900030191648799),(1259,1139543212648317130),(1261,8855491084563197567006),(1262,1040455772562309254),(1263,3514721),(1266,517946396431958042),(1267,355801964828868625),(1269,3514703),(1271,9298240005718076661856),(1272,4612231017210795745367),(1273,120410416455834),(1274,4612095878431219376150),(1275,9187537018878160076914),(1276,3416379),(1277,2580767),(1278,435807790716356108556700885127),(1279,517963990832963606),(1283,517964540790104090),(1284,123155906789409),(1286,927827290380279867),(1287,94909679837260135241580603),(1289,3449175),(1290,62266394973562410019053594),(1292,3383639),(1295,1117015865104736310),(1297,3416445),(1298,1139543212648112304),(1299,9335174029561348923596),(1301,18136064257745605194104854),(1302,1139547610090455154),(1305,3383631),(1306,433326771706860244160326934561),(1307,3416411),(1309,1135044010866016371),(1310,7505070978810781734718419558088734),(1311,139104932921458),(1312,8043618185727237677083),(1313,1414162721943052317),(1314,37782916774058281973399612),(1316,1085494517078286505),(1317,127008761233447),(1318,9335137998015349252265),(1324,1040445326933483655),(1325,13208413754460270542886),(1326,1121528813870227632),(1327,13651113095330338922551),(1328,8633787858466026315806),(1329,8634112154473641828406),(1330,66526963752992),(1332,8670987641972487217325),(1334,3481969),(1335,187),(1336,139104932921525),(1339,1013396237485088799),(1341,563016480385097815),(1342,8634058125027579117706),(1345,3039543),(1346,9187500967539139477657),(1347,9335137998015349260457),(1348,53332421484576),(1350,104576326557677776622018591),(1351,202317723697169),(1352,8892389116999019921579),(1353,3416435),(1354,120410818691186),(1355,1139534962686836850),(1358,72846488503903778604712080),(1359,8120565792),(1360,1121528813870293106),(1361,1139543212648317098),(1363,8338874179505261527154),(1364,139104597450987),(1365,9334831712004035788945),(1367,16980082805),(1368,16980476085),(1369,11585073225236054728730),(1372,1585320401255899168),(1374,15089999657227509891106),(1376,9298276019114752237646),(1377,111829918476942290041921591),(1378,30225396254380090508771338),(1380,129204025663563),(1381,120410751975539),(1382,3449191),(1383,851282596235452572),(1384,129207314784371),(1385,1396179110363324454),(1386,130872677099351581875494934),(1387,1117015863494377505),(1389,109416679050727388246532170),(1392,175925887229977),(1395,563016481593065532),(1397,9187537021625127215218),(1399,113648177709826069249294394),(1400,1139544862251368652),(1401,16712106153),(1403,1139531116543705242),(1404,409860003831472150),(1405,1121528813870399654),(1406,9335174026808475754610),(1408,37781108803954884980383758),(1409,1396179110363324438),(1413,563003285842837578),(1414,1058473471284396146),(1415,136904701657257),(1416,15503794342),(1419,1053962723422486732),(1420,1711436585663037499),(1421,8855446063957603205152),(1424,10551893411576601034759),(1425,14698561563),(1428,13356005721448725102666),(1440,7600896314770914394139),(1441,1139539913509298381),(1442,83566574952471),(1445,8855274911783164182555),(1447,11585046203638290464813),(1448,792729752825872427),(1449,1504253408134668358),(1450,9334867740801054752921),(1452,129207314825421),(1454,1396163716932059167),(1457,66526963793952),(1459,1657386792527921249),(1460,1630361895557636173),(1461,1008905284121591904),(1462,66526963761184),(1474,810742502202261534),(1476,14698496027),(1478,14697521179),(1480,1098995421160906905),(1481,9298244509318241452204),(1482,1396163716931960863),(1483,3514711),(1485,6789217058629136621718),(1486,1040455772629491847),(1489,13208332681418425622535),(1491,94911671576630870917136428),(1494,1139543212648366256),(1495,30225285546889652440727562),(1499,563012083009732650),(1504,8892141388779454971934),(1506,139104396075189),(1507,1693419987324903511),(1510,1085496717980590253),(1512,129207314391179),(1518,1121528814205984944),(1521,8080619762471717273746),(1524,16980582581),(1529,9187239745015581425809),(1530,1116994972370542650),(1534,127008761258150),(1537,1711436585126035516),(1538,136128068501605072126751667825461470355474),(1539,139104596959389),(1541,7859141725703172726920),(1547,123705595469969),(1548,111829881506892948957519927),(1552,11585325462549315379253),(1557,129207314800787),(1558,139103993151661),(1559,111229698818183583327068231),(1561,9187500967539676381337),(1567,127008760971369),(1568,1117015865373171770),(1572,139103992914077),(1573,9335137998015014060238),(1574,708177872841491411418101317646),(1576,86871619936289),(1579,15100780697),(1581,9298140900131283918875),(1590,9187564045425672847533),(1593,8296297847302072330755097399410720),(1594,9334831710354567012497),(1595,86871888371745),(1596,66526963794007),(1597,1035914782559707169),(1599,16617195854583186365523331486006263823),(1600,203417369329699),(1609,12765664862997775466522),(1610,9335137963375833579550),(1611,16174686377),(1614,8855274888140710928435),(1620,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9a19fc5210cc9 0x1dc51a434389ea 0xd460ca881c80ef 0x17602e833502c9) (w 0x129a084c2ed0211 0x181420541658272 0xb9a176c679076a 0x9e413184011522)) (q (w 0x1dd219ac54903da 0x68c219816514f6 0x2b5c23b8bad015a 0x31dc01a80c10212) (w 0x1dc0c28c5104f2 0x84c14c84dd060e 0x31dc62880351816 0x5960c284dd060e))) (q (q (w 0x2e5c40a81a309ad 0x29ec1f4878713d6 0x2eb2109c37908ee 0x84c3b643698ad2) (w 0x10f41a0840100b6 0xda4056810915ae 0xc1c01a8c770182 0x9e40c28c5109ba)) (q (w 0x57c19e83388213 0x5920afc1d503ae 0x1c403b815f078a 0x101c060836900fe) (w 0xc1c13c8c77006a 0x1c626e818518a2 0x1c419a810918f5 0xb8c26e83070532)))) (q (q (q (w 0x119a038c4dd060e 0x327444f407786f2 0x32606483628213 0x3220afc03f0ba9) (w 0x274c1a74165851a 0x5d430e41d79566 0x19d44ef8123099a 0x9e62578869125a)) (q (w 0xc4219ac7070c2d 0xf3415b43118666 0xcce1f489eb07ca 0x6c1c885210c39) (w 0x47c24983e107ca 0x120428943398246 0x19d409181750ea2 0x304074436987d2))) (q (q (w 0x204c114880c86e7 0x2f402e800e8453 0x1762c681ce801f 0x10121a8c351115d) (w 0xc744a5437f8186 0x30606084e0863b 0x1b5a1d5c26d0cc9 0xeee1ff87b118ae)) (q (w 0x2c621dfc07f003d 0xd0402d43c58bc6 0x161c00f43d9803e 0x31e431685ae87e3) (w 0x61c3b487890c2a 0x22ac3b7443388ee 0x2be455c8368889b 0x139a233c1870e66))))) (q (q (q (q (w 0x13442dd44938b76 0x13860358566894f 0x1b8c31e8313069d 0x139c4bc873f0bc2) (w 0x2b4c28884ee89cf 0x12ec256832b0a1e 0x19b4376850b0e8e 0x47c31444ad839e)) (q (w 0x6400d80b08977 0x10c022884e8163 0x11614682d48087 0x1446068845d0a8d) (w 0x7a291c55301d1 0x2a447f45478fc6 0xa142e34553909a 0x312a2c3c2750ad3))) (q (q (w 0x72423445b989ea 0x7264b386711426 0x25d2021c04302f1 0x1d4446945c7885e) (w 0x1d4448746158c0e 0x12fc35546158c2a 0xa3421088ac8c5b 0x23e2317c5cb0b92)) (q (w 0xe9424a464392e2 0x194e1758b9a892b 0x125626f84950b75 0x11232bcbc51709) (w 0x1aec3e4404581b2 0x248c400465d9136 0x7943e384308cc3 0x198406c804508a2)))) (q (q (q (w 0x1b2456682dd0cba 0x1df408e867513d6 0x10c650a83e90e12 0x2254228c0d91605) (w 0x197638486c9115e 0x2502330c0d915f1 0x134230ec5210c3a 0x2a242dd80d101ae)) (q (w 0x1c12331c751053e 0x11820a4c5110292 0x1ed43e144618bc2 0x22fa334c8251212) (w 0x19ae48488a50a6a 0xe4433fc52b123d 0xe464ff82750036 0x1fe219ec33d0cd5))) (q (q (w 0x1a1e03a88930f1e 0xe1a34fc0750ff1 0x222c52086630082 0x32041f4873b112a) (w 0x10621083711526 0x3643b3829f0c85 0x2a4c4748c810082 0x10841f483710cea)) (q (w 0x244ee40418046 0x198e3b387128013 0x239444a818b0ff1 0x44c2d2862901b2) (w 0x224c21688028317 0x1a8e5b688a2885b 0x10ca35dc4911231 0xc6c19746c38a62)))))) (q (q (q (q (q (w 0x2072367c0ed10de 0x2c043e846d58922 0x222a36bc8bd106a 0x170c1c646e58922) (w 0x364051888e8dcf 0xf2e1e581308147 0x16ea374c92301f9 0x1d444f585118a22)) (q (w 0x225c49186fb0666 0x20da375c0d9107a 0x28240c546ed8922 0x40a378c8ef02ce) (w 0x1d4407e848100d6 0x210445e84cd06d2 0x47c5208ab91162 0x48c4ef8643024a))) (q (q (w 0x1412081c3e90cea 0x312c52686411562 0x13341b446f38b2a 0x2ae445888bd1116) (w 0xcea1b4c3e913be 0x228c49e875102ea 0xfa433a81231252 0x13f403e891c8677)) (q (w 0x198c2d247078ebe 0xf7408186f30cc7 0xfa433a8371146e 0xcd2389c6f10682) (w 0x1a542668335864e 0x22f41a785e30d96 0x190c0928c5b1082 0x1c2437183e913be)))) (q (q (q (w 0x229238ac1870f12 0xadc12d84af04f2 0x246212dc3e90c52 0x96e12d88af124e) (w 0x16b428687130e2a 0x9e61a087090dc6 0x22b444988e50809 0xa0213cc34104f2)) (q (w 0x3b41e289f10486 0x126c3b783a30de6 0x2b5c21081250e1e 0x9e414c898306a2) (w 0x1bc41ee85ad0a1a 0xdc45118a3713f2 0x22ba121c01f02ce 0x1704290427986d2))) (q (q (w 0x225c44e8513074e 0xa061f486750246 0xa0423381750e0d 0xadc19d84ab099a) (w 0x48c32789df1572 0x19d40bc806b0c52 0xd2c1e4428187d2 0x1f141a7840d0626)) (q (w 0x18a417f82790502 0x18ac2d683410206 0x1c2437183e90cea 0x16e41b887590c9e) (w 0xa0600f83dd0486 0xd0412d83410205 0x7c14087090dc6 0x7c56d88808207))))) (q (q (q (q (w 0xc341d3854904fe 0x16e42fe86410ede 0xdc43ac818d07ba 0x14dc169425b82ce) (w 0x2144295831b069a 0x16dc590806914f6 0x1b24092805b01b2 0xdc451b83df0e12)) (q (w 0x2b5c1f48b970cea 0xd04140c29902ce 0xf54177433b8a1a 0xa1410c87a10e9e) (w 0x7a177c8570dfa 0xd4412d80ed0676 0x90c37881670206 0x224c47286448207))) (q (q (w 0x96e45688ef0487 0x40e08181671306 0x1ef219dc4911211 0x315c5a289e71952) (w 0x2d1434287bc86d3 0xda408986a105fe 0xfa433a83411116 0x2d121b4c103003e)) (q (w 0x228c4a983c58d0a 0x14de207818c8793 0xc4c31e85fb02a1 0x16e610187f88a93) (w 0x16e2378c5350b49 0xd0437886f380ea 0x19d43718369003e 0x14dc08183e90e12)))) (q (q (q (w 0x26b21b4c10302ce 0x1f92378c72318ae 0x59c40c818f18ae 0x224c37886448e0f) (w 0x1c24371801f0682 0x40c1b488ad0e0e 0xc6c0eb410382ce 0x1ef4347871686d3)) (q (w 0x3642d246f18db2 0x1c2437184388e0f 0x7fc10e85b48e27 0x279456980d5062e) (w 0x2be41c381d7153e 0x26ec47088db111e 0x59c46a88451152 0x10238ac7090d92))) (q (q (w 0x1c541fe87198a1a 0x1c5608188ef0e26 0x22a438dc92711c5 0x22f40d188be8e3b) (w 0x1d2662b813a8e4b 0x167c27d85350ff6 0x104210866b0d0e 0x28dc33a8b970b4a)) (q (w 0x1c54477837107d2 0x1cc22cfc1030a1a 0x12fc1a78655062e 0x1a1e38386448cab) (w 0x40c45488ef111e 0x194156830e8e2b 0x3f431483f700c6 0x31042734065827e))))))) (q (q (q (q (q (q (w 0x22f41fe830f915e 0xa6c54b44e78e2a 0x1dfc5ce830d038e 0x71e27a8a4d179a) (w 0x17745cb8a1f11bd 0x2c15d86d101b2 0x14c02582fd03e6 0xfb413182190466)) (q (w 0xe640f68a4906de 0xd2c31c830d0626 0x17ec0c583110c82 0x4941fe83f908f2) (w 0xd1c0e385a509ce 0x167c38a88ef02ce 0x12e24888e28017 0x14e00581031152))) (q (q (w 0x62e4578c410b61 0x2d745e382050ccd 0x1b244b3832706a6 0xe2c08f85ed0dc6) (w 0xb342ae873f0e6e 0x22bc620818b095e 0x22f442088b10b4a 0x44c4e581c48317)) (q (w 0x222c1fe818a838b 0x14c005859f117e 0xb34452418b91de 0x22520a9c1531232) (w 0x3644fa41c79176 0xff40928153038e 0x14c00585a50316 0x11ca005c25b11de)))) (q (q (q (w 0x59c22c876d18ae 0x59c0c681030802 0xa24115400b8016 0x9e409f83f7012a) (w 0x222c45788b9153e 0x22c442088a9117a 0x9b40ba866480a7 0x2be418b8315007e)) (q (w 0x1b341b58695070e 0x21944518943051a 0x1d42081c1251252 0x16920a9c467090a) (w 0x2c081818b94ca 0x71e0c588e0831b 0x2c477818d00a5 0x7b613685b4831b))) (q (q (w 0x3541c38a9f00d2 0xa340eb8363062e 0x214448589171226 0x4940c688d3112a) (w 0x14e477800b00a6 0x636483818b11f1 0x32a4350405380a6 0x19d43de8685168a)) (q (w 0x222c45c83e9075e 0x227c08482d683e7 0x14c47781f3024a 0xc5c0f642338016) (w 0x4fc3db87c7153e 0x2d1437941ed9246 0x1a403581ed0d0a 0x1c241c38af90dc6))))) (q (q (q (q (w 0x494081823309b6 0x2c02988ef03e6 0x283462b87e08207 0x40c44781d702ca) (w 0x2c47781f3024a 0x32a43e1410380a6 0x26b434287c282cb 0x23bc4498b03075e)) (q (w 0x22b448187090d92 0x14e00580530206 0x40e3e88ca91021 0x23bc00582fb113d) (w 0x8ce3a888ae83e7 0x23bc02983dd0e31 0x98e620823284b7 0xa6e146812505ad))) (q (q (w 0x1ef212dc25b0319 0x7cc15dc3af07fe 0x1a7a029c05304b6 0x1a6418c85a50a6a) (w 0x14c0f9c709027e 0x240a029c25b11de 0x32a421642cd875e 0x22b416687c30b4a)) (q (w 0x2c477825b00a6 0x96e06c840480a7 0xd4447782cd80b6 0x14c17dc29902ce) (w 0xc3634287dc85fb 0x305c3f243118f7a 0x1014188434b924a 0xa6406c818f0322)))) (q (q (q (w 0x14c17e88ef00b6 0x23bc0a9889e80a7 0x217445c88dd1226 0x2c4a189031242) (w 0x2d1434287cc82a7 0xe1c57c889f00ce 0x22e4481815311de 0x8aa0a9c00b11ba)) (q (w 0x2a7c09f83f7055a 0x22f442088b104f2 0x9e645780951116 0x2be40c587071145) (w 0xc5c18a83aa85fb 0x225409f869502ea 0x1a417e88511216 0x23bc13c838715f2))) (q (q (w 0x1c1c57c427982a6 0x9e444788a905fb 0x18b20c6c18d11de 0x1bfc1fb813101aa) (w 0xe9c134826d0b82 0x222c45b8a9f069e 0x1b2437188b1117a 0x193c38486990246)) (q (w 0x227213cc3710eb2 0x3643794311878a 0x110426887110856 0xe9c38784d30b82) (w 0x1ac1e481ed0622 0x4941c38af909b6 0x1b8c091864f04f2 0xfa439d87090d32)))))) (q (q (q (q (q (w 0x1c8a0f6c3710eb2 0x1b8c0b383af02ca 0x5960c681530e12 0x9741d786850f7d) (w 0x70c477816503da 0x14340b38153031a 0x287c3a8415380a6 0xaec1314165912a)) (q (w 0x54e0a9800b1172 0x23bc2d2866102c9 0x26e43fc416582a6 0x5920f6c075031b) (w 0x54e477815303e6 0x23bc0a982431159 0x5961a5898282a7 0x1e840f180070aa9))) (q (q (w 0xfdc3648285172a 0x36402984f50e12 0x1e0a9829900b6 0x1cbc26381e116d1) (w 0x12fc26884410e8a 0x2c84387828100d2 0x1dbc32883df0b6e 0x1db41a8864310a2)) (q (w 0x16c06c81cd029e 0x2e5c38486990532 0xdc43ac83e90e76 0x14340ca816f02ce) (w 0x54c477800700a6 0x63c0b381cd02ca 0xdcc10a400782a6 0x59627a8b0d17fa)))) (q (q (q (w 0x5920f9cc570f61 0x1b241fa8b9503c6 0x70c2c983070e12 0x59c0e681850016) (w 0x23bc02d800700a6 0x177a005c1530532 0xeb420c884f09d6 0x1cec2ea84d5043a)) (q (w 0xa2c5ca801907d2 0x1c241fb86c9050a 0x190c428876f0b6e 0x6540b383511306) (w 0xa6402d80d90322 0x7341ff8a76842b 0x23bc005821502ce 0x14c0a9800707ba))) (q (q (w 0x2e25e84e4800f 0x3a4554844b0945 0x143a029c293144a 0x1b2c34e415389de) (w 0x288c36c86330c6a 0x222210ac6910d1e 0x8765268051178a 0x64c242826b0c1d)) (q (w 0x22c43928a9f0a86 0x64e45f88bd1082 0x90e29f858d0ea5 0x7a0c9c193115d) (w 0x222c3de8193043a 0x2a720c9c8ef000e 0x87614985950562 0x2c33d823b00b1))))) (q (q (q (q (w 0x277c0ba82f90126 0x1b8409089990d02 0x1b5c21286d90dbe 0xa344a3831b01ca) (w 0x228c3e889531296 0x16654f816710ca 0x21e04384bf0d61 0x47446b89d501aa)) (q (w 0xa3413386d70242 0x228c3e889531296 0x4c2049c16710ca 0x8ee35582a91506) (w 0x229414682250b49 0x23bc50f8036844b 0x8ea12ec1930636 0xe540de82370b1a))) (q (q (w 0xdc3d784ff040a 0x974146810713aa 0x1434112831b0bc6 0x64c10e80590126) (w 0x235a02cc55b11de 0x248c3ab836902e2 0x64c10e816700b2 0x8740c9804b11de)) (q (w 0xe54511827680b3 0x41c049c6db088a 0x249c34b80370f5e 0x19c18d85e3051a) (w 0x234c3e28919112a 0x87402c890b122e 0x23bc003848d0326 0x9f4543888880b3)))) (q (q (q (w 0x22f20c9c051178a 0xc9419a421d953e 0x1c9409f8789090a 0x22fc2f18841030e) (w 0x8141214225917a 0xdc3d78107090a 0x89410e42438bc6 0x143444588af0326)) (q (w 0x16447785ad000e 0x896526892a843b 0x9764518051003e 0x14bc44a8a1f102d) (w 0x75c00f827b175a 0xc4c251810b04ba 0x2f1431f85e10896 0x165420680e91552))) (q (q (w 0xdd41f1425d8526 0x1d1425f858d00d6 0x10641d085cf09de 0x13942ad84a3094a) (w 0x47451989ab13be 0x1b64370810b0242 0xc6c14680e500da 0x396248894a80db)) (q (w 0x11dc3a2870d02a5 0x12e40ad858d06c2 0x277c1e1800b099a 0x1b844d58a2312ce) (w 0x225c36c86db0dba 0x229418d89270bc6 0x54e2ad848d0a1a 0x1afc0adcb5d0b49)))))))) (q (q (q (q (q (q (q (w 0x9de14683530db2 0x9c40ff89b315a5 0x23c2d68317062a 0x8ea13cc92d10d2) (w 0x740ff8237097e 0x26641678b0305f2 0x9e41a786d90d7e 0x156c2868121023a)) (q (w 0x8de4968869051a 0x5e44a48069010d 0x1b1c360867513f2 0x35413881ff15a6) (w 0xd8c18b8315019e 0x24b413b823703ae 0x23c2d6855b10d2 0x13442c74237851a))) (q (q (w 0x6f406a848509fe 0x41c3d78121023a 0xda44ea88d7006e 0xa3411b831b0bc6) (w 0x87412e80e502a6 0x54e00388ef00b2 0x1dac24284bd12d5 0xdc3d7812101aa)) (q (w 0xc6c1b488d71356 0x2b0447186d9051a 0x2354422871d111e 0x87412e80e502a6) (w 0x54e00388ef00b2 0x41c3d781110125 0x178c1b48927006e 0x245c48c88950636)))) (q (q (q (w 0x87412e81531216 0x1c24688ef00b2 0x8ec05281fc806f 0x12b415685cd05a2) (w 0x9b42c88b670c26 0x1da43648a9304d2 0x2a7c09f84850902 0x1c241b88b6314ca)) (q (w 0x21044588233030e 0x23bc44588af117a 0x1c246850d0c56 0x16601b88b90ab6) (w 0x1a5436c8c730b1d 0x19240c38b63090a 0x22e44578059117e 0xdc4588841117a))) (q (q (w 0xa5c18a813e80b3 0xdc4134826d1526 0x228c4a1828d0d2a 0xec2049c92910ca) (w 0x4c2b3874709de 0x128c5e884190e7a 0x156c0b3810b1696 0x227c16b814110ba)) (q (w 0x41e28680070212 0x1bd4008883d0d35 0x1a403583830d5e 0xc54271833316a6) (w 0x13fc309813f0406 0x9a4136859116ce 0x1a5436c876913d6 0xfa453284850902))))) (q (q (q (q (w 0x41c32482b7030e 0x123428688ef0126 0x16401b80070ab6 0x90a008c1c70c56) (w 0x227c4a2806d0636 0x1b6072885d1242 0x21a449683150795 0x1bc493813f051a)) (q (w 0x1b64364826904da 0x1b40c38709153e 0x1c28688ef01ca 0x12c0088059006e) (w 0xf2a008c0590022 0x1a5418b831504da 0x23bc44a828d069e 0x61c38486d90d92))) (q (q (w 0x4448988511216 0x46286803700b2 0x22f401bc0990b49 0x2c2dd4059915e) (w 0x18a403587330ace 0x1b607e8751030e 0x299449488651296 0x37c2d288ef0146)) (q (w 0x26602c8011000e 0x9b4034806b0b69 0x41e34a80fd04d2 0x24a443288a31286) (w 0x23bc2d280a314ca 0x16400880070132 0x1c06f86ba8133 0x4604c80590022)))) (q (q (q (w 0x2254084c707020d 0x242c008891311de 0x4602c809910a2 0x16637089df0605) (w 0x44470818b11a5 0x26606c88d68023 0x7c01cca590071 0x3640e44141877a)) (q (w 0x71e52c801e82a7 0x4600381410021 0x8920e4c5950c15 0x2042028c051178a) (w 0xe1444887ef18ae 0xa3400f80511296 0x169445e88a301b2 0x1064591876680a3))) (q (q (w 0x1f740a981810d26 0x22fc3398c570276 0x10e40c986f082a7 0x22a444580d902a6) (w 0x4447780510b4a 0x2cc07b4153800e 0x2f8c4bb85bd05e2 0x55c56781b7066e)) (q (w 0x112c227840f0946 0x7245548bc50c7e 0x204a059c4e90b2a 0x85204cc7f90132) (w 0x5e44a3826704d6 0x178c20789230f76 0x4440eb883d114a 0x2662d689cb0132)))))) (q (q (q (q (q (w 0x315c03a8b450c89 0x1440a980b30132 0x1c008855b0b4a 0x392028c8ef02ce) (w 0x24e45e80930c56 0x22a04cc6850f65 0x168a059c6850276 0xfdc0a780e5851e)) (q (w 0x2cc339862901fa 0x222c06c86590f7a 0x123442088a91172 0x4ee06c864481ef) (w 0x169407b815383da 0x23bc028850d0126 0x14600880070ab6 0x10540878ca912ed))) (q (q (w 0xb9c1ce82c5040e 0x273a049c4f50f1a 0x2ff44e0802f03aa 0xc2c1dc81f7119e) (w 0xd0427a841f0dde 0x10bc05b8342805f 0x43e0a880b7952a 0x1e34074839d05cd)) (q (w 0x8c43de415789ea 0x22a445c86590303 0x19cc32280748327 0x2dc08781570326) (w 0x14447785a50146 0x1c0a08011000e 0xeca028c2fb0023 0xb841178b6b0546)))) (q (q (q (w 0x13d4013803303de 0x9c05b82e2804f 0x1e340b2402781be 0xce27a802f03ee) (w 0xdbc1a388f701f5 0x28c1a1841904ea 0x80442980270066 0xa640c2800717a2)) (q (w 0x59c1838a090b26 0x14427a8011032a 0xef401c8540804f 0x1c02884f5004e) (w 0xce0b38536804f 0xe602d84050f79 0x36401c818f0619 0x9c477829900b6))) (q (q (w 0x36420280110322 0x4414c88ef00b6 0xbe049802e8073 0x19c41b78a4b1729) (w 0x16c27a877d04ea 0xd0c20c82990146 0x8045e88033005e 0x59c008802710f2)) (q (w 0x3e2008c039000e 0xe400889a7085e 0x290a008c007004e 0x22f44518811051a) (w 0x112c116863c804f 0xbe1498b17078e 0x2d4a019c1091285 0x2d9a01cc3d1185e))))) (q (q (q (q (w 0xa62028c4ff0a02 0x24e0b38351059a 0x1df4146867102b5 0x37e45e88ef1146) (w 0x3ee0df885b10d1 0x16940c5825b1129 0x37e06f88ef04c6 0x1b64101410f85f6)) (q (w 0x117c4a94157830e 0x16943b386d30216 0x43c00383e90cea 0x23bc451816715ae) (w 0x219449488e10066 0x228c45e816715ae 0xe0447e403391de 0x1f3c37b871108ea))) (q (q (w 0x4c085811d0ace 0x16943a080d90ece 0xfa433a8b970402 0xf7400281571022) (w 0x245c47788a30066 0x59c4328ad7117a 0x1c087848d0a1a 0x5ea01bc0370067)) (q (w 0x1a1c44a416581aa 0xde4778037115e 0x5ee183890d05c5 0x17842b284eb0bb5) (w 0x9c410d831f0b12 0x5ec076874303fe 0x242c42881910b5a 0x61c3cb86d9032a)))) (q (q (q (w 0xa1c14283710eb2 0x19c45ca80d907ee 0xa640b383510efa 0x14f42e9417b80b6) (w 0x1a426885a10f0a 0xc5c17a85b71642 0xfa433a81870f12 0x63e1fb82870516)) (q (w 0x1c44353837b03d5 0x9a413685e70cca 0x64e1f48b97069a 0x244c0c9831b031d) (w 0x19c41438b9502f6 0x2144485877d07ee 0x1db40ca805b01b2 0xdc14c83510ede))) (q (q (w 0x1234286816711de 0xcc0878011000e 0x63e2178a0e8067 0x5ee0b3817b0edd) (w 0x13ac48683a10851 0x78c296802d07de 0x214c169838900f2 0x80414286710eb2)) (q (w 0x5ec1fb877d06e2 0x1dbc0ca805b01b2 0xdc14c8a09060e 0x44019800511de) (w 0xce0b38007021e 0xde07e84e10c51 0xdc06a80cf09a1 0x16e1828150806f))))))) (q (q (q (q (q (q (w 0x19cc008802f000d 0x210407288a8805f 0x10141fb80fd0c52 0x315c03ccb45029e) (w 0x123401780e580ea 0xbe4778033000e 0x19dc01380f70b49 0xcc01788ef0e12)) (q (w 0xf143d94027800e 0x1fd4403810701ef 0x283418c818d151e 0x264c31f857f004e) (w 0x61c3b4813f0626 0x9e01988ef005e 0x9c03a81b100f1 0xcc003848d09d2))) (q (q (w 0x272c1a7402791de 0x61c36c802701ca 0x23bc0198007091a 0xcc008805a804f) (w 0x602003c007004e 0xbe01988b9075e 0x20341d780f70c89 0x61c36c85b902ae)) (q (w 0x1e6343807480b7 0xcc48a802f00b6 0x44003802711de 0x7ac0008294805f) (w 0x199435386b70262 0x1ae4365832704da 0x222c45f8a9f069e 0x14344588841117a)))) (q (q (q (w 0x91c3be8671004e 0x23bc00381870db2 0x1e43394001805e 0x23bc019802f0002) (w 0x1e01983fd0003 0x22f445c80b303f5 0x54c00385a50066 0x9e01988ef0b4a)) (q (w 0x9c01980750ce5 0x221445f402f91de 0x55c45e88b71172 0x1c9202dc2291396) (w 0x16c2d280330e92 0x19140088027000e 0x1e2d2802f01b2 0x9e01e80a70ba9))) (q (q (w 0x18a403283f70032 0x210445c86b901fa 0x191406c83dd1162 0xff401785a501b2) (w 0x5bc0008033000e 0x194447c40018066 0xbe18c8620800f 0x22f2019c10b0df9)) (q (w 0x2d4400f405b861e 0x2ce146815a80f3 0x49407888fb0cc9 0x3441e6887c81cb) (w 0x3de00b8a07151a 0x82a0a9c06902f1 0x42c4de415b84de 0x9d40b8807682f7))))) (q (q (q (q (w 0x128c25284190742 0x16920c0c3790216 0x1e2430b418d8ece 0x86c2c485648327) (w 0x6fe35d88ae8363 0xff44a983e511c1 0xbc4f588111952 0x15cc10c83a107d2)) (q (w 0xbe27c85951546 0xbcc2b283cf109d 0x19b43b28785041e 0x1df43bd8315062e) (w 0x86c12085648393 0x50e0ff814283db 0x4fc34a81c9040a 0xdc43ac81c989da))) (q (q (w 0x37c2d6802f127a 0x449a88651252 0x40a017c94b117a 0x1b6445e83af10c6) (w 0x37c0178943030e 0x12fc0318178805f 0xe4c06380c502e6 0x3160e7866504e2)) (q (w 0x9ac063cca90fa5 0x315c3f88695018a 0x16b44e58315062e 0x1b64434892d117e) (w 0x4fc1f48675030e 0x5ce5a28b028207 0x7be06f87130205 0x27140858af702a1)))) (q (q (q (w 0x7de62b806705fe 0x1ef40fb83fd1151 0x7f61f486750d0a 0x9c44f383fd1681) (w 0x222c3628b45054e 0x59c3fd83230682 0x2b341f486750b5a 0x1f7442088b10efa)) (q (w 0xfda101c695047e 0x1b145a2832b055a 0x80c0a783411116 0x2104458877d159a) (w 0x1a5411f86a5116a 0x4fc00f831303fa 0x40f780df005e 0x7dc1fe87fe83fb))) (q (q (w 0x7de62b86850f66 0x1f5406285390285 0x202c40487f5100e 0x50c1a080748287) (w 0x61c36c85ad02e6 0x1df433883e90cea 0xfa433a81f70d2a 0xc6418a8317003e)) (q (w 0x7bc01780df0626 0x40c09f81fd0002 0x2abc577410381be 0x40c0c387890626) (w 0x1f220a1c13f0002 0x24cc40483af1952 0x1fac29c80c482e7 0x24430b885d1242)))))) (q (q (q (q (q (w 0x1b640b9863d0bc2 0xfa433a81870f12 0xc5c18a83190626 0xebc04c40918d2a) (w 0xc640488c571326 0x4081802f027e 0x31a017c14301be 0xd3c4a289cb075e)) (q (w 0xbc0c386d901be 0x160c2d7402f8206 0x1b6449388bc8123 0xf341f24099830e) (w 0x22a42bf806701e6 0x32a41fe85bd0f7a 0x994241852f0ade 0x68c30b89cb064e))) (q (q (w 0x18ac3ee813f0d2a 0xfa44f5878901be 0x61c36c86cb0bc6 0x445a8841005e) (w 0x3ce62b8672818b 0x37c04c862b018a 0x61c36c8927005e 0x1ec1a740c5805e)) (q (w 0x61c298819280f7 0x12442f188b51172 0xbc00080c50132 0x1e61328078805f) (w 0x1c1202dc4dd00b5 0x16c62d40998672 0x315c5fa808a818b 0x1c0431e40df917a)))) (q (q (q (w 0x22ba081c13f0626 0x316c08980c501be 0x37e4778a40818b 0x35407281e5059d) (w 0x191411f831505ea 0x4944268a9f069e 0x1df433881870db2 0x49448388ff01be)) (q (w 0x542062c001018a 0x16c45784a3085e 0x40c45c405b805e 0x22d40c3878900b6) (w 0x16e00088bd117e 0x364054847911c1 0x123400f83411146 0x193206fc93510ca))) (q (q (w 0x1b4c2dd85d504de 0x7c1a088a309f6 0x143a080130ace 0x47409087ab11c2) (w 0x61c1d088651252 0xfa45cb89eb0cea 0x8c41d787d081cb 0x37c4a180e5122e)) (q (w 0x80420c842f0b4a 0x24d45c488110946 0x1fe206fc1110216 0x4ec44a40e58276) (w 0x16c0c580de8207 0x401780c50216 0x40c09d807481bf 0x37c2d288ef01ca))))) (q (q (q (q (w 0x314085805b0222 0xd040c6888a80b7 0x16c1f48675003e 0x9b413485b4818b) (w 0x18a206fc69500d2 0x23bc45180e58e0e 0x18c32a411180b6 0x1d9c23b86a28227)) (q (w 0x19d402d81110b4a 0x1eea0a1c8ef07d2 0x225c41e8113036a 0x1d9c068810309d2) (w 0x5c0a185a50296 0x18a436c867502f2 0x59c477818707d2 0x16e08880c500b6))) (q (q (w 0x222a062c66b0b49 0x140431941038e0e 0x29c2d141118a06 0x1bfa089c3f701fa) (w 0x19c419380a7131a 0x3643be813f07ee 0x22c4017805b0b4a 0x222c00088b51082)) (q (w 0x23bc44580e511de 0x2aa2017c05b0922 0x5ec3b3405b8bf6 0x2a447780a2814f) (w 0x35c15e40e5891a 0xbdc1bc83df024e 0x1cec5cb89eb0cea 0x1fc377414387d2)))) (q (q (q (w 0x39c18380730cbe 0x2c406b817c80e7 0xa4426387290a42 0x169c26a89f102b2) (w 0x1db403989110ee2 0x324c1d083cd0286 0x281c33a873b0ef6 0x62404983e90efa)) (q (w 0x22bc000899509f2 0x242c428816715ae 0xbc14c8421032a 0x6540b389830c86) (w 0x1ce017816f005e 0x141c2fd8aa90edd 0xc1c4c1829905c6 0x2b24601407f91a6))) (q (q (w 0x11ec4cb41438932 0x5b403580690c0e 0x52e14c849b00ee 0x13c13a847b1809) (w 0x12d4259814b091e 0x1cec33a8b9707be 0x56614c837907d2 0x8640ac8143000d)) (q (w 0x1fc076831b0dfa 0x242c42881671306 0xfa439d81870f2e 0x186a003c19511a6) (w 0x1e2424c83a30962 0x1d141f4873b030e 0x52c258843680ff 0x27ac3a2807f16a6))))))))) (q (q (q (q (q (q (q (q (w 0xde41f4873b172e 0x2d4c0a5407f8532 0xa641bc84d3074e 0x52c03f84f08297) (w 0x1c48985310f3e 0x260c14c88d306f2 0x654485885102ce 0x2b341f4873b13d6)) (q (w 0x13c45d140078efa 0x144c3a2803f0a42 0x11ec258845502fa 0x1004183407f88ae) (w 0x265456b80070297 0xd7426c415982ce 0x142423d861a82e7 0x2e420bdc4c70e56))) (q (q (w 0x64e20c802d0bf6 0x10f426c847b0105 0x156c0c98721005a 0x64e0c387690532) (w 0x6d626383610e59 0x1264220809102f5 0x61c3c487690936 0x296a0bdc3e90e76)) (q (w 0x11540be89970032 0x17620f7c45708f6 0x10640f782210bc2 0x6d20f7c90b10a2) (w 0x6d20fbc47b08e2 0x884232844906ee 0xeb40f7872103ee 0x13dc488817b074a)))) (q (q (q (w 0x62414c80ed0326 0x242c1838593039a 0x19d40c38789032a 0x1df456683e9172e) (w 0x44ca8ad70a62 0x1fa0bdc167005e 0x108c25a8083028a 0xa6424d84990882)) (q (w 0x2b341f4873b0cea 0x1dba03fc5310efa 0x1be20a1c32f0286 0x12cc041847b028a) (w 0x1fc0238143096a 0x5ec18d86fd0432 0xf740ac89130a62 0xfa43cb873b000e))) (q (q (w 0x260c0398299030e 0x2b5c4578001132a 0x190c485885102ce 0xbc0b7802f032a) (w 0x943d4802c800f 0x6045b5876d006a 0x6142518b551556 0xc1c50485930532)) (q (w 0xa62012c10b02ce 0xd61f489eb1002 0x5ac01a814b0ed9 0x1dba039c167132a) (w 0x3b427c8885022e 0x11c4048851880ff 0x11a4488856708f6 0x77420c83bd0026))))) (q (q (q (q (w 0x1fc10084a3094a 0x1403989130a62 0x3b418d80350eda 0x42c0b4816b004a) (w 0x2e5c0c387690532 0x282456b899507d2 0x654485885102ce 0xd60b68800804b)) (q (w 0x127c039c3a107c1 0x2e5c4f5846d0832 0xd414c837907d2 0xfa44f5829911a6) (w 0x6540008167132a 0x3a03fc007005e 0x3845aa80ff05ca 0x77409c80bd083a))) (q (q (w 0x28242c9818501ce 0x7c2048c005060e 0x14c437e85d3062e 0x52c2ea8913007e) (w 0x5f40f382870516 0x3644c68b9505a2 0xf740488093112a 0x64414c80ed00fe)) (q (w 0xfa433a81870f12 0x2b5c4ca877d0ce2 0x94485885102ce 0xbc0038195115e) (w 0x11ec1ac407f8002 0x181c590846d00d2 0x1dba048c37902fa 0x1dc1d085610aee)))) (q (q (q (w 0xf442bf809102da 0x13e42f18ae70c66 0x19d40c387970532 0x59c4ca83e9172e) (w 0x134441940778432 0x2c8423680690156 0xd45cb867502fa 0x27ac14c837900ee)) (q (w 0x21440b3899507d2 0x1bf436681951216 0x57c0be40358636 0x39c44a80d90516) (w 0x43c10081dd0026 0x1bf401a876d000a 0x9403f831b0d9a 0x22bc56b8a0910a2))) (q (q (w 0x6540c8829902ce 0xfa433a8007091a 0xba003c001005e 0x23f2003c00702de) (w 0x200438887031426 0x5a40b5811d0ace 0x1542009c29906f2 0x965d682650812)) (q (w 0x151401285450611 0x1804171402f800e 0xc6c48440358c3e 0x4fc2e48421115a) (w 0x1df43bd86790bc2 0xd42d282e709d6 0xbe0038545005e 0xbc01ac4f30e15)))))) (q (q (q (q (q (w 0x16641b6402f800e 0x2c3405a84a9161e 0x1de2a2809709ea 0x7a03fc545147d) (w 0x277c464409183b2 0xd4c1a386e105d2 0x24e47a826503b2 0xb6c03780d90055)) (q (w 0x24c52e84131622 0x53403f88f50b4a 0x1c017807702ce 0xac55082e28057) (w 0x3a2015c007005e 0x5c06f402f8c02 0x22540838077870e 0x25e03580de8127))) (q (q (w 0x234c47c80931225 0x24e45788511216 0x5c439783330989 0xadc0838037088a) (w 0x49442688fb0ea2 0xde1a28a410242 0x1d9a055c1d300a1 0x22b445c888b0132)) (q (w 0x31fc1c340bd9082 0x224c41e83df151a 0xfa439d8b970cea 0x1d9c01b884681c3) (w 0x61c39980bd01c2 0x11bc1f489eb0cea 0x234205ec75108ea 0x2f404940e18082)))) (q (q (q (w 0x1df43bd88e901c2 0x143431588ef0b4a 0x9b41a940bd8056 0x227c18d805e81c3) (w 0x39e42389451172 0x3fe4568095117d 0x229462d80770c51 0x169203bc90910d2)) (q (w 0x124403b410f9176 0x238a03bc0ff0156 0x3fc03b88d1021e 0x2f4477809301ce) (w 0xd6c1a740778056 0x24e3ec855f039e 0x133a055c06b02c9 0x38405580930e0e))) (q (q (w 0x1ce4371869914da 0x222c25784e50e7e 0x210445f88a91172 0x43c45240939162) (w 0x21a44968108817b 0x2544a288e3012a 0x24e1298093017a 0x24c48484911159)) (q (w 0xac03b809384a6 0x94c0df88ef000e 0x1d7a015c00700ee 0x158c03e823d0d5a) (w 0x213c3ac8ab90246 0xe9c1b887330cea 0x1a9445b818707d2 0x25406240779152))))) (q (q (q (q (w 0x13e462580ff0676 0x63203ec3e90cea 0x22e44458b1b0132 0x22c442088ad1152) (w 0x27ac33a81870e66 0xdc0bc409587d2 0x224c48180ab01be 0x124442688fb11a2)) (q (w 0x223a01bc3e90cea 0x11bc0688c810352 0x108406c8c930ea2 0x49400b85a511d2) (w 0x25401b8af9070e 0x1df439d877b00fa 0x1f6477802b07d2 0x3641ef84a70c29))) (q (q (w 0x2ae409180ab0b4a 0x1ccc33a8b970e76 0x22a4445818707d2 0x2f64588841115a) (w 0x26dc45d81611149 0x39c472855281cf 0x39e2d283e90cea 0x39c46882fd111d)) (q (w 0x1c477802b017a 0x94c33540bd80fa 0x169445d83e90cea 0x1f405e809281cf) (w 0x3fa03ec8ef000e 0x22b403b80938c56 0x49433140778b5a 0x2f61f4873b0cea)))) (q (q (q (w 0x2cc449410980ee 0x1df433880770212 0x25405e803680ef 0x1f4477802b00ee) (w 0x3642dd846a806f 0x2ac26885a506f2 0x2e5c2e08ab90246 0xfa41d387330cea)) (q (w 0x22a444588b7030e 0x39c4588841116a 0x94c493890880ef 0x1dc45681870db2) (w 0xac003807d006e 0x26c48c402b91de 0xed4329892716d6 0x37c3e28913035e))) (q (q (w 0x30c06a8067100a 0x2be41c381570db2 0x23e444a89bf030e 0x22bc428890b11a6) (w 0x1c0b388ef0056 0xde30684a28057 0x962a280250069 0x2c06b85670925)) (q (w 0x2174490894500da 0x19e2dd8750806b 0xfa44f583e701f9 0x159c490806680ef) (w 0x3f40bc807701ae 0x1f61f486750666 0x24841cb814f0109 0x21204ac37902ce))))))) (q (q (q (q (q (q (w 0x1ccc04a80510c12 0x2161bc81870ed2 0xc6c005811100cd 0x1ac03484d1010a) (w 0x1ccc1bc86b300fa 0xfa45cb81870f2e 0xd242dd804c80cf 0x1ac08e81710ace)) (q (w 0x524324404d80d2 0x22d445c83790152 0x27ac0c387331162 0x1df456682dd07d2) (w 0x1304089862880fb 0x1d9c0858036810b 0xfa433a85a5004a 0x229201bc0071116))) (q (q (w 0x1b64338892708a2 0x16940c3877d004a 0xb1a012c007006e 0x134430440378b2a) (w 0x2ac3598069044e 0xde406c86d30ece 0x210445a88a91116 0x19d40c387331162)) (q (w 0x227204ac3e9172e 0x184444d88970392 0x96c3be8acd05ba 0x18ac2d68431006e) (w 0x1d642d280950142 0xac477802506e2 0x124449f40b3800e 0x159c0a984d0817b)))) (q (q (q (w 0x1b42dd86b301ae 0x22943a883790016 0xb7412d889b112e 0x2e5c33a81870e66) (w 0x35e3be8acd07d2 0x216c03081e300f1 0xa3436980450eee 0x25406b888f11c6)) (q (w 0x19d433880b30b4a 0xac01283e90efa 0x13ac01c402591de 0x1154314804d0b92) (w 0x2b2c1d0894f08ba 0x217c2bd85e10c02 0x1dc38286bd11d6 0x60c44f824d08de))) (q (q (w 0x223c44b888b107a 0x27ac0c387690e66 0x16943be877b07d2 0x222463a87fa809b) (w 0x1af447587bd021a 0x22e410689e70e0a 0x1ccc45888411152 0x1694003810b030e)) (q (w 0x36436987670c8a 0x16941f48675009a 0x94477802b000e 0x2bc43468638809b) (w 0x172c2e785e10832 0x223c41e806680c3 0x169404a813b1136 0x23bc015848d009a))))) (q (q (q (q (w 0x2edc434404d804a 0x19e0de81c110b2 0x60c036800b0a21 0x225c445883d114a) (w 0x27ac0c38733111e 0x21445f406d87d2 0x96c03bc0d91082 0x1d8400c85d480f3)) (q (w 0x2374022811d0636 0x1e4454884511c6 0x1b43698767007a 0xfa43be86750ce2) (w 0x23bc015848d0b4a 0x16a2022c04d004a 0x151413d840d1342 0x223c37586e8810b))) (q (q (w 0x7643c08ad4812b 0x25427a80d90e12 0xd1c03f80850e16 0x1c02288ef02ce) (w 0x94c036407f8b4a 0x6f407d406d8b4a 0x1dc01a805101be 0x36431480fd00d6)) (q (w 0xd60c387690e66 0x94c01a86451151 0x169403f806d01b2 0x114477802b091a) (w 0x10d40444035800e 0x1d42035c5f5145a 0x1ac452800b0a22 0x1ccc2d2883d112e)))) (q (q (q (w 0x13dc1f489eb030e 0x20f42d280a90146 0x2e246889b111e 0x188a035c38f01d1) (w 0x18344d3406d8bee 0x1fe25b808080ef 0x3a45fe81e305a5 0xada040c4f50772)) (q (w 0x8e4043408982e6 0x279406781bd007e 0xa6200bc01700be 0x145c07440878d86) (w 0xc4c37e409584c2 0x26403e85a48167 0x210445888a90c92 0x27ac33a81870e66))) (q (q (w 0x22203ec8b907d2 0x1692044c1870ed2 0x49c45440998146 0x118c051c8b5115a) (w 0x37e2108b0a81af 0x22b445f89911171 0xde4028835681cf 0x14623a846f0e0a)) (q (w 0x200423a80b106b1 0x93c5b485cf0b4a 0xa34324870514c2 0x2074410882d1062) (w 0x277c4f58829102a 0x1d643be877b07d2 0x62c41a40fb86e2 0x28b415a85f48213)))))) (q (q (q (q (q (w 0x29843378a5e821b 0xb7a087c81d105a 0x88c00f41138afe 0x47612f801e822f) (w 0x7a090ca69003d 0x2f0400f41239492 0x50e5e6801e8273 0x7a0a4caeb003d)) (q (w 0x1dfc00f414d95aa 0x5664fe801e82a7 0x7a0afc273003d 0x96400f4165973a) (w 0x5a62fc801e82cf 0x7a0b5c33d003d 0x293400f407180e2 0x7e042801e82db))) (q (q (w 0x3a2042c087106d 0xbc31140878a9e 0x1414004402f8a96 0x13bc14688728013) (w 0x7820b8c50d0042 0x73c0d8831f0cde 0x1d140b88581139a 0x14f43cb877b0b1a)) (q (w 0x61c3be875b0a76 0x20843cd891b0866 0x20c441488150a1a 0xa6441a8477106e) (w 0x13ac60c84f482e3 0x5ee0f18a2a82e7 0x142c13482b3039d 0x38430b834f0112)))) (q (q (q (w 0xa64240848506a6 0xe7c04186d90f12 0x14c44148815030e 0x2261fa80948107) (w 0x20b431580831061 0x156c0038827106a 0xc5c2d981ce8107 0xc0415581e703ca)) (q (w 0x266409c8ad305f2 0x10e436c843b0d7e 0x85c2008825060e 0x2561468829102a) (w 0x10e40298135060d 0x61c4f286d90216 0x15d410c80951896 0x20b441a881d09f2))) (q (q (w 0x14e0418595000e 0x10e402d82e3060d 0x20c02981870db2 0xc6c042813e80a7) (w 0x1b5202dc81d106e 0x20c441b814b000e 0x110c1094083800e 0xa6423b804f133a)) (q (w 0x20841f4813f172e 0x20dc18d805b0106 0x209c41a882d00a6 0x13e4558007103a) (w 0x2672029c0510045 0x1fca018c4770062 0x4fc1be83191952 0x13c376871300b7))))) (q (q (q (q (w 0x7ca041c007103a 0x20a042c1cd081e 0x13e455804f02de 0xeda041c01702f1) (w 0x9a04acafd10ea 0x1d9c3698b5d03ce 0x207445a88b9075e 0x6ec38486c90d32)) (q (w 0x2e141648522804f 0xefc329895112de 0x30c1ed87a7035e 0x218c5818b5d0fe6) (w 0x4040f18027051a 0x4fc34a831304ca 0x1c2436481870db2 0x6c30e402787ba))) (q (q (w 0x11d408f842104ea 0xf44de85bf115a 0x1d9c36980d90216 0x22c440e88af1172) (w 0x1a640c387331082 0x30e16580230e12 0x26245a180270045 0x4e602782cb09f2)) (q (w 0x15e09f831300ad 0x22ba09cc04f0272 0x19720bec81d009a 0x6e4093404d809a) (w 0x2084324870500a2 0x20a4413882d1062 0xb2c011804d102a 0x61c3b487330ab6)))) (q (q (q (w 0x4e41f48b9713d6 0xa62028c04f04a6 0x2fcc5c2412784b6 0x26240c2837f0ca6) (w 0x164c18384f9024e 0x13c0288a0906a2 0x1442c98a09012a 0x172a028c8ab009e)) (q (w 0x9a04ac50309fa 0x13e45a189891156 0x9e165804f0046 0x1d9c06b8b8d04e9) (w 0xde4384869901b2 0x207206bc8b51152 0x9c06b81399156 0xf6a013c2cb0046))) (q (q (w 0x4ec581837d0d0a 0x9c45587090d92 0x5bc02882cb0046 0x9e027825300a2) (w 0x22bc40e80c30089 0x3c404140519156 0x8fc18a80d50cca 0x1a642a186950c8a)) (q (w 0x1df43bd80950e12 0x25140708083851a 0x124441b88691232 0x9c2ad81870db2) (w 0x44a028c8ab00a2 0x216c585809f0432 0xc84092882710de 0x3b414c89830842)))))))) (q (q (q (q (q (w 0x9541f940c3851a 0x8640858575065a 0x3b418d885b00be 0x13e40138351051a) (w 0x22e2028c8ab00a2 0xaec028405f8576 0x1d7433940d59172 0x44e45480f189d2)) (q (w 0x9c45c881d01aa 0x5c31440d580a2 0x124441b8c4d18b6 0x31a00bc7090d32) (w 0x55c34a881304de 0x3542488837128a 0x31e4558051004e 0x13a406ac1a70ce5))) (q (q (w 0x31c0b78050824b 0x31e053802280a3 0x231c33a81818596 0x39c45c8027117e) (w 0x9c45f88c713be 0x1d9c01141839172 0x19d40c1807d0313 0x22fc45c881d118e)) (q (w 0x1441658027115e 0xb2c063883680fb 0x249c063c7090d32 0x62e0c386d90307) (w 0xb2c01380c5106d 0x31649387090d32 0x1b6403e80270316 0x14c324418b830e)))) (q (q (q (w 0x246449b894511c6 0x61c3b487330ab6 0x249c24683e913d6 0x14e0c386d90596) (w 0x14c0c6c02b1141 0x14e03e80270316 0x207403ec05f0225 0x14e02980271172)) (q (w 0x61c36c80270305 0x41c471411380a6 0x1244434892d128a 0x9c16581130132) (w 0x9c376805300a2 0x1b64062409980a6 0x22ac04c8053030e 0xc1c1df808880a7))) (q (q (w 0xd9401640899156 0x26626485e1136a 0x79c00d85870a35 0x1bf4145803f0baa) (w 0x36432188570b6e 0x1c2433b8851104e 0x26418d877d159a 0xc1c4c1808f0636)) (q (w 0x9c4ca835101da 0x2241ee8299009e 0x226455805100a6 0x11d404f858b0ab1) (w 0x51c2ff84d709be 0xea047c29906f2 0x2d64035409982ba 0x18cc31a858b0986))))) (q (q (q (w 0x44424685e10bee 0xb540f3801280d7 0x1ac2ee82850d9a 0x1e1c13a8419087e) (w 0x23c489882701b2 0x156c246831b0222 0x1b240c387970e66 0xfa45cb89eb0e12)) (q (w 0xde40e6814f01da 0x2b343b682dd132a 0x155a009c2990efa 0x15fc23a85791842) (w 0x1e6c2ff83a10746 0x26bc26487ab013e 0x1ccc14c8195028e 0x27ac3848677030e))) (q (q (w 0x122a035c31b07d2 0x134428a871f0a66 0x2c842b4841b00d2 0xf7c3c382750b6e) (w 0x209c06c864310ae 0x4c4c1806b1226 0x1db4077837905ba 0x26541a880ed0b26)) (q (w 0xa6402880270c22 0x1c2433b869900a6 0x2b341f4873b172e 0x22ac044804f0efa) (w 0x27 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,14698537099),(3,16644522015),(4,8523323602544641769638),(5,338959457200491316658534233359505028284447),(6,98967590600843),(7,626452067739111748440538898577),(8,1117021915707818015),(9,8855495627751887945783),(10,19109680905700217567891961347043409937),(11,5111707018198229673814347408138272),(15,76171514199764862978105458),(16,1040418382992457758),(17,1491030),(18,596754806382348002862616018975),(21,8265123243002826063903),(22,14228775057),(23,9335174025712856826040),(24,9335137998007966638167),(25,85216178167850),(26,69823731151933641047932959),(27,1139547611097555089),(28,7464753747913861870062463093432397),(29,9187577556224219463794),(32,37222805907839945487623500226755821599),(33,86442144147048117584379915),(34,67707446794710361238143007),(36,539798683504848137909903155339),(37,1135020361030000672),(38,5132004289128015186288991772344351),(39,1117021915640709175),(41,8855495627749336735776),(43,139104931954720),(44,1445722007349682208),(45,8855450552162121416734),(46,2535548817784198423388617124937762),(47,8855450579108679335967),(48,916152102484763146818283126834),(50,34456525929045055559090193),(51,138554169499683),(54,136903493353586),(55,138550948839478),(56,8892389082359772487713),(57,183632065585222),(58,123707273224246),(59,623997044324491785664011559027),(60,41874454680166658014737684441556320287),(61,563013732343971872),(62,5111761499348017980423617355448351),(63,4612095891077415190557),(64,6288128878774028671676699193565206),(65,2332739577026898688547639745839135),(66,132506251935777),(67,1121528814004502732),(69,139096341807136),(70,927828394523099279),(72,136905372786865),(73,8043618154394042187808),(74,203417369485362),(75,2292159897098957734867316498489359),(76,886440332763672841439801040966),(77,16980517037),(80,139104932995150),(81,6937153602761000625204830342168598),(83,708172734943746073946409402399),(84,2312449737668424247267662166745110),(85,10551893424771143294983),(86,1134993975838253089),(87,891425031574052344718489354278),(88,517972787932028935),(89,103907808591898),(90,132506923581645),(91,71032915284526946693070962),(92,109412029908202684592807978),(93,247724370334834713),(94,1135035756071837728),(95,120410079911963),(96,7859020125214430339211),(97,41875448793098313785401901595438276641),(99,623992812272340254290562441248),(100,2029367045683685834777),(101,7583563793),(106,9298172425331159588896),(107,4665464296355363529243393165361183),(111,4612203985716957077578),(112,175929444081696),(113,517963990765641781),(114,319901816700703694232637421652249751584799),(115,871585958838962477527432904736),(116,14228750536),(117,13577312604388663763017),(118,1135030262003892257),(120,5111724349357119300015587003203615),(121,1135030813638991904),(122,1080987066475348001),(123,3858185466848698294028083097479201133080797199),(124,15101231311),(125,2676407966338596291142222928711461190794215454),(126,17594266599438),(127,9298140900129472200736),(128,93698613920561149874987046),(129,837769590141607959),(130,579421831705618386133667209248),(131,2292159897098957734867316498489366),(132,9150422816958556930078),(134,76473745587089785239273586),(135,61481906586361469475084013708197158942),(136,208915598712892),(139,15772000427),(141,76171514199764863850987635),(142,1400999),(144,1058470171139219629),(145,132506654916777),(146,1135030813639041056),(147,517946396431884319),(149,139104597442794),(151,3189129079498501617188107814150684140422447110),(152,11438305440069153341480),(153,65893320177534707198853134),(154,16174686353),(155,707150362641645626),(156,12482723870),(157,391845606865502239),(159,491552),(160,129208120205519),(161,132506923581613),(162,68727060914280),(163,1080950779504500769),(164,1121525515335049330),(165,1085490669391429665),(166,15975646010007842185238),(168,16175079636),(169,129207784562827),(170,1121523315976560841),(171,3959676957),(172,53199119357155449502834823),(173,62128917282833),(175,810745250310135838),(176,1139547611097555058),(177,1139547610761756872),(178,127008761307271),(179,4868238852423188762918383685656586),(180,1008903634921177121),(181,708177872841473378325411135519),(182,1139543212648358057),(183,1843233),(184,343045836792525599003201687906732606758942),(185,916146661986501892092209881143),(186,14351814606019314769930),(187,1288047087694594070),(188,1288047087694594062),(189,50474866843942231130456086),(190,626465367325197153100903170080),(191,1139547611097325726),(192,86446867058562751019614239),(195,413),(196,10552357295532762456090),(198,76170591758964640833585184),(199,94909679837261784509022267),(203,175925820104729),(204,12214255646),(206,9335174029561348849864),(209,68727597850712),(210,34760233285634434651316262),(216,13356005718149585920045),(225,1058472921126355058),(226,76170370253893070116610070),(227,127007486197895),(228,492749472769627473792103545274663564492832),(230,10604478497),(231,14905419600110310195234),(232,95117554827398),(235,4243021385370123370522),(237,9298240006267967594703),(238,8264852994036614610977),(239,14228750535),(244,9335174030106943537182),(245,1324114368224616454),(246,13355924648405873598509),(250,15503515783),(252,981896882577531018),(253,837748703111888927),(264,711652312128872478),(265,3204930238960591781571105435279415),(271,2170472872860861767495074378301450),(277,20605326094568736334550798092787392546),(280,15101231249),(290,98967926169768),(291,11807051246234088898592),(292,1121525514999603314),(293,1058470170803470504),(295,13355924648407215857675),(296,98967590625448),(297,16980582514),(299,76473265746556739791331473),(301,517961789863288863),(312,277328793864097631546246447120),(314,47834259308566),(321,1414163272303001611),(332,704545),(333,56219293773077215195693087),(334,247724369865023502),(335,19109721485375612037220243545558081558),(336,1058472916629209118),(338,9335174026812368273522),(343,921139219441970303187357958226),(347,6510313504),(351,131951999451169),(352,76171514199764864320782451),(356,1121498023584948377),(364,2332739577330310856690096788619295),(366,1612415116274950179),(369,16174973073),(371,127558852821198),(374,9187564043225441599641),(375,28684590284638259265869872077909619819913482067994),(386,1053962723623813234),(387,123155906691105),(389,9298240006262598221958),(398,76171477274726773384159287),(407,563012083009683516),(408,75263971181233261386203250),(415,247603725516224686323537100806),(420,2028456387322359838346022978994186),(423,21475328032),(424,1008908581716049953),(425,21475229728),(426,9335151512111961227470),(431,15100797085),(435,138555176853619),(438,98967590600871),(440,416),(446,1080950781651451934),(454,68727060914224),(456,156546838286492651155526655015544204419082),(461,1657393389933256721),(463,544997684231807063),(468,371),(471,7583555601),(474,136905372278937),(477,123708950954017),(479,13892722831),(480,4243016879569929216022),(485,6287799547125206915428236105416738),(489,8855491060922825105507),(490,129207784546474),(491,4612203994514123972650),(492,442401),(498,183623744045070),(500,428),(504,6641625090540633333793),(507,3691397142),(513,119857371365409),(517,9187564043223227007144),(520,1080992018707628235),(540,1441290985154633760),(550,128657893703713),(553,15100797081),(557,563013732679901244),(560,134697892724818),(566,1540278906820018198),(575,4868318102952823195197803130511382),(584,8389091360),(586,67797645763702968127700817180873080865),(587,856683826994317094600625569815),(590,1121520566324584562),(605,409845160357314579),(607,1823976541990764550),(613,12618009843415447429145),(616,1841990940500246534),(618,12765628834200420605963),(633,15705333875),(634,129208120270962),(635,15705358563),(636,15436898419),(637,12617969311018801094687),(642,124806650757288),(643,481941791085092943),(655,916146359718113031114648567858),(660,846816880043695580120248672326),(661,1769933346462318598),(666,86441553801713007995387935),(673,6510051359),(675,136904701427881),(676,1139543211976310845),(687,14942272545964605792262),(696,33853944816845430664527916),(701,16980541613),(713,123155906756641),(715,123155772538913),(723,111829881547431942942285874),(724,623997044324487282061497999474),(725,1135039063399170220),(737,20771621605576233810990787261303758882),(739,1121520566727778418),(744,120410416455795),(746,23575307942155871548686342),(747,76171514199764861837590708),(759,13724918087124272185396),(760,139104932561077),(761,13724936103172250435636),(763,136905641074802),(766,139100368904306),(774,9298280541963484291187),(775,309515236545922659105659748386),(780,206716307144792),(788,17594266632214),(791,916141522391061676920597569591),(792,1711436585663037532),(795,70730646661362233630933022),(797,1139544862318485692),(801,8265123232001669980187),(803,2250768519609297657881),(805,563013732679901276),(807,1630431714076123171),(811,76473450479709305011683358),(813,53332488683552),(818,14315123789751604543522),(819,2312442300355490579888528234397714),(820,76170370253894177145102426),(821,5801393134317497750423480742182943),(823,9298275992726473170974),(826,3514655),(827,3547451),(828,136905574195431),(830,1121523862779265176),(831,252563344724350982228952563718),(833,3186967),(836,175924612169745),(839,3383583),(842,393248),(844,3547423),(845,14499591230488700059682),(850,8634112156672665083962),(857,12618090908207934595091),(858,1139547611030405333),(862,136904701190297),(863,3383607),(866,13208413748962376736809),(868,3547447),(870,32989308665882),(871,5111721883150107646288030096171038),(873,10551929453568162258958),(882,837769594638090272),(883,20771621605576233811022334999153508386),(886,1134993971475644446),(893,28723388447),(899,102258272624663),(900,432),(903,104576031409769848825667615),(907,10551893412126692392977),(909,11807051227535143034912),(915,11807051216545395376158),(922,1085496717980950733),(925,3514715),(935,1058472919582457970),(936,6510280736),(940,3416427),(947,10551929453568162258970),(950,1008919576832491553),(951,1053965468711075873),(952,8634112177563386011744),(957,3449203),(958,420),(978,481935743771099215),(983,563013731270230048),(992,58829979639878),(997,1053921485226065969),(1019,1121528813870399713),(1053,8121024600),(1057,837749804301860922),(1063,58830449360938),(1067,11585118278274758623263),(1069,68723436568618),(1073,175925820129309),(1079,9298167939323516395550),(1082,136901345615986),(1089,4612231017210124394528),(1096,37781108803955435071840278),(1109,159),(1131,4612203964823819780118),(1139,29319845736439718850330655),(1141,139104932503705),(1143,183),(1146,136905372786872),(1162,1139542662825287794),(1171,175930249535520),(1176,132505379643537),(1191,1504255607157899334),(1192,96768433111182),(1207,139104932765884),(1209,1058473471284658290),(1217,1008926173902356513),(1220,139103993348269),(1226,1035951070201561121),(1228,3383611),(1230,8121122904),(1241,311),(1244,3959685149),(1246,129207314800794),(1253,138550948626493),(1256,9298240006267967209642),(1259,1139543212648317130),(1261,8855491084563197567006),(1266,517946396431958042),(1269,3514703),(1271,9298240005718076661856),(1273,120410416455834),(1275,9187537018878160076914),(1276,3416379),(1277,2580767),(1284,123155906789409),(1292,3383639),(1298,1139543212648112304),(1299,9335174029561348923596),(1302,1139547610090455154),(1309,1135044010866016371),(1310,7505070978810781734718419558088734),(1311,139104932921458),(1312,8043618185727237677083),(1314,37782916774058281973399612),(1328,8633787858466026315806),(1329,8634112154473641828406),(1330,66526963752992),(1335,187),(1336,139104932921525),(1342,8634058125027579117706),(1346,9187500967539139477657),(1351,202317723697169),(1360,1121528813870293106),(1361,1139543212648317098),(1365,9334831712004035788945),(1367,16980082805),(1368,16980476085),(1374,15089999657227509891106),(1377,111829918476942290041921591),(1378,30225396254380090508771338),(1382,3449191),(1384,129207314784371),(1385,1396179110363324454),(1387,1117015863494377505),(1392,175925887229977),(1400,1139544862251368652),(1401,16712106153),(1404,409860003831472150),(1405,1121528813870399654),(1409,1396179110363324438),(1415,136904701657257),(1416,15503794342),(1428,13356005721448725102666),(1442,83566574952471),(1447,11585046203638290464813),(1454,1396163716932059167),(1461,1008905284121591904),(1474,810742502202261534),(1481,9298244509318241452204),(1483,3514711),(1491,94911671576630870917136428),(1495,30225285546889652440727562),(1507,1693419987324903511),(1518,1121528814205984944),(1524,16980582581),(1539,139104596959389),(1547,123705595469969),(1548,111829881506892948957519927),(1557,129207314800787),(1558,139103993151661),(1561,9187500967539676381337),(1567,127008760971369),(1572,139103992914077),(1573,9335137998015014060238),(1579,15100780697),(1590,9187564045425672847533),(1600,203417369329699),(1609,12765664862997775466522),(1610,9335137963375833579550),(1611,16174686377),(1620,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4e009816f00a5 0x207438486990301 0x13c05088bf0126 0x22bc45583dd0026) (w 0x31c0b58022804f 0x2843848699106e 0xb2c027801307ba 0x9c0c386d9124e)) (q (w 0x26645a740279156 0x27ec42b40518ae2 0x15fc52240538a6a 0x1a62be85750742) (w 0x1ae03680870c4d 0x1004036c8ab060d 0x2260618350810f 0x22bc45f80df1159))) (q (q (w 0x4c0438026811f 0x2072013c01307fa 0x18ea012c8af004a 0x325c12283130c06) (w 0x58c10c8a2505f2 0x21e39a85951546 0x8c248825b106d 0xb2c3848677010e)) (q (w 0x13c012828d09f2 0x15f2049c013004e 0x27ac42d821900e6 0xa3401b83e901da) (w 0xd44183876d06f2 0x13c0498299132a 0xde27c80270026 0x312c2ad80170049)))) (q (q (q (w 0x9c00984f9006e 0x4c01b8c4b0112 0x275a01bc4f9004e 0x22ac01b407380e6) (w 0x22606688d6806f 0x22a440e80e50045 0x24e4558841116a 0x61c36c80270e35)) (q (w 0x27e027801302c2 0x20dc49b80d90151 0x249c3be8acd05ba 0x12340c386d90046) (w 0x5840138093013e 0x4c049c8ab0596 0x2b8204fc037009e 0x1b6441b87f10c8e))) (q (q (w 0xac0f440a9830e 0x9c04f818d0136 0x27e02780131156 0x36c09680030d15) (w 0xfdc366828301a6 0x2e12001c7090cee 0x31645582490286 0x16f403585991509)) (q (w 0x13ac28a852f080e 0x22ac0ca8071018a 0x24c45b5406b826a 0x26443a83b50bee) (w 0x1ac3be8acd0596 0x1db41bc877d159a 0xa644ca83070b26 0x4c01b88ab013e))))) (q (q (q (q (w 0x312a01bc027009e 0xca409f406b810e 0x36405586b3025e 0xfa45cb87090d32) (w 0x2072038c48d1082 0x22fc274807101aa 0x28c06c813880e3 0x8c1bc807300e2)) (q (w 0x4c16588b51152 0x27ac27c8037004e 0x20da038c3e9172e 0x1244011825b024a) (w 0x19dc038828d00d6 0xdc013804f0e12 0x1ae165801309f2 0x1ef2038c0d91121))) (q (q (w 0x8c06c8717081e 0x22a416588ab103a 0xdc01387090d32 0x1ac04940278026) (w 0x20da039c04f0026 0x8c03989270cd6 0x61c38486d90d32 0x22ac01381610596)) (q (w 0x4e027806b0026 0x4e009816f006d 0x9e41a8a65104d 0x4c00880231156) (w 0x16c40e40378596 0xdc45580130022 0x7fc0dd83ca806f 0x1a545698317062a)))) (q (q (q (w 0x25438486c9027e 0x13e146877d0ef6 0x14ac34d83170505 0x179408081eb0d52) (w 0x1b2406d80d30a7a 0xfdc41d899d13f2 0x11dc14683710e12 0xa64286882700b7)) (q (w 0x20744188835006e 0x4c0088829102a 0xde455803702de 0x220c41b80590871) (w 0xb2c41a802308ee 0x68c41b4059904e 0x16414c84770062 0x195a018c835104e))) (q (q (w 0x14202cc09b02da 0x1b64222848907a2 0xc6c441807b0f5e 0x16441b866f124e) (w 0x16b42ad8c570fae 0x2e9a028c28d106a 0x1aac35881310396 0x2664167801d097e)) (q (w 0x1b6408c81150d7e 0xc6443183c103ae 0x14342ad80510fe6 0xc4042828d102a) (w 0xdc0098011103a 0x22ac15040319156 0x4601880130022 0x1bec0268675014d)))))) (q (q (q (q (q (w 0xc616580230596 0xc401bc04f1039 0x8aa018c0130a1a 0x210445888ad01c6) (w 0x143402785430d2a 0x11fc16580230026 0x18ac165802301b2 0x4c2868031006e)) (q (w 0xde286804e8063 0x234a017c02f0c4d 0x8c06c81070282 0x214445782cb0026) (w 0xc448988271216 0x26244758b6a809b 0x1f9c0098011161e 0x22bc14686430192))) (q (q (w 0x108408382d880a3 0x144275802301b2 0x244c146804d11f2 0x22bc428890b104e) (w 0xc6165855b0062 0x26c0b68a710815 0x4c00880310a8a 0x6545c240319156)) (q (w 0x2c3c4c4859311d6 0xc400980111156 0xbc6248c32809b 0x95a017c8eb15a2) (w 0x1af4282859d022e 0x164c50488eb07e2 0x4c00888ab060e 0x301c2cb40518062)))) (q (q (q (w 0x13202cc60311d6 0x1dec317404d80a2 0x26245b540518efa 0x4c0088059161e) (w 0x2822035c04d0062 0x444558593005e 0xbe03580310026 0xbc47c83a902e5)) (q (w 0x4c02688af00d6 0x22017c0310532 0x2fa41b6824b077a 0x14b2004c989161e) (w 0x341b6824b03f2 0x942006cb0f17d2 0x166c1ea8ab1161e 0x264c48009001a))) (q (q (w 0x8243008b1101d1 0x2b442a6862715e6 0x4c5f480090a0a 0x26cc080400d8022) (w 0x8c588845303c6 0xee4074854b0cfa 0x7542bd8c2d0c02 0x4c008802f001a)) (q (w 0x2fa4282400d8596 0xc62f08050805f 0x242758af30046 0x4c008800d0596) (w 0x4c0088009005e 0x13ac018857a805f 0x24006802f0046 0x2616580130022))))) (q (q (q (q (w 0x207445780791151 0x1044293400d8012 0x27442d58573023a 0xbe009800903b6) (w 0x4401780770581 0xbe56880130012 0xa344f280bf0b9d 0x2072018c77d0ef6)) (q (w 0x29a026c8af008a 0xc4455881d06a2 0x1a641de85790432 0xd4400640318e12) (w 0x20dc03c8918801b 0x34004804b0922 0x1af454286228097 0xa342c985cb0bc2))) (q (q (w 0xc4455800d0096 0x8c2d584eb091a 0xb2c0098009005e 0x36008877d0ef6) (w 0x46a018c3510099 0x181433c404b8ad6 0x104c13f80e90a0a 0x3403b8bdd06ce)) (q (w 0x4c0088009005e 0x24008800d0096 0x36568802f0026 0x5a017c8ab0099) (w 0x12e00480178ab6 0x22ac061404d9156 0x5cc455898280d7 0x24009804d00d6)))) (q (q (q (w 0x105a026c77d0ef6 0x152c28e83ef077e 0xb2402885e10c4a 0x15cc2bc87dd09d6) (w 0x23c21083a10996 0x2e5c02688af115a 0x242d5800d07d2 0xb2c00880130046)) (q (w 0x1ae4558350809b 0x2400b80ff115d 0x1ce00680179156 0x260a03bc8ab0061) (w 0x1e614c80c302e6 0x4c3be877b1156 0x1cc03b8009001a 0x12bc0ad404d809a))) (q (q (w 0x22bc45f88ad0f7a 0x1341fa804b1172 0x1b44558009001a 0x1e2026c04d07ea) (w 0x24009877d0ef6 0x5e00b80771156 0x28ea006c00d009a 0x22ac2c9854505da)) (q (w 0x4c006800900e6 0xbac205400d8022 0x4a026c8f50d7a 0x10440e40738282) (w 0x143416588ad1156 0x1e603983dd0026 0x22ac03c80730095 0x1434027802e8097))))))) (q (q (q (q (q (q (w 0x742017c0130096 0xef400281c71856 0xa025c00d0026 0x3b4039c8150636) (w 0x66c24682991156 0x209a03cc28d032a 0xa6403dc8ab16ba 0x1e438486c9051a)) (q (w 0x12c017800900ee 0x1a427581a48097 0xefc18d895103c6 0x3b40b4886f0842) (w 0x45c14c8983060e 0x2542034c8ab032a 0xefc06c864302f6 0xa641838169104e))) (q (q (w 0xc6c455806b022e 0x1ac14680691232 0x12c017800d0012 0x340258016801b) (w 0x11b408f867e801b 0x1b643478a1902ee 0xa741a9801900c6 0x9bc00a80bb08fa)) (q (w 0x32a462b87bd0fba 0xf7428680d9038a 0x108400488b11082 0x340118141115a) (w 0x22e409c82cb0026 0x242414d8836802b 0x5400981410012 0x1f9462b8802802f)))) (q (q (q (w 0x1fca017c05300e2 0x1f5c2108c5700fe 0x5c044802f104a 0x4c00681410046) (w 0x22ac00a828d0596 0x341fe800d02de 0x22a4078881c802b 0x4c286804f1172)) (q (w 0x22ac00a800d0012 0x1240468842802f 0x15ac24f89510052 0x8242a381b70ada) (w 0x2f74205804d161e 0xdc47a809118da 0x28ec227840f0bae 0x13a433c88f50586))) (q (q (w 0x151400680090c1a 0x4c0088015002e 0x3400484e901aa 0x240b7800c8013) (w 0xcc409080e88013 0x5940a9830b093a 0x13d40aa81db0292 0xb2c008800d854a)) (q (w 0x22ba00ac0130012 0x25c4694017806a 0x3f4428890b1226 0x5400b8707006a) (w 0x4c004855b0042 0x152c17340159156 0x2c3c4fb83b901d2 0x540e180b703b6))))) (q (q (q (q (w 0x4c00884f5054a 0xca00ac0090596 0x2043a784a50432 0xb2c0098009016e) (w 0xbba00bc7090d92 0x19dc00b89830c86 0x1c1c0ca831b0e12 0xa942ad802101da)) (q (w 0x44004800d09ea 0x5403582cb0026 0x540c284e91156 0x2d42fb81de801b) (w 0x342a2803b12e6 0x4c008800909ea 0x9c01140098596 0x20ba006c2cb000e))) (q (q (w 0x46004882701f6 0x532009c4910151 0x12941d0884f0432 0x207406c87670216) (w 0x1c2434c86a5116e 0x5616580230012 0x1b241fd8b5d06f9 0x174451380e90e12)) (q (w 0xb2c011800d0012 0x8a00bc015051a 0x172010c2cb04b6 0xadc2f481b101d6) (w 0x298431b883713b6 0x38412d882d104e 0x61c3b486d900ce 0xa3404a83710eb2)))) (q (q (q (w 0x9e05e877d0ef6 0x5c013825b1061 0x241658023002a 0x1143b88060802b) (w 0xa343be877b0022 0x234a008c0090062 0x3644288913020e 0x1dec1468095008a)) (q (w 0x4401186ed0efa 0x4616580150062 0x2c42af87830be5 0x1d9c14484fb088e) (w 0x169c21080510da6 0x1a64165862b0046 0x1dec1f48b970e12 0x22d442086110efa))) (q (q (w 0x22b400488b70d4a 0x1ccc457881d01ce 0x36008800d030e 0xb2c0108a3d0045) (w 0x1dec006828d0022 0x1ca006c0090efa 0x1dec2768c19024e 0x4614c828d0efa)) (q (w 0x260c008806101d9 0x13b4146814f1832 0x1dbc4ca806b1412 0x1df43bd800d0532) (w 0xc5419f400d8012 0x6ec0f380a504d2 0x2b4c5818695027e 0xa3404a87090d92)))))) (q (q (q (q (q (w 0x1b64070877d0ef6 0x7244994011830e 0x2541b8875910ba 0x563be877b051a) (w 0x2bc2006c8ab0019 0x128c4f9841908c2 0x1a641658188802f 0x5c08581390e12)) (q (w 0x8a00bc0090d4a 0x9e165881d01ae 0x9c0d680cb0f79 0x22e400684e9002e) (w 0x4fc1928ac4802f 0x22fc1eb8b29008e 0x22dc45c80e1002e 0x1b6445888b50d4a))) (q (q (w 0x241b88759030e 0x1c35a80f8802f 0x22ac0068009105e 0xa6276804e804f) (w 0x305c5a2402f804e 0x1a54083880b0f96 0xa441788db02ae 0x1df43bd828d012a)) (q (w 0x24ca019c0090382 0x65c405403b87a6 0x6ac0d380290fd2 0x184017803b0066) (w 0x1dec0c386d909d2 0xa3400680090efa 0x3cc0094029802e 0x22ac00b8029001a)))) (q (q (q (w 0xa62d38022802f 0xbe006805f0271 0x87c019c03f07c9 0xfa44f585cf084e) (w 0x161405c877d0ef6 0xdc43ac83a70ac6 0xa240198bae807f 0xe9c2b18585007e)) (q (w 0x27ac01788a90172 0x22c41b8875907d2 0x22b445b86a5116a 0x1b6445c80e1002e) (w 0x2092017c009030e 0x13c01380290042 0x1df43bd82cb1156 0x86017828d002e))) (q (q (w 0xa448183ff0cd1 0x2f43be877b009e 0xb2c0068017051a 0x22ac01780090042) (w 0x41465487ca8043 0x240c386d906a6 0x147c1278010804f 0x1df43bd84ed0b9e)) (q (w 0x13c14683710eb2 0x5c0178021004e 0x2c0a008c009001a 0x1b141a7824f02ce) (w 0x237400a803b03da 0x4449989390d2a 0x1b240c386d90c56 0x1d643be8acd0e12))))) (q (q (q (q (w 0x84017800906e2 0x540088246802b 0x32008c1870db2 0x43a006c01102de) (w 0x409c4011800e 0x17440ce4015801a 0xe42010c8ad002f 0x55401084210976)) (q (w 0x210428684f307ba 0xa24134833e8043 0x2ac5ae8695051e 0x1d9c01e80211152) (w 0x1a6400680d90da6 0x22c442087090d92 0x61c36c88b901c2 0x4e416580230012))) (q (q (w 0x34286804f002a 0x614274806a802b 0x205402d88308043 0x14340008ad7104e) (w 0xa3404a8299001a 0x1df43bd80150042 0x125c09484d08003 0xb2013c299092a)) (q (w 0xfbc53e80550182 0x209c013852906de 0x320406c80db01a6 0x5c201842107ee) (w 0x164c1df800102aa 0xb2c22683071412 0x2e5c14c800d09e6 0xa3404a83e90e76)))) (q (q (q (w 0x1df43bd80150042 0x9e00a83bb0012 0x2aac0ac813d03b9 0x3c0938b8502be) (w 0xc1c0c2898300b2 0xd22007c5931412 0x209c094894f0072 0x1c3c0698c930892)) (q (w 0xfdc32783a70f4a 0xafc00784211586 0x1134000876d161e 0x1da414c800d09e6) (w 0xfa439d89eb030e 0xa3404a83710eb2 0x1df43bd80150042 0x540b780270012))) (q (q (w 0x183c22d40019156 0xb5413a85c50c96 0x2742ea80190036 0x22b423a80051086) (w 0x1d9c14f8751007a 0x59401180d90da6 0x22bc018839b07ba 0x1da428684f30596)) (q (w 0x210438486c90d32 0x445f88b71162 0x61c36c88b901c2 0x1f4006881d0012) (w 0x13c00088b9103a 0x16455800d0a1a 0x2d74001848d0d9d 0x53c38486c90532)))))))) (q (q (q (q (q (q (q (w 0x216c0de831b1412 0x113407a828d01da 0x1401080010012 0x6455800502de) (w 0x17c2002c0070271 0x36516810d0572 0x3e00080570009 0x192c32d84470bdd)) (q (w 0x1d441ca8144802b 0x2af43c280150c1e 0x14308813f064a 0x564588841115e) (w 0x207445c8ca903f5 0x38400a813f1396 0x22e445f81870db2 0x3c0008009116e))) (q (q (w 0x5409f89cb06be 0x40c386d901c2 0x22dc45c800f117e 0x2b5a007c0210012) (w 0xa64413882d073e 0x42441340159062 0x4aa00cc8ab000e 0x2b5c23b899d0bc2)) (q (w 0x644558299104e 0x94a00cc0070012 0x20da00cc0190002 0x1b64493801b9156) (w 0x1c00c800f030e 0x8445580148043 0x63c0164015800e 0x2b436783070636)))) (q (q (q (w 0x178445587090cee 0x113414c84770c32 0x8418e81870f12 0x40078019000e) (w 0x22ac41340278012 0x9c45582be8053 0x9e00380210052 0x9c4558171104d)) (q (w 0x1c00c800f002a 0x4ec01140158042 0x3c013c2cb0043 0xa400c801a8053) (w 0x3b200dc00f0922 0xa1c00140299156 0xcbc257838d0b86 0x66c0ca80670b02))) (q (q (w 0x61c3cb831b0222 0x22ac0a3402f8532 0xa62268029005e 0x2464373828700f5) (w 0x2144485891313de 0x113438486c90052 0x54308801b0532 0x3c00080090032)) (q (w 0x22ac118837c802b 0x540008915000e 0x600082530012 0x55c62b84911025) (w 0x4c0008015001e 0x22ac00780010dda 0x372000c01502de 0x19943a8868308ee))))) (q (q (q (q (w 0x74003813f062e 0xfdc38486c9059e 0x10041aa400f851a 0x3c14c8307147a) (w 0x7942e78419014a 0x20b42f085e509da 0x205441788270c6e 0x1df43bd83f71052)) (q (w 0x438486c9059e 0xa3400388350012 0x30fc5e3400f800a 0x209c27980370532) (w 0xb3c0f181870f12 0x20d400487090d92 0x1d42009c28d000e 0x4c007819f090e))) (q (q (w 0x1c41a8827000a 0x2abc31b400f9156 0x2409f80370626 0x5bc002828d000e) (w 0x8a002c8ab001e 0x20d4165808b08ee 0x3e4558007104e 0x1f044ca836f0245)) (q (w 0xb8c18289830a0e 0x10042fe876d170a 0x113414c8a09060e 0x26c004800f1156) (w 0x3e0028001000e 0x3c0028549027d 0x315c10840058002 0x1c4558835039a)))) (q (q (q (w 0xd2002c00f000a 0x14000881d02fe 0x5f2007c8ab115e 0x22ac002800102fe) (w 0x2416584f7001a 0x2442007c00f000a 0x6ec0f281c90106 0x1c243648ad3009e)) (q (w 0xa3404a83710eb2 0x3252009c77d0ef6 0x26c16588ab0042 0x14000800f0c22) (w 0xc4c4b78150801f 0x4002800f027e 0x7a200ac06b001f 0x404d8b5d1156))) (q (q (w 0xa6400287090d92 0x13a400a828d001e 0x34007c00f030a 0x1400482cb09ee) (w 0x15140078a3e801b 0x160008005001a 0x1dec00388ab021d 0x3600480050efa)) (q (w 0x1c2434c80630085 0x5d414783f6801f 0x1d5405781e7097e 0xc9c55e81cf0cca) (w 0x61c36c834f064a 0x1a24007877d159a 0x94200800f8f7a 0x61c36c85ad103a)))))) (q (q (q (q (q (w 0x2104000800d0c22 0x2435288b71162 0x22ac00288bf116a 0x249c0098836802b) (w 0x18442d681870db2 0x13c43481c88027 0x1d640c386d9124e 0x1dec146809506e2)) (q (w 0x22ac00940198efa 0x240028001002a 0x4e035800d801a 0xb7418d81270005) (w 0x169c0a784010eda 0x3b44ca8a09060e 0x113414c80011156 0x1df43bd8acd001a))) (q (q (w 0x4c1468009000a 0x13a40d9800e8007 0x42d6834f1396 0x22c442081870db2) (w 0x1445f8009116e 0xc40e80070c22 0x22ac45a80090d4a 0x240028010801b)) (q (w 0x3c3088018801f 0x3405e80010b5a 0x24002877d0ef6 0xe001816f1156) (w 0x1b241658b5d0045 0x33c333400d8e12 0x61c36c868900ca 0x79408182d2801f)))) (q (q (q (w 0xc9c006800f04e2 0xb2c1a78695064a 0x61c36c80030b5a 0x22c442087090d92) (w 0x400288bf116a 0x1c376400d8272 0x9c006400f800a 0x4449388368023)) (q (w 0x3400281870db2 0x17ac109400d9156 0x100423b876d133a 0x3b44ca882715ae) (w 0x44558299060e 0x46003800d000a 0x4e18385c705c5 0x1db400985071305))) (q (q (w 0x13dc18389950802 0x4455844d0532 0x4400680090006 0xc042800c8007) (w 0x2072001c8ab0002 0x364558007001e 0x17b413882351725 0x11dc29782050c32)) (q (w 0x1e242d681a1178e 0x3e1328299030e 0x1c9c0078085104d 0x20d440a8829106e) (w 0x40c386d9000e 0x22ac0068009000a 0x1b4200801e801b 0x12841f582e6801f))))) (q (q (q (q (w 0x4fc4e5860d026e 0x13cc00285450a4a 0x3400180010012 0x1445780ff091a) (w 0x242798afb03ea 0x13c001800d0002 0xb02008c0030a1a 0x13cc00888ab0296)) (q (w 0x3400180050012 0x1a2430740118002 0x1ef42bf863108ea 0x16a45ee85e10046) (w 0x4fc34a82650cf2 0xc00082cb0ea2 0x61c3cb86d9001a 0x22fc45888410012))) (q (q (w 0x4e00888af000a 0x8c455813b106d 0x61c36c82cb124e 0x440078013000a) (w 0x340008003000a 0x3427987f6800b 0x40048003000a 0x2455081508013)) (q (w 0x140008003001a 0x4477881a8003 0x2ca001c8ab000e 0xb44de896f0216) (w 0x15fc10c8a8f0f76 0x76c1de85730afa 0x3dc0114005913e 0x2904449862902f2)))) (q (q (q (w 0x19d439d8769000a 0x225440d86fb030e 0xf74000888b107a 0x23bc2ad84f90006) (w 0xebc3dd40059156 0x1ad42e880e907f6 0x260018001113e 0x135415784d10f09)) (q (w 0x239c21080d10956 0x8c57c877d0ef6 0x2409988930162 0x20f444586110c56) (w 0x1cec531889d112a 0x14001889b07d2 0x403780011036 0xc12988ef1156))) (q (q (w 0x2637288a4800b 0x164778001000a 0x1b6400b89271149 0x5042798155030e) (w 0x340208892801b 0xf74000888b1036 0x23bc002850d0006 0x2400182531156)) (q (w 0xf62001c8ef0002 0xf6400140058002 0x26e444540038002 0xc004c0750ff2) (w 0x41ec88ef0002 0x4050806e8007 0x66400183dd000e 0x2252001c8ef0002))))))) (q (w 0xc000881b008a 0xd4005400d91de 0x206c44a80070056 0x3447780030002) (w 0x400440039156 0x29bc00288ef0006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h107 h108 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3950 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z974 18),(R u104 Z2047 104),Z3003⟩,⟨⟨Z340,(R Z4029 u23 23),Z340,Z340⟩,(R Z1230 u96 96),Z2235,Z3395⟩,⟨⟨(R Z613 u108 108),Z4128,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3682⟩,⟨(R u95 Z762 95),Z1769,Z2755,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3969,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1046 u23 23),Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4047,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R (R Z2324 u110 110) u111 111),Z3493⟩,⟨⟨Z632,Z4145,Z632,Z632⟩,Z1510,Z2630,Z3733⟩,⟨(R u32 Z797 32),Z1852,Z2793,Z3879⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R u34 Z2122 34),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z498,(R Z4081 u107 107),Z498,Z498⟩,(R u82 Z1328 82),Z2345,Z3574⟩,⟨⟨Z657,Z4162,Z657,Z657⟩,(R u127 (R u95 Z1597 95) 127),Z2671,Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,Z2920,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z300,Z4011,Z300,Z300⟩,(R u95 Z1169 95),Z2183,Z3319⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1423,(R Z2456 u40 40),Z3618⟩,⟨(R Z721 u110 110),(R u34 (R Z1729 u2 2) 34),Z2710,Z3813⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u40 40) u55 55),Z2965,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R u104 Z2054 104),Z3013⟩,⟨⟨Z345,(R Z4033 u23 23),Z345,Z345⟩,Z1239,Z2243,Z3445⟩,⟨⟨(R Z617 u108 108),Z4132,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u95 Z1484 95),(R u98 (R u82 Z2586 82) 98),Z3688⟩,⟨(R u32 Z780 32),Z1791,Z2762,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,Z2086,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1287,(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨⟨Z638,Z4149,Z638,Z638⟩,(R u32 Z1516 32),(R Z2644 u123 123),Z3742⟩,⟨Z808,Z1867,Z2804,Z3883⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3995 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨⟨Z518,Z4097,Z518,Z518⟩,Z1337,(R u63 Z2385 63),Z3579⟩,⟨⟨Z664,Z4166,Z664,Z664⟩,(R u32 Z1620 32),Z2680,Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨Z315,Z4015,Z315,Z315⟩,(R u32 Z1197 32),(R Z2193 u59 59),Z3325⟩,⟨⟨(R Z561 u107 107),(R Z4116 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1430,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3633⟩,⟨Z725,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R Z938 u23 23),(R Z1984 u55 55),Z2972,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3959,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),(R u104 Z2058 104),Z3071⟩,⟨⟨Z359,(R Z4039 u107 107),Z359,Z359⟩,Z1254,Z2283,Z3462⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R Z1498 u125 125),Z2598,Z3706⟩,⟨(R u32 Z785 32),(R u34 Z1801 34),Z2778,Z3862⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,Z1071,Z2097,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4057,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1305 18),Z2333,Z3524⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,Z1536,Z2652,Z3756⟩,⟨Z816,Z1875,(R Z2881 u55 55),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3999,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R (R Z2166 u108 108) u110 110),(R u63 Z3269 63)⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3595⟩,⟨Z674,(R u32 (R Z1630 u31 31) 32),Z2691,Z3794⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2946,Z3916⟩⟩,⟨⟨⟨Z329,(R Z4020 u23 23),Z329,Z329⟩,(R Z1205 u23 23),Z2226,Z3333⟩,⟨⟨(R Z586 u28 28),(R Z4120 u107 107),(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1442 u96 96),Z2512,Z3641⟩,⟨Z735,Z1751,Z2745,Z3830⟩,⟨Z953,(R u104 Z2039 104),Z2990,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3963 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2064,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R u104 Z399 104),Z4043,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1268,(R Z2300 u61 61),Z3467⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,(R u32 Z1503 32),(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z2783,Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3981 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R (R Z2114 u97 97) u107 107),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2341,Z3559⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R Z1548 u96 96),Z2656,Z3761⟩,⟨(R Z827 u96 96),Z1886,(R u104 Z2901 104),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4007,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u95 Z1157 95),Z2175,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1369,(R u63 Z2401 63),Z3614⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),Z2699,Z3803⟩,⟨(R u82 Z909 82),(R u104 (R u98 Z1943 98) 104),(R (R Z2959 u123 123) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z333,(R Z4025 u23 23),Z333,Z333⟩,Z1215,Z2230,Z3341⟩,⟨⟨Z594,Z4124,Z594,Z594⟩,(R (R Z1469 u31 31) u61 61),(R Z2538 u97 97),Z3661⟩,⟨(R Z748 u31 31),Z1763,(R (R Z2750 u119 119) u125 125),Z3835⟩,⟨Z964,(R u104 Z2043 104),Z2995,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z982 18),(R u104 Z2051 104),Z3004⟩,⟨⟨Z341,(R Z4030 u23 23),Z341,Z341⟩,(R Z1234 u96 96),Z2239,Z3422⟩,⟨⟨(R Z614 u108 108),Z4129,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u95 Z1474 95),(R u34 (R u18 Z2561 18) 34),Z3683⟩,⟨(R Z772 u111 111),Z1770,Z2756,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3970 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3495⟩,⟨⟨Z633,Z4146,Z633,Z633⟩,(R u32 Z1512 32),Z2636,Z3735⟩,⟨Z804,Z1854,Z2794,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R u34 Z2125 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,(R u82 Z1329 82),Z2351,Z3575⟩,⟨⟨Z659,Z4163,Z659,Z659⟩,(R u127 (R u95 Z1598 95) 127),Z2673,Z3769⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2921,Z3908⟩⟩,⟨⟨⟨Z302,Z4012,Z302,Z302⟩,(R Z1178 u119 119),Z2185,Z3321⟩,⟨⟨Z543,Z4113,Z543,Z543⟩,Z1424,Z2458,Z3619⟩,⟨(R Z722 u110 110),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨Z917,(R Z1980 u40 40),Z2966,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u104 Z2055 104),Z3015⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,Z1247,Z2249,Z3446⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,(R u95 Z1485 95),(R u98 (R u82 Z2587 82) 98),Z3697⟩,⟨Z781,(R (R Z1794 u97 97) u107 107),Z2767,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z2088,Z3177⟩,⟨⟨(R u1 Z426 1),(R Z4054 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,Z2330,Z3505⟩,⟨⟨Z639,Z4150,Z639,Z639⟩,Z1525,(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨Z810,Z1868,Z2805,Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3996 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,Z1341,(R u63 Z2388 63),Z3589⟩,⟨⟨Z665,Z4167,Z665,Z665⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2681,Z3786⟩,⟨(R u18 Z890 18),Z1905,(R (R Z2934 u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨Z318,Z4016,Z318,Z318⟩,(R u32 Z1199 32),(R Z2195 u59 59),Z3327⟩,⟨⟨(R Z563 u107 107),(R Z4117 u107 107),(R Z563 u107 107),(R Z563 u107 107)⟩,Z1436,Z2488,Z3635⟩,⟨Z726,(R u98 Z1742 98),Z2732,Z3827⟩,⟨(R Z940 u23 23),(R u104 Z1985 104),Z2977,Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u82 Z1011 82),(R u104 Z2059 104),Z3085⟩,⟨⟨(R Z377 u40 40),Z4040,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1259,Z2285,Z3463⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1500,Z2604,Z3716⟩,⟨Z786,(R u34 Z1802 34),Z2779,Z3866⟩⟩,⟨⟨⟨Z172,Z3978,Z172,Z172⟩,Z1074,Z2100,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2335,Z3525⟩,⟨⟨Z646,Z4154,Z646,Z646⟩,Z1545,Z2653,Z3758⟩,⟨Z818,Z1877,(R (R Z2883 u40 40) u55 55),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2171,(R u63 Z3270 63)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3596⟩,⟨Z681,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2693,Z3799⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1932 98) 104),Z2947,Z3917⟩⟩,⟨⟨⟨Z330,(R Z4022 u23 23),Z330,Z330⟩,Z1211,Z2227,Z3335⟩,⟨⟨(R Z588 u28 28),(R Z4121 u107 107),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1452,Z2513,Z3642⟩,⟨Z737,Z1752,(R (R Z2747 u119 119) u125 125),Z3831⟩,⟨Z961,(R u104 Z2040 104),Z2991,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3964,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1032,Z2065,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,Z1271,(R Z2302 u61 61),Z3488⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,(R u32 Z1504 32),(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨(R u32 Z793 32),(R u98 Z1829 98),Z2787,Z3875⟩⟩,⟨⟨⟨Z194,(R Z3982 u23 23),Z194,Z194⟩,(R u18 Z1082 18),(R (R Z2116 u97 97) u107 107),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4062,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2342,Z3560⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,(R u127 (R u95 Z1592 95) 127),Z2664,Z3762⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R u104 Z2904 104),Z3901⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,(R u95 Z1160 95),Z2177,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z532,Z4109,Z532,Z532⟩,(R u95 Z1372 95),(R u63 Z2402 63),Z3615⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2700,Z3806⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨Z334,(R Z4026 u23 23),Z334,Z334⟩,Z1218,Z2231,Z3372⟩,⟨⟨Z597,Z4125,Z597,Z597⟩,(R (R Z1470 u31 31) u61 61),(R Z2539 u97 97),Z3665⟩,⟨(R Z749 u31 31),Z1764,(R Z2751 u125 125),Z3837⟩,⟨Z967,(R u104 Z2044 104),Z2997,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R u104 Z2052 104),Z3007⟩,⟨⟨Z342,(R Z4031 u23 23),Z342,Z342⟩,Z1235,Z2240,Z3437⟩,⟨⟨(R Z615 u108 108),Z4130,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u95 Z1476 95),(R u98 (R u82 Z2577 82) 98),Z3684⟩,⟨Z777,Z1778,Z2757,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3971,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,Z2080,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z421 1),Z4049,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3496⟩,⟨⟨Z634,Z4147,Z634,Z634⟩,(R u32 Z1513 32),(R (R Z2641 u119 119) u123 123),Z3737⟩,⟨Z805,Z1860,Z2799,Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3993,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),(R u63 Z3235 63)⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,(R u82 Z1332 82),Z2354,Z3577⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,(R u127 (R u95 Z1599 95) 127),Z2678,Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),Z2922,Z3909⟩⟩,⟨⟨⟨Z305,Z4013,Z305,Z305⟩,Z1182,(R Z2191 u59 59),Z3323⟩,⟨⟨Z544,(R Z4114 u107 107),Z544,Z544⟩,Z1428,(R Z2459 u40 40),Z3620⟩,⟨(R Z723 u110 110),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨Z926,(R (R Z1982 u40 40) u55 55),Z2969,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3957,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),(R u104 Z2056 104),Z3016⟩,⟨⟨Z348,Z4036,Z348,Z348⟩,Z1248,Z2276,Z3447⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,(R u95 Z1487 95),Z2594,Z3703⟩,⟨Z782,(R (R Z1796 u97 97) u107 107),Z2768,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,Z2089,Z3194⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),Z2331,Z3517⟩,⟨⟨Z640,Z4151,Z640,Z640⟩,Z1533,(R (R Z2646 u119 119) u123 123),Z3746⟩,⟨Z812,Z1872,Z2859,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3997,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u98 Z2152 98),(R u63 Z3267 63)⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,Z1355,(R u63 Z2390 63),Z3591⟩,⟨Z670,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2682,Z3787⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4017 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u32 Z1200 32),(R Z2196 u59 59),Z3328⟩,⟨⟨(R Z564 u107 107),(R Z4118 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,Z1440,Z2499,Z3637⟩,⟨Z729,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3828⟩,⟨Z950,(R u104 Z1991 104),Z2978,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3961,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R u104 Z2060 104),(R Z3092 u59 59)⟩,⟨⟨(R u104 Z383 104),Z4041,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1260,(R Z2297 u61 61),Z3464⟩,⟨⟨Z624,Z4138,Z624,Z624⟩,(R u32 Z1501 32),(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨(R u32 Z787 32),(R u34 Z1813 34),Z2781,Z3868⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,Z1076,Z2109,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1308 18),Z2337,Z3546⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,Z1546,Z2654,Z3759⟩,⟨Z821,Z1880,(R (R Z2884 u40 40) u55 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4005,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z2172,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3602⟩,⟨Z698,(R u34 (R u1 Z1663 1) 34),Z2696,Z3800⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2948,Z3918⟩⟩,⟨⟨⟨Z331,(R (R Z4023 u23 23) u107 107),Z331,Z331⟩,Z1212,Z2228,Z3337⟩,⟨⟨(R Z590 u28 28),(R Z4122 u107 107),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1453,Z2525,Z3644⟩,⟨(R Z745 u31 31),Z1753,(R (R Z2748 u119 119) u125 125),Z3832⟩,⟨Z962,(R u104 Z2041 104),Z2992,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2067,Z3112⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,Z1274,Z2320,Z3489⟩,⟨⟨Z630,Z4143,Z630,Z630⟩,Z1507,Z2623,Z3726⟩,⟨(R u32 Z794 32),(R u104 (R u98 Z1837 98) 104),Z2788,Z3876⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2117,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R u82 Z1323 82),Z2343,Z3561⟩,⟨⟨Z653,Z4160,Z653,Z653⟩,(R u127 (R u95 Z1594 95) 127),Z2665,Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z2907 u119 119) u128 128),Z3902⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,(R u95 Z1163 95),Z2179,Z3317⟩,⟨⟨Z534,Z4110,Z534,Z534⟩,(R u95 Z1378 95),Z2435,Z3616⟩,⟨(R Z719 u110 110),(R u34 Z1719 34),Z2706,Z3809⟩,⟨(R u82 Z912 82),Z1958,(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨Z335,(R Z4027 u23 23),Z335,Z335⟩,Z1224,Z2232,Z3384⟩,⟨⟨Z603,Z4126,Z603,Z603⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3670⟩,⟨(R Z750 u31 31),Z1765,(R (R Z2752 u119 119) u125 125),Z3840⟩,⟨Z970,(R u104 Z2045 104),Z2998,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u104 Z2053 104),Z3010⟩,⟨⟨Z344,(R Z4032 u23 23),Z344,Z344⟩,Z1236,Z2242,Z3439⟩,⟨⟨(R Z616 u108 108),Z4131,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1478,(R u98 (R u82 Z2583 82) 98),Z3686⟩,⟨Z778,Z1782,Z2761,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1059,Z2083,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4051,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,(R (R Z2327 u110 110) u125 125),Z3498⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,(R u32 Z1515 32),(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨Z807,Z1866,Z2802,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3994,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z517,Z4095,Z517,Z517⟩,(R u82 Z1334 82),Z2355,Z3578⟩,⟨⟨Z663,Z4165,Z663,Z663⟩,(R (R u95 Z1600 95) u96 96),Z2679,Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2932,Z3910⟩⟩,⟨⟨⟨Z309,Z4014,Z309,Z309⟩,(R u32 Z1196 32),Z2192,Z3324⟩,⟨⟨Z546,(R Z4115 u107 107),Z546,Z546⟩,Z1429,(R Z2460 u40 40),Z3632⟩,⟨Z724,(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨Z937,(R (R Z1983 u40 40) u55 55),Z2971,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),(R u104 Z2057 104),Z3017⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,Z1251,Z2281,Z3460⟩,⟨⟨Z620,Z4135,Z620,Z620⟩,Z1490,Z2597,Z3704⟩,⟨(R u32 Z783 32),Z1799,Z2776,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,Z2096,Z3196⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2332,Z3521⟩,⟨⟨Z643,Z4152,Z643,Z643⟩,Z1535,Z2647,Z3749⟩,⟨Z814,Z1874,(R (R Z2880 u40 40) u55 55),Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),(R u98 Z2163 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z524,(R Z4103 u107 107),Z524,Z524⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2392 63),Z3593⟩,⟨Z671,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2690,Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨Z328,(R Z4018 u23 23),Z328,Z328⟩,(R u32 Z1202 32),Z2224,Z3331⟩,⟨⟨Z565,(R Z4119 u107 107),Z565,Z565⟩,(R Z1441 u96 96),Z2511,Z3639⟩,⟨Z731,Z1746,Z2736,Z3829⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z2989,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3962,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u104 Z2063 104),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R u104 Z392 104),Z4042,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1265,(R Z2299 u61 61),Z3465⟩,⟨⟨Z625,Z4139,Z625,Z625⟩,(R u32 Z1502 32),(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨(R u32 Z789 32),(R u104 (R u98 Z1826 98) 104),Z2782,Z3873⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,(R u18 Z1077 18),(R (R Z2112 u97 97) u107 107),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2339,Z3553⟩,⟨⟨Z650,Z4157,Z650,Z650⟩,(R Z1547 u96 96),Z2655,Z3760⟩,⟨(R Z824 u96 96),Z1881,(R u104 Z2897 104),Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z2174,(R u63 Z3272 63)⟩,⟨⟨Z530,Z4107,Z530,Z530⟩,(R u95 Z1368 95),(R u63 Z2399 63),Z3613⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),Z2697,Z3801⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z2958,Z3919⟩⟩,⟨⟨⟨Z332,(R Z4024 u23 23),Z332,Z332⟩,Z1214,Z2229,Z3339⟩,⟨⟨Z593,(R Z4123 u107 107),Z593,Z593⟩,Z1464,(R Z2537 u97 97),Z3651⟩,⟨(R Z747 u31 31),Z1754,(R Z2749 u119 119),Z3833⟩,⟨Z963,(R u104 Z2042 104),Z2994,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1044 u23 23),Z2070,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4046,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3491⟩,⟨⟨Z631,Z4144,Z631,Z631⟩,Z1509,Z2624,Z3732⟩,⟨(R u32 Z796 32),(R u98 Z1841 98),Z2789,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u34 Z2119 34),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,(R u82 Z1325 82),Z2344,Z3572⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,(R u127 (R u95 Z1595 95) 127),Z2670,Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z2912,Z3906⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4010,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1166 95),Z2181,Z3318⟩,⟨⟨Z539,Z4111,Z539,Z539⟩,(R Z1391 u123 123),Z2448,Z3617⟩,⟨(R Z720 u110 110),(R u34 Z1720 34),Z2707,Z3810⟩,⟨(R u82 Z914 82),Z1971,(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨Z336,(R Z4028 u23 23),Z336,Z336⟩,Z1227,Z2233,Z3385⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,(R Z1472 u61 61),(R u34 (R u18 Z2557 18) 34),Z3680⟩,⟨(R u95 Z753 95),Z1766,Z2753,Z3841⟩,⟨(R u18 Z971 18),(R u104 Z2046 104),Z3001,Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
